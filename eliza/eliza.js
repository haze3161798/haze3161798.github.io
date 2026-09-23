/*
 * eliza.js — ELIZA 中文版引擎
 *
 * 仿照 Joseph Weizenbaum 1966 年的 ELIZA（DOCTOR 劇本）以及
 * mass:werk 的 elizabot.js 的作法，但針對中文做了調整：
 *
 *   1. 中文沒有空格分詞，所以關鍵字用「子字串比對」而不是「單字比對」。
 *   2. 代名詞反轉（我→你）用一次到位的正規表示式替換，避免換過去又換回來。
 *   3. 擷取到的片段會自動去掉尾端標點與語助詞（啊、吧、嗎…）。
 *
 * 處理流程（transform）：
 *   輸入 → 正規化 → 檢查是否道別 → 前置替換 → 拆成子句
 *   → 每個子句找關鍵字 → 依 rank 排序 → 依序試分解規則
 *   → 第一個成功的規則挑一個重組模板 → 填入擷取片段（已反轉代名詞）
 *   → 都失敗就用記憶或預設回覆
 *
 * 使用方式：
 *   const bot = new ElizaBot(ELIZA_SCRIPT_ZH);
 *   bot.getInitial();        // 開場白
 *   bot.transform("我很累");  // 回覆
 *   bot.quit;                // 使用者道別後為 true
 */
(function (root, factory) {
  if (typeof module === "object" && module.exports) {
    module.exports = factory();
  } else {
    root.ElizaBot = factory();
  }
}(typeof self !== "undefined" ? self : this, function () {
  "use strict";

  // 擷取片段頭尾要去掉的標點
  const PUNCT_EDGE = /^[\s，,、。.！!？?；;：:…~～「」『』"'()（）]+|[\s，,、。.！!？?；;：:…~～「」『』"'()（）]+$/g;
  // 擷取片段尾端要去掉的語助詞
  const PARTICLE_END = /[啊吧喔哦耶呢嘛嗎啦欸唷囉哩喲呀哇]+$/;
  // 拆句用的標點（逗號不拆，讓「如果…就…」這類句子保持完整）
  const SENTENCE_SPLIT = /[。！？!?；;\n]+/;
  // 中日韓文字範圍（用來移除中文字之間多餘的空白）
  const CJK = "[\\u3400-\\u9fff\\uf900-\\ufaff\\u3000-\\u303f\\uff00-\\uffef]";
  const SPACE_BETWEEN_CJK = new RegExp("(?<=" + CJK + ") +| +(?=" + CJK + ")", "g");
  const TEMPLATE_SLOT = /\((\d+)\)/g;

  function escapeRegExp(s) {
    return s.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  }

  function byLengthDesc(a, b) {
    return b.length - a.length;
  }

  function randomIndex(n) {
    return Math.floor(Math.random() * n);
  }

  class ElizaBot {
    constructor(script, options) {
      if (!script || !Array.isArray(script.keywords)) {
        throw new Error("ElizaBot 需要一份劇本（script）");
      }
      this.script = script;
      this.options = Object.assign({ memoryChance: 0.4, maxMemory: 5 }, options || {});
      this._compile();
      this.reset();
    }

    /* ---------- 編譯劇本：把字串規則變成 RegExp ---------- */

    _compile() {
      const s = this.script;

      // 同義詞展開：@名稱 → (?:a|b|c)，長的排前面避免被短的先搶走
      this._expand = (pattern) => pattern.replace(/@([㐀-鿿A-Za-z0-9_]+)/g, (m, name) => {
        const list = s.synons && s.synons[name];
        if (!list) throw new Error("劇本裡沒有定義同義詞群組：@" + name);
        return "(?:" + list.slice().sort(byLengthDesc).map(escapeRegExp).join("|") + ")";
      });

      // 前置替換與代名詞反轉，都是「一次掃過、長字優先」
      this._preRe = this._buildMapRegex(s.pres);
      this._postRe = this._buildMapRegex(s.posts);

      // 道別用字
      const quits = (s.quits || []).map(q => escapeRegExp(q.toLowerCase()));
      this._quitRe = quits.length ? new RegExp(quits.join("|")) : null;

      // 關鍵字
      this._keywords = [];
      this._byName = {};
      s.keywords.forEach((kw, order) => {
        const keys = Array.isArray(kw.key) ? kw.key : [kw.key];
        const name = keys[0];
        const alts = keys.map(k => k.startsWith("@") ? this._expand(k) : escapeRegExp(k.toLowerCase()));
        // pattern：用正規表示式決定這個關鍵字要不要觸發（例如整句只有「對」「嗯」）
        let keyRe;
        if (name === "xnone") keyRe = /.*/;
        else if (kw.pattern) keyRe = new RegExp(this._expand(kw.pattern));
        else keyRe = new RegExp(alts.join("|"));
        const compiled = {
          name: name,
          rank: typeof kw.rank === "number" ? kw.rank : 0,
          order: order,
          re: keyRe,
          rules: (kw.rules || []).map(rule => ({
            re: new RegExp(this._expand(rule.decomp)),
            reasmb: rule.reasmb.slice(),
            idx: randomIndex(rule.reasmb.length)
          })),
          memory: null
        };
        if (kw.memory && kw.memory.length) {
          const memDecomp = kw.memoryDecomp || (kw.rules && kw.rules[0] && kw.rules[0].decomp) || ".*";
          compiled.memory = {
            re: new RegExp(this._expand(memDecomp)),
            reasmb: kw.memory.slice(),
            idx: randomIndex(kw.memory.length)
          };
        }
        keys.forEach(k => { this._byName[k] = compiled; });
        this._keywords.push(compiled);
      });

      this._xnone = this._byName["xnone"] || {
        name: "xnone", rank: -1, order: 9999, re: /.*/,
        rules: [{ re: /.*/, reasmb: ["請繼續說。"], idx: 0 }], memory: null
      };
      // xnone 不參與一般搜尋
      this._keywords = this._keywords.filter(k => k.name !== "xnone");
    }

    _buildMapRegex(map) {
      if (!map) return null;
      const keys = Object.keys(map).sort(byLengthDesc);
      if (!keys.length) return null;
      return { re: new RegExp(keys.map(escapeRegExp).join("|"), "g"), map: map };
    }

    /* ---------- 對話狀態 ---------- */

    reset() {
      this.memory = [];
      this.quit = false;
      this._lastReply = "";
      this._initialIdx = randomIndex(this.script.initials.length);
      this._finalIdx = randomIndex(this.script.finals.length);
    }

    getInitial() {
      const list = this.script.initials;
      return list[this._initialIdx++ % list.length];
    }

    getFinal() {
      const list = this.script.finals;
      return list[this._finalIdx++ % list.length];
    }

    /* ---------- 主要流程 ---------- */

    transform(input) {
      const text = this._normalize(input);

      if (!text) {
        return this._pickPlain(this.script.empty || ["請繼續說。"]);
      }

      if (this._quitRe && this._quitRe.test(text)) {
        this.quit = true;
        return this.getFinal();
      }

      const prepared = this._applyMap(text, this._preRe);
      const clauses = prepared.split(SENTENCE_SPLIT).map(c => c.trim()).filter(Boolean);

      // 收集所有（子句, 關鍵字）組合，依 rank 由高到低、再依出現順序排序
      const candidates = [];
      clauses.forEach((clause, ci) => {
        this._keywords.forEach(kw => {
          if (kw.re.test(clause)) candidates.push({ kw, clause, ci });
        });
      });
      candidates.sort((a, b) =>
        (b.kw.rank - a.kw.rank) || (a.ci - b.ci) || (a.kw.order - b.kw.order));

      // 最優先的關鍵字若帶有記憶模板，先把記憶存起來（仿原版 ELIZA 的 MY 記憶）
      if (candidates.length && candidates[0].kw.memory) {
        this._remember(candidates[0].kw, candidates[0].clause);
      }

      for (const c of candidates) {
        const reply = this._applyKeyword(c.kw, c.clause, 0);
        if (reply) return this._finish(reply);
      }

      // 沒有任何規則成立：有機會拿出先前的記憶
      if (this.memory.length && Math.random() < this.options.memoryChance) {
        return this._finish(this.memory.shift());
      }

      return this._finish(this._applyKeyword(this._xnone, prepared, 0) || "請繼續說。");
    }

    /* ---------- 內部工具 ---------- */

    _normalize(input) {
      let t = String(input == null ? "" : input).trim().toLowerCase();
      t = t.replace(/[　\s]+/g, " ");
      t = t.replace(SPACE_BETWEEN_CJK, "");
      return t;
    }

    _applyMap(text, compiled) {
      if (!compiled) return text;
      return text.replace(compiled.re, m => compiled.map[m]);
    }

    // 代名詞反轉：我→你、你→我
    reflect(text) {
      return this._applyMap(text, this._postRe);
    }

    _cleanGroup(g) {
      let s = (g || "").replace(PUNCT_EDGE, "");
      s = s.replace(PARTICLE_END, "");
      s = s.replace(PUNCT_EDGE, "");
      return this.reflect(s);
    }

    _slotsFilled(template, groups) {
      let ok = true;
      template.replace(TEMPLATE_SLOT, (m, n) => {
        if (!groups[Number(n) - 1]) ok = false;
        return m;
      });
      return ok;
    }

    _fill(template, groups) {
      return template.replace(TEMPLATE_SLOT, (m, n) => groups[Number(n) - 1] || "");
    }

    _applyKeyword(kw, clause, depth) {
      for (const rule of kw.rules) {
        const m = rule.re.exec(clause);
        if (!m) continue;
        const groups = m.slice(1).map(g => this._cleanGroup(g));
        const usable = rule.reasmb.filter(t => this._slotsFilled(t, groups));
        if (!usable.length) continue;

        let template = usable[rule.idx++ % usable.length];
        if (template.startsWith("goto ")) {
          const target = this._byName[template.slice(5).trim()];
          if (target && depth < 5) {
            const r = this._applyKeyword(target, clause, depth + 1);
            if (r) return r;
          }
          continue;
        }

        let reply = this._fill(template, groups);
        // 避免連續兩句一模一樣
        if (reply === this._lastReply && usable.length > 1) {
          template = usable[rule.idx++ % usable.length];
          if (!template.startsWith("goto ")) reply = this._fill(template, groups);
        }
        return reply;
      }
      return null;
    }

    _remember(kw, clause) {
      const mem = kw.memory;
      const m = mem.re.exec(clause);
      if (!m) return;
      const groups = m.slice(1).map(g => this._cleanGroup(g));
      const usable = mem.reasmb.filter(t => this._slotsFilled(t, groups));
      if (!usable.length) return;
      const reply = this._fill(usable[mem.idx++ % usable.length], groups);
      this.memory.push(reply);
      if (this.memory.length > this.options.maxMemory) this.memory.shift();
    }

    _pickPlain(list) {
      return this._finish(list[randomIndex(list.length)]);
    }

    _finish(reply) {
      this._lastReply = reply;
      return reply;
    }
  }

  return ElizaBot;
}));
