import type { LanguageRegistration } from "vitepress";

const grammar: LanguageRegistration = {
  name: "yuami",
  scopeName: "source.yulang",
  fileTypes: ["yu"],
  aliases: ["yuami-fragment", "yulang", "yulang-fragment"],
  patterns: [
    { include: "#comment" },
    { include: "#string" },
    { include: "#number" },
    { include: "#keyword" },
    { include: "#type-var" },
    { include: "#role" },
    // A column-zero manuscript marker takes precedence over a range.
    { name: "keyword.control.yulang", match: "^\\.\\.\\.(?=[ \\t]*\\r?$)" },
    { include: "#operator" },
    { include: "#tag" },
    { include: "#identifier" },
  ],
  repository: {
    comment: {
      name: "comment.line.yulang",
      match: "--.*$",
    },
    string: {
      name: "string.quoted.double.yulang",
      begin: '"',
      end: '"',
      patterns: [
        { name: "constant.character.escape.yulang", match: "\\\\." },
      ],
    },
    number: {
      name: "constant.numeric.yulang",
      match: "\\b[0-9]+(?:\\.[0-9]+)?\\b",
    },
    keyword: {
      name: "keyword.control.yulang",
      match:
        "\\b(my|our|pub|use|mod|if|else|case|struct|enum|error|with|derives|where|type|cast|act|catch|role|impl|for|in|sub|return|guard|each|all|any|once|true|false)\\b",
    },
    tag: {
      name: "constant.other.symbol.yulang",
      match: "(?<![A-Za-z0-9_)\\]]):[a-z_][a-zA-Z0-9_]*",
    },
    role: {
      name: "entity.name.type.yulang",
      match: "\\b[A-Z][a-zA-Z0-9_]*\\b",
    },
    "type-var": {
      name: "entity.name.type.yulang",
      match: "'[a-z_][a-zA-Z0-9_]*",
    },
    operator: {
      name: "keyword.operator.yulang",
      match: "->|=>|::|\\.\\.|&&|\\|\\||[+\\-*/%<>=!&|^~]+",
    },
    identifier: {
      patterns: [
        {
          name: "support.function.yulang",
          match: "\\b(say|print)\\b",
        },
        {
          name: "variable.other.yulang",
          match: "\\$[a-z_][a-zA-Z0-9_]*",
        },
        {
          name: "variable.other.mutable.yulang",
          match: "&[a-z_][a-zA-Z0-9_]*",
        },
        {
          name: "entity.name.type.struct.yulang",
          match: "\\b[a-z][a-zA-Z0-9_]*(?=\\s*\\{)",
        },
        {
          name: "variable.other.yulang",
          match: "\\b[a-z_][a-zA-Z0-9_]*\\b",
        },
      ],
    },
  },
};

export default grammar;
