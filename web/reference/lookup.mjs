import { containsType, typeTokens } from "../../crates/yu-core/src/bin/yulang/doc/type-search.mjs";

const normalize = value => value.normalize("NFKC").toLowerCase().trim();

// Search the source path as an alias. Only the declaration itself is
// displayed, since re-exports can change the name used at a call site.
export function prepareIndex(index) {
  for (const topic of index.topics) {
    topic.search = normalize(topic.title + " " + topic.body);
    topic.label = normalize(topic.body.split("\n", 1)[0]);
  }
  for (const row of index.declarations) {
    const path = "std::" + row.file.slice(0, -3).replaceAll("/", "::");
    const name = row.owner ? row.owner + "." + row.name : row.name;
    const full = path + "::" + (row.module || "") + name;
    row.keys = [row.name, name, path, full].map(normalize);
    row.signature = typeTokens(row.type || "");
    row.description = normalize([full, path + "::" + row.name, row.file, row.header, row.doc].join(" "));
    row.search = row.description + " " + normalize(row.type || "");
  }
  return index;
}

export function lookup(index, query) {
  const words = normalize(query).split(/\s+/);
  const matches = text => words.every(word => text.includes(word));
  // A named symbol in a heading outranks punctuation in prose or examples.
  // This distinguishes `::` from a substring of `std::data::map`.
  const code = "`" + normalize(query) + "`";
  const rank = row => {
    if (row.label.includes(code)) return 5;
    if (row.search.includes("\n| " + code)) return 4;
    // A project name can occur in several chapters' headings.
    if (!row.link.includes("#") && matches(normalize(row.title))) return 3;
    if (matches(normalize(row.heading))) return 2;
    return Number(row.search.includes(code));
  };
  const topics = index.topics.filter(row => matches(row.search)).sort((a, b) => rank(b) - rank(a));
  const signature = normalize(query).replace(/\s+/g, " ");
  const type = signature.includes("->") ? typeTokens(signature) : null;
  const declarations = [];
  for (const row of index.declarations) {
    let exact;
    if (type) {
      const found = containsType(row.signature, type);
      if (!found && !row.description.includes(signature)) continue;
      exact = found && row.signature.length === type.length;
    } else {
      if (!matches(row.search)) continue;
      exact = words.some(word => row.keys.includes(word));
    }
    declarations.push({ ...row, exact });
  }
  declarations.sort((a, b) => Number(b.exact) - Number(a.exact) || Number(!!b.doc) - Number(!!a.doc));
  return { topics, declarations };
}
