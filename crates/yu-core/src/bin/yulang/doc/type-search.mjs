// Shared by the reference site and the self-contained HTML from yuami doc.
// Compare displayed tokens, without attempting to infer or unify a type.
export function typeTokens(text) {
  return text.normalize("NFKC").toLowerCase().match(/'?[\p{ID_Continue}]+|->|::|\S/gu) ?? [];
}

function matchesAt(type, query, start) {
  let forward, reverse;
  for (let i = 0; i < query.length; i++) {
    const a = query[i], b = type[start + i];
    if (!a.startsWith("'") || a.length === 1) {
      if (a !== b) return false;
      continue;
    }
    // Variable names may change, but repetitions, distinct variables and
    // the weak-polymorphism marker (spec §7.2b) must survive the rename.
    if (!b.startsWith("'") || b.length === 1 || (a[1] === "_") !== (b[1] === "_")) return false;
    forward ??= new Map();
    reverse ??= new Map();
    if (forward.has(a)) {
      if (forward.get(a) !== b) return false;
    } else {
      if (reverse.has(b)) return false;
      forward.set(a, b);
      reverse.set(b, a);
    }
  }
  return true;
}

export function containsType(type, query) {
  for (let start = 0; start <= type.length - query.length; start++) {
    if (matchesAt(type, query, start)) return true;
  }
  return false;
}
