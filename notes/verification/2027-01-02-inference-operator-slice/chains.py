"""Two early-completion policies for operator components with ready suppliers."""
from pathlib import Path
import sys


def candidate(source, policy):
    a = source.index("            let entry = &mut inputs.entries[i];")
    b = source.index("            // A terminal supplier", a)
    init = source[a:b].replace("&mut inputs.entries[i]", "inputs.entries[i]")
    init = init.replace("let before =", "let mut before =")
    if policy == "single":
        body = """            if let [j] = before
                && division == Id::MAX
                && let root = inputs.entries[*j].mark
                && root < n
            {
                #[cfg(test)]
                { inputs.visits += 1; }
                total.transfer(inputs.entries[root].evidence, &g.ports[i], false);
                before = &[];
            }
"""
    elif policy == "prefix":
        body = """            // A completed component cannot reach i. A fresh leaf without
            // a pending division is itself a complete singleton. Fold that
            // prefix in order, leaving any possible back edge, the remaining
            // predecessors and the virtual division to the usual DFS.
            while let Some((&j, rest)) = before.split_first() {
                let mark = inputs.entries[j].mark;
                let ready = if mark < n {
                    inputs.entries[mark].evidence
                } else if mark == Id::MAX && g.before[j].is_empty() {
                    let child = &mut inputs.entries[j];
                    child.mark = j;
                    child.evidence.lower = g.ports[j].lower;
                    inputs.open |= child.evidence.live;
                    if keep_order {
                        inputs.order.push(j);
                    }
                    child.evidence
                } else {
                    break;
                };
                #[cfg(test)]
                { inputs.visits += 1; }
                total.transfer(ready, &g.ports[i], false);
                before = rest;
            }
"""
    else:
        raise ValueError(policy)
    tail = source[source.index("            if before.is_empty()", b):]
    return source[:a] + init + body + "            let entry = &mut inputs.entries[i];\n" + tail


if __name__ == "__main__":
    sys.stdout.write(candidate(Path(sys.argv[1]).read_text(), sys.argv[2]))
