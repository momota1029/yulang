"""Read Yuami CSTs after ordinary checking. Only analyse return provenance.
The original calls, guards, actuals and earlier statements stay in Yuami.
Unknown shapes fail the experiment instead of silently becoming scalars.
"""
from dataclasses import dataclass, field
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from reach import Plan, answer, explicit

HERE = Path(__file__).resolve().parent


@dataclass
class Node:
    kind: str
    text: str
    start: int
    children: list = field(default_factory=list)

    def one(self, kind):
        x, = [c for c in self.children if c.kind == kind]
        return x

    def below(self, kind):
        if self.kind == kind:
            yield self
        for child in self.children:
            yield from child.below(kind)


def definitions(tool, path, names):
    text = Path(path).read_bytes()
    dump = subprocess.check_output([tool, path, *names], text=True)
    stack = []
    result = {}
    for row in dump.splitlines():
        level, kind, a, b = row.split()
        node = Node(kind, text[int(a):int(b)].decode().strip(), int(a))
        del stack[int(level):]
        if stack:
            stack[-1].children.append(node)
        else:
            result[node.start] = node
        stack.append(node)
    defs = {next(d.one("BindingHeader").below("IdentifierPattern")).text: d
            for d in result.values()}
    assert set(defs) == set(names) and len(defs) == len(result)
    return defs


def check(binary, path):
    line = subprocess.check_output([binary, path], text=True, timeout=40).strip()
    plain, printed, *items = line.split("\t")
    assert plain == printed == "ok"
    return dict(item.split("=", 1) for item in items)


class Slice:
    def __init__(self, defs, types):
        self.plan = Plan()
        self.defs = defs
        self.types = types
        self.roots = {}
        self.opaque = {}
        self.call_sites = set()
        self.guards = set()
        self.prefixes = set()

    def root(self, name):
        if name not in self.roots:
            body = self.defs[name].one("BindingBody")
            self.roots[name] = self.lower(body, {})
        return self.roots[name]

    def lower(self, n, aliases):
        # The external functions return pairs without parameter references
        # in their results. All actuals have been checked by Yuami.
        if n.kind in ("BindingBody", "Statement"):
            child, = n.children
            return self.lower(child, aliases)
        if n.kind == "IndentedStatementBlock":
            *prefix, result = [c for c in n.children if c.kind == "Statement"]
            local = aliases.copy()
            for stmt in prefix:
                self.prefixes.add(id(stmt))
                patterns = list(stmt.below("ParenthesizedPattern"))
                if patterns:
                    pattern, = patterns
                    names = [x.text for x in pattern.below("IdentifierPattern")]
                    call = stmt.one("BindingStatement").one("BindingBody").one("OperatorChain")
                    pair = self.lower(call, local)
                    kind, fields = self.plan.nodes[pair]
                    assert kind == "product" and len(fields) == len(names)
                    local.update((key, fields[i]) for i, key in enumerate(names))
            return self.lower(result, local)
        if n.kind == "IfExpression":
            arms = []
            for arm in n.children:
                if arm.kind == "IfArm":
                    self.guards.add(id(arm.one("Condition")))
                else:
                    assert arm.kind == "ElseArm"
                arms.append(self.lower(arm.children[-1], aliases))
            assert n.children[-1].kind == "ElseArm" and len(arms) >= 2
            return self.plan.node("choice", *arms)
        if n.kind == "ParenthesizedExpression":
            a, b = n.children
            return self.plan.pair(self.lower(a, aliases), self.lower(b, aliases))
        if n.kind == "OperatorChain":
            head, *tail = n.children
            if not tail:
                return self.lower(head, aliases)
            if head.kind == "IdentifierExpression" and head.text in ("beta_tails", "gamma_tails"):
                self.call_sites.add(id(n))
                tag = head.text.split("_")[0]
                result = self.types[tag].split(" -> ")[-1]
                assert result == "(float, float)"
                return self.plan.pair(*(self.plan.node("leaf", (n.start, f"{tag}.{i}", "float"))
                                        for i in (0, 1)))
            if head.kind == "IdentifierExpression" and head.text in self.defs:
                self.call_sites.add(id(n))
                assert all(a.kind == "MlArgument" for a in tail)
                # These two non-generic callees have closed scalar outputs.
                return self.plan.node("call", self.root(head.text))
            # Only the four compound coordinates of triangle_tails are opaque.
            # No type is guessed for arithmetic.
            if any(c.kind == "InfixOperatorUse" for c in tail):
                self.opaque[n.start] = n.text
                return self.plan.node("leaf", (n.start, n.text, "?"))
        if n.kind in ("IntegerLiteral", "FloatLiteral"):
            ty = "int" if n.kind == "IntegerLiteral" else "float"
            return self.plan.node("leaf", (n.start, n.text, ty))
        if n.kind == "IdentifierExpression" and n.text in aliases:
            return aliases[n.text]
        raise ValueError((n.kind, n.text))

    def query(self, wrapper, expected):
        chain = self.defs[wrapper].one("BindingBody").one("OperatorChain")
        fn, args, tail = chain.children
        assert (fn.kind, args.kind, tail.kind) == ("IdentifierExpression", "CallTail", "FieldTail")
        assert tail.text in (".0", ".1")
        i = int(tail.text[1])
        self.call_sites.add(id(chain))
        root = self.root(fn.text)
        result = answer(self.plan.compile([i])[root][0], 1)
        assert result and result == explicit(self.plan.expand(root, []), [i])
        origins = sorted(site for _, site in result)
        public = self.types[expected].split(" -> ")[-1]
        assert all(ty == public or ty == "?" for _, _, ty in origins)
        print(wrapper, i, public, *[f"{a}/{b}" for a, b, _ in origins])
        return [b for _, b, _ in origins]


def scalar_checks(dist, opaque, binary):
    # Preserve original parameters and the block up to its final conditional.
    fn = dist["triangle_tails"]
    stmt = list(fn.one("BindingBody").one("IndentedStatementBlock").children)[-1]
    assert stmt.kind == "Statement" and stmt.text.startswith("if ")
    head = fn.text[:fn.text.rindex(stmt.text)]
    source = ["use std::stats::numeric::{finite,positive}",
              dist["observation"].text, dist["triangle_width"].text]
    for i, expr in enumerate(opaque.values()):
        source.append(head.replace("my triangle_tails", f"our part{i}", 1) + expr)
    with TemporaryDirectory() as directory:
        path = Path(directory) / "pieces.yu"
        path.write_text("\n".join(source) + "\n")
        types = check(binary, path)
        for i in range(len(opaque)):
            assert types[f"part{i}"] == "float -> float -> float -> float -> float"


def main(tool, binary):
    dist = definitions(tool, "lib/std/stats/dist.yu", ["observation", "triangle_width", "triangle_tails", "ptriang", "striang"])
    counts = definitions(tool, "lib/std/stats/counts.yu", [
        "binomial_tails", "nb_tails", "binomial", "negative_binomial", "poisson",
        "pbinom", "sbinom", "ppois", "spois", "pnbinom", "snbinom"])
    font = definitions(tool, "lib/std/yumark/typeset.yu", ["cm_subarray"])
    types = check(binary, HERE / "stats.yu")
    with TemporaryDirectory() as directory:
        path = Path(directory) / "font.yu"
        path.write_text(font["cm_subarray"].text + "\nour left x = cm_subarray(x).0\n"
                        "our right x = cm_subarray(x).1\n")
        types.update(check(binary, path))
        font = definitions(tool, str(path), ["cm_subarray", "left", "right"])
    print("wrapper index public_type leaf_byte_offset/source")
    c = Slice({**dist, **counts, **font}, types)
    for stem, suffix in [("triang", "triangle"), ("binom", "bin"),
                         ("nbinom", "neg"), ("pois", "pois")]:
        p = c.query("p" + stem, "lower_" + suffix)
        s = c.query("s" + stem, "upper_" + suffix)
        if stem == "pois":
            assert p == ["0.0", "gamma.1"] and s == ["1.0", "gamma.0"]
        elif stem != "triang":
            assert p[-1] == "beta.0" and s[-1] == "beta.1"
        else:
            assert len(p) == len(s) == 4 and p[:2] == ["0.0", "1.0"] and s[:2] == ["1.0", "0.0"]
    assert c.query("left", "left") == ["1036", "914", "815", "850", "789", "789"]
    assert c.query("right", "right") == ["146", "146", "146", "135", "127", "120"]
    print("guard sites", len(c.guards), "prefix statements", len(c.prefixes),
          "wrapper and result calls", len(c.call_sites))
    assert len(c.opaque) == 4
    scalar_checks(dist, c.opaque, binary)
    print("four isolated triangle coordinates checked in original parameter and local context")


if __name__ == "__main__":
    main(*sys.argv[1:])
