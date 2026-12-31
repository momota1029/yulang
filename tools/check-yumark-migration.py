"""Exercise the public TeX → Yumark → Tojihimo → Kyogo interfaces in a fresh directory."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile


TEX = r"""\newcommand{\target}{\R}
\newcommand{\R}{\mathbb{R}^n}
\renewcommand{\L}{\mathcal{L}}
\begin{document}
\section{Other}

Skipped.

\section{準備}
\label{sec:pre}

First paragraph. $\L$ and $\R$.

\begin{theorem}
\label{thm:square}
The square of $x\in\target$ is nonnegative.
\end{theorem}

\begin{proof}
The claim follows.
\end{proof}

\begin{equation}
x^2 \geq 0
\end{equation}
\end{document}
"""


def check(root):
    def run(*args, request=None, reject=False):
        result = subprocess.run(
            args, cwd=root, capture_output=True, timeout=30,
            input=None if request is None else json.dumps(request).encode() + b"\n",
        )
        if (result.returncode != 0) != reject:
            raise RuntimeError(f"{args} exited {result.returncode}: {result.stderr.decode()}")
        return result.stdout

    def convert(start):
        return json.loads(run("yumark_canvas", "--tex-draft", request={
            "source": tex, "section": start, "path": origin, "draft_path": draft,
        }))

    tex = TEX.replace("\n", "\r\n")
    origin, draft = "source.tex", "part/intro.yu"
    (root / origin).write_bytes(tex.encode())
    (root / "part").mkdir()
    whole = json.loads(run("yumark_canvas", "--tex-document", request={
        "source": tex, "path": origin, "draft_path": draft,
    }))
    assert "Skipped" in whole["source"] and "準備" in whole["source"]
    check = json.loads(run("yumark_canvas", "--check-map", request={
        "tex": tex, "yu": whole["source"], "map": whole["map"],
    }))
    assert check["review"] == "pending" and check["items"] == len(whole["map"]["items"])
    selected = next(s for s in convert(None)["sections"] if s["title"] == "準備")
    result = convert(selected["start"])
    mapping, yu = result["map"], result["source"]
    assert "Skipped" not in yu and mapping["draft"]["source"] == yu
    sidecar = draft + ".map.json"
    (root / draft).write_bytes(yu.encode())
    (root / sidecar).write_bytes(json.dumps(mapping).encode())
    cli = shutil.which("yuami") or "yulang"
    run(cli, "check-map", origin, draft)
    run("tojihimo", "init", draft, "v1", "first.json")
    snapshot = json.loads((root / "first.json").read_bytes())["source_map"]["snapshot"]
    assert [unit["kind"] for unit in snapshot["units"]] == [
        "heading", "paragraph", "theorem", "proof", "paragraph",
    ]
    assert "\\proof:\n    The claim follows." in yu
    assert snapshot["units"][-1]["annotations"]["tojihimo.yumark.display"] is True
    inputs = (origin, draft, sidecar, "--units")
    scan = json.loads(run("kyogo", "yumark-scan", *inputs, "first.json"))
    assert scan["review"] == "pending" and not scan["changes"]
    assert len(scan["candidates"]) == 5 and all(c["draft_units"] for c in scan["candidates"])

    assert not scan["recheck"]
    # The writer spells a single letter at the use site. R has
    # structure, so it still owns a definition and target depends on it.
    assert [(d["name"], d["yu_name"]) for d in mapping["math"]["definitions"]] == [
        ("R", "R"), ("target", "target"),
    ]
    assert "cal(L)" in yu and "bb(R)^n" in yu
    first = mapping["math"]["formulas"][0]["uses"][0]
    a, b = first["alphabet"]
    assert tex.encode()[a:b].decode() == TEX.splitlines()[2]
    assert yu.encode()[first["yu_start"]:first["yu_end"]].strip() == b"cal(L)"
    assert [f["item"] for f in mapping["math"]["formulas"]] == [1, 1, 2, 4]

    # Changing one declaration reaches both a direct use and its alias.
    # A separate edit to the equation should not be attributed to that change.
    combined = yu.replace("bb(R)", "bb(Q)").replace("x^2", "z^2")
    (root / draft).write_bytes(combined.encode())
    run("tojihimo", "update", draft, "mixed", "first.json", "mixed.json")
    report = json.loads(run("kyogo", "yumark-diff", *inputs, "mixed.json"))
    assert report["review"] == "pending"
    assert report["recheck"] == [
        dict(formula=1, item=1, definitions=["R"], direct=False, uncertain=False),
        dict(formula=2, item=2, definitions=["R"], direct=False, uncertain=False),
        dict(formula=3, item=4, definitions=[], direct=True, uncertain=False),
    ], report["recheck"]

    # Validate the pre-index form of version 1 in both tools as well.
    legacy = {k: v for k, v in mapping.items() if k != "math"}
    (root / sidecar).write_bytes(json.dumps(legacy).encode())
    (root / draft).write_bytes(yu.encode())
    run(cli, "check-map", origin, draft)
    assert json.loads(run("kyogo", "yumark-scan", *inputs, "first.json"))["review"] == "pending"
    (root / sidecar).write_bytes(json.dumps(mapping).encode())

    edited = yu.replace("First paragraph.", "First 追記 paragraph.")
    (root / draft).write_bytes(edited.encode())
    run(cli, "check-map", origin, draft, reject=True)
    run("kyogo", "yumark-scan", *inputs, "first.json", reject=True)
    run("tojihimo", "update", draft, "v2", "first.json", "second.json")
    diff = json.loads(run("kyogo", "yumark-diff", *inputs, "second.json"))
    assert diff["review"] == "pending" and diff["candidates"] == scan["candidates"]
    assert not diff["recheck"]
    change, = diff["changes"]
    assert change["candidates"] == [1] and not change["before"] and change["after"] == "追記 "
    (root / origin).write_bytes(TEX.encode())
    run("kyogo", "yumark-diff", *inputs, "second.json", reject=True)
    assert not (root / ".kyogo").exists()


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory))
    print("TeX → Yumark → Tojihimo → Kyogo: 5 candidates, 2 dependent formulas, 1 direct edit, no approval")
