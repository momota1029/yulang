"""A US Letter article using the installed standard SATySFi packages."""
from pathlib import Path

def satysfi(root, cases):
    header = r"""@require: stdja
@require: math

let-block ctx +body text =
  read-block (ctx |> set-font-size 10pt |> set-leading 12pt
                  |> set-paragraph-margin 0pt 3pt) text
in
let page = (|
  paper-size = USLetter;
  text-width = 360pt;
  text-height = 612pt;
  text-origin = (126pt,90pt);
  header-origin = (126pt,56pt);
  footer-origin = (126pt,735pt);
  header-width = 360pt;
  footer-width = 360pt;
  show-pages = true;
|) in
document (|
  title = {Notes on intervals};
  author = {Temi Narita};
  show-title = true;
  show-toc = false;
|) ?:page '<
  +body<
  +p{Abstract. We describe a map between two intervals.}
  +section{Introduction}<
"""
    for case, n in cases.items():
        folder = Path(root) / case
        folder.mkdir(exist_ok=True, parents=True)
        parts = [header]
        for i in range(1, n+1):
            parts.append(f"    +p{{Row {i:03d} is a short paragraph about intervals.}}\n")
            if case == "math":
                parts.append(r"    +math(" + "$" + r"{f(x) = \frac{x^2 + " + str(i)
                             + r"}{1+x^2} + \sqrt{x^2+y^2}});" + "\n")
        (folder / "article.saty").write_text("".join(parts) + "  >\n  >\n>\n")


def check(pdf, n, expected):
    from hashlib import sha256
    import re
    import subprocess
    import unicodedata

    raw = subprocess.check_output(["pdftotext","-raw",pdf,"-"],timeout=20).decode()
    labels = re.findall(r"Row\s+(\d+)\s+is a short paragraph about intervals\.",raw)
    assert list(map(int,labels))==list(range(1,n+1)),(pdf,labels[:5],len(labels))
    for part in ("Notes on intervals","Temi Narita","We describe a map between two intervals.","Introduction"):
        assert part in raw, (pdf,part)
    if pdf.parent.name=="math":
        # This font's PDF text map loses superscripts and the radical. Check
        # the constants in order, then compare all rendered pages to trial 0.
        clean = re.sub(r"\s+","",unicodedata.normalize("NFKC",raw))
        values = re.findall(r"f\(x\)=x\+(\d+)1\+x\+x\+y",clean)
        assert list(map(int,values))==list(range(1,n+1)),(pdf,values,clean[:240])
    digest = sha256()
    proc = subprocess.Popen(["pdftoppm","-r","108","-gray",pdf],stdout=subprocess.PIPE)
    while data := proc.stdout.read(1024*1024):
        digest.update(data)
    assert proc.wait(90)==0
    assert digest.digest()==expected.setdefault(pdf.parent.name,digest.digest())
    pages = raw.rstrip("\n\f").split("\f")
    return len(pages), "/".join(str(p.count("Row ")) for p in pages)
