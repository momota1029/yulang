"""Derive four distinct silent pages from the single-page curve fixture."""
from pathlib import Path
import sys

base = Path(sys.argv[1]).read_text()
head, _ = base.split("\\scene:", 1)
head = head.replace("my sheet =", "my sheet name =")
head = head.replace('"Yulang   /   Yumark"', "name")
pages = []
for i, name in enumerate(["BLUE", "MINT", "GOLD", "OCEAN"]):
    effect = ('\\cover()', '\\wipe(1)', '\\zoom(x=320,y=180,109)', '\\cover()')[i]
    pages.append(f'''\\scene:
    \\sheet("{name}")

{effect}

\\hold(1)

\\trace(ink=mint,width=3,first)

\\hold(1)
''')
Path(sys.argv[2]).write_text(head + "\n".join(pages))
