"""Locate fenced examples in spec/*.md, keeping both the source and the Markdown margin."""
from dataclasses import dataclass
from pathlib import Path
import re


@dataclass(frozen=True)
class Block:
    file: str
    line: int
    language: str
    margin: int
    raw: str

    @property
    def site(self):
        return f"{self.file}:{self.line}"

    @property
    def body(self):
        # A fence nested in a list removes at most its opening indent.
        # dedent() would also remove indentation belonging to the program.
        return re.sub(rf"(?m)^ {{0,{self.margin}}}", "", self.raw) if self.margin else self.raw


def blocks(directory):
    """Read all fence languages so a quoted fence inside a longer example stays literal."""
    for md in sorted(Path(directory).glob("*.md")):
        with md.open(encoding="utf-8", newline="") as f:
            lines = f.readlines()
        start = None
        for i, physical in enumerate(lines, 1):
            line = physical.rstrip("\r\n")
            if start is None:
                match = re.fullmatch(r"( *)(`{3,}|~{3,})[ \t]*([^`]*?)\s*", line)
                if match:
                    indent, fence, info = match.groups()
                    start = i
            elif line.strip().startswith(fence) and not line.strip().strip(fence[0]):
                lang = info.split()[0] if info else ""
                raw = "".join(lines[start:i - 1])
                yield Block(md.name, start, lang, len(indent), raw)
                start = None
        if start is not None:
            raise ValueError(f"{md}:{start}: unclosed {fence} fence")
