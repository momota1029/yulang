"""Expectations for source examples in the Japanese specification."""
from dataclasses import dataclass, field
from spec_blocks import Block


@dataclass(frozen=True)
class Gap:
    """A known check failure, separate from the language contract."""
    layer: str
    cause: str
    at: str

    def __post_init__(self):
        if not self.layer or not self.at.strip() or self.cause in ('', 'Syntax', 'Unknown', 'Unsupported'):
            raise ValueError("identify the failing stage, primary diagnostic and fragment")


@dataclass(frozen=True)
class Case:
    source: str
    stdout: str | None = None
    roots: str | None = None
    types: tuple[str, ...] = ()
    reject: str | None = None
    at: str | None = None
    occurrence: int | None = None
    warning: str | None = None
    tests: int | None = None
    files: dict[str, str] = field(default_factory=dict)
    install: tuple[str, ...] = ()
    gap: Gap | None = None

    def expected_span(self):
        """One-based occurrence in the actual program, in UTF-8 byte offsets."""
        if self.occurrence is None:
            return None
        if not self.at or not 1 <= self.occurrence <= self.source.count(self.at):
            raise ValueError("missing diagnostic occurrence")
        parts = self.source.split(self.at, self.occurrence)
        start = len(self.at.join(parts[:-1]).encode())
        return [start, start + len(self.at.encode())]

    @property
    def action(self):
        if self.reject:
            return 'reject'
        if self.tests is not None:
            return 'test'
        if self.roots is not None or self.stdout is not None:
            return 'run'
        return 'types' if self.types else 'check'


@dataclass
class Example:
    block: Block
    cases: list[Case] = field(default_factory=list)
    note: str = ''

    @property
    def code(self):
        return self.block.body

    def add(self, *, before='', after='', part=None, prefix='', suffix='', **contract):
        """Supply the surrounding program separately. Keep the unmodified block for inspection."""
        source = self.code if part is None else part
        if part is not None and (not source.strip() or source not in self.code):
            raise ValueError(f"{self.block.site}: excerpt is not verbatim")
        source = prefix + source + suffix
        program = ''.join(x if x.endswith('\n') else x + '\n' for x in (before, source, after) if x)
        self.cases.append(Case(program, **contract))

    def run(self, out, **context):
        self.add(stdout=out, **context)

    def roots(self, roots, **context):
        self.add(roots=roots, **context)

    def reject(self, cause, **context):
        self.add(reject=cause, **context)


class Book:
    def __init__(self, blocks):
        self.examples = [Example(b) for b in blocks]
        self.used = set()

    def chapter(self, chapter):
        """Anchor to an unambiguous quote, independent of line numbers or block order."""
        examples = [e for e in self.examples if e.block.file.split('.')[0].split('-')[0] == chapter]

        def get(anchor):
            matches = [e for e in examples if anchor in e.code]
            if len(matches) != 1:
                raise ValueError(f"{chapter}: {len(matches)} examples containing {anchor!r}")
            entry, = matches
            if entry.block.site in self.used:
                raise ValueError(f"{entry.block.site}: duplicate registration")
            self.used.add(entry.block.site)
            return entry

        return get

    def validate(self):
        missing = []
        for e in self.examples:
            if not e.cases and not e.note:
                missing.append(e.block.site)
            for c in e.cases:
                if not c.source.strip():
                    raise ValueError(f"{e.block.site}: empty example")
                if c.at is not None and not c.reject:
                    raise ValueError(f"{e.block.site}: a diagnostic span requires a rejection")
                c.expected_span()
                if c.reject and (c.stdout is not None or c.roots is not None or c.types
                                 or c.tests is not None or c.warning):
                    raise ValueError(f"{e.block.site}: contradictory expectations")
                if c.tests is not None and (c.stdout is not None or c.roots is not None):
                    raise ValueError(f"{e.block.site}: test and run are separate actions")
                if c.gap and (not isinstance(c.gap, Gap) or c.gap.at not in c.source):
                    raise ValueError(f"{e.block.site}: unknown failure fragment")
        if missing:
            raise ValueError('missing specification contracts: ' + ', '.join(missing))


def register(blocks):
    from . import declarations, expressions, types, effects, roles, library, documents
    book = Book(blocks)
    for module in (declarations, expressions, types, effects, roles, library, documents):
        module.cases(book)
    book.validate()
    return book.examples
