"""Prepare only the compact playground std in a disposable Yulang2 export."""
from pathlib import Path

# Guard the edit against a checkout or a different source revision. The
# caller extracts the paths listed in the playground README with Git.
root = Path.cwd()
if (root / ".git").exists():
    raise SystemExit("Use a temporary git archive, never a checkout")
build = root / "crates/wasm/build.rs"
lib = root / "crates/wasm/src/lib.rs"
before = '''    if let Err(error) = write_embedded_full_std_artifact() {
        panic!("failed to build embedded full std artifact: {error}");
    }
'''
lookup = "fn embedded_full_std_artifact() -> EmbeddedArtifactLookup {"
text = build.read_text()
source = lib.read_text()
if text.count(before) != 1 or source.count(lookup) != 1:
    raise SystemExit("Expected unmodified d4c8bc8fc sources")
build.write_text(text.replace(before, ""))
source = source.replace(
    'include_bytes!(concat!(env!("OUT_DIR"), "/embedded_full_std.yucu"))', "&[]"
)
lib.write_text(source.replace(lookup, lookup + '''
    assert!(!EMBEDDED_FULL_STD_ARTIFACT.is_empty(), "full std required by benchmark");'''))
