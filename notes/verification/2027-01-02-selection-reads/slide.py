"""Render the opt-in session fixture through both CLIs with fixed fonts and date."""
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys

d = Path(sys.argv[1]).resolve()
source = (d / "old/crates/yu-core/tests/yumark_session.rs").read_text()
body = source.split("fn ptex_slide_inline_sums_keep_their_elastic_spaces_and_following_number(")[1]
work = d / "inline"
work.mkdir()
text = body.split('r#"')[1].split('"#;')[0].replace("PREFIX", "あ" * 33)
(work / "main.yu").write_text(text)
for key in ("YULANG_CACHE", "YUMARK_BODY_FONTS", "YUAMI_STANDARD_HEADERS"):
    os.environ.pop(key, None)
os.environ.update(YUAMI_CACHE="off", YUMARK_FONTS=str(d / "fonts"), SOURCE_DATE_EPOCH="1800000000")
for version in ("before", "after"):
    subprocess.run([d / version, "main.yu", "-o", version + ".pdf"], cwd=work,
                   check=True, timeout=60)
data = (work / "before.pdf").read_bytes()
assert data.startswith(b"%PDF") and data == (work / "after.pdf").read_bytes()
print("inline", sha256(data).hexdigest(), sep="\t")
