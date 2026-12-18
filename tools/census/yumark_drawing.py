"""Check the Yumark drawing example, including the two ways to embed a figure."""
from pathlib import Path
import subprocess
import sys
from xml.etree import ElementTree


SAMPLE = Path(__file__).resolve().parents[2] / "examples/yumark_drawing.yu"


def run(binary, source, error=None):
    result = subprocess.run([binary, "run", "-"], input=source.encode(), capture_output=True)
    if error is not None:
        assert result.returncode == 1 and error in result.stderr, result.stderr
        assert not result.stdout
        return
    assert result.returncode == 0, result.stderr
    return result.stdout


def main(binary):
    source = SAMPLE.read_text(encoding="utf-8")
    program, body = source.split("\n...\n")
    call = body.strip()
    assert call.startswith(r"\drawing(")
    direct = run(binary, source)
    picture = ElementTree.fromstring(direct)
    assert picture.tag == "{http://www.w3.org/2000/svg}svg"
    assert len(picture.findall(".//{*}circle")) == 4
    assert len(picture.findall(".//{*}path")) == 8
    assert [t.text for t in picture.findall(".//{*}text")] == list("ABCDfghk")

    # Move the identical expression before the output command.
    preamble, output = program.rsplit("\nsay:", 1)
    named = f"{preamble}\nmy square = {call[1:]}\nsay:{output}\n...\n\\square;\n"
    assert run(binary, named) == direct
    paragraphs = run(binary, f"{program}\n...\n前\n\n{call}\n\n後\n")
    assert paragraphs == "<p>前</p>".encode() + direct.rstrip() + "<p>後</p>\n".encode()
    inline = run(binary, f"{program}\n...\n図は{call};だ。\n")
    assert inline.startswith("<p>図は<svg ".encode()) and b"8em" in inline
    assert inline.endswith("</svg>だ。</p>\n".encode())

    assert b"&lt;&amp;&gt;" in run(binary, source.replace('"f"', '"<&>"'))

    # Only edit the calls. The declaration also contains "arrow a b".
    def drawing(edited):
        return f"{program}\n...\n{edited}"

    reversed_arrows = body.replace("arrow a b", "arrow b a").replace("arrow a c", "arrow c a")
    reverse = run(binary, drawing(reversed_arrows))
    assert b"l23 -11" in reverse and b"l-11 23" in reverse
    run(binary, drawing(body.replace("arrow a b", "arrow a d")), b"horizontal")
    run(binary, drawing(body.replace("arrow a b", "arrow a a")), b"Coincident")
    run(binary, drawing(body.replace("260 48", "85 48")), b"too close")
    run(binary, drawing(body.replace("arrow a b", "arrow 42 b")), b"InconsistentTypes")
    print("Named, direct, block and inline SVG drawings and diagnostics passed.")


if __name__ == "__main__":
    main(sys.argv[1])
