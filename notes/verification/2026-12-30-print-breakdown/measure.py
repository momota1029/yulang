"""Time print-cache reads in an isolated source tree."""
from pathlib import Path
from sys import argv

root = Path(argv[1])/"crates/yu-core/src"

def probe(path, first, pieces):
    path = root/path
    data = path.read_text()
    def inject(key,text):
        nonlocal data
        assert data.count(key)==1,key
        data=data.replace(key,text+key)
    inject(first, "        let mut elapsed = std::time::Instant::now();\n")
    for k,(name,anchor) in enumerate(pieces):
        text = '        eprintln!("stage\\t'+name+'\\t{}",elapsed.elapsed().as_nanos());\n'
        if k+1<len(pieces):
            text += '        elapsed = std::time::Instant::now();\n'
        inject(anchor,text)
    path.write_text(data)

probe("effect/nominal/syntax/script/cache/print.rs", "        let bytes = self.slot.read()",[
  ("read", "        let source = bytes.strip_prefix"),
  ("manifest", "        let mut staged"),
  ("replay", "        let ((mut steps, actions, sites)"),
  ("instructions", "        let program = Program::from_print_image"),
  ("validate", "        let events = actions.into_iter()"),
  ("check", "        let mut script = Script::new"),
  ("prepare", "        script.host_sites = sites"),
  ("sources", "        Some(Checked { script, strings })"),
])
path=root/"recursive/branch.rs"
src=path.read_text().replace("            executable: image.link().ok()?,","""            executable: {
                let verified = image.link().ok()?;
                eprintln!("stage\\tlink\\t{}", elapsed.elapsed().as_nanos());
                verified
            },""")
path.write_text(src)
probe("recursive/branch.rs", "        let image = Image::load_print", [
    ("bodies","        if count != image.initializers"),
    ("count","                let verified = image.link().ok()?"),
    ("linked","                verified\n"),
])
