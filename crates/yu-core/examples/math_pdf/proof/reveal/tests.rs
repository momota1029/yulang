use super::*;

#[test]
fn textarea_offsets_must_not_split_surrogates() {
    let source = "前😀$x$";
    assert_eq!(byte_offset(source, 0), Some(0));
    assert_eq!(byte_offset(source, 1), Some(3));
    assert_eq!(byte_offset(source, 2), None);
    assert_eq!(byte_offset(source, 3), Some(7));
    assert_eq!(byte_offset(source, 6), Some(source.len()));
    assert_eq!(byte_offset(source, 7), None);
}

#[test]
#[ignore = "requires YUMARK_FONTS"]
fn expose_one_embedding_without_executing_the_manuscript() {
    std::thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(check)
        .unwrap()
        .join()
        .unwrap();
}

fn check() {
    let fonts = PathBuf::from(std::env::var_os("YUMARK_FONTS").unwrap());
    let read = |name| std::fs::read(fonts.join(name)).unwrap();
    let file = "main.yu";
    let mut session = Preview::open(
        file,
        ManuscriptSession::new(Path::new(file), "paper", "site"),
        "",
        read("latinmodern-math.otf"),
        read("HaranoAjiMincho-Regular.otf"),
        read("HaranoAjiGothic-Medium.otf"),
    )
    .unwrap();
    let source = r#"use std::mark::format::*
use std::mark::jlreq::*
use std::mark::typeset::*
use std::mark::article::*

// 😀
my hello s = "Say " + s
write_japanese(manuscript::get())

...

\title: 題名

式は $sqrt(3^2+4^2)$ の次に $x$ を置く。

挨拶は \hello("こんにちは"); で始まる。

前文$$x^2+1$$後文

$$
a &= b \
x &= y
$$

$u+2$

$$:step
c=d
$$

\embed mod child
"#;
    let child = "emit manuscript::get()\n\n...\n\n子の $y$ も残る。";
    let files = HashMap::from([
        (file.into(), source.into()),
        ("child.yu".into(), child.into()),
    ]);
    let proof = session.compose(&files, false).unwrap();
    let original = proof.pdf().unwrap();
    for (path, input, token) in [
        (file, source, "$sqrt(3^2+4^2)$"),
        (file, source, r#"\hello("こんにちは");"#),
        (file, source, "$$x^2+1$$"),
        (file, source, "$$\na &= b \\\nx &= y\n$$"),
        (file, source, "$u+2$"),
        (file, source, "$$:step\nc=d\n$$"),
        (file, source, r"\title: 題名"),
        ("child.yu", child, "$y$"),
    ] {
        let start = input.split_once(token).unwrap().0.encode_utf16().count();
        let end = start + token.encode_utf16().count();
        let view = session
            .reveal(&proof, path, start, end)
            .unwrap_or_else(|| panic!("{token}"));
        assert_eq!((view.frame.compile, view.frame.execute), (0., 0.));
        assert!(view.captured.is_none());
        let spelling = view
            .entries
            .iter()
            .filter(|e| e.kind == "spelling")
            .map(|e| {
                assert_eq!(e.file().unwrap_or_else(|| Path::new(file)), Path::new(path));
                &input[e.source.clone()]
            })
            .collect::<String>();
        assert_eq!(spelling, token.replace('\n', ""));
        assert!(session.reveal(&view, path, start, end).is_none());
    }
    let tag = "$$:step\nc=d\n$$";
    let start = source.split_once(tag).unwrap().0.encode_utf16().count();
    let edit = session
        .reveal_as(
            &proof,
            file,
            start,
            start + tag.len(),
            Some("$$:new(".into()),
        )
        .unwrap();
    assert_eq!((edit.frame.compile, edit.frame.execute), (0., 0.));
    assert_eq!(
        edit.entries
            .iter()
            .filter(|e| e.kind == "spelling")
            .map(|e| e.source.len())
            .sum::<usize>(),
        7
    );
    assert!(session.reveal(&proof, file, start, usize::MAX).is_none());
    assert!(session.reveal(&proof, "missing.yu", 0, 3).is_none());
    assert!(proof.entries.iter().all(|e| e.kind != "spelling"));
    assert_eq!(original, proof.pdf().unwrap());
}
