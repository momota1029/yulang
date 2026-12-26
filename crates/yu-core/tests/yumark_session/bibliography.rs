use super::*;

#[test]
#[ignore = "needs YUMARK_FONTS containing the three standard fonts"]
fn cited_titles_keep_formulas_links_and_emphasis_after_reordering() {
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let dir=PathBuf::from(env::var_os("YUMARK_FONTS").expect("set YUMARK_FONTS"));
            let mut session=Session::from_font_directory("main.yu",&dir,"").unwrap();
            let source = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::ams::article::*
use std::mark::bibliography::*

my books = read_bib("books.bib")
amsart(manuscript::get())

...

Read \bib("b") and \bib("a") about \bib_field(books, "a", "title").

\bibliography_as(english_reference, books)
"#;
            let data=r"@book{a,title={From $l_p$ to $p^2$},note={\href{https://example.org/a--b?q=1\&p=2}{Proof}, \textbf{71}, \emph{Theory}, pp.~15--20}}
@misc{skip,title={Uncited $3/16-\varepsilon$},note={\href{https://example.org/hidden}{Hidden}}}
@book{b,title={An $\underline{\Box}_\lambda$-metric in $\mathbb{R}^2$}}";
            let files = HashMap::from([
                (PathBuf::from("main.yu"),Arc::<str>::from(source)),
                (PathBuf::from("books.bib"),Arc::<str>::from(data)),
            ]);
            session.build(1,files.iter().map(|(p,s)|(p.clone(),Some(s.clone()))),true,None).unwrap();
            let pdf=session.pdf(1).unwrap();
            assert!(pdf.starts_with(b"%PDF-"));
            let tex=session.latex(1).unwrap();
            assert_eq!(tex,yumark::latex(Path::new("main.yu"),&files).unwrap());
            assert!(!tex.contains("Uncited") && !tex.contains("Hidden"));
            assert!(!tex.contains(r"\textbackslash"));
            assert_eq!(tex.matches(r"$ l_{p} $").count(),2,"{tex}");
            assert_eq!(tex.matches(r"\bibitem{").count(),2);
            assert!(tex.find(r"\bibitem{b}").unwrap() < tex.find(r"\bibitem{a}").unwrap());
            for want in [
                r"{\underline{\square}}_{\lambda}",
                r"\mathbb{R}^{2}",
                r"\href{https://example.org/a--b?q=1\&p=2}{Proof}",
                r"\textbf{71}, \emph{Theory}, pp.~15--20",
            ] {
                assert!(tex.contains(want),"{want} in {tex}");
            }
        }).unwrap().join().unwrap();
}
