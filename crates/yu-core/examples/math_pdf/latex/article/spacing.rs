//! jsclasses distances used by the semantic LaTeX exporter. Keep TeX in
//! charge of page and line breaks, including reflow after a subsequent edit.
use super::{ArticlePage, imported};
use std::fmt::Write;

impl ArticlePage {
    // Scale only the sans text of headings. Loading fix-cm for the whole
    // document would change math metrics, including the width of diagrams.
    pub(in super::super) fn heading_fonts(&self, ja: bool, document: &str) -> String {
        // OT1 cmss drops accented letters silently under XeLaTeX.
        // Both the TU and T1 preambles provide Latin Modern Sans.
        let extended = document.lines().any(|line| {
            let s = line.trim_start();
            [r"\chapter", r"\section", r"\subsection", r"\subsubsection"]
                .iter()
                .any(|cmd| s.starts_with(cmd))
                && super::super::super::texts::extra_latin(s)
        });
        if !self.jsclasses() && !extended {
            return "\\newcommand{\\yuHeadingFont}{\\fontencoding{OT1}\\fontfamily{cmss}\\selectfont}\n".into();
        }
        let mut out = if extended {
            String::from(r"\newcommand{\yuHeadingFont}{\fontfamily{\sfdefault}\selectfont")
        } else {
            String::from(
                r"\DeclareFontFamily{OT1}{yuHeadSans}{}
\DeclareFontShape{OT1}{yuHeadSans}{m}{n}{<-12>cmss10<12-17>cmss12<17->cmss17}{}
\newcommand{\yuHeadingFont}{\fontencoding{OT1}\fontfamily{yuHeadSans}\selectfont",
            )
        };
        if ja && self.jsclasses() && !self.ipaex {
            out.push_str(r"\CJKfamily{\CJKsfdefault}");
        }
        out.push_str("}\n");
        if self.cover && document.contains(r"\maketitle") {
            // The base classes use 60pt before the title. In jsclasses this
            // follows the design scale. Patch before hyperref wraps maketitle.
            writeln!(
                out,
                r"\usepackage{{etoolbox}}
\makeatletter
\patchcmd{{\maketitle}}{{\vskip 60\p@}}{{\vskip {:.5}bp}}{{}}{{}}
\makeatother",
                6. * self.em
            )
            .unwrap();
        }
        out
    }

    pub(in super::super) fn spacing(&self, out: &mut String, body: &str) {
        if self.xe.is_some() {
            return;
        }
        if ["\\section", "\\subsection", "\\subsubsection"]
            .iter()
            .any(|cmd| body.contains(cmd))
        {
            self.sections(out);
        }
        // Keep any existing display hooks installed by amsmath. The three
        // narrow sizes have separate display baselines in jsclasses.
        if let Some([above, below, short, tail]) = self.skips {
            let stretch = self.em * 0.3;
            let shrink = self.em * 0.4;
            let pitch = self.display_pitch(10);
            let line = self.em * 0.1;
            // amsmath resets its row strut from the current strutbox,
            // even when everydisplay has already changed baselineskip.
            writeln!(
                out,
                r"\newcommand{{\yuDisplayPitch}}{{{pitch:.5}bp}}
\newcommand{{\yuNormalSkips}}{{%
  \setlength{{\abovedisplayskip}}{{{above:.5}bp plus {stretch:.5}bp minus {shrink:.5}bp}}%
  \setlength{{\belowdisplayskip}}{{{below:.5}bp plus {stretch:.5}bp minus {shrink:.5}bp}}%
  \setlength{{\abovedisplayshortskip}}{{{short:.5}bp plus {stretch:.5}bp}}%
  \setlength{{\belowdisplayshortskip}}{{{tail:.5}bp plus {stretch:.5}bp minus {shrink:.5}bp}}}}
\newcommand{{\yuCompactSkips}}[3]{{%
  \abovedisplayskip=#1 plus #2 minus #3\relax
  \belowdisplayskip=\abovedisplayskip
  \abovedisplayshortskip=0pt plus #2\relax
  \belowdisplayshortskip=\belowdisplayskip}}
\AtBeginDocument{{%
  \yuNormalSkips
  \everydisplay\expandafter{{\the\everydisplay\baselineskip=\yuDisplayPitch\relax
    \normallineskiplimit={line:.5}bp\relax
    \lineskiplimit=\normallineskiplimit
    \setbox\strutbox=\hbox{{\vrule height .7\baselineskip depth .3\baselineskip width 0pt}}}}}}"
            )
            .unwrap();
        }
    }

    pub(super) fn display_pitch(&self, size: u8) -> f32 {
        match size {
            8 => self.leading * 9.5 / 16.,
            9 => self.leading * 11. / 16.,
            10 => self.leading * 12. / 16.,
            12 if self.columns => self.leading,
            _ => self.font_metrics().font(size).1,
        }
    }

    // The leading and trailing space of a chapter are measured in
    // nominal lines. The number and title use different design sizes.
    pub(super) fn chapters(&self, out: &mut String) {
        let cv = self.cv;
        let (number, n_pitch) = imported::dimensions(20, self.em, cv);
        let (title, t_pitch) = imported::dimensions(22, self.em, cv);
        let (pre, post) = if self.class == super::Class::Book {
            (r"\if@mainmatter", r"\fi")
        } else {
            ("", "")
        };
        let top = 2. * cv;
        let bottom = 3. * cv;
        writeln!(
            out,
            r"\makeatletter
\newcommand{{\yuNumberedChapter}}{{%
  \ifnum\c@secnumdepth>\m@ne {pre}%
    \fontsize{{{number:.5}bp}}{{{n_pitch:.5}bp}}\selectfont\yuChapterNumber
    \par\nobreak\vskip{cv:.5}bp {post}\fi}}
\newcommand{{\yuChapterHead}}[2]{{%
  \@afterindenttrue\vspace*{{{top:.5}bp}}%
  {{\parindent\z@\raggedright\normalfont\yuHeadingFont\linespread{{1}}%
    #1\interlinepenalty\@M
    \fontsize{{{title:.5}bp}}{{{t_pitch:.5}bp}}\selectfont #2\par\nobreak\vskip{bottom:.5}bp}}}}
\renewcommand{{\@makechapterhead}}[1]{{\yuChapterHead{{\yuNumberedChapter}}{{#1}}}}
\renewcommand{{\@makeschapterhead}}[1]{{\yuChapterHead{{}}{{#1}}}}
\makeatother"
        )
        .unwrap();
    }

    // A jsclasses section starts with a zero-height box. This retains
    // the first heading's vertical space after a page break. Consecutive
    // headings share the previous heading's skip. The standard section
    // primitive still handles numbering, stars, marks and PDF destinations.
    fn sections(&self, out: &mut String) {
        out.push_str(
            r"\makeatletter
\newcommand{\yuHead}[6]{%
  \if@noskipsec\leavevmode\fi\par
  \if@nobreak\else
    \addpenalty{\@secpenalty}%
    \ifdim#3>0pt\null\nobreak\vskip\dimexpr#3-\baselineskip\relax\nobreak\fi
  \fi
  \@startsection{#1}{#2}{\z@}{\z@}{#4}{%
    \normalfont\linespread{1}\fontsize{#5}{#6}\selectfont\yuHeadingFont\raggedright}}
",
        );
        let cv = self.cv;
        let settings = if self.columns {
            [(12, 0.6 * cv, 0.4 * cv), (10, 0., 0.), (10, 0., 0.)]
        } else {
            [(14, cv, 0.5 * cv), (12, cv, 0.5 * cv), (10, cv, 0.)]
        };
        for (i, (cmd, (n, before, after))) in ["section", "subsection", "subsubsection"]
            .into_iter()
            .zip(settings)
            .enumerate()
        {
            let level = i + 1;
            let (size, pitch) = imported::dimensions(n, self.em, self.leading);
            let pitch = if self.columns { self.leading } else { pitch };
            // Exactly zero afterskip means a run-in heading in article.cls.
            let after = after.max(0.0001);
            writeln!(out, r"\renewcommand{{\{cmd}}}{{\yuHead{{{cmd}}}{{{level}}}{{{before:.5}bp}}{{{after:.5}bp}}{{{size:.5}bp}}{{{pitch:.5}bp}}}}").unwrap();
        }
        out.push_str("\\makeatother\n");
    }
}
