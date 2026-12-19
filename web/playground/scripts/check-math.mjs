// The TeX inputs are fixed fixtures. Never execute TeX on an author's manuscript.
import assert from "node:assert/strict";
import {execFileSync, spawnSync} from "node:child_process";
import {mkdirSync, mkdtempSync, readFileSync, writeFileSync} from "node:fs";
import {tmpdir} from "node:os";
import {join, resolve} from "node:path";
import {fileURLToPath} from "node:url";
import katex from "katex";
import {chromium} from "playwright-core";

const root = fileURLToPath(new URL("../../../", import.meta.url));
const binary = resolve(process.argv[2] || join(root, "target/release/examples/math_pdf"));
const cwd = process.argv[3] ? resolve(process.argv[3]) : mkdtempSync(join(tmpdir(), "yumark-"));
mkdirSync(cwd, {recursive:true});
const save = (name, data) => writeFileSync(join(cwd, name), data);
const read = name => readFileSync(join(cwd, name), "utf8");
console.log(cwd);

const fixture = ext => readFileSync(join(root, "notes/verification/yumark-amsmath-fractions." + ext), "utf8");
const formulas = [...fixture("tex").matchAll(/^\\measure\{([^}]+)\}\{(.+)\}$/gm)]
    .map(([, name, tex]) => ({name, tex}));
assert.equal(formulas.length, 14);
formulas.push(
    {name:"line", tex:String.raw`\displaystyle\frac{x}{t}+\frac{y}{1-t}=1`, yu:"$$x/t + y/(1-t) = 1$$"},
    {name:"curve", tex:String.raw`\displaystyle\sqrt{x}+\sqrt{y}=1`, yu:"$$sqrt(x) + sqrt(y) = 1$$"},
    {name:"point", tex:"(t^2,(1-t)^2)", yu:"本文 $(t^2, (1-t)^2)$"},
    {name:"quarter", tex:String.raw`(\frac14,\frac14)`, yu:"本文 $(1/4, 1/4)$"},
);
const yu = fixture("yu") + formulas.filter(f => f.yu).map(f => "\n" + f.yu + "\n").join("");
save("samples.yu", yu);
const run = (args, opts={}) => {
    const r = spawnSync(binary, args, {cwd, encoding:"utf8", ...opts});
    assert.equal(r.status, 0, r.error?.message ?? r.stderr);
    return r;
};
const pdf = run(["--session", "--flow", "samples.yu", "samples.pdf"], {input:"build\nbuild\n"});
assert.deepEqual(pdf.stdout.trim().split("\n").map(s => JSON.parse(s).ok), [true,true]);
assert.ok(readFileSync(join(cwd, "samples.pdf")).includes("LatinModernMath-Regular"));
const html = ["--html", "samples.yu", "samples.html"];
assert.equal(run(html).stderr, "");
const missing = run(["--html", "samples.yu", "missing.html"], {
    env:{...process.env, YUMARK_FONTS:join(cwd,"absent")},
});
assert.match(missing.stderr, /MathML: missing latinmodern-math\.otf/);
assert.equal(read("missing.html").match(/<math /g).length, formulas.length);
assert.ok(!read("missing.html").includes("<svg "));
save("fallback.yu", String.raw`use std::mark::format::*
use std::mark::typeset::*

my cat_symbol = math {mathml:"<mi>猫</mi>",}
output manuscript::get()

...

前 $x$ と \cat_symbol; と $y$。
`);
const failed = run(["--html","fallback.yu","fallback.html"]);
assert.match(failed.stderr, /formula 2 displayed as MathML: .*猫/);
assert.equal(read("fallback.html").match(/<svg /g).length, 2);
assert.match(read("fallback.html"), /<math display='inline' [^>]*><mi>猫<\/mi><\/math>/);

// LuaLaTeX measures the TeX box, then ships one padded box per PDF page.
save("tex.tex", String.raw`\documentclass[10pt]{article}
\usepackage{amsmath,unicode-math}
\setmathfont{latinmodern-math.otf}
\newcommand{\sample}[1]{\setbox0=\hbox{$#1$}%
  \typeout{YU \the\wd0,\the\ht0,\the\dp0}%
  \pagewidth=\dimexpr\wd0+10pt\relax
  \pageheight=\dimexpr\ht0+\dp0+10pt\relax
  \hoffset=\dimexpr5pt-1in\relax\voffset=\hoffset\shipout\box0}
\begin{document}
${formulas.map(f => "\\sample{" + f.tex + "}").join("\n")}
\end{document}
`);
execFileSync("lualatex", ["--no-shell-escape","--halt-on-error","--interaction=nonstopmode","tex.tex"], {cwd});
const latex = [...read("tex.log").matchAll(/^YU ([\d.]+)pt,([\d.]+)pt,([\d.]+)pt/gm)]
    .map(m => m.slice(1).map(Number));
assert.equal(latex.length, formulas.length);
execFileSync("mutool", ["draw","-q","-F","svg","-o","page-%d.svg","tex.pdf"], {cwd});

// Load local KaTeX fonts in the comparison page only. Measure the rendered
// advance at 100px/em, and the struts above and below the common baseline.
const dist = new URL("../node_modules/katex/dist/", import.meta.url);
const css = readFileSync(new URL("katex.min.css",dist),"utf8").replace(
    /src:url\((fonts\/[^)]+\.woff2)\)[^}]+/g,
    (_,font) => "src:url(data:font/woff2;base64," + readFileSync(new URL(font,dist)).toString("base64") + ') format("woff2")',
);
const browser = await chromium.launch({executablePath:process.env.CHROMIUM});
try {
    const page = await browser.newPage({viewport:{width:1090,height:740}, deviceScaleFactor:1.5});
    await page.setContent(read("samples.html"));
    const yumark = await page.locator("[data-formula]").evaluateAll(spans => spans.map(span => {
        const svg = span.querySelector(":scope > svg");
        const math = span.querySelector(":scope > math");
        const box = svg.viewBox.baseVal;
        if (svg.getAttribute("aria-hidden") !== "true" || math.hasAttribute("aria-hidden") ||
            math.getBoundingClientRect().width > 1 || svg.getBBox().width <= 0 ||
            ![...svg.querySelectorAll("use")].every(use => svg.contains(document.getElementById(use.href.baseVal.slice(1))))) {
            throw Error("Invalid SVG or missing companion MathML");
        }
        return {svg:svg.outerHTML, box:[box.width,-box.y,box.height+box.y].map(x=>x/100)};
    }));
    assert.equal(yumark.length, formulas.length);
    const ax = await page.context().newCDPSession(page);
    const {nodes} = await ax.send("Accessibility.getFullAXTree");
    assert.equal(nodes.filter(n=>n.role.value==="MathMLMath" && !n.ignored).length, formulas.length);
    assert.ok(nodes.some(n=>n.role.value==="MathMLFraction" && !n.ignored));
    assert.ok(nodes.some(n=>n.role.value==="MathMLSquareRoot" && !n.ignored));

    // A quarter of the Japanese text size on each touching edge. The
    // space goes away on wrapping even if it was included in the fit test.
    save("edges.yu", String.raw`use std::mark::format::*
use std::mark::typeset::*

output manuscript::get()

...

和$x$文

式$x$。

「$x$」

和 $x$ 文

A$x$B
`);
    for (const fallback of [false, true]) {
        run(["--html", "edges.yu", "edges.html"], fallback ? {env:{...process.env, YUMARK_FONTS:join(cwd,"absent")}} : {});
        await page.setContent(read("edges.html"));
        const edges = await page.locator("p").evaluateAll(ps => {
            const rect = el => el.getBoundingClientRect();
            const p = ps[0], [left, before, formula, after, right] = p.children;
            const size = parseFloat(getComputedStyle(left).fontSize);
            const gaps = [(rect(formula).left - rect(left).right)/size, (rect(right).left - rect(formula).right)/size];
            const counts = ps.map(el=>el.querySelectorAll("[data-math-gap]").length);
            p.style.width = Math.ceil(Math.max(rect(formula).width,rect(left).width))+1+"px";
            return {counts, gaps, wrapped:rect(left).top < rect(formula).top && rect(formula).top < rect(right).top,
                widths:[rect(before).width,rect(after).width]};
        });
        assert.deepEqual(edges.counts, [2,1,0,0,0]);
        assert.ok(edges.gaps.every(n=>Math.abs(n-.25)<.005), JSON.stringify(edges));
        assert.ok(edges.wrapped, JSON.stringify(edges));
        assert.deepEqual(edges.widths,[0,0]);
    }

    const rows = formulas.map(({tex,name}, i) => {
        const formula = katex.renderToString(tex,{output:"html"});
        const img = Buffer.from(read(`page-${i+1}.svg`)).toString("base64");
        return `<tr><th>${name}</th><td>${yumark[i].svg}</td>
            <td><img style="width:${latex[i][0]/10+1}em" src="data:image/svg+xml;base64,${img}"></td>
            <td>${formula}</td></tr>`;
    });
    save("compare.html", `<!doctype html><meta charset="utf-8"><title>Yumark · Math comparison</title>
    <style>${css}
    body{color:#192f41;background:#fafaf7;font:16px system-ui;margin:2em}
    table{border-collapse:collapse;width:100%;font-size:26px;table-layout:fixed;background:white}
    tr{border-bottom:1px solid #e2e7e7}th{font:500 14px system-ui;color:#506875}
    thead th{font-size:17px;background:#193b45;color:white;padding:.85em}
    th:first-child{width:100px}td{text-align:center;height:4.35em}
    img{vertical-align:middle}svg{overflow:visible}.katex{font-size:1em}
    </style><table><thead><tr><th>10 pt</th><th>Yumark</th><th>LuaLaTeX</th><th>KaTeX ${katex.version}</th></tr></thead>
    <tbody>${[...rows.slice(-4),...rows.slice(0,-4)].join("")}</tbody></table>`);
    await page.setContent(read("compare.html"));
    await page.evaluate(() => document.fonts.ready);
    await page.screenshot({path:join(cwd,"compare.png"), fullPage:true});
    const measurements = await page.evaluate(async () => {
        document.querySelector("table").style.cssText = "font-size:100px;width:3600px";
        await document.fonts.ready;
        if (![...document.fonts].some(f=>f.family==="KaTeX_Math" && f.status==="loaded")) throw Error("KaTeX font unavailable");
        return Object.fromEntries([...document.querySelectorAll("tbody tr")].map(row=>{
            const bases = [...row.querySelectorAll(".katex-html > .base")];
            const width = bases.reduce((w,b)=>w+b.getBoundingClientRect().width,0);
            const boxes = bases.map(b=>getComputedStyle(b.querySelector(":scope > .strut")));
            const depths = boxes.map(s=>-(parseFloat(s.verticalAlign)||0));
            const heights = boxes.map((s,i)=>parseFloat(s.height)-depths[i]);
            return [row.querySelector("th").textContent,[width,Math.max(...heights),Math.max(...depths)].map(n=>n/10)];
        }));
    });
    const report = formulas.map(({name}, i) => {
        const actual = yumark[i].box, reference = latex[i], measured = measurements[name];
        assert.ok(measured.every(Number.isFinite) && measured[0]>0);
        const diff = other => Math.max(...actual.map((n,j)=>Math.abs(n-other[j])));
        return {name, yumark:actual, latex:reference, katex:measured,
            maxLatex:diff(reference), maxKatex:diff(measured)};
    });
    save("dimensions.json",JSON.stringify(report,null,2)+"\n");
    console.table(report.map(({name,maxLatex,maxKatex})=>({name, maxLatex:maxLatex.toFixed(4), maxKatex:maxKatex.toFixed(4)})));
    // Retain the existing fraction fixture's 0.02pt contract. The article
    // also includes intentionally larger fences, reported separately.
    for (const row of report.slice(0,14)) assert.ok(row.maxLatex<=.02, JSON.stringify(row));
} finally {
    await browser.close();
}
