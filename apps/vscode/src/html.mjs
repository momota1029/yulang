import { Uri } from "vscode";
export function panelHtml(web, dir, nonce, t, tex = false) {
    const asset = name => web.asWebviewUri(Uri.joinPath(Uri.file(dir),name));
    return [
        '<!doctype html><html lang="'+t("ja","en")+'"><head><meta charset="utf-8">',
        '<meta http-equiv="Content-Security-Policy" content="default-src \'none\'; style-src '+web.cspSource+'; font-src '+web.cspSource+'; script-src \'wasm-unsafe-eval\' \'nonce-'+nonce+'\';">',
        '<link rel="stylesheet" href="'+asset("panel.css")+'"></head><body>',
        '<header><output id="pages"></output>',
        '<button id="minus" title="'+t("縮小","Zoom out")+'">−</button><output id="zoom"></output>',
        '<button id="plus" title="'+t("拡大","Zoom in")+'">+</button>',
        '<button id="fit">'+t("幅に合わせる","Fit width")+'</button>',
        '<button id="edit" '+(tex ? 'hidden disabled ' : '')+'aria-pressed="false">'+t("紙面を編集","Edit pages")+'</button>',
        '<button id="pdf" disabled>'+t("PDF 保存","Export PDF")+'</button></header>',
        '<main id="desk" tabindex="0" aria-label="'+t("紙面","Pages")+'"><div id="book"><div id="paper"></div><div id="selection"></div><div id="source-mark" aria-hidden="true" hidden></div></div><div id="paper-selection"></div></main>',
        '<textarea id="input" wrap="off" autocomplete="off" spellcheck="false" aria-label="'+t("紙面の入力","Type on page")+'"></textarea>',
        '<footer role="status">'+t("組版エンジンを起動中…","Starting typesetter…")+'</footer>',
        '<script nonce="'+nonce+'" src="'+asset("panel.js")+'"></script></body></html>'
    ].join("");
}
