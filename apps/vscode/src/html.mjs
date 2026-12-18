import { Uri } from "vscode";
export function panelHtml(web, dir, nonce, t) {
    const asset = name => web.asWebviewUri(Uri.joinPath(Uri.file(dir),name));
    return [
        '<!doctype html><html lang="'+t("ja","en")+'"><head><meta charset="utf-8">',
        '<meta http-equiv="Content-Security-Policy" content="default-src \'none\'; style-src '+web.cspSource+'; script-src \'nonce-'+nonce+'\';">',
        '<link rel="stylesheet" href="'+asset("panel.css")+'"></head><body>',
        '<header><output id="pages"></output>',
        '<button id="minus" title="'+t("縮小","Zoom out")+'">−</button><output id="zoom"></output>',
        '<button id="plus" title="'+t("拡大","Zoom in")+'">+</button>',
        '<button id="fit">'+t("幅に合わせる","Fit width")+'</button>',
        '<button id="follow" aria-pressed="true" title="'+t("カーソルを追う","Follow cursor")+'">'+t("追従","Follow")+'</button>',
        '<button id="pdf" disabled>'+t("PDF 保存","Export PDF")+'</button></header>',
        '<main id="desk" tabindex="0" aria-label="'+t("紙面","Pages")+'"><div id="paper"></div><div id="mark" hidden></div></main>',
        '<footer role="status">'+t("組版エンジンを起動中…","Starting typesetter…")+'</footer>',
        '<script nonce="'+nonce+'" src="'+asset("panel.js")+'"></script></body></html>'
    ].join("");
}
