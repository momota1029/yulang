import * as vscode from "vscode";
import { LanguageClient } from "vscode-languageclient/node";
import { executable } from "./engine.mjs";
import { openPreview } from "./preview.mjs";
import { registerSync } from "./sync.mjs";

let client;
export function activate(context) {
    const dir = context.asAbsolutePath("dist");
    registerSync(vscode, context);
    let current;
    const command = (name, fn) => context.subscriptions.push(vscode.commands.registerCommand(name, fn));
    command("yumark.preview", (uri) => {
        const editor = vscode.window.activeTextEditor;
        const root = uri || editor?.document.uri;
        if (!root || root.scheme !== "file" || !/\.(yu|tex)$/i.test(root.fsPath)) {
            return vscode.window.showInformationMessage("Open a .yu or .tex file to preview a manuscript.");
        }
        current?.dispose();
        current = openPreview(dir,root,editor?.viewColumn,() => {
            current = undefined;
            vscode.commands.executeCommand("setContext","yumark.open",false);
        });
        vscode.commands.executeCommand("setContext","yumark.open",true);
    });
    command("yumark.reveal", () => current?.reveal(vscode.window.activeTextEditor));
    command("yumark.export", () => current?.exportPdf());
    context.subscriptions.push({dispose: () => current?.dispose()});

    const language = context.extension.packageJSON.contributes.languages[0].id;
    context.subscriptions.push(vscode.debug.registerDebugConfigurationProvider(language, {
        resolveDebugConfiguration(_folder, config) {
            if (config.type || config.request || config.name) return config;
            const document = vscode.window.activeTextEditor?.document;
            if (document?.languageId !== language || document.uri.scheme !== "file") return;
            const [defaults] = context.extension.packageJSON.contributes.debuggers[0].initialConfigurations;
            return {...defaults, ...config};
        }
    }));
    client = new LanguageClient(language, "Yulang", {command:executable(dir,"yulang-lsp")}, {
        initializationOptions:{manuscriptSync:false},
        documentSelector:[{language,scheme:"file"}, {scheme:"file",pattern:"**/*.bib"}],
    });
    client.start().catch(e => vscode.window.showErrorMessage("Yulang LSP: " + e.message));
}

export async function deactivate() {
    if (client?.isRunning()) await client.stop();
}
