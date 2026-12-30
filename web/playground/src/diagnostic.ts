import type { RelatedDiagnostic } from "./response";

type SelectRange = (range: {start: number; end: number}) => void;
type OriginLabels = Record<RelatedDiagnostic["origin"] | RelatedDiagnostic["role"] | "heading", string>;

const originLabels: Record<"ja" | "en", OriginLabels> = {
    ja: {
        heading: "型が決まった箇所",
        expected: "必要な型",
        actual: "実際の型",
        callee: "呼び出し先が要求する引数の型",
        type_annotation: "型注釈",
        expression: "式",
        requirement: "使い方による制約",
    },
    en: {
        heading: "Type origins",
        expected: "Expected",
        actual: "Actual",
        callee: "Argument type required by callee",
        type_annotation: "type annotation",
        expression: "expression",
        requirement: "type requirement",
    },
};

export function renderRelatedDiagnostics(
    source: string,
    related: RelatedDiagnostic[],
    lang: "ja" | "en",
    select: SelectRange,
): HTMLElement {
    const labels = originLabels[lang];
    const group = diagnosticElement("diagnostic-related");
    group.append(diagnosticElement("diagnostic-related-heading", labels.heading));
    for (const item of related) {
        const row = diagnosticElement("diagnostic-related-item");
        const description = diagnosticElement("diagnostic-related-description");
        description.append(
            diagnosticElement("diagnostic-related-message", `${labels[item.role]} ${item.ty}`),
            " ",
            diagnosticElement("diagnostic-related-origin", `(${labels[item.origin]})`),
        );
        row.append(description);
        // Byte ranges in another file never index the editor buffer.
        if (item.source !== undefined) {
            description.append(` ${item.source} ${item.start}..${item.end}`);
        } else {
            row.append(renderDiagnosticSourceFrame(source, item.start, item.end, lang, select, "related"));
        }
        group.append(row);
    }
    return group;
}

export function renderDiagnosticSourceFrame(
    source: string,
    start: number,
    end: number,
    lang: "ja" | "en",
    select: SelectRange,
    role: "primary" | "related" = "primary",
): HTMLElement {
    const frameData = extractSourceFrame(source, start, end);
    const frame = document.createElement("button");
    frame.type = "button";
    frame.className = "diagnostic-source-frame";
    const { lineNumber: line, column } = frameData;
    frame.title = lang === "ja"
        ? `エディタの ${line} 行 ${column} 列に移動`
        : `Go to line ${line}, column ${column} in the editor`;
    if (frameData.previousLine !== undefined) {
        const previous = diagnosticElement("diagnostic-source-row");
        const code = document.createElement("code");
        code.className = "diagnostic-source-text";
        code.textContent = frameData.previousLine;
        previous.append(diagnosticElement("diagnostic-source-gutter", String(line - 1)), code);
        frame.append(previous);
    }
    frame.setAttribute("aria-label", [frame.title, frameData.previousLine, frameData.lineText].filter(Boolean).join(" · "));
    frame.addEventListener("click", () => select(frameData.range));
    const sourceRow = diagnosticElement("diagnostic-source-row");
    const lineNumber = diagnosticElement(
        "diagnostic-source-gutter",
        String(frameData.lineNumber),
    );
    lineNumber.setAttribute("aria-hidden", "true");
    const sourceText = document.createElement("code");
    sourceText.className = "diagnostic-source-text";
    const markedText = frameData.lineText.slice(
        frameData.startColumn,
        frameData.endColumn,
    );
    sourceText.append(frameData.lineText.slice(0, frameData.startColumn));
    if (start === end) {
        sourceText.append(diagnosticElement("missing"));
    } else if (markedText.length > 0) {
        sourceText.append(
            diagnosticElement(
                role === "primary" ? "diagnostic-source-range" : "diagnostic-related-range",
                markedText,
            ),
        );
    }
    sourceText.append(frameData.lineText.slice(frameData.endColumn));
    sourceRow.append(lineNumber, sourceText);
    frame.append(sourceRow);

    if (frameData.continuedLineCount > 0) {
        const truncationRow = diagnosticElement(
            "diagnostic-source-row diagnostic-source-truncation-row",
        );
        const truncationGutter = diagnosticElement("diagnostic-source-gutter");
        truncationGutter.setAttribute("aria-hidden", "true");
        const lines = frameData.continuedLineCount === 1 ? "line" : "lines";
        truncationRow.append(
            truncationGutter,
            diagnosticElement(
                "diagnostic-source-truncation",
                `+${frameData.continuedLineCount} more ${lines}`,
            ),
        );
        frame.append(truncationRow);
    }

    return frame;
}

function diagnosticElement(className: string, text?: string): HTMLSpanElement {
    const element = document.createElement("span");
    element.className = className;
    if (text !== undefined) {
        element.textContent = text;
    }
    return element;
}

type SourcePosition = {
    line: number;
    column: number;
    index: number;
};

type SourceFrame = {
    lineText: string;
    previousLine?: string;
    lineNumber: number;
    column: number;
    /** Entire selection in the textarea, even for a truncated excerpt. */
    range: {start: number; end: number};
    /** Zero-based UTF-16 offsets into lineText, suitable for String#slice. */
    startColumn: number;
    endColumn: number;
    continuedLineCount: number;
};

function extractSourceFrame(
    source: string,
    start: number,
    end: number,
): SourceFrame {
    const startOffset = clampSourceByteOffset(start);
    const endOffset = Math.max(startOffset, clampSourceByteOffset(end));
    const startPosition = sourcePositionAtByteOffset(source, startOffset);
    const endPosition = sourcePositionAtByteOffset(source, endOffset);
    const previousLineBreak =
        startPosition.index === 0
            ? -1
            : source.lastIndexOf("\n", startPosition.index - 1);
    const lineStart = previousLineBreak + 1;
    const nextLineBreak = source.indexOf("\n", startPosition.index);
    let lineEnd = nextLineBreak === -1 ? source.length : nextLineBreak;
    if (lineEnd > lineStart && source.charCodeAt(lineEnd - 1) === 0x0d) {
        lineEnd -= 1;
    }

    const lineText = source.slice(lineStart, lineEnd);
    let previousLine: string | undefined;
    if (start === end && previousLineBreak >= 0 && !lineText.trim()) {
        const from = source.lastIndexOf("\n", previousLineBreak - 1) + 1;
        previousLine = source.slice(from, previousLineBreak).replace(/\r$/, "");
    }
    const startColumn = Math.min(
        Math.max(0, startPosition.index - lineStart),
        lineText.length,
    );
    const endColumn =
        startPosition.line === endPosition.line
            ? Math.min(
                  Math.max(startColumn, endPosition.index - lineStart),
                  lineText.length,
              )
            : lineText.length;

    return {
        lineText,
        previousLine,
        lineNumber: startPosition.line,
        column: startPosition.column,
        range: {start: startPosition.index, end: endPosition.index},
        startColumn,
        endColumn,
        continuedLineCount: Math.max(
            0,
            endPosition.line - startPosition.line,
        ),
    };
}

function sourcePositionAtByteOffset(
    source: string,
    targetOffset: number,
): SourcePosition {
    const clampedTargetOffset = clampSourceByteOffset(targetOffset);
    let byteOffset = 0;
    let line = 1;
    let column = 1;
    let index = 0;
    while (index < source.length) {
        const codePoint = source.codePointAt(index);
        if (codePoint === undefined) {
            break;
        }
        const byteLength = utf8ByteLengthOfCodePoint(codePoint);
        if (byteOffset + byteLength > clampedTargetOffset) {
            break;
        }
        byteOffset += byteLength;
        index += codePoint > 0xffff ? 2 : 1;
        if (codePoint === 0x0a) {
            line += 1;
            column = 1;
        } else {
            column += 1;
        }
    }
    return { line, column, index };
}

function clampSourceByteOffset(offset: number): number {
    if (!Number.isFinite(offset)) {
        return 0;
    }
    return Math.max(0, offset);
}

function utf8ByteLengthOfCodePoint(codePoint: number): number {
    if (codePoint <= 0x7f) {
        return 1;
    }
    if (codePoint <= 0x7ff) {
        return 2;
    }
    if (codePoint <= 0xffff) {
        return 3;
    }
    return 4;
}
