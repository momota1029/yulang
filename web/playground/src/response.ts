export type RelatedDiagnostic = {
    message: string;
    origin: "type_annotation" | "expression" | "requirement";
    role: "expected" | "actual" | "callee";
    ty: string;
    source?: string;
    start: number;
    end: number;
};

export type Response = {
    failed?: undefined;
    cached: boolean;
    replayed: boolean;
    stdout: string;
    roots: string[];
    types: [string, string | null][];
    workerMs: number;
    error: {
        message: string;
        hint?: string;
        start: number | null;
        end: number | null;
        related?: RelatedDiagnostic[];
    } | null;
} | {
    failed: string;
    error?: undefined;
};
