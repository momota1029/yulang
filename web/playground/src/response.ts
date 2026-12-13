export type Response = {
    failed?: undefined;
    cached: boolean;
    replayed: boolean;
    stdout: string;
    roots: string[];
    types: [string, string | null][];
    workerMs: number;
    error: { message: string; start: number | null; end: number | null } | null;
} | {
    failed: string;
    error?: undefined;
};
