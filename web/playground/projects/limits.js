// Bound the transfer before reading files or accumulating a batch of PDFs.
export const MiB = 1024 * 1024;
export const maxProjects = 256;
export const maxZip = 128 * MiB;
export const maxSource = 16 * MiB;
export const maxSources = 64 * MiB;
