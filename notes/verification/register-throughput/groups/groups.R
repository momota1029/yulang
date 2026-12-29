library(data.table)
setDTthreads(1L)

grouped <- function(path, out) {
    rows <- fread(file = path, sep = ",", header = FALSE, quote = "",
                  col.names = c("k", "v"), colClasses = c("integer", "integer"),
                  nThread = 1L, showProgress = FALSE)
    groups <- rows[v >= 5000L, .(n = .N, s = sum(v)), by = k][order(k)]
    if (nrow(groups)) {
        cat(sprintf("(%d, %d, %.0f)\n", groups$k, groups$n, groups$s), file = out, sep = "")
    }
    cat(sprintf("(%.0f, %.0f)\n", sum(groups$n), sum(groups$s)), file = out)
}

args <- commandArgs(trailingOnly = TRUE)
if (length(args) == 1L) {
    grouped(args[1L], stdout())
} else {
    check <- length(args) == 4L && args[4L] == "--check"
    stopifnot(args[2L] == "--resident", length(args) == 3L || check)
    expected <- readBin(args[3L], "raw", file.size(args[3L]))
    for (sample in seq_len(if (check) 1L else 4L) - 1L) {
        if (!check) start <- proc.time()
        out <- rawConnection(raw(), "w")
        grouped(args[1L], out)
        actual <- rawConnectionValue(out)
        close(out)
        if (!check) elapsed <- proc.time() - start
        if (!identical(actual, expected)) stop("data.table output mismatch in sample ", sample)
        if (check) {
            cat('{"name":"data.table","sample":0,"checked":true}\n')
        } else {
            cat(sprintf('{"name":"data.table","sample":%d,"wall_ns":%.0f,"cpu_ns":%.0f}\n',
                        sample, elapsed[3L] * 1e9, sum(elapsed[1:2]) * 1e9))
        }
    }
}
