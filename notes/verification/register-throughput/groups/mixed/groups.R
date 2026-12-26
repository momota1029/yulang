library(data.table)

# A multiple of 1/32 needs at most five fractional digits. Keep one
# digit for integral sums, including the initial positive zero.
decimal <- function(x) {
    sub("(\\.[0-9]*[1-9]|\\.0)0+$", "\\1", sprintf("%.5f", x + 0))
}

grouped <- function(path) {
    rows <- fread(file = path, sep = ",", header = TRUE, quote = "",
                  colClasses = c("character", "numeric", "numeric"), showProgress = FALSE)
    rows[, revenue := price * units]
    groups <- rows[, .(n = .N, qty = sum(units), total = sum(revenue)), by = shop]
    lines <- sprintf("(%s, %d, %s, %s)\n", groups$shop, groups$n,
                     decimal(groups$qty), decimal(groups$total))
    charToRaw(paste(lines, collapse = ""))
}

args <- commandArgs(trailingOnly = TRUE)
paired <- length(args) > 2L && tail(args, 1L) == "--paired"
if (paired) {
    args <- head(args, -1L)
    control <- file("stdin", "r")
}
check <- length(args) == 3L && args[3L] == "--check"
stopifnot(length(args) == 2L || check)
expected <- readBin(args[2L], "raw", file.size(args[2L]))
count <- if (paired) as.integer(readLines(control, n = 1L)) else if (check) 1L else 4L
for (sample in seq_len(count) - 1L) {
    if (paired) stopifnot(identical(readLines(control, n = 1L), as.character(sample)))
    if (!check) start <- proc.time()
    actual <- grouped(args[1L])
    if (!check) elapsed <- proc.time() - start
    if (!identical(actual, expected)) stop("data.table output mismatch in sample ", sample)
    if (check) {
        cat('{"name":"data.table","sample":0,"checked":true}\n')
    } else {
        cat(sprintf('{"name":"data.table","sample":%d,"wall_ns":%.0f,"cpu_ns":%.0f}\n',
                    sample, elapsed[3L] * 1e9, sum(elapsed[1:2]) * 1e9))
    }
    if (paired) flush(stdout())
}
