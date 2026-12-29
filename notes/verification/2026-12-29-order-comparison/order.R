args <- commandArgs(trailingOnly=TRUE)
x <- scan(args[1], what=double(), quiet=TRUE)
expected <- scan(args[2], what=integer(), quiet=TRUE) + 1L
stopifnot(length(x) == 65536L, length(expected) == 65536L)
sample_one <- function() {
    start <- as.numeric(Sys.time())
    ids <- order(x, method="radix")
    elapsed <- as.numeric(Sys.time()) - start
    stopifnot(identical(ids, expected))
    cat(sprintf("%.0f\n", elapsed * 1e9))
    flush(stdout())
}
input <- file("stdin", open="r")
cat("ready\n")
flush(stdout())
while (length(readLines(input, n=1L, warn=FALSE))) sample_one()
