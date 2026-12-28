args <- commandArgs(trailingOnly=TRUE)
op <- as.integer(args[1])
expected <- as.numeric(args[2])
idx <- 0:199999
x <- (idx %% 1021L) / 4 - 112
sample_one <- function() {
    start <- as.numeric(Sys.time())
    value <- switch(op+1L, sum(x > 0), 17 + sum(idx[x > 0]), 17 + sum(x[x > 0]))
    elapsed <- as.numeric(Sys.time()) - start
    stopifnot(value == expected)
    cat(sprintf("%.0f\n", elapsed * 1e9))
    flush(stdout())
}
input <- file("stdin", open="r")
cat("ready\n")
flush(stdout())
while (length(readLines(input, n=1L, warn=FALSE))) sample_one()
