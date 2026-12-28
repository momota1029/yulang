args <- commandArgs(trailingOnly=TRUE)
op <- as.integer(args[1]) + 1L
expect <- as.numeric(args[-1])
n <- 200000L
x <- (0:(n+2L) %% 1021) * 0.25 - 112
ids <- as.integer(((0:(n-1L))*131071) %% n) + 1L
i <- seq_len(n)
next_i <- 2L:(n+1L)
back_i <- n:1L
sample_one <- function() {
    start <- as.numeric(Sys.time())
    out <- switch(op, x[next_i] - x[i], x[i] - x[back_i], x[ids])
    elapsed <- as.numeric(Sys.time()) - start
    stopifnot(length(out) == n,
              identical(out[c(1L, 2L, 1021L, n %/% 2L + 1L, n)], expect))
    cat(sprintf("%.0f\n", elapsed * 1e9))
    flush(stdout())
}
input <- file("stdin", open="r")
cat("ready\n")
flush(stdout())
while (length(readLines(input, n=1L, warn=FALSE))) sample_one()
close(input)
