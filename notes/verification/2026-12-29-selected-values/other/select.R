i <- 0:199999
x <- 0.25*((7919*i) %% 16381)-1024
sample_one <- function() {
    t <- as.numeric(Sys.time())
    p <- x[x > 750]
    elapsed <- as.numeric(Sys.time()) - t
    n <- length(p)
    stopifnot(n == 113350,
              identical(p[c(1, 2, 3, n %/% 2 + 1, n)],
                        c(955.75, 2935.5, 820.0, 1400.5, 1845.25)))
    cat(sprintf("%.0f\n", elapsed * 1e9))
    flush(stdout())
}

input <- file("stdin", open="r")
cat("ready\n")
flush(stdout())
while (length(readLines(input, n=1L, warn=FALSE))) sample_one()
close(input)
