value <- function(n) {
    a <- 0
    b <- 1
    for (j in seq_len(n)) {
        z <- a + b
        a <- b
        b <- z
    }
    a
}
i <- as.double(0:4110)
xs <- 3 + (i*i*313 + 17*i) %% 53
for (p in 0:14) {
    a <- Sys.time()
    total <- 0
    for (k in (p+1):(p+4096)) total <- total + value(xs[k])
    elapsed <- as.numeric(difftime(Sys.time(), a, units = "secs"))
    cat(sprintf("%.0f %.0f\n", total, elapsed * 1e9))
}
