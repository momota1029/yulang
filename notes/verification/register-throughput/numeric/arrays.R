grid <- function(n) {
    a <- outer(0:(n-1), 0:(n-1), "-") / 256
    diag(a) <- 4
    a
}

run_case <- function(index) {
    if (index == 0) {
        v <- (0:199999 - 100000) * 0.25
        return(as.numeric(crossprod(v)))
    }
    if (index == 1) {
        a <- grid(256)
        i <- row(a) - 1
        j <- col(a) - 1
        b <- ifelse(i + j < 256, i + 2*j - 256, i - j) / 128
        u <- rep(1, 256)
        c <- a %*% b
        return(as.numeric(crossprod(c %*% u, u)))
    }
    g <- tcrossprod(grid(96))
    g[1,1] + g[8,25] + g[96,96]
}

con <- file("stdin", "r")
cat("ready\n")
flush(stdout())
repeat {
    line <- readLines(con, n=1, warn=FALSE)
    if (!length(line)) break
    args <- as.integer(strsplit(line, " ", fixed=TRUE)[[1]])
    s <- 0
    for (i in seq_len(args[2])) s <- s + run_case(args[1])
    cat(sprintf("%.17g\n", s))
    flush(stdout())
}
