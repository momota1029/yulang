# Run base R in a warmed session. Input generation belongs to each timed call.
affine <- function(k) {
    force(k)
    function(x) if (x < 70000) k*x + 1 else x - k
}
vector_affine <- function(k) {
    force(k)
    function(x) {
        small <- x < 70000
        y <- x - k
        y[small] <- k*x[small] + 1
        y
    }
}
quadratic <- function(x) as.double(x)*x - 5
callbacks <- function(make) list(make(2), quadratic, make(7))
pick <- function(y) y[c(1, 80000, 200000)]

total <- function(f) {
    s <- 0
    for (x in 0:199999) s <- s + f(x)
    s
}
mapped <- function(f) pick(vapply(1:200000, f, numeric(1)))
total_vec <- function(f) sum(f(0:199999))
mapped_vec <- function(f) pick(f(1:200000))
step <- function(x, y) if (x < y) x + 1 else x - 1
scalar <- function() {
    s <- 0
    for (i in 0:499999) s <- step(s, 100)
    s
}
both <- function(dense) {
    if (dense) {
        x <- 1 / outer((1:64000) / 64000, 1:4, "+")
    } else {
        x <- matrix(0, 64000, 4)
        for (j in 1:4) x[(1:16000) + (j-1)*16000, j] <- j
    }
    c(svd(x, nu=0, nv=0)$d, svd(t(x), nu=0, nv=0)$d)
}
run <- function(case) {
    switch(case,
        scalar = scalar(),
        average = mean(vapply(0:199999, function(x) 0.25*x-1024, numeric(1))),
        average_vec = mean(0.25*(0:199999)-1024),
        higher = vapply(callbacks(affine), total, numeric(1)),
        mapped = vapply(callbacks(affine), mapped, numeric(3)),
        higher_vec = vapply(callbacks(vector_affine), total_vec, numeric(1)),
        mapped_vec = vapply(callbacks(vector_affine), mapped_vec, numeric(3)),
        wide = both(FALSE),
        dense = both(TRUE),
        stop("unknown case"))
}

args <- commandArgs(trailingOnly=TRUE)
if (length(args) == 1L) {
    cat(sprintf("%.17g", run(args[[1]])), "\n")
    quit(save="no")
}
input <- file("stdin", "r")
cat("ready", as.character(getRversion()), "\n")
flush(stdout())
repeat {
    case <- readLines(input, n=1L)
    if (!length(case)) break
    start <- Sys.time()
    value <- run(case)
    ns <- as.numeric(difftime(Sys.time(), start, units="secs")) * 1e9
    cat(sprintf("%.0f", ns), sprintf("%.17g", value), "\n")
    flush(stdout())
}
close(input)
