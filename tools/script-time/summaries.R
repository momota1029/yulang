# One warmed base R session for summaries.py. Evaluate inputs before
# starting a prepared sample, including the masks for the two-column cut.
inputs <- function(case) {
    i <- 0:199999
    w <- masks <- NULL
    if (startsWith(case, "permuted_")) {
        x <- 0.25*((7919*i) %% 16381)-1024
        if (case != "permuted_average") w <- 1+((1601*i) %% 8191)*0.0625
        if (case == "permuted_pairs") masks <- list(x > 0, w < 401)
    } else {
        if (case == "pairs") masks <- list(i > 15999, i < 176000)
        if (!case %in% c("average", "reciprocal", "variance")) {
            w <- 1+i*0.0625
            w[1:50000] <- 0
        }
        x <- if (case %in% c("reciprocal", "mixed_dot")) 1/(i+1) else 0.25*i-1024
    }
    list(x=x, w=w, masks=masks)
}

evaluate <- function(op, columns) {
    x <- columns$x
    w <- columns$w
    switch(op,
        average = , reciprocal = mean(x),
        variance = var(x)*((length(x)-1)/length(x)),
        covariance = cov(x, w)*((length(x)-1)/length(x)),
        dot = , mixed_dot = as.numeric(crossprod(x, w)),
        weighted = weighted.mean(x, w),
        wvar = weighted.mean((x-weighted.mean(x, w))^2, w),
        pairs = {
            keep <- columns$masks[[1]] & columns$masks[[2]]
            list(x[keep], w[keep])
        },
        stop("unknown case"))
}

answer <- function(op, value) {
    if (op != "pairs") return(value)
    n <- length(value[[1]])
    c(n, value[[1]][1], value[[2]][n])
}

measure <- function(case, prepared) {
    op <- sub("^permuted_", "", case)
    if (prepared) columns <- inputs(case)
    start <- as.numeric(Sys.time())
    if (!prepared) columns <- inputs(case)
    result <- evaluate(op, columns)
    if (!prepared) result <- answer(op, result)
    ns <- (as.numeric(Sys.time()) - start) * 1e9
    if (prepared) result <- answer(op, result)
    cat(sprintf("%.0f", ns), sprintf("%.17g", result), "\n")
    flush(stdout())
}

prepared <- identical(commandArgs(trailingOnly=TRUE), "prepared")
input <- file("stdin", "r")
cat("ready", as.character(getRversion()), "\n")
flush(stdout())
repeat {
    case <- readLines(input, n=1L)
    if (!length(case)) break
    measure(case, prepared)
}
close(input)
