args <- commandArgs(trailingOnly = TRUE)
x <- readBin(args[1], what = "double", n = as.integer(args[2]))
p <- as.double(args[-(1:3)])
stopifnot(length(x) == as.integer(args[2]))
for (i in seq_len(as.integer(args[3]))) {
    begin <- Sys.time()
    y <- stats::quantile(x, probs = p, names = FALSE, type = 7)
    end <- Sys.time()
    ns <- as.numeric(difftime(end, begin, units = "secs")) * 1e9
    cat("[", paste(sprintf("%.17g", y), collapse = ", "), "]\n", sep = "")
    cat(sprintf("%.0f\n", ns))
}
