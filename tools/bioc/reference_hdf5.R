# Synthetic site measurements. The Python harness owns this temporary directory.
suppressPackageStartupMessages(library(HDF5Array))
args <- commandArgs(trailingOnly = TRUE)
stopifnot(length(args) == if (args[2] == "sparse") 3 else 2)
setwd(args[1])

train <- rbind(c(42,42,42,42), c(9,11,10,10), c(0,0,-2,2), c(-2,-2,2,2), c(-5,5,0,0))
dimnames(train) <- list(c("ref","level","気圧","drift,1",'offset"x'), c("north","south","east","west"))
future <- rbind(c(2,0), c(0,1), c(2,4), c(1,-2), c(12,10))
dimnames(future) <- list(c("drift,1",'offset"x',"extra","気圧","level"), c("海岸","plain"))
gaps <- rbind(c(0,NA,4), c(NA,0,NA), c(NA,NA,NA), c(-0.0,6,3))
dimnames(gaps) <- list(c("北,一","東","南\n2","下"), c("x","風","z"))
special <- matrix(c(NA_real_,NaN,0,-0.0,1,2), 2, dimnames = list(c("NA","NaN"),c("x","y","z")))
write_array <- function(x, stem) {
    invisible(writeHDF5Array(x, paste0(stem, ".h5"), "measurements", with.dimnames = TRUE))
}

if (args[2] == "write") {
    write_array(train, "train-r")
    write_array(future, "future-r")
    write_array(gaps, "gaps-r")
    write_array(special, "special-r")
    m <- matrix(c(1L, NA_integer_, 3L, 4L), 2, dimnames = list(c("a","b"), c("x","y")))
    write_array(m, "missing-r")
    dimnames(m) <- list(c("a", NA_character_), c("x","y"))
    write_array(m, "missing-id-r")
} else if (args[2] == "host") {
    copied <- as.matrix(HDF5Array("host-copy.h5", "matrix"))
    stopifnot(identical(copied, special), identical(is.nan(copied), is.nan(special)),
              1 / copied[2,2] == -Inf)
} else if (args[2] %in% c("read", "read-host")) {
    special_back <- as.matrix(HDF5Array("special-back.h5", "matrix"))
    stopifnot(identical(special_back, special), identical(is.nan(special_back), is.nan(special)),
              1 / special_back[2,2] == -Inf)
    x <- as.matrix(HDF5Array("train-back.h5", "data/sites"))
    stopifnot(identical(x, train))
    restored <- as.matrix(HDF5Array("masked-back.h5", "matrix"))
    stopifnot(identical(dimnames(restored), dimnames(gaps)),
              identical(is.na(restored), is.na(gaps)),
              identical(restored[!is.na(restored)], gaps[!is.na(gaps)]),
              1 / restored[4,1] == -Inf)
    labels <- as.matrix(HDF5Array("labels-r.h5", "matrix"))
    stopifnot(identical(rownames(labels), c("NA", "next\nrow")),
              identical(colnames(labels), c("NA", "港")),
              1 / labels[1, 2] == -Inf)
    # Sign convention in signed_axes: the largest absolute loading is positive.
    keep <- rownames(train)[-1]
    model <- prcomp(t(train[keep,]), rank. = 2)
    scores <- predict(model, t(future[keep,]))
    for (j in seq_len(ncol(scores))) {
        v <- model$rotation[, j]
        if (v[which.max(abs(v))] < 0) scores[, j] <- -scores[, j]
    }
    y <- as.matrix(HDF5Array("scores-r.h5", "matrix"))
    stopifnot(identical(dimnames(scores), dimnames(y)), max(abs(scores-y)) < 1e-12)
    if (args[2] == "read-host") {
        direct <- as.matrix(HDF5Array("host-scores.h5", "matrix"))
        stopifnot(identical(dimnames(scores), dimnames(direct)), max(abs(scores-direct)) < 1e-12)
    }
    cat("HDF5Array", as.character(packageVersion("HDF5Array")), "and rhdf5",
        as.character(packageVersion("rhdf5")), "matched both axes, values and prcomp projections\n")
} else if (args[2] == "sparse") {
    expected <- as.matrix(Matrix::readMM(args[3]))
    sites <- as.matrix(H5SparseMatrix("sparse.h5", "/matrix"))
    stopifnot(identical(sites, expected))
    for (prefix in c("encoded", "h5sparse")) {
        for (order in c("csc", "csr")) {
            group <- paste0("/", prefix, "_", order)
            x <- as.matrix(H5SparseMatrix("formats.h5", group))
            stopifnot(identical(x, t(expected)))
        }
    }
    cat("H5SparseMatrix matched Matrix::readMM and the transpose of four attribute layouts\n")
} else {
    stop("expected read, read-host, write, host or sparse")
}
