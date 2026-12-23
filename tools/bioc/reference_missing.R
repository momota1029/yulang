# Compare explicit presence bits with the matching NA positions.
suppressPackageStartupMessages({
    library(MatrixGenerics)
    library(DelayedMatrixStats)
    library(sparseMatrixStats)
})
set.seed(137)
make_case <- function(n, p, unique=FALSE) {
    values <- matrix(sample(c(-4:5,rep(0,7)), n*p, replace=TRUE), n, p)
    storage.mode(values) <- "double"
    missing <- matrix(FALSE,n,p)
    for (i in seq_len(n-1L))
        missing[i,1L + (i-1L) %% (p-1L)] <- TRUE
    missing[1L,2L] <- TRUE
    values[1L,1L] <- 0
    values[1L,2L] <- 4
    values[n,1L] <- 0
    if (unique) {
        values <- matrix(seq_len(n*p)^3, n, p)
        diag(values) <- 0
    }
    z <- values
    z[missing] <- NA_real_
    summarize <- function(m) {
        out <- list()
        for (axis in c("row", "col")) {
            compute <- function(suffix, ...) {
                fn <- getExportedValue("MatrixGenerics", paste0(axis, suffix))
                y <- fn(m, ...)
                if (is.null(dim(y))) unname(as.vector(y)) else unname(as.matrix(y))
            }
            out[[paste0(axis,"AnyNAs")]] <- compute("AnyNAs")
            for (op in c("Sums","Means","Sums2","Means2","Vars","Sds","Mins","Maxs","Medians","IQRs","Mads"))
                out[[paste0(axis,op)]] <- compute(op, na.rm=TRUE)
            out[[paste0(axis,"Quantiles")]] <- compute("Quantiles", probs=c(0,0.25,0.75,1), na.rm=TRUE)
            w <- seq_len(if (axis == "row") ncol(m) else nrow(m))
            for (op in c("WeightedMeans","WeightedVars","WeightedSds"))
                out[[paste0(axis,op)]] <- compute(op, w=w, na.rm=TRUE)
            # With ties, matrixStats can reorder different weights within
            # a run. Compare equal weights there. The Python reference
            # checks the stable order for unequal weights separately.
            if (!unique && !is(m,"dgCMatrix")) w[] <- 1L
            for (op in c("WeightedMedians","WeightedMads"))
                out[[paste0(axis,op)]] <- compute(op, w=w, na.rm=TRUE)
        }
        out
    }
    inputs <- list(a=z, d=DelayedArray::DelayedArray(z), m=as(z,"dgCMatrix"))
    list(values=values, present=!missing, unique=unique, results=lapply(inputs,summarize))
}
out <- list(make_case(6L,7L), make_case(9L,5L), make_case(4L,4L), make_case(5L,6L,TRUE))
cat(jsonlite::toJSON(out, digits=NA, na="string"))
