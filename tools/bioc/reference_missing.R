# Compare explicit presence bits with the matching NA positions.
suppressPackageStartupMessages({
    library(MatrixGenerics)
    library(DelayedMatrixStats)
    library(sparseMatrixStats)
})
set.seed(137)
make_case <- function(n, p) {
    values <- matrix(sample(c(-4:5,rep(0,7)), n*p, replace=TRUE), n, p)
    storage.mode(values) <- "double"
    missing <- matrix(FALSE,n,p)
    for (i in seq_len(n-1L))
        missing[i,1L + (i-1L) %% (p-1L)] <- TRUE
    missing[1L,2L] <- TRUE
    values[1L,1L] <- 0
    values[1L,2L] <- 4
    values[n,1L] <- 0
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
        }
        out
    }
    inputs <- list(a=z, d=DelayedArray::DelayedArray(z), m=as(z,"dgCMatrix"))
    list(values=values, present=!missing, results=lapply(inputs,summarize))
}
out <- list(make_case(6L,7L), make_case(9L,5L), make_case(4L,4L))
cat(jsonlite::toJSON(out, digits=NA, na="string"))
