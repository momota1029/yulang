# Compare the same small integer arrays across all three MatrixGenerics backends.
suppressPackageStartupMessages({
    library(MatrixGenerics)
    library(DelayedMatrixStats)
    library(sparseMatrixStats)
})
set.seed(710)
make_case <- function(n, p) {
    x <- matrix(sample(c(-3L:3L, rep(0L, 5L)), n*p, replace=TRUE), n, p)
    x[1,] <- 0L
    x[,2] <- 0L
    x[2,] <- rep(c(-2L, 1L, 1L), length.out=p)
    x[,ncol(x)] <- rep(c(-1L, 1L, 3L, 2L), length.out=n)
    groups <- matrix(c(3L, 1L, 4L, 2L, 2L, 1L), nrow=2L)
    levels <- c(0L, 1L, -3L, 2L, 7L)
    summarize <- function(m) {
        out <- list()
        for (axis in c("row", "col")) {
            compute <- function(suffix, ...) {
                fn <- getExportedValue("MatrixGenerics", paste0(axis, suffix))
                y <- fn(m, ...)
                if (!is.null(dim(y))) unname(as.matrix(y)) else unname(as.vector(y))
            }
            for (op in c("Cumsums","Cumprods","Cummins","Cummaxs","Prods"))
                out[[paste0(axis,op)]] <- compute(op)
            out[[paste0(axis,"Tabulates")]] <- compute("Tabulates", values=levels)
            # The default FUN in DelayedMatrixStats 1.32.0 rejects useNames.
            fn <- if (axis == "row") rowMeans2 else colMeans2
            suffix <- if (axis == "row") "AvgsPerColSet" else "AvgsPerRowSet"
            out[[paste0(axis,"Sets")]] <- compute(suffix, S=groups, FUN=fn)
            sums <- if (axis == "row") rowSums2 else colSums2
            out[[paste0(axis,"SetSums")]] <- compute(suffix, S=groups, FUN=sums)
            for (k in 1:2)
                out[[paste0(axis,"Diffs",k)]] <- compute("Diffs", lag=k)
            for (op in c("VarDiffs","SdDiffs","IQRDiffs","MadDiffs"))
                for (k in 0:2)
                    out[[paste0(axis,op,k)]] <- compute(op, diff=k)
        }
        out
    }
    inputs <- list(a=x, d=DelayedArray::DelayedArray(x), m=as(x,"dgCMatrix"))
    list(values=x, groups=t(groups)-1L, levels=levels, results=lapply(inputs,summarize))
}
cases <- list(make_case(7L,9L), make_case(8L,5L), make_case(4L,4L))
cat(jsonlite::toJSON(cases, digits=NA, na="string"))
