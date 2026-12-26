# Synthetic, finite measurement matrices. The two calls exchange files
# only inside a temporary directory owned by compare_sparse.py.
suppressPackageStartupMessages({
    library(Matrix)
    library(MatrixGenerics)
    library(sparseMatrixStats)
    library(SparseArray)
})
args <- commandArgs(trailingOnly=TRUE)
stopifnot(length(args) == 2)
location <- function(name) file.path(args[1], paste0(name, ".mtx"))
dense <- function(m) unname(unclass(as.matrix(m)))

if (args[2] == "read") {
    for (name in c("numeric", "symmetric", "pattern", "empty")) {
        a <- dense(Matrix::readMM(location(name)))
        b <- dense(Matrix::readMM(location(paste0(name, "-back"))))
        stopifnot(identical(dim(b), rev(dim(a))), all(b == t(a)))
    }
    limits <- as.numeric(Matrix::readMM(location("limits")))
    stopifnot(identical(limits, c(5e-324, .Machine$double.xmax, -.1, 0, 1e-100,
                                  1, 1 + .Machine$double.eps)))
    quit(status=0L)
}
stopifnot(args[2] == "write")
set.seed(311)
a <- matrix(sample(c(-5:7, rep(0, 15)), 11*8, TRUE), 11, 8)
a[1,] <- 0
a[,4] <- 0
a[5,] <- c(0, 2, 0, 0, -.5, -2.5, 5, 7)
a[8,] <- c(4, 3, 6, 0, 8, 1, 2, 9)
x <- as(a, "dgCMatrix")
y <- SparseArray::SparseArray(a)
stopifnot(identical(dense(x), dense(y)))
ii <- c(8L,1L,5L,8L,2L)
jj <- c(1L,6L,6L,4L,7L,2L)
entries <- summary(x)
means <- list()
for (axis in c("row","col")) {
    width <- if (axis == "row") ncol(x) else nrow(x)
    size <- if (axis == "row") nrow(x) else ncol(x)
    for (kind in c("Sums2","Means2","Mins","Maxs","Ranges","Vars","Sds",
                   "Medians","Mads","IQRs","Counts","Quantiles","Ranks","WeightedMeans","LogSumExps",
                  "OrderStats","Anys","Alls","Collapse","WeightedVars","WeightedSds",
                  "WeightedMedians","WeightedMads")) {
        name <- paste0(axis,kind)
        fn <- getExportedValue("MatrixGenerics",name)
        opts <- switch(kind, Quantiles=list(probs=c(0,.15,.5,.9,1)),
                       Ranks=list(ties.method="average", preserveShape=TRUE),
                       OrderStats=list(which=2L),
                       Collapse=list(idxs=(seq_len(size) %% width)+1L),
                       WeightedVars=, WeightedSds=, WeightedMedians=, WeightedMads=,
                       WeightedMeans=list(w=seq_len(width)),
                       Anys=, Alls=, Counts=list(value=0), list())
        means[[name]] <- unname(do.call(fn,c(list(x),opts)))
    }
}
files <- list(numeric=x, symmetric=Matrix::forceSymmetric(crossprod(x), uplo="L"),
              pattern=as(x != 0,"nMatrix"), empty=Matrix::sparseMatrix(i=integer(),
              j=integer(), x=double(), dims=c(0,3)))
for (name in names(files)) {
    invisible(Matrix::writeMM(files[[name]], location(name)))
}
products <- list(as.vector(x %*% seq_len(ncol(x))),
                 as.vector(crossprod(x, seq_len(nrow(x)))),
                 dense(tcrossprod(x)), dense(crossprod(x)), dense(x+x),
                 dense(cbind(x,x)), dense(rbind(x,x)))
rhs <- -x[,rev(seq_len(ncol(x))),drop=FALSE]
combined <- Matrix::drop0(x + rhs)
pkgs <- c("Matrix","sparseMatrixStats","SparseArray")
versions <- setNames(lapply(pkgs,function(p) as.character(packageVersion(p))),pkgs)
out <- list(versions=versions, input=a, ptr=x@p, rows=x@i, values=x@x,
            triples=list(entries$i-1L,entries$j-1L,entries$x),
            selection=list(ii-1L,jj-1L), subset=dense(y[ii,jj]),
            transpose=dense(t(y)), summaries=means,
            counts=list(as.integer(rowSums(y != 0)),as.integer(colSums(y != 0))),
            products=products, region=dense(y[4:9,3:7]),
            rhs=dense(rhs), combined=list(combined@p,combined@i,combined@x))
cat(jsonlite::toJSON(out, digits=NA, null="null", na="null"))
