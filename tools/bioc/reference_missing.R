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
            # Check the permutation used by R on ties with unequal weights.
            # Dispatch CSC through the dense method here because the
            # sparseMatrixStats method uses integer repetition counts.
            for (op in c("WeightedMedians","WeightedMads")) {
                key <- paste0(axis,op)
                fn <- getExportedValue("MatrixGenerics", key)
                input <- if (is(m,"dgCMatrix")) z else m
                out[[paste0(key,"R")]] <- unname(fn(input, w=w, na.rm=TRUE))
            }
            # Retain the separate checks of stable order with equal
            # weights and of the sparse repetition rule.
            if (!unique && !is(m,"dgCMatrix")) w[] <- 1L
            for (op in c("WeightedMedians","WeightedMads"))
                out[[paste0(axis,op)]] <- compute(op, w=w, na.rm=TRUE)
        }
        out
    }
    inputs <- list(a=z, d=DelayedArray::DelayedArray(z), m=as(z,"dgCMatrix"))
    list(values=values, present=!missing, unique=unique, results=lapply(inputs,summarize))
}

# A three-cycle distinguishes the direction of the permutation. One
# new site has no readings at all and should project to the origin.
projection_case <- function() {
    x <- rbind(c(0,2,1), c(1,-2,NA), c(NA,3,15), c(5,NA,4),
               c(-2,3,8), c(3,-8,-6), c(1,3,7))
    y <- rbind(c(10,1,-7), c(6,NA,8), c(2,-1,NA), c(NA,3,11), c(NA,NA,NA))
    colnames(y) <- colnames(x) <- c("level","drift","noise")
    rownames(x) <- LETTERS[1:7]
    rownames(y) <- LETTERS[8:12]
    means <- colMeans(x, na.rm=TRUE)
    fill <- function(m) {
        for (j in colnames(m)) m[is.na(m[,j]),j] <- means[j]
        m
    }
    model <- function(scale) {
        f <- prcomp(fill(x), center=TRUE, scale.=scale, rank.=2L)
        pred <- predict(f, newdata=fill(y[,c("drift","noise","level")]))
        list(variance=100 * (f$sdev^2/sum(f$sdev^2))[1:2],
             loadings=unname(f$rotation), scores=unname(pred))
    }
    cells <- function(m)
        unname(rbind(c("site",colnames(m)), cbind(rownames(m),ifelse(is.na(m),"",m))))
    list(training=cells(x), future=cells(y), means=unname(means),
         centered=model(FALSE), scaled=model(TRUE))
}

out <- list(make_case(6L,7L), make_case(9L,5L), make_case(4L,4L), make_case(5L,6L,TRUE))
cat(jsonlite::toJSON(list(cases=out, projection=projection_case()), digits=NA, na="string"))
