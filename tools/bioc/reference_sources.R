# Independent numerical references. Use only synthetic measurements.
suppressPackageStartupMessages({
    library(DelayedArray)
    library(ScaledMatrix)
    library(BiocSingular)
})
dense <- function(x) unname(as.matrix(x))
case <- function(a, k=min(dim(a)), center=FALSE, scale=FALSE, pca=TRUE) {
    m <- DelayedArray(a)
    z <- ScaledMatrix(m, center=if (center) TRUE else NULL, scale=if (scale) TRUE else NULL)
    s <- runSVD(m, k=k, center=center, scale=scale, BSPARAM=ExactParam())
    out <- list(input=dense(m), transformed=dense(z), center=center, scale=scale, k=k,
                u=dense(s$u), v=dense(s$v), d=unname(s$d))
    if (pca) {
        f <- runPCA(m, rank=k, center=center, scale=scale, BSPARAM=ExactParam())
        x <- base::scale(a, center=center, scale=scale)
        origin <- if (center) attr(x, "scaled:center") else rep(0, ncol(a))
        divisor <- if (scale) attr(x, "scaled:scale") else rep(1, ncol(a))
        holdout <- matrix(seq_len(3L*ncol(a)) / 7 - 0.5, nrow=3)
        pred <- base::scale(holdout, center=origin, scale=divisor) %*% f$rotation
        out$pca <- list(scores=dense(f$x), rotation=dense(f$rotation), sdev=unname(f$sdev),
                        variance=unname(100*f$sdev^2*(nrow(m)-1)/sum(x*x)),
                        origin=unname(origin), divisor=unname(divisor),
                        holdout=dense(holdout), projected=dense(pred))
    }
    out
}

set.seed(736)
x <- matrix(rnorm(17*5), ncol=5)
x[abs(x) < 0.65] <- 0
y <- cbind(c(-1,1,0,0), c(0,0,-1,1), c(-2,-2,2,2))
cases <- list(
    case(x), case(x, k=3, center=TRUE, scale=TRUE),
    case(t(x), k=2, center=TRUE), case(t(x), k=3, scale=TRUE),
    case(y, center=TRUE), case(cbind(y, y[,1]+y[,2], y[,2], 1), center=TRUE),
    case(rbind(y, y), k=1), case(matrix(c(3,4,6,1), ncol=1)),
    case(matrix(c(3,4,6,1), nrow=1), pca=FALSE),
    case(matrix(0, nrow=2, ncol=3), pca=FALSE)
)
packages <- c("BiocSingular","DelayedArray","ScaledMatrix")
versions <- setNames(lapply(packages,function(name) as.character(packageVersion(name))),packages)
cat(jsonlite::toJSON(list(cases=cases, versions=versions), digits=NA))
