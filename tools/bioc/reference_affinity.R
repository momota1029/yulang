# Rectangular numerical tables. Disable similarity noise so that a
# second implementation sees the same preferences and off-diagonal data.
suppressPackageStartupMessages(library(apcluster))
set.seed(1041L)

case <- function(x, q=0.5, individual=FALSE) {
    s <- -as.matrix(dist(x))^2
    p <- unname(quantile(s[row(s)!=col(s)],q))
    if (individual)
        p <- p * seq(0.5,1.3,length.out=nrow(x))
    fit <- apcluster(s, p=p, convits=12, maxits=220, lam=0.75, nonoise=TRUE)
    stopifnot(length(fit@exemplars) > 0, fit@it < 219)
    list(x=x,q=q,individual=individual,preferences=rep_len(p,nrow(x)),
         exemplars=sort(fit@exemplars)-1L, representatives=unname(fit@idx)-1L,
         scores=c(fit@dpsim,fit@expref,fit@netsim),iterations=fit@it)
}

cases <- list(case(matrix(c(0,1,2,4,6,8,17),ncol=1L)),
              case(matrix(rnorm(18L),ncol=2L),0.15),
              case(matrix(rnorm(42L),ncol=3L),0.65),
              case(matrix(rnorm(64L),ncol=4L),0.8),
              case(matrix(rnorm(36L),ncol=3L),0.35,TRUE),
              case(matrix(rnorm(32L),ncol=2L),0.5,TRUE))
cat(jsonlite::toJSON(list(package=as.character(packageVersion("apcluster")),cases=cases),
                     digits=NA))
