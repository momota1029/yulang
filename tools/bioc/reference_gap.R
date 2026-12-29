# Save the actual reference tables received by the clustering callback.
# This separates comparisons of the statistic from differences in RNGs.
suppressPackageStartupMessages(library(cluster))
set.seed(780L)
rules <- c("firstmax","globalmax","firstSEmax","globalSEmax","Tibs2001SEmax")
selections <- function(g, e, f) {
    vapply(rules, function(m) as.integer(maxSE(g, e, m, SE.factor=f)),
           integer(1L), USE.NAMES=FALSE)
}
check <- function(n, p, power, k, b, box) {
    x <- matrix(rnorm(n*p), ncol=p)
    samples <- list()
    split <- function(rows, k) {
        if (k == 2L) samples[[length(samples)+1L]] <<- rows
        list(cluster=cutree(hclust(dist(rows), method="ward.D2"), k=k))
    }
    stats <- clusGap(x, split, k, B=b, d.power=power, spaceH0=box, verbose=FALSE)$Tab
    stopifnot(length(samples) == b+1L, isTRUE(all.equal(samples[[1]], x)))
    choices <- lapply(c(0,1,1.75), function(f) selections(stats[,3],stats[,4],f))
    list(x=x, k=k, power=power, samples=samples[-1], scores=unname(t(stats)), choices=choices)
}
cases <- list(check(8,2,1,4,5,"original"),check(10,4,2,3,6,"scaledPCA"),
              check(7,11,2,3,4,"scaledPCA"),check(9,1,3,5,4,"original"),
              check(12,3,4,4,4,"scaledPCA"),check(14,3,1,5,5,"scaledPCA"))
# Include flat stretches and exact threshold equalities.
choose <- function(g, e, multiplier) {
    list(gaps=g,errors=e,multiplier=multiplier,counts=selections(g,e,multiplier))
}
extra <- lapply(seq_len(50L), function(i) {
    n <- sample(2:14, 1)
    choose(sample(-7:8, n, TRUE)/4, sample(0:6, n, TRUE)/4, (i%%6)/2)
})
extra <- c(list(choose(c(1,2,2,1,5),c(0.5,1,0,1,0),1),choose(2,0,1)),extra)
cat(jsonlite::toJSON(list(cluster=as.character(packageVersion("cluster")),cases=cases,extra=extra),
                     digits=NA))
