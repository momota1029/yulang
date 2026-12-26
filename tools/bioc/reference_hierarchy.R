# Check top-down splits, average-link merges and bluster's two wrappers.
suppressPackageStartupMessages({
    library(bluster)
    library(cluster)
})
set.seed(184L)
codes <- function(x) match(x,unique(x))-1L

tree <- function(fit, coefficient, k) {
    t <- as.hclust(fit)
    height <- numeric(length(t$order))
    depth <- integer(2L*length(t$order)-1L)
    id <- function(child) ifelse(child < 0L,-child,length(t$order)+child)
    for (i in rev(seq_along(t$height))) {
        pair <- t$merge[i,]
        height[-pair[pair < 0L]] <- t$height[i]
        depth[id(pair)] <- depth[length(t$order)+i]+1L
    }
    list(height=t$height,coefficient=coefficient,leaf=height,depth=head(depth,length(t$order)),
         order=t$order-1L, distances=as.numeric(cophenetic(t)),
         cuts=lapply(k, function(m) codes(cutree(t,k=m))))
}

measure <- function(n, p, k) {
    x <- matrix(rnorm(n*p),ncol=p)
    top <- diana(x)
    columns <- diana(t(x))$order
    city <- diana(x,metric="manhattan")
    bottom <- agnes(x,method="average")
    params <- list(DianaParam(cut.params=list(k=k)),
                   AgnesParam(method="average",cut.params=list(k=k)))
    labels <- lapply(params, function(z) codes(clusterRows(x,z)))
    ks <- c(1L,k,n-1L,n)
    list(x=x,k=ks,divisive=tree(top,top$dc,ks),average=tree(bottom,bottom$ac,ks),
         city=tree(city,city$dc,ks),labels=labels,columns=columns-1L,
         reordered=x[top$order,columns,drop=FALSE])
}

cases <- list(measure(9L,2L,2L),measure(12L,3L,4L),measure(21L,4L,5L),
              measure(34L,2L,7L),measure(15L,6L,3L))
cat(jsonlite::toJSON(list(cluster=as.character(packageVersion("cluster")),
                          bluster=as.character(packageVersion("bluster")), cases=cases),digits=NA))
