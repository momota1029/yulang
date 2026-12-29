# Compare links after keying each vertex by partition and original label.
# Only synthetic labels and coordinates are used.
suppressPackageStartupMessages(library(bluster))
set.seed(12476L)
codes <- function(x) match(x, unique(x))-1L

links <- function(parts) {
    names(parts) <- paste0("p", seq_along(parts))
    sizes <- lapply(parts, function(x) tabulate(codes(x)+1L))
    keys <- unlist(Map(function(p, x) paste(p, unique(x), sep="."),
                      names(parts), parts), use.names=FALSE)
    mat <- function(d) {
        g <- linkClusters(parts, denominator=d)
        a <- igraph::as_adjacency_matrix(g, attr="weight", sparse=FALSE)
        unname(a[keys,keys,drop=FALSE])
    }
    list(parts=unname(parts), levels=unname(unlist(lapply(parts, unique))),
         sizes=unname(unlist(sizes)), offsets=c(0L,cumsum(lengths(sizes))),
         matrices=lapply(c("union","min","max"), mat))
}

stages <- function(n, p, k, end) {
    x <- matrix(rnorm(n*p),ncol=p)
    first <- HclustParam(method="ward.D2", cut.params=list(k=k))
    second <- HclustParam(method="complete", cut.params=list(k=end))
    result <- clusterRows(x, TwoStepParam(first,second), full=TRUE)
    labels <- codes(clusterRows(x, first))
    centers <- result$objects$centroids
    coarse <- codes(clusterRows(centers,second))
    stopifnot(identical(coarse[labels+1L], codes(result$clusters)))
    list(x=x,first=labels,centers=unname(centers),second=coarse,labels=codes(result$clusters))
}

a <- c(8,8,8,9,9,9)
b <- c(9,9,10,8,8,8)
z <- c(5,5,5,10,10,4)
cases <- list(links(list(a)), links(list(a,b,z)), links(list(a,a,a,b)),
              links(list(a,rev(a),rep(-7,6),seq_along(a))),
              links(lapply(c(2,4,5,5,7),function(k) sample.int(k,35,replace=TRUE)-4L)))
steps <- list(stages(17L,2L,6L,3L),stages(32L,4L,8L,3L),stages(23L,3L,4L,2L))
cat(jsonlite::toJSON(list(bluster=as.character(packageVersion("bluster")),
                          cases=cases,steps=steps),digits=NA))
