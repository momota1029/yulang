# Synthetic weighted graphs and a table of locations in the plane.
suppressPackageStartupMessages(library(bluster))
suppressPackageStartupMessages(library(BiocNeighbors))
set.seed(392)

graph_case <- function(a, steps) {
    g <- igraph::graph_from_adjacency_matrix(a, weighted=TRUE, mode="undirected")
    w <- igraph::cluster_walktrap(g, steps=steps)
    cuts <- lapply(0:nrow(w$merges), function(i) as.integer(igraph::cut_at(w, steps=i)))
    list(a=a, steps=steps, scores=w$modularity, cuts=cuts, best=as.integer(igraph::membership(w)))
}
graphs <- list()
for (n in c(7L,11L,19L)) {
    a <- matrix(0,n,n)
    a[lower.tri(a)] <- runif(n*(n-1)/2, 0.1, 6)
    a[a<2.9] <- 0
    a <- a+t(a)
    if (n==11L) {
        a[1:5,6:n] <- a[6:n,1:5] <- 0
        a[n,] <- a[,n] <- 0
    }
    for (steps in c(1L,2L,4L,7L))
        graphs[[length(graphs)+1L]] <- graph_case(a,steps)
}

neighbors <- lapply(c(2L,4L,6L), function(k) {
    x <- matrix(rnorm(48L),ncol=2L)
    p <- ExhaustiveParam()
    settings <- list(KNNGraphParam(k=k,BNPARAM=p), SNNGraphParam(k=k,BNPARAM=p),
                     SNNGraphParam(k=k,type="jaccard",BNPARAM=p))
    result <- lapply(settings, function(model) {
        groups <- clusterRows(x, model, full=TRUE)
        list(groups=as.integer(groups$clusters),
             score=igraph::modularity(groups$objects$communities))
    })
    list(x=x,k=k,results=result)
})

cat(jsonlite::toJSON(list(igraph=as.character(packageVersion("igraph")),
                          bluster=as.character(packageVersion("bluster")),
                          graphs=graphs, neighbors=neighbors),digits=NA))
