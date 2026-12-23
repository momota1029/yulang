# Point clouds and fixed lists of neighbors, with exhaustive search.
suppressPackageStartupMessages({
    library(bluster)
    library(BiocNeighbors)
})
set.seed(238)

adjacency <- function(g) {
    field <- if ("weight" %in% igraph::edge_attr_names(g)) "weight" else NULL
    as.matrix(igraph::as_adjacency_matrix(g, attr=field))
}
weights <- c("rank", "number", "jaccard")
graphs <- function(ids) {
    list(ids=ids-1L,
         directed=adjacency(neighborsToKNNGraph(ids, directed=TRUE)),
         undirected=adjacency(neighborsToKNNGraph(ids)),
         shared=lapply(weights, function(w) adjacency(neighborsToSNNGraph(ids, type=w))))
}
cases <- list(
    # Two disjoint parts. Some pairs share only their last neighbor.
    graphs(matrix(c(2L,1L,2L,3L,6L,5L), ncol=1L)),
    graphs(matrix(c(2L,3L,1L,3L,1L,2L,1L,3L,3L,4L), ncol=2L, byrow=TRUE))
)
param <- ExhaustiveParam()
for (k in c(1L, 3L, 8L, 12L)) {
    x <- matrix(rnorm(13L*5L), ncol=5L)
    data <- graphs(findKNN(x, k, BNPARAM=param)$index)
    data$x <- x
    stopifnot(identical(data$directed, adjacency(makeKNNGraph(x, k, directed=TRUE, BNPARAM=param))),
              identical(data$undirected, adjacency(makeKNNGraph(x, k, BNPARAM=param))))
    for (i in seq_along(weights)) {
        actual <- adjacency(makeSNNGraph(x, k, type=weights[i], BNPARAM=param))
        stopifnot(identical(data$shared[[i]], actual))
    }
    cases[[length(cases)+1L]] <- data
}
cat(jsonlite::toJSON(list(version=as.character(packageVersion("bluster")), cases=cases), digits=NA))
