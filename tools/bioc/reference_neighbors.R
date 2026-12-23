# Numeric point clouds with no intended distance ties. The reference
# always uses exhaustive search. Repeated coordinates are tested separately.
suppressPackageStartupMessages(library(BiocNeighbors))
set.seed(352)

case <- function(x, q, algorithm, k, radius, pcs=FALSE) {
    input <- x
    queries <- q
    if (pcs) {
        model <- prcomp(x, rank.=3L)
        x <- model$x
        q <- predict(model, newdata=q)
    }
    param <- ExhaustiveParam(distance=algorithm)
    ref <- buildIndex(x, BNPARAM=param)
    ids <- c(nrow(x), 2L, 1L, 2L)
    zero <- function(result) {
        result$index <- if (is.matrix(result$index)) result$index-1L else
            lapply(result$index, function(i) i-1L)
        result
    }
    mutual <- findMutualNN(x, q, k1=k, k2=k-1L, BNPARAM=param)
    radii <- seq(0, 1.7*radius, length.out=nrow(x))
    queryRadii <- seq(2*radius, 0, length.out=nrow(q))
    queryEach <- zero(queryNeighbors(ref, q, queryRadii))
    list(input=input, queries=queries, algorithm=algorithm, k=k, radius=radius,
         pcs=pcs, ids=ids-1L, nearest=zero(findKNN(ref, k)),
         subset=zero(findKNN(ref, k, subset=ids)), held=zero(queryKNN(ref, q, k)),
         kth=findDistance(ref, k), queryKth=queryDistance(ref, q, k),
         within=zero(findNeighbors(ref, radius)), queryWithin=zero(queryNeighbors(ref, q, radius)),
         counts=findNeighbors(ref, radius, get.index=FALSE, get.distance=FALSE),
         queryCounts=queryNeighbors(ref, q, radius, get.index=FALSE, get.distance=FALSE),
         radii=radii, queryRadii=queryRadii,
         each=zero(findNeighbors(ref, radii)), queryEach=queryEach,
         eachCounts=findNeighbors(ref, radii, get.index=FALSE, get.distance=FALSE),
         eachQueryCounts=queryNeighbors(ref, q, queryRadii, get.index=FALSE, get.distance=FALSE),
         subjects=tabulate(unlist(queryEach$index)+1L, nbins=nrow(x)),
         first=mutual$first-1L, second=mutual$second-1L)
}

cases <- list()
for (p in c(3L, 7L)) {
    x <- matrix(rnorm(19L*p), ncol=p)
    q <- matrix(rnorm(8L*p), ncol=p)
    for (metric in c("Euclidean", "Manhattan", "Cosine")) {
        r <- switch(metric, Euclidean=sqrt(p), Manhattan=0.9*p, Cosine=1.3)
        cases[[length(cases)+1L]] <- case(x, q, metric, p, r)
    }
}
cases[[length(cases)+1L]] <- case(x, q, "Euclidean", 4L, 2, TRUE)
cat(jsonlite::toJSON(list(version=as.character(packageVersion("BiocNeighbors")),
                          cases=cases), digits=NA))
