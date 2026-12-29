# Synthetic measurements and graph partitions. No external data files.
suppressPackageStartupMessages({
    library(bluster)
    library(BiocNeighbors)
    library(igraph)
})
set.seed(618)
param <- ExhaustiveParam()
number <- function(x) as.numeric(as.character(x))
codes <- function(x) match(x, unique(x))-1L
labels <- function(x) factor(x, levels=unique(x))

# Retain the upper triangle in first-occurrence order even if R chooses
# another factor order. Each unordered pair contributes once.
upper <- function(x, ids, missing=0) {
    out <- matrix(missing, length(ids), length(ids))
    for (j in seq_along(ids)) {
        i <- seq_len(j)
        out[i,j] <- x[cbind(pmin(ids[i],ids[j]), pmax(ids[i],ids[j]))]
    }
    out
}

# Preserve the existing closed-ball contract, even when squaring a
# distance rounded down by sqrt excludes the boundary in BiocNeighbors.
# Also compare all bluster results on exactly the rows it used.
balls <- function(x, a, k, w) {
    d <- as.matrix(dist(x))
    radius <- median(apply(d, 1L, function(row) sort(row)[k+1L]))
    external <- median(findDistance(x, k=k, BNPARAM=param))
    stopifnot(isTRUE(all.equal(radius, external)))
    inside <- d <= radius
    found <- findNeighbors(x, threshold=external, BNPARAM=param)$index
    hits <- diag(TRUE, nrow(x))
    for (j in seq_along(found)) hits[j,found[[j]]] <- TRUE
    changed <- hits != inside
    stopifnot(all(abs(d[changed]-radius) <= 1e-12 * radius))
    # Choose an interior threshold for a second, independent replay.
    replay <- (max(d[hits]) + min(d[!hits])) / 2
    stopifnot(all(hits == (d <= replay)))
    lev <- sort(unique(a))
    closed <- lapply(list(1/as.numeric(table(a)[as.character(a)]), rep(1,length(a)), w),
                     function(weights) {
        votes <- vapply(lev, function(id) drop(inside %*% (weights*(a == id))), numeric(length(a)))
        own <- votes[cbind(seq_along(a), match(a,lev))]
        list(purity=own/rowSums(votes), maximum=lev[max.col(votes, ties.method="first")])
    })
    list(radius=radius, replay=replay, boundary=sum(changed)/2, closed=closed)
}

diagnostics <- function(x, a, b, k) {
    lev <- as.character(unique(a))
    alt <- as.character(unique(b))
    u <- labels(a)
    v <- labels(b)
    sil <- approxSilhouette(x, a)
    w <- seq_along(a)+1
    purities <- lapply(list(TRUE, FALSE, w), function(weight) {
        ans <- neighborPurity(x, a, k=k, weighted=weight, BNPARAM=param)
        list(purity=ans$purity, maximum=number(ans$maximum))
    })
    links <- lapply(c("union","min","max"), function(denom) {
        unname(linkClustersMatrix(u, v, denominator=denom)[lev,alt,drop=FALSE])
    })
    nested <- nestedClusters(a, b)
    ref <- nested$ref.score[lev]
    mapped <- nested$alt.mapping[alt,]
    rand <- lapply(c(TRUE, FALSE), function(adjusted) {
        pairs <- pairwiseRand(u, v, mode="pairs", adjusted=adjusted)
        ids <- match(lev, rownames(pairs$correct))
        ratio <- pairwiseRand(u, v, adjusted=adjusted)
        list(correct=upper(pairs$correct, ids), total=upper(pairs$total, ids),
             ratio=upper(ratio, ids, NA_real_),
             index=pairwiseRand(u, v, mode="index", adjusted=adjusted))
    })
    centers <- t(vapply(unique(a), function(id) colMeans(x[a == id,,drop=FALSE]), numeric(ncol(x))))
    if (ncol(x) == 1L) centers <- t(centers)
    ss <- clusterRMSD(x, u, sum=TRUE)[lev]
    # Direct sums of squared residuals are zero for a singleton.
    ss[table(u)[lev] == 1L] <- 0
    partitions <- list(first=a, second=b, third=rev(a))
    comparisons <- lapply(c(TRUE, FALSE), function(adjusted) {
        m <- compareClusterings(partitions, adjusted=adjusted)
        # Yulang evaluates self-comparisons, including the diagonal.
        for (i in seq_along(partitions)) {
            z <- partitions[[i]]
            m[i,i] <- pairwiseRand(z, z, mode="index", adjusted=adjusted)
        }
        unname(m)
    })
    groups <- rowsum(x, a, reorder=FALSE)
    local <- balls(x, a, k, w)
    by.group <- function(xs, f) unname(vapply(split(xs,u), f, numeric(1)))
    p <- local$closed[[1L]]
    quality <- list(by.group(sil$width, mean), by.group(p$purity, mean),
                    by.group(sil$width < 0, sum), by.group(p$maximum != a, sum))
    list(x=x, a=a, b=b, k=k, weights=w, centers=unname(centers),
         rmsd=unname(clusterRMSD(x,u)[lev]), sums=unname(ss),
         other=number(sil$other), width=sil$width,
         balls=local, purities=purities, quality=quality, grouped=unname(groups),
         comparisons=comparisons,
         links=links, nesting=unname(nested$proportions[alt,lev,drop=FALSE]),
         closest=number(mapped$which), fraction=mapped$max, ref_score=unname(ref), rand=rand)
}

graph_case <- function(x, a, clear=FALSE) {
    g <- graph_from_adjacency_matrix(x, mode="undirected", weighted=TRUE)
    lab <- labels(a)
    resolution <- c(0, 0.45, 1, 2.5)
    scores <- vapply(resolution, function(r) {
        modularity(g, as.integer(lab), weights=E(g)$weight, resolution=r)
    }, numeric(1))
    parts <- pairwiseModularity(g, lab, get.weights=TRUE)
    ids <- match(levels(lab), rownames(parts$observed))
    partition <- if (clear) codes(membership(cluster_louvain(g))) else NULL
    start <- if (clear) c(1L,1L,2L,2L,rep(3L,5L)) else a
    target <- length(unique(start))-1L
    merged <- if (clear) codes(mergeCommunities(g, labels(start), number=target)) else NULL
    list(x=x, labels=a, resolutions=resolution, scores=scores, partition=partition,
         start=start, target=target, merged=merged,
         components=codes(components(g)$membership),
         observed=upper(parts$observed, ids), expected=upper(parts$expected, ids),
         values=upper(pairwiseModularity(g, lab), ids),
         ratio=upper(pairwiseModularity(g, lab, as.ratio=TRUE), ids, NA_real_))
}

cases <- list(diagnostics(matrix(c(0,1,2,5,6,8), ncol=1L),
                          c(4,4,4,1,1,5), c(2,2,1,1,3,3), 2L))
a <- matrix(0, 9L, 9L)
a[1:4,1:4] <- 2
a[5:9,5:9] <- 3
a[4,5] <- a[5,4] <- 0.01
diag(a) <- 0
graphs <- list(graph_case(a, c(rep(8L,4),rep(-4L,5)), TRUE))
for (i in seq_len(4L)) {
    n <- i*6L+13L
    x <- matrix(rnorm(n*(i+1L)), nrow=n)
    a <- sample(rep(seq(-3L, i, by=2L), length.out=n))
    b <- sample(rep(seq_len(i+3L), length.out=n))
    cases[[i+1L]] <- diagnostics(x, a, b, i+2L)
    g <- matrix(runif(n*n), nrow=n)
    g[lower.tri(g, diag=TRUE) | g < .8] <- 0
    if (i == 1L) g[,n] <- 0
    graphs[[i+1L]] <- graph_case(g+t(g), a)
}
cat(jsonlite::toJSON(list(bluster=as.character(packageVersion("bluster")),
    igraph=as.character(packageVersion("igraph")), cases=cases, graphs=graphs),
    digits=NA, na="null", null="null"))
