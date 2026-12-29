# Synthetic coordinates only. Bind both wrappers and the underlying
# cluster package to the same metric, sample and row order.
suppressPackageStartupMessages({
    library(bluster)
    library(cluster)
})
set.seed(872)
codes <- function(x) match(x, unique(x))-1L

measure <- function(x, k, width) {
    n <- nrow(x)
    trial <- clusterRows(x, PamParam(k), full=TRUE)
    fit <- trial$objects$pam
    direct <- pam(x, k)
    stopifnot(identical(codes(trial$clusters), codes(direct$clustering)),
              identical(fit$id.med, direct$id.med))
    initial <- seq_len(k)
    from <- pam(x, k, medoids=initial)
    dis <- as.matrix(dist(x))
    rows <- function(p) {
        labels <- codes(p$clustering)
        # id.med is indexed by the numerical group, not by observation.
        medoids <- p$id.med[unique(p$clustering)]
        list(medoids=unname(medoids)-1L, labels=labels,
             distances=unname(dis[cbind(seq_len(n),medoids[labels+1L])]),
             objective=unname(tail(p$objective, 1L)))
    }
    city <- pam(x, k, metric="manhattan")
    all <- clusterRows(x, ClaraParam(k, samples=1L, sampsize=n), full=TRUE)
    trial <- clara(x, k, samples=1L, sampsize=width, rngR=TRUE, pamLike=TRUE)
    ids <- as.integer(trial$sample)
    local <- pam(x[ids,,drop=FALSE], k)
    selected <- ids[local$id.med]
    list(x=x, k=k, distances=unname(dis), initial=initial-1L,
         pam=rows(fit), build=unname(fit$objective[1L]), from=rows(from),
         city=list(labels=codes(city$clustering), medoids=unname(city$id.med)-1L,
                   objective=unname(city$objective[2L])),
         all=list(labels=codes(all$clusters),medoids=unname(all$objects$clara$i.med)-1L,
                  objective=all$objects$clara$objective),
         trial=list(sample=ids-1L, labels=codes(trial$clustering),
                    medoids=unname(trial$i.med)-1L, objective=trial$objective,
                    local=unname(selected)-1L,
                    full=mean(apply(dis[,selected,drop=FALSE],1L,min))))
}

cases <- list(measure(matrix(rnorm(14*3),ncol=3),3L,9L),
              measure(matrix(rnorm(17*2),ncol=2),2L,12L),
              measure(matrix(rnorm(21*4),ncol=4),3L,14L),
              measure(matrix(rnorm(19*3),ncol=3),4L,13L))
cat(jsonlite::toJSON(list(cluster=as.character(packageVersion("cluster")),
                          bluster=as.character(packageVersion("bluster")), cases=cases),digits=NA))
