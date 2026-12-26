# Replay the actual draws, not an assumed shared random-number generator.
suppressPackageStartupMessages(library(bluster))
set.seed(70)
classify <- function(x) as.integer(x >= -2) + as.integer(x >= 2)

example <- function(x, labels, iterations, seed) {
    reference <- factor(labels, levels=unique(labels))
    observations <- cbind(x, seq_along(x))
    set.seed(seed)
    draws <- list()
    record <- function(rows) {
        draws[[length(draws)+1L]] <<- rows[,2L]
        classify(rows[,1L])
    }
    adjusted <- bootstrapStability(observations, FUN=record, clusters=reference,
                                   iterations=iterations)
    stopifnot(length(draws) == iterations)
    tabulate <- function(reference, draws, adjust, result) {
        parts <- lapply(draws, function(ids) {
            pairwiseRand(reference[ids], classify(x[ids]), adjusted=adjust)
        })
        counts <- Reduce("+", lapply(parts, is.finite))
        scores <- vapply(draws, function(ids) {
            pairwiseRand(reference[ids], classify(x[ids]), adjusted=adjust, mode="index")
        }, numeric(1L))
        stopifnot(all(is.finite(scores)))
        list(ratio=unname(result), counts=unname(counts), scores=scores)
    }
    # Exercise transposed input while applying the same draws and classifier.
    i <- 0L
    replay <- function(rows) {
        i <<- i+1L
        stopifnot(identical(as.integer(rows[2L,]), as.integer(draws[[i]])))
        classify(rows[1L,])
    }
    old <- .Random.seed
    set.seed(seed)
    ordinary <- bootstrapStability(t(observations), FUN=replay, clusters=reference,
                                   iterations=iterations, adjusted=FALSE, average="mean",
                                   transposed=TRUE)
    stopifnot(identical(old, .Random.seed))
    list(x=x, labels=labels, levels=unique(labels), sizes=as.integer(table(reference)),
         draws=lapply(draws, function(ids) ids-1L),
         adjusted=tabulate(reference, draws, TRUE, adjusted),
         ordinary=tabulate(reference, draws, FALSE, ordinary),
         ward=unname(t(cutree(hclust(dist(x), method="ward.D2"), k=2:4))))
}

cases <- list(example(c(-4.1,-3.02,-2.23,-0.73,0.02,1.12,2.41,3.0,4.15),
                      c(30,30,30,-7,-7,-7,0,0,2), 24L, 70L),
              example(rnorm(17L,0,3), rep(c(8,4,4,8,3,-4), length.out=17L), 21L, 121L))
cat(jsonlite::toJSON(list(bluster=as.character(packageVersion("bluster")), cases=cases),
                     na="null", digits=NA))
