# Use a common initial map, with no implicit centering/scaling of X
# and no PCA. Rtsne absorbs a factor of four into the learning rate.
suppressPackageStartupMessages(library(Rtsne))
set.seed(781L)
fixture <- function(n, p, dims, target, warmup) {
    x <- matrix(rnorm(n*p), nrow=n)
    initial <- matrix(rnorm(n*dims, sd=.08), nrow=n)
    fit <- function(steps) {
        Rtsne(x, dims=dims, perplexity=target, pca=FALSE, theta=0,
              normalize=FALSE, Y_init=initial, max_iter=steps,
              stop_lying_iter=warmup, mom_switch_iter=warmup,
              eta=2.0, exaggeration_factor=3.0, momentum=0.4,
              final_momentum=0.7, num_threads=1)$Y
    }
    list(x=x, initial=initial, target=target, warmup=warmup,
         first=fit(1L), final=fit(6L))
}

cases <- list(fixture(11L,3L,2L,2.5,0L), fixture(15L,4L,3L,3.4,3L),
              fixture(18L,2L,2L,5.0,2L), fixture(21L,6L,1L,4.2,3L))
cat(jsonlite::toJSON(list(version=as.character(packageVersion("Rtsne")),cases=cases),
                     digits=NA,matrix="rowmajor"))
