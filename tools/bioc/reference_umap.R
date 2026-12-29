# Compare the fuzzy graph and weighted projection before stochastic
# updates. Both implementations receive the same ordered neighbors.
suppressPackageStartupMessages(library(uwot))
set.seed(917L)
fixture <- function(n, k, connectivity, mix, minimum, spread) {
    t <- seq(0, 8, length.out=n)
    x <- cbind(t + runif(n, -.03, .03), .4*sin(t), runif(n, -.1, .1))
    query <- x[c(n,2L,n%/%2L),] + matrix(rnorm(9,sd=.18), nrow=3)
    neighbors <- function(points) {
        v <- FNN::get.knnx(x, points, k=k, algorithm="brute")
        list(idx=v$nn.index, dist=v$nn.dist)
    }
    train <- neighbors(x)
    test <- neighbors(query)
    fit <- umap(x, n_neighbors=k, nn_method=train, local_connectivity=connectivity,
                set_op_mix_ratio=mix, min_dist=minimum, spread=spread,
                ret_model=TRUE, ret_extra=c("fgraph","sigma","rho"),
                init="random", n_epochs=0L, n_threads=1, n_sgd_threads=1, seed=39L)
    novel <- umap_transform(model=fit, nn_method=test, init="weighted", n_epochs=0L,
                            ret_extra=c("sigma","rho"), n_threads=1, n_sgd_threads=1)
    list(x=unname(x), query=unname(query), k=k, connectivity=connectivity, mix=mix,
         minimum=minimum, spread=spread, curve=c(fit$a,fit$b),
         graph=unname(as.matrix(fit$fgraph)), index=train$idx[,-1]-1L,
         sigma=fit$sigma, rho=fit$rho, initial=unname(fit$embedding),
         projection=unname(novel$embedding), extra_index=test$idx-1L,
         extra_sigma=novel$sigma, extra_rho=novel$rho)
}
cases <- list(fixture(12L,4L,1,1,.1,1), fixture(19L,6L,1.35,.5,.01,1),
              fixture(25L,8L,1.75,0,.3,1.5), fixture(31L,9L,2.25,.7,.6,.9),
              fixture(10L,5L,1.1,1,0,1))
cat(jsonlite::toJSON(list(version=as.character(packageVersion("uwot")),cases=cases),
                     digits=NA,matrix="rowmajor"))
