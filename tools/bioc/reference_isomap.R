# Distinct distances keep the choice of k identical in vegan and Yulang.
suppressPackageStartupMessages(library(vegan))
set.seed(613L)
case <- function(x, k, d) {
    n <- nrow(x)
    query <- x[c(n,1L,3L),,drop=FALSE] + matrix(rnorm(ncol(x)*3L,sd=.02),nrow=3L)
    z <- dist(x)
    paths <- as.matrix(isomapdist(z,k=k))
    map <- isomap(z,ndim=d,k=k)
    list(x=unname(x),query=unname(query),k=k,d=d,paths=unname(paths),
         kernel=unname(tcrossprod(map$points)))
}

roll <- function(n) {
    t <- seq(.15, 5, length.out=n)
    cbind((1+t)*cos(t), (1+t)*sin(t), runif(n,-.4,.4))
}
cloud <- function(n, p) matrix(rnorm(n*p),nrow=n)
cases <- list(case(roll(11L),3L,2L), case(roll(23L),4L,3L),
              case(cloud(15L,4L),4L,2L), case(cloud(29L,7L),6L,3L))
cat(jsonlite::toJSON(list(vegan=as.character(packageVersion("vegan")),cases=cases),
                     digits=NA,matrix="rowmajor"))
