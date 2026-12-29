# Compare axis-independent Gram matrices. Eigenvectors have arbitrary
# signs, and an orthogonal basis within a repeated root is not unique.
suppressPackageStartupMessages(library(vegan))
set.seed(147L)

table <- function(f, n) {
    axes <- f$points
    list(eigen=sort(c(f$eig,rep(0,n-length(f$eig))),decreasing=TRUE),
         kernel=tcrossprod(axes),gof=f$GOF,correction=if(isTRUE(f$add=="lingoes")) f$ac else 0)
}

measure <- function(d, k, extra) {
    n <- attr(d,"Size")
    w <- sample(1:6,n,TRUE)
    base <- cmdscale(d,k,eig=TRUE)
    ordinary <- wcmdscale(d,k,eig=TRUE)
    compare <- function(a,b) isTRUE(all.equal(a,b,tolerance=1e-9,check.attributes=FALSE))
    stopifnot(compare(tcrossprod(base$points),tcrossprod(ordinary$points)),
              compare(base$GOF,ordinary$GOF))
    fits <- list(ordinary,wcmdscale(d,k,eig=TRUE,add="lingoes"),
                 wcmdscale(d,k,w=w,eig=TRUE),wcmdscale(d,k,w=w,eig=TRUE,add="lingoes"))
    list(distance=unname(as.matrix(d)),k=k,weights=w,extra=unname(extra),
         fits=lapply(fits,table,n=n))
}
sample_case <- function(n,p,k,metric) {
    a <- matrix(rnorm((n+3)*p),ncol=p)
    x <- a[seq_len(n),,drop=FALSE]
    full <- as.matrix(dist(a,method=metric))
    extra <- full[n+seq_len(3),seq_len(n),drop=FALSE]
    result <- measure(dist(x,method=metric),k,extra)
    result$full <- unname(full)
    result
}
cases <- list(sample_case(7,3,2,"euclidean"),sample_case(9,5,3,"manhattan"),
              sample_case(12,4,2,"maximum"),sample_case(8,10,4,"euclidean"),
              sample_case(14,3,3,"canberra"))
cat(jsonlite::toJSON(list(cases=cases,vegan=as.character(packageVersion("vegan"))),digits=NA))
