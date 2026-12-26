# One numeric layer. Repeat one batch epoch at each requested radius so
# the schedules are identical even when the packages interpolate differently.
suppressPackageStartupMessages(library(kohonen))
set.seed(431L)

lattice <- function(w, h, hex, wrap, kernel="bubble") {
    somgrid(xdim=w,ydim=h,topo=if (hex) "hexagonal" else "rectangular",
            toroidal=wrap,neighbourhood.fct=kernel)
}

layout <- function(grid) {
    hex <- grid$topo == "hexagonal"
    w <- grid$xdim
    h <- grid$ydim
    xy <- sweep(grid$pts,2L,c(1,if (hex) sqrt(0.75) else 1),"-")
    list(w=w,h=h,hex=hex,wrap=grid$toroidal,positions=unname(xy),
         distances=unname(as.matrix(unit.distances(grid))))
}

measure <- function(w, h, hex, wrap, kernel, radii) {
    k <- w*h
    n <- 2L*k+7L
    x <- matrix(rnorm(3L*n),ncol=3L)
    init <- x[seq_len(k),]
    grid <- lattice(w,h,hex,wrap,kernel)
    codes <- init
    history <- list()
    for (r in radii) {
        fit <- supersom(list(x),grid=grid,mode="batch",rlen=1L,init=list(codes),
                        radius=c(r,r),dist.fcts="sumofsquares")
        codes <- fit$codes[[1]]
        history <- c(history,list(unname(codes)))
    }
    future <- matrix(rnorm(12L),ncol=3L)
    projected <- map(fit,list(future))
    neighbors <- as.matrix(unit.distances(grid))
    hit <- tabulate(fit$unit.classif,nbins=k)
    reshape <- function(v) matrix(v,ncol=w,byrow=TRUE)
    nearest <- t(apply(x,1L,function(y) {
        d <- rowSums(sweep(codes,2L,y,"-")^2)
        order(d)[1:2]
    }))
    err <- mean(neighbors[nearest] > 1+1e-10)
    u <- rowSums(as.matrix(dist(codes))*(neighbors <= 1+1e-10))
    list(grid=layout(grid),kernel=kernel,x=x,init=init,radii=radii,history=history,
         labels=fit$unit.classif-1L,squared=fit$distances,qe=mean(sqrt(fit$distances)),
         te=err,hit=reshape(hit),plane=reshape(codes[,2]),umatrix=reshape(u),
         future=future,projected=projected$unit.classif-1L,predicted=projected$distances)
}

basic <- c(1.1,0.6,0)
smooth <- c(1.3,0.65,0.4)
cases <- list(measure(5,1,FALSE,FALSE,"bubble",basic),
              measure(3,3,FALSE,FALSE,"bubble",basic),
              measure(4,3,TRUE,FALSE,"bubble",basic),
              measure(4,4,TRUE,TRUE,"bubble",basic),
              measure(4,4,FALSE,TRUE,"gaussian",smooth),
              measure(3,3,TRUE,FALSE,"gaussian",smooth),
              measure(4,2,TRUE,TRUE,"gaussian",smooth))
layouts <- list(layout(lattice(3,3,TRUE,TRUE)),layout(lattice(1,4,FALSE,TRUE)),
                layout(lattice(6,1,TRUE,FALSE)))
cat(jsonlite::toJSON(list(package=as.character(packageVersion("kohonen")),
                          cases=cases,layouts=layouts),digits=NA))
