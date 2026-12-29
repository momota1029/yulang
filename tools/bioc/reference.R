# Independent R references for the numerical examples. No external data.
suppressPackageStartupMessages({
    library(SummarizedExperiment)
    library(SingleCellExperiment)
    library(MultiAssayExperiment)
    library(MatrixGenerics)
    library(DelayedArray)
    library(DelayedMatrixStats)
    library(IRanges)
    library(S4Vectors)
})

matrix_only <- function(x) unname(unclass(as.matrix(x)))
numbered <- function(m) {
    dimnames(m) <- list(paste0("v", seq_len(nrow(m)) - 1L),
                        paste0("s", seq_len(ncol(m)) - 1L))
    m
}
x <- numbered(matrix(c(1,3,7,15,8,5,4,12,27,19,10,5,53,20,28,32,7,3,4,8), nrow=5))
case <- function(m, center=TRUE, scale=FALSE, rank=NULL, remove=NULL, transposed=FALSE) {
    input <- if (transposed) t(m) else m
    fit <- suppressMessages(PCAtools::pca(input, center=center, scale=scale, rank=rank,
                                           removeVar=remove, transposed=transposed))
    list(input=matrix_only(input), center=center, scale=scale, rank=rank, remove=remove,
         transposed=transposed, kept=match(fit$xvars, rownames(m))-1L,
         variance=unname(PCAtools::getVars(fit)),
         scores=matrix_only(fit$rotated), loadings=matrix_only(PCAtools::getLoadings(fit)),
         sdev=unname(fit$sdev))
}

set.seed(301)
tall <- numbered(matrix(rnorm(13*6), 13))
wide <- numbered(matrix(rnorm(6*13), 6))
ties <- numbered(rbind(1:6, 6:1, c(4,0,2,0,1,9), rep(7,6)))
cases <- list(case(x), case(x, scale=TRUE), case(x, center=FALSE),
              case(x, scale=TRUE, center=FALSE),
              case(x, rank=2, scale=TRUE, remove=0.25), case(tall, rank=4),
              case(wide), case(wide, scale=TRUE, transposed=TRUE),
              case(wide, rank=3, remove=0), case(ties, remove=0.25),
              case(tall, rank=1, remove=1), case(tall, scale=TRUE, remove=0.4),
              case(numbered(rbind(1:6, 2*(1:6), rep(3,6)))),
              case(tall, center=FALSE, scale=TRUE, remove=0.33),
              case(numbered(rbind(1:4, 2*(1:4), rep(7,4), c(3,2,4,1), c(6,4,8,2)))),
              case(numbered(matrix(rnorm(8*8), 8))),
              case(numbered(matrix(rnorm(71*7), 71))),
              case(numbered(rbind(c(-1,1,0,0), c(0,0,-1,1)))),
              case(numbered(rbind(c(-1,1,0,0), c(0,0,-1,1), c(2,2,-2,-2)))))
fit <- PCAtools::pca(x)
accessors <- lapply(list(c(3L,1L,2L),2L), function(ids) {
    rows <- matrix_only(PCAtools::getLoadings(fit,ids))
    top <- order(-rowSums(rows^2), method="radix")[1:3]
    shares <- sweep(rows^2, 2, colSums(rows^2), "/") * 100
    list(ids=ids-1L, labels=unname(PCAtools::getComponents(fit,ids)),
         variance=unname(PCAtools::getVars(fit,ids)),
         loadings=rows, top=top-1L, contributions=shares[top,,drop=FALSE],
         covered=unname(colSums(shares[top,,drop=FALSE])))
})
cut <- function(f, m=x, p=fit) {
    z <- f(m, var.explained=p$sdev^2, noise=2.5)
    c(as.integer(z), unname(attr(z, "limit")))
}
curves <- list(fit$variance, c(40,35,15,6,4), c(4,3,2,1), c(8,8,8), c(99,0.9,0.1))
wide_fit <- PCAtools::pca(wide)
scree <- list(curves=lapply(curves, unname),
              elbows=unname(vapply(curves, function(y) as.integer(PCAtools::findElbowPoint(y)), integer(1))),
              mp=cut(PCAtools::chooseMarchenkoPastur), gd=cut(PCAtools::chooseGavishDonoho),
              wide_mp=cut(PCAtools::chooseMarchenkoPastur, wide, wide_fit),
              wide_gd=cut(PCAtools::chooseGavishDonoho, wide, wide_fit))

# The packages have different seeded random streams. Feed PCAtools'
# own permutation matrix to the selection step, then use the Yulang
# shuffle stream to compare every refitted spectrum independently.
set.seed(771)
pa <- PCAtools::parallelPCA(x, max.rank=2, niters=7, threshold=0.25)
parallel <- list(observed=unname(pa$original$variance), permuted=matrix_only(pa$permuted), n=pa$n)
seed <- 33
shuffle <- function(v) {
    out <- numeric(length(v))
    for (i in seq_along(v)) {
        remaining <- length(v) - i + 1
        repeat {
            seed <<- (16807 * seed) %% 2147483647
            if (seed <= 2147483646 - (2147483646 %% remaining)) break
        }
        j <- 1 + (seed - 1) %% remaining
        out[i] <- v[j]
        v[j] <- v[remaining]
    }
    out
}
parallel$reference <- replicate(5, {
    m <- t(apply(x, 1, shuffle))
    unname(PCAtools::pca(m, rank=2)$variance)
})
parallel$seed <- seed
seed <- 33
parallel$scaled <- replicate(3, {
    m <- t(apply(x, 1, shuffle))
    unname(suppressMessages(PCAtools::pca(m, rank=2, scale=TRUE, removeVar=0.2))$variance)
})

# Include a missing observation and a constant annotation.
meta <- data.frame(temp=c(1.5,-8,4,2.3), score=c(NA,1.9,-2.2,5.8), fixed=rep(2,4),
                   row.names=colnames(x))
annotated <- PCAtools::pca(x, metadata=meta)
rs <- ps <- matrix(0,2,2)
for (i in 1:2) for (j in 1:2) {
    ct <- cor.test(annotated$rotated[,i], meta[,j])
    rs[i,j] <- unname(ct$estimate)
    ps[i,j] <- ct$p.value
}
correlations <- list(estimates=rs, p=ps, q=matrix(p.adjust(ps, "BH"), 2))

se <- SummarizedExperiment(assays=list(first=x, second=x+2),
                           rowData=DataFrame(code=1:5), colData=DataFrame(meta))
sub <- se[c(5,3,1), c(4,2)]
sce <- SingleCellExperiment(assays=assays(se), colData=colData(se))
reducedDim(sce,"view") <- matrix(1:8, ncol=2)
altExp(sce,"other") <- SummarizedExperiment(assays=list(value=x[2:3,,drop=FALSE]))
subset_sce <- sce[c(5,3,1), c(4,2)]
subset <- list(first=matrix_only(assay(sub,1)), second=matrix_only(assay(sub,2)),
               features=rowData(sub)$code, samples=colData(sub)$temp,
               view=matrix_only(reducedDim(subset_sce,1)),
               alternative=matrix_only(assay(altExp(subset_sce,1))))
# Different backing stores with the same orientation and metadata.
nonzero <- x
nonzero[nonzero < 7] <- 0
layers <- SummarizedExperiment(
    assays=list(sparse=as(nonzero, "dgCMatrix"), delayed=DelayedArray(x) * 2),
    rowData=rowData(se), colData=colData(se))
narrow <- layers[c(5,3,1), c(4,2)]
columns <- cbind(layers[,1:2], layers[,3:4])
rows <- rbind(layers[1:2,], layers[3:5,])
all_layers <- function(e) unname(lapply(assays(e), matrix_only))
view_data <- list(selected=all_layers(narrow), features=rowData(narrow)$code,
                  samples=colData(narrow)$temp, columns=all_layers(columns),
                  rows=all_layers(rows))
a <- matrix(1:8,2,dimnames=list(c("x","y"),letters[1:4]))
b <- matrix(1:6,2,dimnames=list(c("x","y"),letters[5:7]))
primary <- DataFrame(score=c(5,3,4,9),row.names=paste0("p",0:3))
mapping <- DataFrame(assay=factor(rep(c("left","right"),c(4,3))),
                     primary=c("p1","p0","p1","p2","p2","p1","p3"), colname=letters[1:7])
multi <- MultiAssayExperiment(experiments=list(left=a,right=b),colData=primary,sampleMap=mapping)
ordered <- multi[,c(3,2)]
merged <- suppressMessages(mergeReplicates(intersectColumns(multi)))
# mergeReplicates can reorder labels. Compare in primary order.
collapsed <- function(i) {
    tab <- sampleMap(merged)
    tab <- tab[tab$assay == names(merged)[i],]
    m <- assays(merged)[[i]]
    matrix_only(m[,tab$colname[match(c("p1","p2"),tab$primary)],drop=FALSE])
}
multi_data <- list(complete=unname(complete.cases(multi)),
                   counts=matrix_only(table(factor(mapping$primary,levels=rownames(primary)), mapping$assay)),
                   first=matrix_only(assays(ordered)[[1]]), second=matrix_only(assays(ordered)[[2]]),
                   scores=unname(primary[as.character(sampleMap(multi)$primary), "score"]),
                   merged_a=collapsed(1), merged_b=collapsed(2))

delayed <- DelayedArray(x)
matrix_data <- delayed_data <- list()
for (axis in c("row","col")) {
    width <- if (axis == "row") ncol(x) else nrow(x)
    size <- if (axis == "row") nrow(x) else ncol(x)
    for (suffix in c("Sums2","Means2","Vars","Sds","Medians","Mins","Maxs","Ranges",
                     "IQRs","Mads","Quantiles","Ranks","WeightedMeans","Counts","LogSumExps",
                  "OrderStats","Anys","Alls","Collapse","WeightedVars","WeightedSds",
                  "WeightedMedians","WeightedMads")) {
        fun <- getExportedValue("MatrixGenerics",paste0(axis,suffix))
        args <- switch(suffix,
            Quantiles=list(probs=c(0.1,0.5,0.9)),
            Ranks=list(ties.method="average",preserveShape=TRUE),
            OrderStats=list(which=2L),
            Collapse=list(idxs=(seq_len(size) %% width)+1L),
            WeightedVars=, WeightedSds=, WeightedMedians=, WeightedMads=,
            WeightedMeans=list(w=seq_len(width)),
            Anys=, Alls=, Counts=list(value=7), list())
        matrix_data[[paste0(axis,suffix)]] <- unname(do.call(fun,c(list(x),args)))
        delayed_data[[paste0(axis,suffix)]] <- unname(do.call(fun,c(list(delayed * 2),args)))
    }
}
block <- matrix_only(t(delayed[c(5,2),c(3,1,3)] * 2))
blocks <- blockApply(delayed, function(b) unname(rowSums(b)), grid=rowAutoGrid(delayed, nrow=2))
column_blocks <- blockApply(delayed, function(b) unname(rowSums(b)), grid=colAutoGrid(delayed, ncol=3))

coordinates <- function(x) list(unname(start(x)),unname(width(x)))
run_data <- function(r) list(unname(runValue(r)),unname(runLength(r)))
interval_case <- function(a, b) {
    h <- findOverlaps(a,b)
    ord <- order(queryHits(h),subjectHits(h))
    weights <- rep(c(-1L,0L,3L),length.out=length(a))
    weighted <- if (length(a)) coverage(a, width=17, weight=weights) else coverage(a,width=17)
    list(a=coordinates(a), b=coordinates(b), weights=weights,
         q=as.integer(queryHits(h)[ord])-1L, s=as.integer(subjectHits(h)[ord])-1L,
         counts=as.integer(countOverlaps(a,b)), any=as.logical(overlapsAny(a,b)),
         reduced=coordinates(reduce(a)), disjoint=coordinates(disjoin(a)),
         gaps=coordinates(gaps(a,start=-2L,end=16L)),
         union=coordinates(union(a,b)), intersection=coordinates(intersect(a,b)),
         difference=coordinates(setdiff(a,b)),
         coverage=run_data(coverage(a)), weighted=run_data(weighted))
}
times <- IRanges(c(4,8,10,12,25),width=c(4,0,4,0,0))
points <- IRanges(c(2,7,9,10),width=0)
mixed <- IRanges(c(1,1,3,4,6,9,10,-2,0,3,1),width=c(0,2,0,2,3,1,0,3,3,1,0))
set.seed(117)
random_spans <- function(n) IRanges(sample(-10:23,n,TRUE),width=sample(0:6,n,TRUE))
intervals <- list(interval_case(times,times), interval_case(mixed,times),
                  interval_case(mixed,mixed), interval_case(points,mixed),
                  interval_case(IRanges(),points), interval_case(times,IRanges()),
                  interval_case(points,points), interval_case(random_spans(37),random_spans(29)),
                  interval_case(random_spans(9),random_spans(14)))
runs <- Rle(c(3L,2L,1L,1L,4L),c(2L,0L,3L,1L,1L))
encoded <- list(full=run_data(runs), window=run_data(window(runs,start=2L,width=4L)),
                decoded=as.integer(runs), total=as.integer(sum(runs)))

packages <- c("PCAtools","BiocSingular","SummarizedExperiment","SingleCellExperiment",
              "MultiAssayExperiment","MatrixGenerics","matrixStats","DelayedArray","DelayedMatrixStats","RMTstat",
              "IRanges","S4Vectors")
versions <- setNames(lapply(packages,function(name) as.character(packageVersion(name))),packages)
cat(jsonlite::toJSON(list(cases=cases, accessors=accessors, scree=scree, parallel=parallel, correlations=correlations,
                          subset=subset, multi=multi_data, matrix=matrix_data, block=block, blocks=blocks,
                          views=view_data, delayed=delayed_data, column_blocks=column_blocks,
                          intervals=intervals, encoded=encoded, versions=versions), digits=NA, null="null", na="null"))
