# Short decoded inputs for an independent S4Vectors reference. Run
# boundaries are unrelated across the three channels.
suppressPackageStartupMessages(library(S4Vectors))
set.seed(76)
case <- function(n) {
    spans <- sample(0:4, n, replace=TRUE)
    spans[1L] <- 3L
    values <- sample(c(-3, 0, 0.25, 0.25, 1.5, 4), n, replace=TRUE)
    x <- Rle(values, spans)
    tags <- c("north", "west", "east")
    labels <- sample.int(length(tags), length(x), replace=TRUE)
    s <- Rle(tags[labels])
    keep <- sample(c(TRUE, FALSE), length(x), replace=TRUE)
    b <- Rle(keep)
    ids <- sample.int(length(x), min(length(x), 15), replace=TRUE)
    ids <- c(length(x), 1L, ids, 1L)
    t <- sample.int(length(x), 1L)
    w <- sample.int(length(x)-t+1L, 1L)
    fields <- function(r) {
        v <- runValue(r)
        list(values=if (is.character(v)) match(v,tags) else v, lengths=runLength(r), ends=end(r))
    }
    decoded <- as.numeric(x)
    list(values=values, spans=spans, labels=labels, keep=keep, ids=ids-1L, start=t-1L, width=w,
         x=fields(x), s=fields(s), b=fields(b),
         observed=fields(x[b]), kept=fields(s[b]), window=fields(window(x,start=t,width=w)),
         selected=decoded[ids], labelWindow=labels[t:(t+w-1L)], hits=sum(b),
         summaries=c(sum(x), mean(x), var(decoded), sd(decoded), median(decoded),
                     mad(decoded,constant=1)))
}
cat(jsonlite::toJSON(list(version=as.character(packageVersion("S4Vectors")),
                          cases=lapply(c(2L, 3L, 7L, 12L, 18L, 32L, 47L, 64L), case)), digits=NA))
