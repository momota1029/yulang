# Typed survey columns. Keep the unobserved level between "M" and "XL".
suppressPackageStartupMessages(library(cluster))
set.seed(842)
compare <- function(n) {
    masked <- function(x) {
        x[sample.int(n, n %/% 4L)] <- NA
        x
    }
    values <- list(
        x=masked(rnorm(n)),
        id=masked(sample(-4:5, n, TRUE)),
        group=masked(sample(c("", "K", "Z", "red"), n, TRUE)),
        flag=masked(sample(c(TRUE,FALSE), n, TRUE)),
        sym=masked(rep(c(0L,1L), length.out=n)),
        order=masked(sample(c("S","M","XL"), n, TRUE)),
        rank=masked(sample(c(4,8,30,90), n, TRUE)),
        amount=masked(exp(rnorm(n))),
        constant=rep(7,n)
    )
    frame <- data.frame(values)
    frame$group <- factor(values$group)
    frame$order <- ordered(values$order, levels=c("S","M","L","XL"))
    weights <- sample(1:7,ncol(frame),TRUE)
    types <- list(symm="sym",ordratio="rank",logratio="amount")
    distance <- function(x, ...) {
        d <- suppressWarnings(daisy(x, metric="gower", ...))
        ifelse(is.na(d), -1, as.numeric(d))
    }
    base <- distance(frame[1:4])
    full <- distance(frame, type=types, weights=weights)
    binary <- distance(frame["flag"])
    ordinal <- distance(frame["order"])
    score <- distance(frame["rank"],type=list(ordratio="rank"))
    amount <- distance(frame["amount"],type=list(logratio="amount"))
    list(values=values,weights=weights,
         outputs=list(base,full,binary,ordinal,score,amount))
}
cases <- lapply(c(8L,12L,19L,25L,32L), compare)
cat(jsonlite::toJSON(list(cluster=as.character(packageVersion("cluster")),cases=cases),
                     digits=NA,na="null"))
