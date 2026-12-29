# Counts of trips by mode at 18 fictional locations. Complete the
# likelihood at the fitted parameters to avoid comparing an old E step.
suppressPackageStartupMessages(library(DirichletMultinomial))
x <- matrix(c(32,5,3, 19,7,1, 26,2,5, 20,7,8, 36,4,6, 17,2,4,
              6,32,3, 3,19,8, 5,26,2, 8,23,3, 2,33,6, 4,17,2,
              5,5,27, 1,2,19, 1,8,21, 9,7,30, 3,6,25, 4,3,16), byrow=TRUE,ncol=3L)
colnames(x) <- c("walk","bus","train")
totals <- rowSums(x)
terms <- lgamma(totals+1)-rowSums(lgamma(x+1))
one <- function(k) {
    fit <- dmn(x, k, seed=39L)
    a <- t(fitted(fit))
    w <- mixturewt(fit)$pi
    parts <- sapply(seq_len(k), function(i) {
        terms + rowSums(lgamma(sweep(x,2L,a[i,],"+"))) - sum(lgamma(a[i,])) +
            lgamma(sum(a[i,])) - lgamma(totals+sum(a[i,])) + log(w[i])
    })
    mass <- rowSums(exp(parts))
    posterior <- exp(parts)/mass
    gof <- goodnessOfFit(fit)
    list(weights=w, alpha=unname(a), posterior=posterior, log_prob=log(mass),
         labels=max.col(posterior,ties.method="first")-1L,
         criteria=unname(gof[c("NLE","AIC","BIC")]), laplace=unname(gof["Laplace"]))
}
cat(jsonlite::toJSON(list(package=as.character(packageVersion("DirichletMultinomial")),
                          x=unname(x),cases=lapply(1:3,one)), digits=NA))
