# Centered fits and a fixed permutation matrix for a common test in both languages.
suppressPackageStartupMessages(library(vegan))
set.seed(417L)
case <- function(n, d, noise) {
    x <- matrix(rnorm(n*d), n)
    extra <- matrix(rnorm(3*d), 3)
    axes <- qr.Q(qr(matrix(rnorm(d*d), d)))
    y <- sweep((x %*% axes)*1.7 + matrix(rnorm(n*d, sd=noise), n), 2, seq_len(d), "+")
    fit <- procrustes(y, x)
    rigid <- procrustes(y, x, scale=FALSE)
    orders <- t(replicate(19, sample.int(n)))
    test <- protest(y, x, permutations=orders)
    list(x=x, target=y, extra=extra, orders=orders-1L,
         coordinates=unname(fitted(fit)), scale=fit$scale, rmse=sqrt(fit$ss/n),
         predicted=unname(predict(fit, newdata=extra)), rotation=unname(fit$rotation),
         residuals=unname(residuals(fit)), rigid=unname(fitted(rigid)),
         correlation=test$t0, permutations=unname(test$t), p=test$signif)
}
cases <- list(case(9L, 2L, .06), case(12L, 3L, .4), case(19L, 5L, .7),
              case(7L, 2L, 3), case(8L, 4L, 9))
cat(jsonlite::toJSON(list(vegan=as.character(packageVersion("vegan")),cases=cases),
                     digits=NA,matrix="rowmajor"))
