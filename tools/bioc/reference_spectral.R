# Compare the full signed spectrum. Axes are not unique on repeated roots.
set.seed(441L)
table <- function(x) {
    stopifnot(isSymmetric(x))
    list(x=x,values=eigen(x,symmetric=TRUE,only.values=TRUE)$values)
}
frame <- function(n) {
    a <- matrix(rnorm(n*n),ncol=n)
    table((a+t(a))/2)
}
rank.deficient <- function(n,k) {
    a <- matrix(rnorm(n*k), ncol=k)
    table(tcrossprod(a))
}
cases <- c(list(table(matrix(-3.5)),table(matrix(0,4,4)),table(diag(c(1,1,2,2,-1,-1))),
                table(matrix(1,5,5)),table(matrix(c(0,1,1,0),2,2))),
           lapply(c(2,3,6,11,17,24),frame),
           list(rank.deficient(9,2), rank.deficient(14,5)))
cat(jsonlite::toJSON(cases,digits=NA))
