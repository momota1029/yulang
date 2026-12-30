# Solve the two exact similarity problems independently, in centered coordinates.
# Subtract an anchor first so the 1e16 grid never needs a half-step midpoint.
fit <- function(x, y, rows) {
    cx <- sweep(x, 2, x[1, ])
    cx <- sweep(cx, 2, colMeans(cx[rows, ]))
    cy <- sweep(y, 2, colMeans(y[rows, ]))
    a <- cx[rows, ]
    b <- cy[rows, ]
    s <- svd(crossprod(a, b))
    rot <- s$u %*% t(s$v)
    corr <- sum(s$d)/sqrt(sum(a*a)*sum(b*b))
    scale <- sum(s$d)/sum(a*a)
    pred <- sweep((cx %*% rot)*scale, 2, colMeans(y[rows, ]), "+")
    rmse <- sqrt(sum((pred[rows, ]-y[rows, ])^2)/length(rows))
    list(coordinates=pred, scale=scale, rmse=rmse, corr=corr, disparity=1-corr^2)
}
x <- rbind(c(0,0), c(1,0), c(0,1), c(1,1), c(2,2))
y <- rbind(c(10,18), c(10,20), c(12,18), c(12,20), c(19,22))
p <- fit(x,y,c(4,1,2,3))
u <- rbind(c(1e16,0),c(1e16+2,0),c(1e16,2),c(1e16+2,2))
g <- fit(u,x[1:4, ],1:4)
values <- c(p$scale, p$corr, p$disparity, p$rmse, g$scale, g$rmse, as.vector(t(g$coordinates)))
writeLines(sprintf("%.17g",values))
