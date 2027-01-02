# Use base R only. Preserve the shape of matrices as lists of rows.
options(warn = 2)
numbers <- function(x) paste0("[", paste(sprintf("%.17g", x), collapse = ", "), "]")
emit <- function(name, value) {
  stopifnot(is.numeric(value), all(is.finite(value)))
  text <- if (is.matrix(value)) {
    paste0("[", paste(apply(value, 1, numbers), collapse = ", "), "]")
  } else if (length(value) == 1L) {
    sprintf("%.17g", value)
  } else numbers(value)
  cat(name, "\t", text, "\n", sep = "")
}

# 要約統計と点推定
emit("summaries/location", { x <- c(3, 4, 4, 5, 34); c(mean(x), median(x)) })
emit("summaries/sample_variance", { x <- c(2, 5, 4, 9); c(mean((x - mean(x))^2), var(x)) })
emit("summaries/center", { x <- c(10, 11, 6, 9); x - mean(x) })
emit("summaries/standardize", as.numeric(scale(c(152, 160, 166, 174))))
emit("summaries/weighted", weighted.mean(c(60, 75, 80), c(12, 24, 18)))
emit("summaries/trimmed", mean(c(1, 4, 5, 8, 80), trim = 0.2))
emit("summaries/geometric", prod(c(1.1, 0.95, 1.2))^(1/3) - 1)
emit("summaries/harmonic", 1 / mean(1 / c(40, 60)))
emit("summaries/rms", sqrt(mean(c(-2, 3, 0, -4)^2)))
emit("summaries/standard_error", { x <- c(21, 24, 20, 22, 23, 25); sd(x) / sqrt(length(x)) })

# 順位と分位点
emit("ordering/stable", order(c(9, 3, 3, 8)) - 1)
emit("ordering/sort", head(sort(c(9, 3, 5, 3, 8)), 3))
emit("ordering/rank", rank(c(10, 40, 10, 20)))
emit("ordering/quartiles", quantile(c(3, 8, 12, 17, 25, 36), c(.25, .5, .75), type = 7))
emit("ordering/iqr", IQR(c(5, 6, 9, 13, 14, 22)))
emit("ordering/mad", mad(c(1, 2, 4, 5, 100), constant = 1))
emit("ordering/empirical_cdf", ecdf(c(2, 2, 3, 7))(c(1, 2, 5, 7)))
emit("ordering/modes", { counts <- table(c(3, 1, 1, 2, 3)); as.numeric(names(counts)[counts == max(counts)]) })
emit("ordering/spearman", cor(c(1, 1, 2, 3, 4), c(3, 5, 2, 4, 1), method = "spearman"))
emit("ordering/kendall", cor(c(4, 2, 3, 1), c(3, 1, 4, 2), method = "kendall"))

# 時系列と移動窓
emit("series/diff", diff(c(4, 7, 6, 11)))
emit("series/lag", diff(c(4, 7, 6, 11, 13), lag = 2))
emit("series/growth", { x <- c(80, 100, 90, 99); diff(x) / head(x, -1) })
emit("series/balance", cumsum(c(120, -10, -30, 5)))
emit("series/compound", cumprod(c(1.2, .9, 1.1)))
emit("series/record_low", cummin(c(7, 6, 9, 2, 4)))
emit("series/record_high", cummax(c(7, 6, 9, 2, 14)))
emit("series/moving_total", rowSums(embed(c(2, 0, 4, 7, 1), 3)))
emit("series/moving_mean", rowMeans(embed(c(2, 7, 3, 6, 8), 3)))
emit("series/moving_median", apply(embed(c(2, 7, 99, 6, 8), 3), 1, median))

# 行列計算
emit("matrix/dot", sum(c(2, -1, 3) * c(4, 2, 1)))
a <- rbind(c(1, 2, 3), c(4, 0, 1))
emit("matrix/linear_map", as.vector(a %*% c(1, 0, 2)))
emit("matrix/product", a %*% rbind(c(1, 1), c(0, 1), c(1, 0)))
emit("matrix/column_gram", crossprod(a))
emit("matrix/row_gram", tcrossprod(a))
s <- rbind(c(4, 2), c(2, 5))
emit("matrix/cholesky", t(chol(s)))
emit("matrix/solve", solve(s, c(6, 7)))
emit("matrix/inverse", solve(s))
emit("matrix/logdet", log(det(s)))
emit("matrix/reuse", rbind(solve(s, c(1, 0)), solve(s, c(0, 1))))

# 回帰、相関、予測誤差
x <- 1:5
y <- c(2, 5, 5, 8, 11)
fit <- lm(y ~ x)
emit("estimation/covariance", cov(x, y))
emit("estimation/correlation", cor(x, y))
emit("estimation/slope", coef(fit))
emit("estimation/robust", { z <- c(3, 5, 7, 9, 50); median(combn(1:5, 2, function(i) diff(z[i]) / diff(i))) })
emit("estimation/fitted", fitted(fit))
emit("estimation/predict", predict(fit, data.frame(x = c(2.5, 6))))
emit("estimation/residuals", resid(fit))
emit("estimation/rmse", sqrt(mean(resid(fit)^2)))
emit("estimation/r_squared", summary(fit)$r.squared)
emit("estimation/weighted_fit", coef(lm(y ~ x, weights = c(2, 1, 2, 3, 1))))

# 区間推定と検定
emit("inference/mean_ci", t.test(c(9, 11, 15, 12, 17))$conf.int)
emit("inference/one_sample", t.test(c(9, 11, 15, 12, 17), mu = 10)$p.value)
emit("inference/paired", { z <- t.test(c(4, 9, 6, 11), c(3, 7, 6, 8), paired = TRUE); c(z$estimate, z$p.value) })
emit("inference/welch", { z <- t.test(c(2, 4, 7, 5), c(4, 11, 3, 8, 12)); c(z$statistic, z$p.value) })
emit("inference/correlation_test", cor.test(x, y)$p.value)
emit("inference/binomial", { z <- binom.test(14, 20); c(z$estimate, z$p.value) })
emit("inference/exact_ci", binom.test(14, 20)$conf.int)
emit("inference/wilson", prop.test(14, 20, correct = FALSE)$conf.int)
emit("inference/holm", p.adjust(c(.02, .001, .04, .7), method = "holm"))
emit("inference/bh", p.adjust(c(.02, .001, .04, .7), method = "BH"))

# 表の行選択と欠測値
emit("tables/permute", c(12, 5, 9, 18)[c(4, 2, 3, 1)])
emit("tables/positive", { x <- c(-2, 3, 0, 8, -1); x[x > 0] })
emit("tables/sort_column", (11:14)[order(c(7, 2, 2, 5))])
emit("tables/resample", mean(c(4, 11, 9)[c(2, 3, 2, 1)]))
emit("tables/exclude", { x <- c(19,20,22,29,30,31); x[x >= 20 & x < 30] })
emit("tables/complete", { x <- c(20, NA, 21, 19); x[!is.na(x)] })
emit("tables/impute", { x <- c(4,NA,8,9); x[is.na(x)] <- mean(x,na.rm=TRUE); x })
emit("tables/group_totals", as.vector(tapply(c(4,2,5,6,7), c(1,2,1,2,2), sum)))
emit("tables/top", c(12,23,34,45)[head(order(c(34,12,41,22), decreasing=TRUE), 2)])
emit("tables/correct", c(19, 25, 21, 22) + 2)
