# Read exact hexadecimal binary64 inputs. Compare R's own mathematical functions.
args <- commandArgs(trailingOnly=TRUE)
rows <- read.table(args[1], sep="\t", colClasses="character", quote="", comment.char="")
evaluate <- function(name, a, b) {
    x <- as.numeric(a)
    y <- as.numeric(b)
    switch(name,
        pi=pi,
        sqrt=sqrt(x), root=sqrt(x), pow=x^y,
        exp=exp(x), exponential=exp(x), ln=log(x),
        sin=sin(x), cos=cos(x), tan=tan(x), atan2=atan2(x,y),
        abs=abs(x), floor=floor(x), ceil=ceiling(x), round=round(x),
        sigmoid=plogis(x), expm1=expm1(x), log1p=log1p(x),
        stop(name))
}
values <- suppressWarnings(mapply(evaluate, rows[[1]], rows[[2]], rows[[3]]))
writeLines(sprintf("%a",values))
