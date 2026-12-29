compute <- function() {
    i <- 0:1535
    items <- list(position=list(i,i+1L),key=i+1L,name=rep("a",length(i)),
                  more=list(i,i+2L,i,i+3L),tail=list(i,i+4L,i,i+5L))
    total <- 0L
    for (turn in 1:32)
        total <- total + sum(items$key)
    total
}
for (trial in 0:15) {
    start <- Sys.time()
    value <- compute()
    ns <- as.numeric(difftime(Sys.time(),start,units="secs"))*1e9
    cat(sprintf("%d\t%.0f\t%d\n",trial,ns,value))
}
