BEGIN {
    OFS = ","
    print "format", "variant", "storage", "private", "bodies", "instructions", "capacity", "buffers", "table_bytes"
}
/^inventory / {
    for (i = 2; i <= 8; i++) values[i] = $i
}
/^standard print / {
    key = $3 "-" $4
    if (length(values) != 7) exit 1
    if (values[2] == "owned") {
        counts[key] = values[4] "," values[5]
        if (values[7] != values[4]) exit 1
    } else if (values[2] != "packed" || counts[key] != values[4] "," values[5] || values[7] != 1) exit 1
    print $3, $4, values[2], values[3], values[4], values[5], values[6], values[7], values[8]
    delete values
    n++
}
END { if (n != 12 || length(counts) != 6) exit 1 }
