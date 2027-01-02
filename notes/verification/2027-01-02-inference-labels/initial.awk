$1 == "case" { pass = $2 }
$1 == "audit" {
    gate[pass] += $15
    build[pass] += $16
    save[pass] += $17
    if ($9 == "ready") {
        n[pass]++
        if ($10 == "match") hit[pass]++
        if ($8 == "visibility") views[pass]++
    }
}
END {
    print "pass,predictions,matches,visibility,gate_ns,build_ns,save_ns"
    for (i = 1; i < 3; i++)
        printf "%d,%d,%d,%d,%d,%d,%d\n", i,n[i],hit[i],views[i],gate[i],build[i],save[i]
}
