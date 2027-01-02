source notes/verification/2027-01-01-inference-cold/paths.sh
for width in 4 32 128; do
    for prefix in read whole alias same copy; do
        files+=("$P/inputs/$prefix$width.yu")
    done
done
[[ ${#files[@]} == 58 ]]
