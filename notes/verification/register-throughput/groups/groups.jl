function grouped(path, out)
    counts = zeros(Int64, 1000)
    sums = zeros(Int64, 1000)
    count = total = Int64(0)
    for line in eachline(path)
        isempty(line) && continue
        comma = findfirst(==(','), line)
        key = parse(Int, SubString(line, 1, comma - 1))
        value = parse(Int64, SubString(line, comma + 1))
        0 <= key < 1000 || error("key out of range")
        value < 5000 && continue
        counts[key + 1] += 1
        sums[key + 1] += value
        count += 1
        total += value
    end
    for i in eachindex(counts)
        counts[i] > 0 && println(out, (i - 1, counts[i], sums[i]))
    end
    println(out, (count, total))
end

# POSIX clock() reports process CPU time in millionths of a second.
cpu_ns() = ccall(:clock, Clong, ()) * 1000

function resident(path, expected, check)
    wanted = read(expected)
    for sample in 0:(check ? 0 : 3)
        if !check
            wall, cpu = time_ns(), cpu_ns()
        end
        out = IOBuffer()
        grouped(path, out)
        actual = take!(out)
        if !check
            cpu, wall = cpu_ns() - cpu, time_ns() - wall
        end
        actual == wanted || error("Julia output mismatch in sample $sample")
        if check
            println("""{"name":"julia","sample":0,"checked":true}""")
        else
            println("""{"name":"julia","sample":$sample,"wall_ns":$wall,"cpu_ns":$cpu}""")
        end
    end
end

if length(ARGS) == 1
    grouped(only(ARGS), stdout)
else
    check = length(ARGS) == 4 && ARGS[4] == "--check"
    @assert ARGS[2] == "--resident" && (length(ARGS) == 3 || check)
    resident(ARGS[1], ARGS[3], check)
end
