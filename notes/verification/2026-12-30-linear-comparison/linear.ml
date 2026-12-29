let rec next n a b = if n = 0 then a else next (n-1) b (a+b)
let value n = next n 0 1
let xs = Array.init 4111 (fun i -> 3 + (i*i*313 + 17*i) mod 53)
let () =
  for p = 0 to 14 do
    let a = Unix.gettimeofday () in
    let total = ref 0 in
    for k = p to p+4095 do total := !total + value xs.(k) done;
    let b = Unix.gettimeofday () in
    Printf.printf "%d %.0f\n" !total ((b -. a) *. 1.e9)
  done
