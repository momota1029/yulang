let x = Array.init 200000 (fun i ->
    0.25 *. float_of_int ((7919 * i) mod 16381) -. 1024.0)

let sample () =
  let start = Unix.gettimeofday () in
  let p = Array.make (Array.length x) 0.0 in
  let n = ref 0 in
  for i = 0 to Array.length x - 1 do
    let v = x.(i) in
    if v > 750.0 then (p.(!n) <- v; incr n)
  done;
  let elapsed = Unix.gettimeofday () -. start in
  assert (!n = 113350 && p.(0) = 955.75 && p.(1) = 2935.5 && p.(2) = 820.0);
  assert (p.(!n / 2) = 1400.5 && p.(!n - 1) = 1845.25);
  Printf.printf "%.0f\n%!" (1e9 *. elapsed)

let () =
  print_endline "ready";
  try while true do ignore (read_line ()); sample () done with End_of_file -> ()
