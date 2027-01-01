let rec walk n a b =
  if n = 0 then b else walk (n - 1) (a + n) (b + a)

let run n =
  let s = ref 0 in
  for i = 0 to 255 do
    s := !s + walk n i 5
  done;
  !s

let measure n =
  for k = -16 to 30 do
    let start = Unix.gettimeofday () in
    let result = run n in
    let elapsed = Unix.gettimeofday () -. start in
    Printf.printf "%d %d %.0f %d\n" n k (elapsed *. 1e9) result
  done

let () = measure 64; measure 4096
