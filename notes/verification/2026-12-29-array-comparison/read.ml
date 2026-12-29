let n = 200000
let x = Array.init (n + 3) (fun i -> 0.25 *. float_of_int (i mod 1021) -. 112.0)
let ids = Array.init n (fun i -> 131071 * i mod n)
let positions = [|0; 1; 1020; n/2; n-1|]
let expected = Array.init 5 (fun i -> float_of_string Sys.argv.(i+2))
let op = int_of_string Sys.argv.(1)

let sample () =
  let start = Unix.gettimeofday () in
  let out = Array.make n 0.0 in
  (match op with
   | 0 -> for i = 0 to n-1 do out.(i) <- x.(i+1) -. x.(i) done
   | 1 -> for i = 0 to n-1 do out.(i) <- x.(i) -. x.(n-1-i) done
   | 2 -> for i = 0 to n-1 do out.(i) <- x.(ids.(i)) done
   | _ -> assert false);
  let elapsed = Unix.gettimeofday () -. start in
  Array.iteri (fun i pos -> assert (out.(pos) = expected.(i))) positions;
  Printf.printf "%.0f\n%!" (elapsed *. 1e9)

let () =
  print_endline "ready";
  try while true do ignore (read_line ()); sample () done with End_of_file -> ()
