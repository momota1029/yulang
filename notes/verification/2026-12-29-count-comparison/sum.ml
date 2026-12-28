let n = 200000
let x = Array.init n (fun i -> 0.25 *. float_of_int (i mod 1021) -. 112.0)
let op = int_of_string Sys.argv.(1)
let expected = float_of_string Sys.argv.(2)

let sample () =
  let start = Unix.gettimeofday () in
  let result = match op with
    | 0 ->
        let count = ref 0 in
        for i = 0 to n-1 do if x.(i) > 0.0 then incr count done;
        float_of_int !count
    | 1 ->
        let count = ref 17 in
        for i = 0 to n-1 do if x.(i) > 0.0 then count := !count + i done;
        float_of_int !count
    | 2 ->
        let total = ref 17.0 in
        for i = 0 to n-1 do if x.(i) > 0.0 then total := !total +. x.(i) done;
        !total
    | _ -> assert false
  in
  let elapsed = Unix.gettimeofday () -. start in
  assert (result = expected);
  Printf.printf "%.0f\n%!" (elapsed *. 1e9)

let () =
  print_endline "ready";
  try while true do ignore (read_line ()); sample () done with End_of_file -> ()
