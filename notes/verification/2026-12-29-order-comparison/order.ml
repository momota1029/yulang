let n = 65536
let read path parse =
  let f = open_in path in
  let v = Array.init n (fun _ -> parse (input_line f)) in
  close_in f;
  v
let x = read Sys.argv.(1) float_of_string
let expected = read Sys.argv.(2) int_of_string
let by_value a b = Float.compare x.(a) x.(b)
let sample () =
  let start = Unix.gettimeofday () in
  let ids = Array.init n Fun.id in
  Array.stable_sort by_value ids;
  let elapsed = Unix.gettimeofday () -. start in
  assert (ids = expected);
  Printf.printf "%.0f\n%!" (elapsed *. 1e9)

let () =
  print_endline "ready";
  try while true do ignore (read_line ()); sample () done with End_of_file -> ()
