let dot () =
  let v = Array.init 200000 (fun i -> float_of_int (i - 100000) *. 0.25) in
  let s = ref 0. in
  for i = 0 to Array.length v - 1 do
    s := !s +. v.(i) *. v.(i)
  done;
  !s

let rows n =
  Array.init n (fun i ->
    Array.init n (fun j -> if i = j then 4. else float_of_int (i-j) /. 256.))

let product () =
  let n = 256 in
  let a = rows n in
  let b = Array.init n (fun i -> Array.init n (fun j ->
    float_of_int (if i+j < n then i+2*j-n else i-j) /. 128.)) in
  let u = Array.make n 1. in
  let c = Array.make_matrix n n 0. in
  for i = 0 to n-1 do
    let row = c.(i) in
    for k = 0 to n-1 do
      let x = a.(i).(k) and y = b.(k) in
      for j = 0 to n-1 do row.(j) <- row.(j) +. x *. y.(j) done
    done
  done;
  let total = ref 0. in
  for i = 0 to n-1 do
    let s = ref 0. in
    for j = 0 to n-1 do s := !s +. c.(i).(j) *. u.(j) done;
    total := !total +. !s *. u.(i)
  done;
  !total

let gram () =
  let n = 96 in
  let a = rows n and g = Array.make_matrix n n 0. in
  for i = 0 to n-1 do
    for j = 0 to n-1 do
      let s = ref 0. and x = a.(i) and y = a.(j) in
      for k = 0 to n-1 do s := !s +. x.(k) *. y.(k) done;
      g.(i).(j) <- !s
    done
  done;
  g.(0).(0) +. g.(7).(24) +. g.(95).(95)

let rec fib n = if n < 2 then n else fib (n-1) + fib (n-2)
let rec division n acc =
  if n = 0 then acc else division (n-1) (acc + n / (-7) + (-n) mod 13)

let cases = [|dot; product; gram; (fun () -> float_of_int (fib 24));
              (fun () -> float_of_int (division 60000 0))|]

let () =
  print_endline "ready";
  try while true do
    Scanf.sscanf (read_line ()) "%d %d" (fun index count ->
      let s = ref 0. in
      for _ = 1 to count do s := !s +. cases.(index) () done;
      Printf.printf "%.17g\n%!" !s)
  done with End_of_file -> ()
