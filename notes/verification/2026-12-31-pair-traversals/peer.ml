(* OCaml 4.14 on a 64-bit host. Build a fresh list inside every run. *)
let rows () = List.init 4096 (fun i -> ((i * 233) mod 1021, i + 1))
let add s (k, v) = s + k + v
let product s (k, v) = s + k * v

(* Removing the last item of a linked list copies the retained spine. *)
let trim items =
  let rec init = function
    | [] | [_] -> []
    | x :: xs -> x :: init xs
  in
  match items with [] -> [] | _ :: xs -> init xs

let scalar_case = function
  | "scan" -> List.fold_left add 0
  | "dot" -> List.fold_left product 0
  | "captured" -> (fun xs ->
      let weighted scale =
        List.fold_left (fun s (k, v) -> s + scale * k + v) 0 xs
      in
      weighted 7)
  | "repeat" -> (fun xs ->
      let first = List.fold_left add 0 xs in
      let second = List.fold_left product first xs in
      List.fold_left add second xs)
  | "remap" -> (fun xs ->
      let ys = List.map (fun (k, v) -> (3 * v - k, k + v)) xs in
      List.fold_left (fun s (a, b) -> s + a * 5 + b) 0 ys)
  | "scalar" -> (fun xs ->
      let ys = List.map (fun (k, v) -> 3 * k + v) xs in
      List.fold_left ( + ) 0 ys)
  | "swap" -> (fun xs ->
      let ys = List.map (fun (k, v) -> (v, k)) xs in
      List.fold_left (fun s (a, b) -> s + a * 7 + b) 0 ys)
  | "divide" -> List.fold_left (fun s (k, v) -> (s + 7 * k + v) / 3) 0
  | "negative" -> List.fold_left (fun s (k, v) -> s - k * v) (-13)
  | "slice" -> (fun xs ->
      let window = trim (trim xs) in
      List.fold_left (fun s (k, v) -> s + k * 3 + v) 0 window)
  | "branch" ->
      List.fold_left (fun s (k, v) -> if k < v then s + v - k else s + k - v) 0
  | name -> invalid_arg name

let carry = List.fold_left (fun (a, b) (k, v) -> (b + k, a + v)) (1, 2)

(* --check keeps the protocol but never consults the clock. *)
let now =
  match Sys.argv with
  | [|_|] -> Unix.gettimeofday
  | [|_; "--check"|] -> (fun () -> 0.)
  | _ -> invalid_arg "expected no arguments or --check"

let serve consume show =
  print_endline "ready";
  let rec loop () =
    match read_line () with
    | "run" ->
        let start = now () in
        let answer = Sys.opaque_identity (consume (rows ())) in
        let stop = now () in
        Printf.printf "%.0f\t%s\n%!" ((stop -. start) *. 1e9) (show answer);
        loop ()
    | "end" -> ()
    | command -> invalid_arg command
  in
  loop ()

let () =
  try
    while true do
      match read_line () with
      | "carry" -> serve carry (fun (a, b) -> Printf.sprintf "(%d, %d)" a b)
      | name -> serve (scalar_case name) string_of_int
    done
  with End_of_file -> ()
