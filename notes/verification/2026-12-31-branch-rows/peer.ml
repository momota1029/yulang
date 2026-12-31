(* OCaml 4.14. Traversals comes from the previous peer.ml, without its
   request loop. Allocate the input and render the answer on every run. *)
open Traversals

let program = function
  | "carry" -> (fun () ->
      let a, b = carry (rows ()) in
      Printf.sprintf "(%d, %d)\n" a b)
  | name ->
      let consume = scalar_case name in
      fun () -> string_of_int (consume (rows ())) ^ "\n"

let respond mode name =
  let execute = program name in
  match mode with
  | "run" ->
      Gc.full_major ();
      let cpu = Sys.time () in
      let wall = Unix.gettimeofday () in
      let answer = Sys.opaque_identity (execute ()) in
      let elapsed = Unix.gettimeofday () -. wall in
      let used = Sys.time () -. cpu in
      Printf.printf "%.0f\t%.0f\t%s%!" (elapsed *. 1e9) (used *. 1e9) answer
  | "check" -> Printf.printf "0\t0\t%s%!" (execute ())
  | _ -> invalid_arg mode

let () =
  try
    while true do
      match String.split_on_char '\t' (read_line ()) with
      | [mode; name] -> respond mode name
      | _ -> invalid_arg "expected mode and case name"
    done
  with End_of_file -> ()
