let pair (a,b) = Printf.sprintf "(%d, %d)" a b
let setup () = M.cardinal (create ())

(* In an alternating session the driver verifies each formatted answer. *)
let serve f show =
  print_endline "ready";
  try while read_line () = "run" do
    let a = Unix.gettimeofday () in
    let value = Sys.opaque_identity (f ()) in
    let b = Unix.gettimeofday () in
    Printf.printf "%.0f\t%s\n%!" ((b -. a) *. 1e9) (show value)
  done with End_of_file -> ()

let () =
    try while true do
      match read_line () with
      | "setup" -> serve setup string_of_int
      | "probe" -> serve probe pair
      | name -> failwith name
    done with End_of_file -> ()
