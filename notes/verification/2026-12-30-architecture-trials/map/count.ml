module M = Map.Make(String)

let solve text =
  let words = String.split_on_char ' ' text in
  let incr = function None -> Some 1 | Some n -> Some (n + 1) in
  let m = List.fold_left (fun t k -> M.update k incr t) M.empty words in
  M.fold (fun k n h -> h + String.length k * n * n) m 0

let () =
  let text = In_channel.with_open_bin Sys.argv.(1) In_channel.input_all in
  for _ = 1 to 6 do
    let a = Unix.gettimeofday () in
    let v = solve text in
    let b = Unix.gettimeofday () in
    Printf.printf "%d %.0f\n" v ((b -. a) *. 1e9)
  done
