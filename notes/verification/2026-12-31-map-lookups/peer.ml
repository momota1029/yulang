(* Include list construction, persistent map construction and all queries. *)
module M = Map.Make(Int)

let create () =
  let entries = List.init 1021 (fun i -> ((i*233) mod 1021, i+1)) in
  List.fold_left (fun m (k, v) -> M.add k v m) M.empty entries

let rec fold i f v =
  if i >= 16384 then v else fold (i+1) f (f v i)

let probe () =
  let m = create () in
  fold 0 (fun ((hits, total) as acc) i ->
    match M.find_opt ((i*421) mod 1531) m with
    | None -> acc
    | Some x -> hits+1, total+x) (0, 0)

let measure name f show =
  let answer = String.trim (In_channel.with_open_bin (name^".out") In_channel.input_all) in
  for i = 0 to 111 do
    let a = Unix.gettimeofday () in
    let value = Sys.opaque_identity (f ()) in
    let b = Unix.gettimeofday () in
    if show value <> answer || b <= a then failwith name;
    Printf.printf "%s,%s,%d,%.0f\n" name Sys.argv.(1) i ((b -. a) *. 1e9)
  done

let () =
  measure "setup" (fun () -> M.cardinal (create ())) string_of_int;
  measure "probe" probe (fun (a,b) -> Printf.sprintf "(%d, %d)" a b)
