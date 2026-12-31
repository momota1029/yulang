(* Native OCaml, no mutation of an earlier tree or map. *)
type tree = Leaf | Node of tree * int * tree

let rec insert t k = match t with
  | Leaf -> Node (Leaf, k, Leaf)
  | Node (l, x, r) ->
    if k < x then Node (insert l k, x, r)
    else if x < k then Node (l, x, insert r k)
    else t

let rec walk t h = match t with
  | Leaf -> h
  | Node (l, x, r) -> walk r ((walk l h * 31 + x) mod 1000003)

let rec fold i limit f v =
  if i >= limit then v else fold (i+1) limit f (f v i)

let bst () =
  let t = fold 0 2000 (fun t i -> insert t ((i*7919) mod 10007)) Leaf in
  walk t 7

module M = Map.Make(Int)

let digest m = M.fold (fun k v h -> (h*31 + k*3 + v) mod 1000003) m 0

let create () =
  let entries = List.init 1021 (fun i -> ((i*233) mod 1021, i+1)) in
  List.fold_left (fun m (k, v) -> M.add k v m) M.empty entries

let build () =
  let m = create () in
  M.cardinal m, digest m

let replace () =
  let m = create () in
  let n = fold 0 2048 (fun m i -> M.add ((i*307) mod 1021) (i+7) m) m in
  digest m, digest n

let remove () =
  let m = create () in
  let n = fold 0 511 (fun m i -> M.remove ((i*317) mod 1021) m) m in
  digest m, M.cardinal n, digest n

let probe () =
  let m = create () in
  fold 0 16384 (fun ((hits, total) as acc) i ->
    match M.find_opt ((i*421) mod 1531) m with
    | None -> acc
    | Some x -> hits+1, total+x) (0, 0)

module Words = Map.Make(String)

let words text () =
  let incr = function None -> Some 1 | Some n -> Some (n+1) in
  let counts = List.fold_left (fun t k -> Words.update k incr t)
      Words.empty (String.split_on_char ' ' text) in
  Words.fold (fun k c h -> h + String.length k * c * c) counts 0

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
  let pair (a,b) = Printf.sprintf "(%d, %d)" a b in
  measure "bst" bst string_of_int;
  measure "create" build pair;
  measure "replace" replace pair;
  measure "remove" remove (fun (a,b,c) -> Printf.sprintf "(%d, %d, %d)" a b c);
  measure "probe" probe pair;
  List.iter (fun n ->
    let name = "words" ^ string_of_int n in
    let text = In_channel.with_open_bin (name^".txt") In_channel.input_all in
    measure name (words text) string_of_int) [1;12;257;4096]
