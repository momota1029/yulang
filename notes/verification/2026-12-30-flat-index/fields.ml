type row = {position:int*int; key:int; name:string;
            more:int*int*int*int; tail:int*int*int*int}
let sum () =
  let items = Array.init 1536 (fun i ->
    {position=(i,i+1);key=i+1;name="a";more=(i,i+2,i,i+3);tail=(i,i+4,i,i+5)}) in
  let total = ref 0 in
  for _i = 0 to 31 do
    for i = 0 to Array.length items-1 do
      total := !total + items.(i).key
    done
  done;
  !total
let () =
  for trial=0 to 15 do
    let t = Unix.gettimeofday () in
    let v = Sys.opaque_identity (sum ()) in
    let dt = Unix.gettimeofday () -. t in
    Printf.printf "%d\t%.0f\t%d\n" trial (dt *. 1e9) v
  done
