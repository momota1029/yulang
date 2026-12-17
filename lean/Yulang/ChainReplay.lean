import Yulang.RustArguments

/-!
# End-to-end replay of an instantiated path

Read rows from the oldest active caller to the newest callee (newest
first in the snapshot). The only inputs are pre-collapse port graphs,
resolved pairs of port numbers and actual argument tags. No intermediate
flags are inputs. Distinct fresh ports are given separate names; the
reference and fast paths use the same renaming.

We reconstruct the entire input bundle as an ordered list. To evaluate
a target the oracle scans this list and uses finite bit closure on the
original graph. It does not use the packed stack or the mutable scatter.
-/
namespace Yulang.UnifiedInference.ChainReplay

open Fresh (Base)
open DispatchReplay (Snapshot)
open DispatchChain (Inputs Words Trace Call ValidTrace arity Parcel)
open DispatchTransport (Links)
open SccProjection.Packed (Word)
open PackedDispatch (pack decode lookup)
open AssociatedBounds (Query Source)

/-- Name an open producer by body position and port. The third
component is its upper bound, as checked by `DispatchReplay.Valid`. -/
abbrev Name := Nat × Nat × Base
def cap (x : Name) : Base := x.2.2

structure Frame where
  snap : Snapshot
  args : Inputs
  links : Links

def Frame.call (d : Nat) (f : Frame) : Call Name :=
  let q := f.snap.query 0
  let terms := fun j => match q.terms j with
    | .fixed l => Source.fixed l
    | .child x => Source.child (d, x, q.cap x)
  ⟨⟨q.graph,terms⟩,f.args,f.links⟩

def calls : List Frame → Trace Name
  | [] => []
  | f::fs => f.call fs.length :: calls fs

def size : List Frame → Nat
  | [] => 0
  | f::_ => f.snap.edges.size

theorem size_eq (fs : List Frame) : arity (calls fs) = size fs := by cases fs <;> rfl

def valid : List Frame → Bool
  | [] => true
  | f::fs =>
    valid fs && DispatchReplay.wellFormed f.snap &&
    f.args.all (fun a => decide (a.1 < f.snap.edges.size)) &&
    f.links.all (fun l => decide (l.1 < size fs ∧ l.2 < f.snap.edges.size))

theorem valid_iff (fs : List Frame) :
    valid fs ↔ ValidTrace (calls fs) ∧ ∀ f ∈ fs, DispatchReplay.Valid f.snap := by
  induction fs with
  | nil => simp [valid,calls,ValidTrace]
  | cons f fs ih =>
    simp only [valid,Bool.and_eq_true,ih,DispatchReplay.wellFormed_iff,List.all_eq_true,
      decide_eq_true_eq,List.forall_mem_cons,calls,ValidTrace,size_eq,DispatchTransport.Valid]
    exact ⟨fun ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ => ⟨⟨a,c.bounded,d,e⟩,c,b⟩,
      fun ⟨⟨a,_,d,e⟩,c,b⟩ => ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩⟩

theorem cache_eq (d : Nat) (f : Frame) :
    DispatchChain.prepare cap (f.call d).callee = PackedDispatch.build (f.snap.query 0) := by
  let q := f.snap.query 0
  let q' := DispatchChain.query cap (f.call d).callee
  have eq : (fun j => DispatchTransport.encode q'.cap (q'.terms j)) =
      fun j => DispatchTransport.encode q.cap (q.terms j) := by
    funext i b
    dsimp only [q',DispatchChain.query,Frame.call]
    cases (f.snap.query 0).terms i <;> rfl
  change PackedDispatch.build q' = PackedDispatch.build q
  simp only [PackedDispatch.build,eq]
  rfl

/-- Keep zeros in the input scan. The separately checked delivery list
must omit them, and must retain every nonzero occurrence in order. -/
def payload (f : Frame) (u : Words) : Parcel := f.links.map fun (j,i) => (i,u j)

def nonzero (xs : Parcel) : Parcel := xs.filter fun x => x.2 != 0

theorem nonzero_eq (links : Links) (u : Words) :
    nonzero (links.map fun (j,i) => (i,u j)) = DispatchChain.transmit links u := by
  unfold nonzero DispatchChain.transmit
  induction links with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨j,i⟩ := a
    rw [List.map_cons,List.filter_cons,List.filterMap_cons]
    by_cases h : u j = 0
    · simpa [h] using ih
    · simp only [ite_false, bne_iff_ne, ne_eq, h, not_false_eq_true, ite_true,ih]

theorem drop_eq (xs : Parcel) (i : Nat) :
    DispatchChain.atTarget i (nonzero xs) = DispatchChain.atTarget i xs := by
  unfold nonzero
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨j,w⟩ := a
    rw [List.filter_cons]
    by_cases h : w = 0
    · subst w
      simpa [DispatchChain.atTarget] using ih
    · simp only [bne_iff_ne, ne_eq, h, not_false_eq_true, ite_true,DispatchChain.atTarget,ih]

def argument (f : Frame) (u : Words) : DispatchTransport.Data :=
  let xs := DispatchChain.direct f.args ++ payload f u
  fun i => decode (DispatchChain.atTarget i xs)

def step (f : Frame) (u : Words) : Words :=
  let data := TransportReplay.replay (f.snap.query 0) (argument f u)
  fun i => pack (data i .float) (data i .rat)

def replay : List Frame → Words
  | [] => fun _ => 0
  | f::fs => step f (replay fs)

private theorem congr_filter {α β : Type} {f g : α → Option β} {xs : List α}
    (h : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filterMap_cons,List.filterMap_cons,h x List.mem_cons_self,
      ih (fun y p => h y (List.mem_cons_of_mem _ p))]

theorem step_eq (f : Frame) (d : Nat) (h : DispatchReplay.Valid f.snap)
    (u : Words) {i : Nat} (hi : i < f.snap.edges.size) :
    step f u i = DispatchChain.enter (DispatchChain.prepare cap (f.call d).callee)
      f.args f.links u i := by
  let q := f.snap.query 0
  have sz : (PackedDispatch.build q).after.size = f.snap.edges.size := by
    simp [PackedDispatch.build,SccProjection.Components.transpose,q,DispatchReplay.Snapshot.query]
  let out := DispatchChain.transmit f.links u
  let a := DispatchChain.receive q.graph.size (DispatchChain.direct f.args) out
  let data := fun j => decode (SccProjection.Packed.read a j)
  have agree : ∀ j, j < q.graph.size → data j = argument f u j := by
    intro j hj
    dsimp only [argument,data,a,out]
    rw [DispatchChain.receive_at hj,DispatchChain.at_append,←nonzero_eq,drop_eq]
    rfl
  have inputs : PackedDispatch.apply (PackedDispatch.build q) (argument f u) =
      PackedDispatch.apply (PackedDispatch.build q) data := by
    unfold PackedDispatch.apply PackedDispatch.propagate
    have ini : SccProjection.Packed.initial (PackedDispatch.build q).after
          (PackedDispatch.encode (argument f u)) =
        SccProjection.Packed.initial (PackedDispatch.build q).after (PackedDispatch.encode data) := by
      unfold SccProjection.Packed.initial
      congr 2
      apply congr_filter
      intro j mem
      rw [show PackedDispatch.encode data j = PackedDispatch.encode (argument f u) j by
            unfold PackedDispatch.encode
            rw [agree j (by rw [sz] at mem; exact List.mem_range.mp mem)]]
    simp only [SccProjection.Packed.solve,ini]
  dsimp only [step,DispatchChain.enter]
  rw [cache_eq,sz]
  change pack (TransportReplay.replay q (argument f u) i .float)
          (TransportReplay.replay q (argument f u) i .rat) =
      PackedDispatch.apply (PackedDispatch.build q) data i
  rw [←inputs, TransportReplay.replay_eq _ _ h.bounded hi (.inl rfl),
    TransportReplay.replay_eq _ _ h.bounded hi (.inr rfl),
    ←PackedDispatch.apply_eq h.bounded hi _ .float (.inl rfl),
    ←PackedDispatch.apply_eq h.bounded hi _ .rat (.inr rfl)]
  exact DispatchChain.Machine.repack _

/-- The actual list sent across one edge is determined by its input
ports, including the order and multiplicity of the wire entries. -/
theorem wire_eq {f : Frame} {fs : List Frame}
    (h : ValidTrace (calls (f::fs))) (u v : Words)
    (e : ∀ j, j < size fs → u j = v j) :
    DispatchChain.transmit f.links u = DispatchChain.transmit f.links v := by
  unfold DispatchChain.transmit
  apply congr_filter
  intro x mem
  obtain ⟨j,i⟩ := x
  have lt := (h.2.2.2 _ mem).1
  rw [size_eq] at lt
  dsimp only
  rw [e j lt]

theorem replay_eq {fs : List Frame} (ok : valid fs) :
    ∀ i, i < size fs → replay fs i = DispatchChain.run cap (calls fs) i := by
  induction fs with
  | nil => intro i hi; exact False.elim (Nat.not_lt_zero i hi)
  | cons f fs ih =>
    have h := (valid_iff _).mp ok
    have prior := ih ((valid_iff _).mpr ⟨h.1.1,fun x e => h.2 x (.tail _ e)⟩)
    intro i hi
    rw [replay, step_eq f fs.length (h.2 f List.mem_cons_self) _ hi,calls,DispatchChain.run]
    unfold DispatchChain.enter
    rw [wire_eq h.1 _ _ prior]
    rfl

/-- Record the delivered entries, the decisions at **all** ports, and
the four bits at all ports whenever an instance table was materialized.
Record bytes as natural numbers so out-of-range bits cannot be masked. -/
abbrev Bytes := List (Nat × Nat)
abbrev Answer := Bytes × List (Option Base) × Option (List Nat)

def report (n : Nat) (parcel : Parcel) (u : Words) (active : Bool) : Answer :=
  let ps := List.range n
  (parcel.map (fun x => (x.1,x.2.toNat)),ps.map (lookup ∘ u),
    if active then some (ps.map fun j => (u j).toNat) else none)

def observe (f : Frame) (fs : List Frame) (active : Bool) : Answer :=
  let parent := DispatchChain.run cap (calls fs)
  let here := DispatchChain.run cap (calls (f::fs))
  report f.snap.edges.size (DispatchChain.transmit f.links parent) here active

def expected (f : Frame) (fs : List Frame) (active : Bool) : Answer :=
  let parent := replay fs
  report f.snap.edges.size (nonzero (payload f parent)) (step f parent) active

def check (f : Frame) (fs : List Frame) (answer : Answer) :=
  valid (f::fs) && decide (answer = expected f fs answer.2.2.isSome)

private theorem report_eq {n : Nat} {u v : Words} (xs : Parcel) (active : Bool)
    (same : ∀ i ∈ List.range n, u i = v i) :
    report n xs u active = report n xs v active := by
  unfold report
  dsimp only
  congr 2
  · apply List.map_congr_left
    intro i mem
    simp only [Function.comp_apply,same i mem]
  · split <;> try rfl
    congr 1
    apply List.map_congr_left
    intro i mem
    rw [same i mem]

theorem expected_eq {f : Frame} {fs : List Frame} (ok : valid (f::fs)) (active : Bool) :
    expected f fs active = observe f fs active := by
  have h := (valid_iff _).mp ok
  have prior : valid fs := (valid_iff _).mpr ⟨h.1.1,fun x e => h.2 x (.tail _ e)⟩
  have atPort := replay_eq ok
  have same : ∀ i ∈ List.range f.snap.edges.size, step f (replay fs) i =
      DispatchChain.run cap (calls (f::fs)) i := fun i m => atPort i (List.mem_range.mp m)
  unfold expected observe payload
  dsimp only
  rw [nonzero_eq,wire_eq h.1 _ _ (replay_eq prior)]
  exact report_eq _ _ same

theorem check_iff {f : Frame} {fs : List Frame} {answer : Answer} :
    check f fs answer ↔ ValidTrace (calls (f::fs)) ∧
      (∀ x ∈ f::fs, DispatchReplay.Valid x.snap) ∧
      answer = observe f fs answer.2.2.isSome := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨h,r⟩
    have v := (valid_iff _).mp h
    exact ⟨v.1,v.2,r.trans (expected_eq h _)⟩
  · rintro ⟨a,b,r⟩
    have h := (valid_iff _).mpr ⟨a,b⟩
    exact ⟨h,r.trans (expected_eq h _).symm⟩

private theorem at_read {n i : Nat} (xs : Parcel) (u : Words) (active : Bool) (h : i < n) :
    (report n xs u active).2.1[i]? = some (lookup (u i)) := by
  simp [report,h]

/-- A checked decision for a port is necessary and sufficient for
the universal scalar bound from the *whole* instantiation path. -/
theorem checked_key {f : Frame} {fs : List Frame} {answer : Answer}
    (h : check f fs answer) {i : Nat} (hi : i < f.snap.edges.size) (b : Base) :
    answer.2.1[i]? = some (some b) ↔
      DispatchChain.Required cap (calls (f::fs)) [i] b := by
  obtain ⟨v,_,e⟩ := check_iff.mp h
  have indexed : ∀ j ∈ [i], j < arity (calls (f::fs)) := by
    intro j h
    obtain rfl := List.mem_singleton.mp h
    exact hi
  rw [e,observe,at_read _ _ _ hi,Option.some.injEq,
    ←DispatchChain.exact_iff _ v indexed b]
  simp [DispatchChain.choose,PackedDispatch.aggregate]

/-- Inspect a send even if it returns an empty packet and therefore
creates no caller bundle at all. A missing send could otherwise elude
the check performed on entry to the callee. -/
def bytes (p : Parcel) : Bytes := p.map fun x => (x.1,x.2.toNat)

def checkSend (fs : List Frame) (links : Links) (sent : Bytes) :=
  let u := replay fs
  let all := links.map fun (j,i) => (i,u j)
  valid fs && links.all (fun a => decide (a.1 < size fs)) &&
    decide (sent = bytes (nonzero all))

theorem checkSend_iff {fs : List Frame} {links : Links} {sent : Bytes} :
    checkSend fs links sent ↔ (ValidTrace (calls fs) ∧ ∀ f ∈ fs, DispatchReplay.Valid f.snap) ∧
      (∀ a ∈ links, a.1 < size fs) ∧
      sent = bytes (DispatchChain.transmit links (DispatchChain.run cap (calls fs))) := by
  simp only [checkSend,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq, and_assoc]
  rw [valid_iff, and_assoc]
  apply and_congr_right
  intro trace
  apply and_congr_right
  intro h
  apply and_congr_right
  intro bounded
  have eq : nonzero (links.map fun (j,i) => (i,replay fs j)) =
      DispatchChain.transmit links (DispatchChain.run cap (calls fs)) := by
    rw [nonzero_eq]
    unfold DispatchChain.transmit
    apply congr_filter
    rintro ⟨j,i⟩ mem
    dsimp only
    rw [replay_eq ((valid_iff _).mpr ⟨trace,h⟩) j (bounded _ mem)]
  rw [eq]

end Yulang.UnifiedInference.ChainReplay
