import Fresh.RecBlock
import Fresh.RefineWitness

/-!
One frame for the entire SCC. Pack the argument slots, then all result
slots, then the local lambda inputs of each body in declaration order.
The compact index is independent of the magnitude of declaration IDs.
-/
namespace Fresh.RecBlock
open Fresh.Refine

abbrev Request := Nat × Input

structure Problem where
  env : List Symbolic
  members : List Member
  outer : Assignment
  requests : List Request := []

def Meets (σ : Assumptions) (qs : List Request) :=
  ∀ q ∈ qs, Below (σ q.1).ty q.2.ty

namespace Problem

def ids (b : Problem) :=
  ((b.members.flatMap fun m => m.id :: m.peers) ++ b.requests.map Prod.fst).eraseDups

def localCount (ms : List Member) := (ms.map fun m => m.body.slots).sum
def slots (b : Problem) := b.ids.length + b.ids.length + localCount b.members

def pack (ids : List Nat) (σ : Assumptions) (ys : List Input) :=
  (ids.map (fun i => (σ i).arg) ++ ids.map (fun i => (σ i).out)) ++ ys

def pair {α} (default : α) (ids : List Nat) (xs : List α) (i : Nat) : α × α :=
  let k := ids.idxOf i
  if k < ids.length then (xs[k]?.getD default, xs[ids.length + k]?.getD default)
  else (default,default)

def types (ids : List Nat) (xs : List Input) : Assumptions := fun i =>
  let (a,r) := pair Input.any ids xs i
  ⟨a,r⟩

def chunks : List Member → List Input → List (List Input)
  | [], _ => []
  | m :: ms, ys => ys.take m.body.slots :: chunks ms (ys.drop m.body.slots)

def decode (b : Problem) (xs : List Input) : Witness :=
  ⟨types b.ids xs, chunks b.members (xs.drop (b.ids.length + b.ids.length))⟩

def Accepts (b : Problem) (w : Witness) :=
  (compile b.env b.members).check b.outer w = true ∧ Meets w.types b.requests

def Model (b : Problem) (xs : List Input) := b.Accepts (b.decode xs)

def Solvable (b : Problem) :=
  ∃ σ, Typed b.env b.members b.outer σ ∧ Meets σ b.requests

theorem accepted {b : Problem} {w} (ok : b.Accepts w) : b.Solvable :=
  ⟨w.types, (block_exact _ _ _ _).mp ⟨w.nested,ok.1⟩,ok.2⟩

theorem types_pack {i ids} (mem : i ∈ ids) (σ ys) :
    types ids (pack ids σ ys) i = σ i := by
  letI : EquivBEq Nat := instEquivBEqOfLawfulBEq
  have lt := List.idxOf_lt_length_of_mem mem
  simp only [types, pair, pack, List.append_assoc, lt, ↓reduceIte]
  rw [List.getElem?_append_left (by simpa using lt),
    List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simpa using lt)]
  simp [List.getElem?_eq_getElem lt, List.getElem_idxOf]

theorem types_independent (ids : List Nat) (σ ys) :
    types ids (pack ids σ ys) = types ids (pack ids σ []) := by
  funext i
  by_cases mem : i ∈ ids
  · rw [types_pack mem, types_pack mem]
  · have no : ¬ ids.idxOf i < ids.length := fun h =>
      mem (List.getElem_idxOf h ▸ List.getElem_mem h)
    simp [types, pair, no]

theorem drop_pack (ids σ ys) :
    (pack ids σ ys).drop (ids.length + ids.length) = ys := by
  unfold pack
  generalize ha : ids.map (fun i => (σ i).arg) = as
  generalize ho : ids.map (fun i => (σ i).out) = os
  have len : (as ++ os).length = ids.length + ids.length := by simp [← ha, ← ho]
  rw [← len, List.drop_left]

abbrev PartialSig := Nat → I × I

def readSig (f : PartialSig) (σ : Assignment) : Assumptions :=
  fun i => ⟨(f i).1.read σ, (f i).2.read σ⟩

def arrow (f : PartialSig) (i : Nat) := T.arr (f i).1 (f i).2.asType

private theorem read_types (ids p σ) :
    readSig (pair I.any ids p) σ = types ids (p.map (I.read σ)) := by
  funext i
  have h (k : Nat) : (p[k]?.getD I.any).read σ = ((p.map (I.read σ))[k]?).getD Input.any := by
    cases e : p[k]? <;> simp [e, I.read]
  simp only [readSig, types, pair]
  split <;> simp [h, I.read]

/-- Return the first issue. A successful body must fit its own result
    slot, even if it has no callers. -/
def testOne (Γ : List T) (e : Raw) (r : I) (xs : Frame) : Check Unit :=
  if xs.length = e.slots then
    (visit (fun i => xs[i]?.getD .any) Γ 0 e).bind fun t => Refine.compare t r
  else .error .clash

def testBodies (Γ : List T) (f : PartialSig) : List Member → Frame → Check Unit
  | [], _ => .ok ()
  | m :: ms, xs =>
    let ctx := (f m.id).1.asType :: (m.peers.map (arrow f) ++ Γ)
    (testOne ctx m.body (f m.id).2 (xs.take m.body.slots)).bind fun _ =>
      testBodies Γ f ms (xs.drop m.body.slots)

def testRequests (f : PartialSig) : List Request → Check Unit
  | [] => .ok ()
  | (i,t) :: qs =>
    (Refine.compare (arrow f i) (I.rigid t)).bind fun _ => testRequests f qs

def test (b : Problem) : Frame → Check Unit :=
  let ids := b.ids
  let Γ := (Capture.concrete b.outer b.env).map T.rigid
  fun p => do
    let f := pair I.any ids p
    testRequests f b.requests
    testBodies Γ f b.members (p.drop (ids.length + ids.length))

private theorem testOne_ok (Γ e r xs) :
    Tests (testOne Γ e r xs) (fun σ => ∃ t,
      (synth (Γ.map (T.read σ)) e).instantiate (xs.map (I.read σ)) = some t ∧
        accepts t (r.read σ).test = true) := by
  unfold testOne
  split
  · rename_i len
    have hv := visit_ok (fun i => xs[i]?.getD .any) Γ 0 e
    have eq (σ) : inst (fun i => xs[i]?.getD .any) σ = assign (xs.map (I.read σ)) := by
      funext i
      cases he : xs[i]? <;> simp [inst,assign,he,I.read]
    simp only [eq] at hv
    have h := hv.bind (read' := fun _ x => x) (step := fun t => Refine.compare t r)
      (g := fun σ t => ensure (accepts t (r.read σ).test)) (fun t => compare_correct t r)
    simp only [instantiate_eq _ e (xs.map (I.read _)) (by simp [len])]
    constructor
    · intro ok
      have yes := h.base
      rw [show _ = Except.ok () from ok] at yes
      exact (by simpa [Option.bind_eq_some_iff, ensure_ok, Except.toOption] using yes)
    · rintro issue err σ ⟨t,ht,acc⟩
      have req := h.necessary σ () (by rw [ht]; exact (ensure_ok _ _).mpr acc)
      rw [show _ = Except.error issue from err] at req
      exact req
  · rename_i bad
    constructor
    · intro h; contradiction
    · rintro issue _ σ ⟨t,h,_⟩
      simp [Fresh.Scheme.instantiate, synth, bad] at h

private theorem bodies_ok (Δ ρ f ms p) :
    Tests (testBodies ((Capture.concrete ρ Δ).map T.rigid) f ms p)
      (fun σ => (compile Δ ms).check ρ
        ⟨readSig f σ, chunks ms (p.map (I.read σ))⟩ = true) := by
  induction ms generalizing p with
  | nil => exact ⟨fun _ => rfl, by intros; contradiction⟩
  | cons m ms ih =>
    have h := (testOne_ok ((f m.id).1.asType :: (m.peers.map (arrow f) ++
      (Capture.concrete ρ Δ).map T.rigid)) m.body (f m.id).2 (p.take m.body.slots)).andThen
        (ih (p.drop m.body.slots))
    simpa only [testBodies, chunks, check_cons, List.map_cons, List.map_append, List.map_map,
      Function.comp_def, arrow, T.read, I.read_asType, T.read_rigid, show ∀ xs : List Ty, xs.map (fun x => x) = xs from fun xs => List.map_id xs,
      List.map_drop, List.map_take, readSig, Signature.ty] using h

private theorem requests_ok (f qs) :
    Tests (testRequests f qs) (fun σ => Meets (readSig f σ) qs) := by
  induction qs with
  | nil => exact ⟨fun _ => by simp [Meets], by intros; contradiction⟩
  | cons q qs ih =>
    obtain ⟨i,t⟩ := q
    have h := (Checks.tests (compare_correct (arrow f i) (I.rigid t))).andThen ih
    simpa only [testRequests, Meets, List.forall_mem_cons, arrow, T.read, I.read_asType,
      I.read_rigid, input_exact, readSig, Signature.ty] using h

theorem test_ok (b : Problem) (p) :
    Tests (b.test p) (fun σ => b.Model (p.map (I.read σ))) := by
  have h := (requests_ok (pair I.any b.ids p) b.requests).andThen
    (bodies_ok b.env b.outer (pair I.any b.ids p) b.members
      (p.drop (b.ids.length + b.ids.length)))
  simp only [read_types, List.map_drop] at h
  simp only [test, Model, Accepts, decode, and_comm]
  exact h

end Problem
end Fresh.RecBlock
