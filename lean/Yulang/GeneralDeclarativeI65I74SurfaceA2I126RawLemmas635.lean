import Yulang.GeneralDeclarativeI65I74SurfaceA2I126Raw635

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open SurfaceA1Goal570 (returned)

set_option maxHeartbeats 1500000

theorem raw635_of_frozen {f : Source2} {p : ProjectionAt} {x : RawProducer} {l r : Shape}
    (old : RawMulti f p x l r) : RawAuthored635 f p x l r := by
  obtain ⟨a,b,c,d,e,g,h,i,j,k,m,_,_⟩ := old
  exact ⟨a,b,c,d,e,g,h,i,j,k,m⟩

theorem trial_ready635 {bytes : ByteArray} {q : Nat} {f : Source2}
    {p : ProjectionAt} {x : RawProducer} {l r : Shape}
    (can : CanonicalMulti bytes q f) (auth : RawAuthored635 f p x l r) :
    ∀ row ∈ f.rows, TrialRowReady632 row := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,details⟩ := auth
  rintro rd hm
  cases rd with
  | legacy d => trivial
  | role d => trivial
  | impl d =>
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hm
    have sel : f.rows[i]? = some (.impl d) := List.getElem?_eq_some_iff.mpr ⟨hi,e⟩
    obtain ⟨_,_,_,n,_,_,hw⟩ := details i d sel
    refine ⟨?_,fun w m => raw_where_has_ordinary_input632 can (hw w m)⟩
    intro empt
    simp [empt] at n

theorem written_decoder635 {bytes : ByteArray} {q : Nat} {f : Source2}
    {p : ProjectionAt} {x : RawProducer} {l r : Shape}
    (can : CanonicalMulti bytes q f) (auth : RawAuthored635 f p x l r) :
    decodeTrial bytes = some f :=
  decode_trial_canonical_exact632 can (trial_ready635 can auth)

theorem tape_empty_exact635 (f : Source2) (a b : InputSite) :
    (actualPairTape632 f a b).filter (fun s => eligible s.visits) = [] ↔
      ∀ i, ¬ PairMatch f a.shape b.shape i := by
  constructor
  · intro h i m
    obtain ⟨s,hs,_⟩ := (election_support_exact633 f a b i).mpr m
    simp [h] at hs
  · intro h
    cases e : (actualPairTape632 f a b).filter (fun s => eligible s.visits) with
    | nil => rfl
    | cons s rest =>
      have hm : s ∈ (actualPairTape632 f a b).filter (fun s => eligible s.visits) := by simp [e]
      exact False.elim (h s.owner ((election_support_exact633 f a b s.owner).mp ⟨s,hm,rfl⟩))

theorem election_written_exact635 (f : Source2) (a b : InputSite)
    (nd : ∀ (j : Nat) (d : Impl2), f.rows[j]? = some (.impl d) → (d.heads.flatMap Pat.vars).Nodup)
    (v : Option Result) :
    inspectResult [a,b] (actualPairTape632 f a b) = v ↔ ElectionWritten635 f a.shape b.shape v := by
  cases v with
  | some o => exact repaired_election_exact633 f a b nd o
  | none =>
    have cycle := paired_k2_before_election_exact632 f a b nd
    have empty := tape_empty_exact635 f a b
    let T := actualPairTape632 f a b
    have facts :
        inspectResult [a,b] T = none ↔
        inspectResult [a,b] T ≠ some .rejectedK2 ∧
          T.filter (fun s => eligible s.visits) = [] := by
      unfold inspectResult
      split
      · simp
      · cases hv : T.filter (fun s => eligible s.visits) with
        | nil => simp
        | cons v vs => cases vs <;> simp
    change _ ↔ ¬ RawCycleAtPosition f a.shape b.shape ∧ ∀ j, ¬ PairMatch f a.shape b.shape j
    exact facts.trans (and_congr (not_congr cycle) empty)

theorem phase_written_exact635 {f : Source2} {p : ProjectionAt} {x : RawProducer}
    {b : GroundRelease} {l r : InputSite}
    (root : b.base.root = x.root)
    (proj : b.projection = none ↔ p.owner ≠ x.root)
    (pd : ProjectionWritten f.shadow p) (decl : WrittenDecls635 f) :
    let e := inspectResult [l,r] (actualPairTape632 f l r)
    (e.bind (repairedFinal633 f p b (actualPairTape632 f l r))).isSome = true ↔
      e.isSome = true ∧ RawProjectionPhase f p x l.shape r.shape := by
  let e := inspectResult [l,r] (actualPairTape632 f l r)
  change (e.bind (repairedFinal633 f p b (actualPairTape632 f l r))).isSome = true ↔
    e.isSome = true ∧ RawProjectionPhase f p x l.shape r.shape
  cases he : e with
  | none => simp
  | some o =>
    have ran : inspectResult [l,r] (actualPairTape632 f l r) = some o := he
    simp only [Option.bind_some,Option.isSome_some,true_and]
    constructor
    · intro h
      cases hf : repairedFinal633 f p b (actualPairTape632 f l r) o with
      | none => simp [hf] at h
      | some v => exact final_recovers_raw_phase633 root pd decl hf
    · intro h
      obtain ⟨v,hv⟩ := raw_phase_builds_final633 root proj pd decl ran h
      simp [hv]

theorem ports_written635 {f : Source2} {l r : Shape} {w : Wire635}
    (inputs : w.inputs = [port f 0 l,port f 1 r])
    (tape : w.visits = actualPairTape632 f (port f 0 l) (port f 1 r)) :
    PortsWritten635 f l r w := by
  let frozen : MultiWire := ⟨w.release,w.argumentRead,w.freshGraph,w.inputs,w.visits,
    w.bodies,none,inequalities (positionEqualities f)⟩
  exact (exact_written_wire_ports633 (w := frozen) inputs tape rfl).1

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
