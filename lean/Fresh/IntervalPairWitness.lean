import Fresh.IntervalPairSuperset

/-! Return a finite index. Decoding is used in the specification,
    never during preparation. The witness is exactly the one chosen
    by the original solver, including its defaults on unused holes. -/
namespace Fresh.Interval.Rigid.Pair
open Refine

def prepare (v : Labels) (cs : Constraints) : Option Graph :=
  let fs := (compute v cs).facts
  let g := graphOf cs fs
  if fs.all passes && finiteCheck v g then some g else none

def heightLimit (g : Graph) := g.ns.length * (g.ns.length+1)

def decode (v : Labels) (g : Graph) : Assignment :=
  fun i => if I.hole i ∈ g.ns then pick v g (heightLimit g) (g.span (.hole i)) else .any

variable {v : Labels} {cs : Constraints} {g : Graph}

theorem prepare_eq (v cs) :
    prepare v cs = if accepts v cs then some (index v cs) else none := rfl

theorem prepare_some (ok : prepare v cs = some g) : accepts v cs = true ∧ g = index v cs := by
  rw [prepare_eq] at ok
  split at ok
  · exact ⟨by assumption,(Option.some.inj ok).symm⟩
  · contradiction

theorem agreement (ok : accepts v cs = true) :
    Memo.Extends (index v cs) (graph (result v cs).problem) ∧
    Memo.Extends (graph (result v cs).problem) (index v cs) := by
  obtain ⟨ρ,sat⟩ := (Pair.exact _ _).mp ok
  have done : Memo.Final v (result v cs).problem :=
    ⟨⟨ρ,(result_exact _ _ _).mpr sat⟩,(result_ok sat).1⟩
  have k := index_kernel ok
  exact ⟨index_sub done (Memo.reference_kept _ _ _),
    k.rounds sat (k.close (List.Subset.refl _) (index_kept _ _)) _⟩

theorem ready (ok : prepare v cs = some g) :
    ∀ x ∈ g.ns, Bounded v g (heightLimit g) (g.span x) := by
  obtain ⟨hit,rfl⟩ := prepare_some ok
  have bound := finite_sound (g := index v cs) (Bool.and_eq_true_iff.mp hit).2
  simpa only [pool_size,heightLimit] using bound

private theorem missing (v : Labels) (f : Graph) (i : Nat) (out : I.hole i ∉ f.ns) :
    (Rigid.scan v f).candidate i = .any := by
  unfold Rigid.scan
  have empty : (f.ns.map fun a => (a,entry v f a)).lookup (.hole i) = none := by
    rw [List.lookup_eq_none_iff]
    intro p m
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp m
    have : I.hole i ≠ a := fun e => out (e.symm ▸ h)
    simp [this]
  simp [empty]

theorem witness_eq (ok : prepare v cs = some g) :
    decode v g = (result v cs).witness := by
  have d := ready ok
  obtain ⟨hit,rfl⟩ := prepare_some ok
  obtain ⟨lr,rl⟩ := agreement hit
  obtain ⟨_,sat⟩ := (Pair.exact _ _).mp hit
  have stable := (result_ok sat).1
  have good := closure ((result_exact _ _ _).mpr sat)
  have cand : (result v cs).witness = (Rigid.scan v (graph (result v cs).problem)).candidate :=
    Memo.reference_candidate _ _ _
  rw [cand]
  funext i
  unfold decode
  split
  next m =>
    rw [lookup (lr.nodes m)]
    exact Built.unique ((index_kernel hit).built ((index_kernel hit).valid m) (d _ m))
      (Memo.transport rl lr (rl.span _) (lr.span _)
        (stable_entry good (saturated _) stable (lr.nodes m)))
  next no => exact (missing _ _ _ (fun h => no (rl.nodes h))).symm

theorem decode_eq (v cs) : (prepare v cs).map (decode v) = Rigid.solve v cs := by
  cases h : prepare v cs with
  | some g =>
    obtain ⟨_,sat⟩ := (Pair.exact _ _).mp (prepare_some h).1
    rw [Option.map_some,witness_eq h,solve_complete sat]
  | none =>
    rw [prepare_eq,equivalent] at h
    cases e : Rigid.solve v cs <;> simp [e] at h ⊢

end Fresh.Interval.Rigid.Pair
