import Yulang.I137C662Observer
import IfMissing664

namespace I137Observer662.C664

def slide (d : Nat) (s : Span) : Span :=
  ⟨s.lo + d, s.hi + d⟩

theorem physicalTouch_slide_iff (d : Nat) (s r : Span) :
    PhysicalTouch (slide d s) (slide d r) ↔ PhysicalTouch s r := by
  simp [PhysicalTouch, slide]

def relabel (f : Nat → Nat) (d : Nat) (r : Recovery) : Recovery :=
  ⟨r.origin.map f, slide d r.extent⟩

/-- Keeping the target owner's preimage a singleton suffices. A global
bijection or unrelated owners' uniqueness is not needed. -/
theorem relabel_interferes_iff (f : Nat → Nat) (d i : Nat)
    (hi : ∀ j, f j = f i → j = i) (s : Span) (r : Recovery) :
    Interferes (slide d s) (f i) (relabel f d r) ↔ Interferes s i r := by
  simp only [Interferes, relabel, physicalTouch_slide_iff]
  cases h : r.origin with
  | none => simp
  | some j =>
      simp only [Option.map_some, Option.some.injEq]
      exact or_congr ⟨hi j, fun e => congrArg f e⟩ Iff.rfl

theorem recoveryFree_relabel_iff (f : Nat → Nat) (d i : Nat)
    (hi : ∀ j, f j = f i → j = i) (s : Span) (rs : Option (List Recovery)) :
    RecoveryFree (rs.map (List.map (relabel f d))) (slide d s) (f i) ↔
    RecoveryFree rs s i := by
  cases rs with
  | none => simp [RecoveryFree]
  | some rr =>
      simp only [RecoveryFree, Option.map_some, Option.some.injEq]
      constructor
      · rintro ⟨xs, rfl, moved⟩
        refine ⟨rr, rfl, ?_⟩
        intro r mem bad
        exact moved (relabel f d r) (List.mem_map.mpr ⟨r,mem,rfl⟩)
          ((relabel_interferes_iff f d i hi s r).mpr bad)
      · rintro ⟨xs, rfl, free⟩
        refine ⟨rr.map (relabel f d), rfl, ?_⟩
        intro r mem
        obtain ⟨base, hb, rfl⟩ := List.mem_map.mp mem
        exact fun bad => free base hb ((relabel_interferes_iff f d i hi s base).mp bad)

theorem recoverySafe_relabel (f : Nat → Nat) (d i : Nat)
    (hi : ∀ j, f j = f i → j = i) (s : Span) (rs : Option (List Recovery)) :
    recoverySafe (rs.map (List.map (relabel f d))) (slide d s) (f i) =
    recoverySafe rs s i := by
  have e : (recoverySafe (rs.map (List.map (relabel f d))) (slide d s) (f i) = true) ↔
      (recoverySafe rs s i = true) :=
    (recovery_safe_iff _ _ _).trans ((recoveryFree_relabel_iff f d i hi s rs).trans
      (recovery_safe_iff _ _ _).symm)
  cases l : recoverySafe (rs.map (List.map (relabel f d))) (slide d s) (f i) <;>
    cases r : recoverySafe rs s i <;> simp_all

theorem same_ranges_different_owner :
    recoverySafe (some [⟨some 7,⟨0,1⟩⟩]) ⟨100,110⟩ 7 = false ∧
    recoverySafe (some [⟨some 8,⟨0,1⟩⟩]) ⟨100,110⟩ 7 = true := by decide

theorem noninjective_relabel_creates_interference :
    let rr : List Recovery := [⟨some 8,⟨0,1⟩⟩]
    recoverySafe (some rr) ⟨100,110⟩ 7 = true ∧
    recoverySafe (some (rr.map (relabel (fun _ => 7) 0))) ⟨100,110⟩ 7 = false := by decide

/-- The condition on the target fibre is also necessary if the law is
asserted for *every* observer list and target byte window. -/
theorem uniform_recovery_law_iff (f : Nat → Nat) (d i : Nat) :
    (∀ s rs, recoverySafe (rs.map (List.map (relabel f d))) (slide d s) (f i) =
      recoverySafe rs s i) ↔ (∀ j, f j = f i → j = i) := by
  constructor
  · intro law j h
    classical
    apply Classical.byContradiction
    intro hne
    have e := law ⟨100, 110⟩ (some [⟨some j, ⟨0, 1⟩⟩])
    simp [recoverySafe, relabel, Interferes, PhysicalTouch, slide, h, hne] at e
  · exact fun h s rs => recoverySafe_relabel f d i h s rs

def pointRecord (p : Nat × Nat) : Recovery :=
  ⟨none,⟨p.1,p.2⟩⟩

theorem modeled_missing_touches_original_argument
    (pre ga gb ord : Nat) (other : List Recovery) :
    let mm := Dots.I137.C664.IfMissing.missingPair pre ga gb
    let w : Span := ⟨pre, pre + 3 + ga + 4 + gb + 1⟩
    recoverySafe (some (pointRecord mm.1 :: pointRecord mm.2 :: other)) w ord = false := by
  intro mm w
  cases e : recoverySafe (some (pointRecord mm.1 :: pointRecord mm.2 :: other)) w ord
  · rfl
  · obtain ⟨rr, h, safe⟩ := (recovery_safe_iff _ _ _).mp e
    cases h
    have mem : pointRecord mm.1 ∈ pointRecord mm.1 :: pointRecord mm.2 :: other :=
      .head _
    apply False.elim
    apply safe _ mem
    apply Or.inr
    left
    dsimp [mm, w, pointRecord]
    rw [Dots.I137.C664.IfMissing.positions_from_selected_branches]
    simp [Dots.I137.C664.IfMissing.point]
    omega

#print axioms physicalTouch_slide_iff
#print axioms relabel_interferes_iff
#print axioms recoveryFree_relabel_iff
#print axioms recoverySafe_relabel
#print axioms same_ranges_different_owner
#print axioms noninjective_relabel_creates_interference
#print axioms uniform_recovery_law_iff
#print axioms modeled_missing_touches_original_argument

end I137Observer662.C664
