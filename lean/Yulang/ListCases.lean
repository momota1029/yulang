import Yulang.UnifiedInference

/-! §3b.3–4. Case on an evaluated finite list. A spread binds the middle
segment. Both fixed parts and the remainder are represented by list atoms.
The guard here is a pure predicate. Bodies are open blocks in the signed
core. Every body contributes to the same result, including skipped arms. -/
namespace Yulang.UnifiedInference.ListCases

open Directed OperationalTyping InfiniteOperationalCorrespondence
open RecursiveEffects (SchemeEnv Scheme)
open Inference (CompTerm)

structure Test where
  front : Nat
  back : Nat
  spread : Bool
  deriving Repr

def Test.width (p : Test) := p.front + p.back

def Test.fits (p : Test) (k : Nat) :=
  if p.spread then decide (p.width ≤ k) else decide (p.width = k)

/-- Front offsets are zero-based; back offsets count from one. -/
inductive EndOffset where
  | front : Nat → EndOffset
  | back : Nat → EndOffset

def EndOffset.index (q : EndOffset) (len : Nat) : Nat :=
  match q with
  | .front i => i
  | .back i => len - i

def EndOffset.inTest (q : EndOffset) (p : Test) : Prop :=
  match q with
  | .front i => i < p.front
  | .back i => 0 < i ∧ i ≤ p.back

/-- Opposite Boolean tests cover their common lengths when they use
the same offset. The other components of these tests only bind values. -/
theorem complementary_bits (no yes : Test) (q : EndOffset) (xs : List Bool)
    (site : q.inTest no) (fitsNo : no.fits xs.length) (fitsYes : yes.fits xs.length) :
    (no.fits xs.length ∧ xs[q.index xs.length]? = some false) ∨
    (yes.fits xs.length ∧ xs[q.index xs.length]? = some true) := by
  have len : no.width ≤ xs.length := by
    unfold Test.fits at fitsNo
    split at fitsNo <;> simp_all
  have inside : q.index xs.length < xs.length := by
    unfold Test.width at len
    cases q <;> simp only [EndOffset.index, EndOffset.inTest] at * <;> omega
  rw [List.getElem?_eq_getElem inside]
  cases xs[q.index xs.length] <;> simp [fitsNo, fitsYes]

variable {A Key α : Type} {n : Nat} {Γ : List Shape} {s : Shape}

/-- A set of arms may cover one position by inspecting all its constructors
and their payloads. The length check must admit each of those arms. -/
theorem projected_coverage (arms : List (Test × (A → Prop))) (q : EndOffset)
    (xs : List A) (ok : ∀ a ∈ arms, q.inTest a.1 ∧ a.1.fits xs.length)
    (nonempty : arms ≠ []) (cover : ∀ x, ∃ a ∈ arms, a.2 x) :
    ∃ a ∈ arms, a.1.fits xs.length ∧ ∃ x, xs[q.index xs.length]? = some x ∧ a.2 x := by
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil arms nonempty
  obtain ⟨site, fits⟩ := ok b hb
  have len : b.1.width ≤ xs.length := by
    unfold Test.fits at fits
    split at fits <;> simp_all
  have inside : q.index xs.length < xs.length := by
    unfold Test.width at len
    cases q <;> simp only [EndOffset.index, EndOffset.inTest] at * <;> omega
  obtain ⟨a, ha, test⟩ := cover xs[q.index xs.length]
  exact ⟨a, ha, (ok a ha).2, _, List.getElem?_eq_getElem inside, test⟩

structure Parts (A : Type) where
  front : List A
  rest : List A
  back : List A
  deriving BEq

def cut (p : Test) (xs : List A) : Parts A :=
  let later := xs.drop p.front
  let width := xs.length - p.width
  ⟨xs.take p.front, later.take width, later.drop width⟩

theorem cut_exact (p : Test) (xs : List A) (ok : p.fits xs.length) :
    let r := cut p xs
    r.front ++ r.rest ++ r.back = xs ∧ r.front.length = p.front ∧
      r.back.length = p.back ∧ (p.spread = false → r.rest = []) := by
  have len : p.width ≤ xs.length := by
    unfold Test.fits at ok
    split at ok <;> simp_all
  unfold Test.width at len
  dsimp [cut, Test.width]
  refine ⟨by rw [List.append_assoc,List.take_append_drop,List.take_append_drop], by simp; omega, by simp; omega, ?_⟩
  intro no
  simp [Test.fits, no, Test.width] at ok
  have same := of_decide_eq_true ok
  rw [same, Nat.sub_self, List.take_zero]

/-- An alternative tests the length before reading its components.
Its result is the chosen lexical interface, not the result of the guard. -/
def attempt (xs : List A) (alternative : Test × (Parts A → Option α)) : Option α :=
  if alternative.1.fits xs.length then alternative.2 (cut alternative.1 xs) else none

/-- All alternatives of one arm share one guard. -/
def guardedChoice (xs : List A) (alternatives : List (Test × (Parts A → Option α)))
    (guard : α → Bool) : Option α :=
  (alternatives.findSome? (attempt xs)).filter guard

theorem attempt_bad_length (xs : List A) (alternative : Test × (Parts A → Option α))
    (bad : alternative.1.fits xs.length = false) : attempt xs alternative = none := by
  simp [attempt, bad]

/-- Failed choices are skipped. Once the first successful binding is
selected, a false guard rejects the whole arm, not just that choice. -/
theorem guardedChoice_commits (xs : List A)
    (before after : List (Test × (Parts A → Option α)))
    (chosen : Test × (Parts A → Option α)) (value : α) (guard : α → Bool)
    (miss : ∀ alternative ∈ before, attempt xs alternative = none)
    (hit : attempt xs chosen = some value) :
    guardedChoice xs (before ++ chosen :: after) guard = (some value).filter guard := by
  unfold guardedChoice
  congr 1
  induction before with
  | nil => simp [hit]
  | cons a before ih =>
    have head := miss a (by simp)
    have tail : ∀ alternative ∈ before, attempt xs alternative = none :=
      fun alternative member => miss alternative (List.mem_cons_of_mem _ member)
    simp [head, ih tail]

/-- Lengths through one beyond every explicit width suffice. -/
def bound : List Test → Nat
  | [] => 0
  | p :: ps => max (p.width + 1) (bound ps)

private theorem width_lt_bound {p : Test} {ps : List Test} (h : p ∈ ps) :
    p.width < bound ps := by
  induction ps with
  | nil => cases h
  | cons a as ih =>
    simp only [bound]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

def covers (ps : List Test) : Bool :=
  (List.range (bound ps + 1)).all fun k => ps.any fun p => p.fits k

theorem covers_exact (ps : List Test) :
    covers ps ↔ ∀ k, ∃ p ∈ ps, p.fits k := by
  simp only [covers, List.all_eq_true, List.mem_range, List.any_eq_true]
  refine ⟨?_, fun all k _ => all k⟩
  intro ok k
  by_cases small : k < bound ps + 1
  · exact ok k small
  obtain ⟨p, h, fits⟩ := ok (bound ps) (by omega)
  have lt := width_lt_bound h
  refine ⟨p,h,?_⟩
  unfold Test.fits at *
  split at fits <;> simp_all <;> omega

def minimum (ps : List Test) := ((ps.filter (·.spread)).map Test.width).min?

/-- The Rust checker keeps the smallest open width and the first gap
among the fixed widths. This is equivalent to the finite test above. -/
theorem minimum_exact (ps : List Test) :
    covers ps ↔ ∃ m, minimum ps = some m ∧
      ∀ k < m, ∃ p ∈ ps, p.spread = false ∧ p.width = k := by
  rw [covers_exact]
  constructor
  · intro full
    cases h : minimum ps with
    | none =>
      obtain ⟨p, mem, fits⟩ := full (bound ps)
      have no := List.min?_eq_none_iff.mp h
      have fixed : p.spread = false := by
        cases spread : p.spread with
        | false => rfl
        | true =>
          have member : p.width ∈ (ps.filter (·.spread)).map Test.width :=
            List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨mem,spread⟩,rfl⟩
          rw [no] at member
          contradiction
      have lt := width_lt_bound mem
      simp [Test.fits, fixed, Nat.ne_of_lt lt] at fits
    | some m =>
      refine ⟨m,rfl,?_⟩
      intro k lt
      obtain ⟨p,mem,fits⟩ := full k
      cases spread : p.spread with
      | false => exact ⟨p,mem,spread,by simpa [Test.fits,spread] using fits⟩
      | true =>
        have min := (List.min?_eq_some_iff.mp h).2 p.width
          (List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨mem,spread⟩,rfl⟩)
        simp [Test.fits,spread] at fits
        omega
  · rintro ⟨m,hit,earlier⟩ k
    by_cases small : k < m
    · obtain ⟨p,mem,exactWidth,eq⟩ := earlier k small
      exact ⟨p,mem,by simp [Test.fits,exactWidth,eq]⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.min?_eq_some_iff.mp hit).1
    obtain ⟨mem,spread⟩ := List.mem_filter.mp hp
    exact ⟨p,mem,by simp [Test.fits,spread]; omega⟩

structure Arm (n : Nat) (Key A : Type) (Γ : List Shape) (s : Shape) where
  test : Test
  guard : Option (Parts A → Bool)
  body : Block n Key (List A) (.atom :: .atom :: .atom :: Γ) s

abbrev Arms (n : Nat) (Key A : Type) (Γ : List Shape) (s : Shape) :=
  List (Arm n Key A Γ s)

def certain (as : Arms n Key A Γ s) :=
  as.filterMap fun arm => if arm.guard.isNone then some arm.test else none

def matchesArm (xs : List A) (arm : Arm n Key A Γ s) : Bool :=
  arm.test.fits xs.length && match arm.guard with
    | none => true
    | some ok => ok (cut arm.test xs)

def selected (as : Arms n Key A Γ s) (xs : List A) :=
  as.find? (matchesArm xs)

theorem first_exact (as : Arms n Key A Γ s) (xs : List A) (arm : Arm n Key A Γ s) :
    selected as xs = some arm ↔ matchesArm xs arm ∧
      ∃ before after, as = before ++ arm :: after ∧ ∀ a ∈ before, matchesArm xs a = false := by
  simp [selected, List.find?_eq_some_iff_append]

theorem hit (as : Arms n Key A Γ s) (xs : List A) (full : covers (certain as)) :
    ∃ arm, selected as xs = some arm ∧ arm ∈ as ∧ arm.test.fits xs.length := by
  obtain ⟨p, mem, fits⟩ := (covers_exact _).mp full xs.length
  obtain ⟨a, mem, eq⟩ := List.mem_filterMap.mp mem
  cases found : selected as xs with
  | none =>
    have no := List.find?_eq_none.mp found a mem
    cases hg : a.guard <;> simp_all [matchesArm]
  | some arm =>
    have good : matchesArm xs arm := List.find?_some found
    exact ⟨arm, rfl, List.mem_of_find?_eq_some found,
      (Bool.and_eq_true_iff.mp good).1⟩

def slot : CompTerm α := .pure (.base .unit)

def bind (ctx : SchemeEnv Key (Fin n) α) := Scheme.mono slot :: ctx

def extend (r : Parts A) (env : Env (Tree n Key (List A)) Γ) :
    Env (Tree n Key (List A)) (.atom :: .atom :: .atom :: Γ) :=
  Env.cons (.pure r.front) (Env.cons (.pure r.rest) (Env.cons (.pure r.back) env))

variable [DecidableEq Key] (ctx : SchemeEnv Key (Fin n) α)

def allSchemes : Arms n Key A Γ s → Scheme Key (Fin n) α
  | [] => .top
  | a :: as => .and (UnifiedInference.infer (bind (bind (bind ctx))) a.body) (allSchemes as)

def infer (as : Arms n Key A Γ s) : Option (Scheme Key (Fin n) α) :=
  if covers (certain as) then some (allSchemes ctx as) else none

theorem all_exact (as : Arms n Key A Γ s) (ρ : α → CoreComp n Key) (c : CoreComp n Key) :
    Instance (allSchemes ctx as) ρ c ↔
      ∀ a ∈ as, Instance (UnifiedInference.infer (bind (bind (bind ctx))) a.body) ρ c := by
  unfold Instance
  induction as <;> simp_all [allSchemes, RecursiveEffects.Formula.Holds]

private theorem add (v : List A) (ρ : α → CoreComp n Key)
    (env : Env (Tree n Key (List A)) Γ) (ok : EnvRel ctx ρ env) :
    EnvRel (bind ctx) ρ (Env.cons (s := .atom) (.pure v) env) := by
  obtain ⟨bs, links, inputs⟩ := ok
  have good : CompHolds (Inference.Comp.pure (Model n Key) (.base .unit))
      (.pure v : Tree n Key (List A) .atom) := ⟨trivial, rfl⟩
  exact ⟨_, links.mono slot, inputs.mono _ _ good⟩

def run (as : Arms n Key A Γ s) (xs : List A) (env : Env (Tree n Key (List A)) Γ) :=
  (selected as xs).map fun a => eval (extend (cut a.test xs) env) (code a.body)

theorem sound (as : Arms n Key A Γ s) (xs : List A) (scheme : Scheme Key (Fin n) α)
    (ρ : α → CoreComp n Key) (c : CoreComp n Key)
    (env : Env (Tree n Key (List A)) Γ) (depth : Nat)
    (ok : infer ctx as = some scheme) (inst : Instance scheme ρ c) (inputs : EnvRel ctx ρ env) :
    ∃ tree, run as xs env = some tree ∧ SafePrefix c depth tree := by
  unfold infer at ok
  split at ok
  next full =>
    cases Option.some.inj ok
    obtain ⟨a, eq, mem, _⟩ := hit as xs full
    refine ⟨_, by unfold run; rw [eq]; rfl, ?_⟩
    apply UnifiedInference.sound _ a.body _ _ _ _ ((all_exact ctx as ρ c).mp inst a mem)
    exact add _ _ _ _ (add _ _ _ _ (add _ _ _ _ inputs))
  next => contradiction

/-- A whole-list alias adds one ordinary value slot. The guard observes
the original list, and the three component slots retain their order. -/
def withWhole
    (test : Test) (guard : Option (List A → Parts A → Bool))
    (body : Block n Key (List A) (.atom :: .atom :: .atom :: .atom :: Γ) s) :
    Arm n Key A (.atom :: Γ) s :=
  ⟨test, guard.map (fun f parts => f (parts.front ++ parts.rest ++ parts.back) parts), body⟩

omit [DecidableEq Key] in
theorem matchesWhole (test : Test) (guard : Option (List A → Parts A → Bool))
    (body : Block n Key (List A) (.atom :: .atom :: .atom :: .atom :: Γ) s)
    (xs : List A) :
    matchesArm xs (withWhole test guard body) =
      (test.fits xs.length && match guard with
        | none => true
        | some f => f xs (cut test xs)) := by
  cases guard with
  | none => rfl
  | some f =>
    cases h : test.fits xs.length with
    | false => simp [matchesArm, withWhole, h]
    | true =>
      have same : (cut test xs).front ++ ((cut test xs).rest ++ (cut test xs).back) = xs := by
        simpa only [List.append_assoc] using (cut_exact test xs h).1
      simp [matchesArm, withWhole, h, same]

theorem soundWithWhole (as : Arms n Key A (.atom :: Γ) s) (xs : List A)
    (scheme : Scheme Key (Fin n) α) (ρ : α → CoreComp n Key) (c : CoreComp n Key)
    (env : Env (Tree n Key (List A)) Γ) (depth : Nat)
    (ok : infer (bind ctx) as = some scheme) (inst : Instance scheme ρ c)
    (inputs : EnvRel ctx ρ env) :
    ∃ tree,
      run as xs (Env.cons (s := .atom) (.pure xs) env) = some tree ∧ SafePrefix c depth tree :=
  sound (bind ctx) as xs scheme ρ c _ depth ok inst (add ctx xs ρ env inputs)

#guard covers [⟨0,0,false⟩,⟨1,0,false⟩,⟨1,1,true⟩]
#guard !covers [⟨0,0,false⟩,⟨1,1,true⟩]
#guard cut ⟨1,1,true⟩ [1,2,3,4] == ⟨[1],[2,3],[4]⟩

end Yulang.UnifiedInference.ListCases
