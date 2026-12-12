import Fresh.Settlement

/-!
The direct nominal judgment ranges over leaves of source bodies.
Neither a dependency graph nor generated Horn rules are part of it.
-/
namespace Fresh.BodySource
open Deferred Fresh.Union
open Companion (Owner)

def Contains : Body → Source → Prop
  | .value e, s => s = .seed e
  | .call i, s => s = .copy i
  | .select i k, s => s = .dot i k
  | .branch a b, s => Contains a s ∨ Contains b s

def Site (group : Group) (i : Nat) (s : Source) :=
  ∃ b, (i,b) ∈ group ∧ Contains b s

def Wraps (e : Flow.Term 0) (o : Owner) :=
  ∀ x : Input, Flow.evaluate Fin.elim0 (.leaf x) e = .nominal o (.leaf x)

inductive Head (d : Registry) (group : Group) : Nat → Owner → Prop where
  | value : Site group i (.seed e) → Wraps e x → Head d group i x
  | call : Site group i (.copy j) → Head d group j x → Head d group i x
  | dot : Site group i (.dot j k) → Head d group j x →
      m ∈ d.methods x k → Head d group m y → Head d group i y

def Pick (d : Registry) (group : Group) (i : Nat) (k : String) (o : Owner) (m : Nat) :=
  Head d group i o ∧ Qualified.Only (d.methods o k) m ∧
    (∀ x, Head d group i x → ∀ j ∈ d.methods x k, x = o) ∧
    ∀ x, Head d group i x → CanCast d x o

def ValidGroup (d : Registry) (group : Group) :=
  ∀ i s, Site group i s → match s with
    | .seed e => ∃ o, Wraps e o
    | .copy _ => True
    | .dot j k => ∃ o m, Pick d group j k o m

theorem constructor_exact (e : Flow.Term 0) (o) :
    constructor e = some o ↔ ∀ x : Input,
      Flow.evaluate Fin.elim0 (.leaf x) e = .nominal o (.leaf x) := by
  rw [show (∀ x : Input, Flow.evaluate Fin.elim0 (.leaf x) e = .nominal o (.leaf x)) ↔
    Flow.result e = .nominal o (.leaf ()) from (Flow.nominal_iff e o (.leaf ())).symm]
  unfold constructor
  split <;> simp_all

private theorem leaf_exact (i j b s) :
    (⟨i,s⟩ : Rule) ∈ Deferred.generate j b ↔ i = j ∧ Contains b s := by
  induction b with
  | branch a b ia ib => simp only [Deferred.generate,List.mem_append,ia,ib,Contains,and_or_left]
  | _ => simp [Deferred.generate,Contains]

theorem site_exact (group i s) :
    (⟨i,s⟩ : Rule) ∈ constraints group ↔ Site group i s := by
  constructor
  · intro mem
    obtain ⟨⟨j,b⟩,h,m⟩ := List.mem_flatMap.mp mem
    obtain ⟨rfl,site⟩ := (leaf_exact i j b s).mp m
    exact ⟨b,h,site⟩
  · rintro ⟨b,h,site⟩
    exact List.mem_flatMap.mpr ⟨(i,b),h,(leaf_exact i i b s).mpr ⟨rfl,site⟩⟩

theorem head_exact (d group i x) :
    Has d (constraints group) i x ↔ Head d group i x := by
  constructor
  · intro h
    induction h with
    | value mem eq => exact .value ((site_exact _ _ _).mp mem) ((constructor_exact _ _).mp eq)
    | copy mem _ ih => exact .call ((site_exact _ _ _).mp mem) ih
    | dot mem _ m _ hi hj => exact .dot ((site_exact _ _ _).mp mem) hi m hj
  · intro h
    induction h with
    | value mem eq => exact .value ((site_exact _ _ _).mpr mem) ((constructor_exact _ _).mpr eq)
    | call mem _ ih => exact .copy ((site_exact _ _ _).mpr mem) ih
    | dot mem _ m _ hi hj => exact .dot ((site_exact _ _ _).mpr mem) hi m hj

theorem pick_exact (d group i k o j) :
    Chosen d (constraints group) i k o j ↔ Pick d group i k o j := by
  simp only [Chosen,Pick,head_exact]

theorem valid_exact (d group) :
    Valid d (constraints group) ↔ ValidGroup d group := by
  constructor
  · intro h i s site
    have ok := h ⟨i,s⟩ ((site_exact _ _ _).mpr site)
    cases s <;> simp only [constructor_exact,Wraps,pick_exact] at ok ⊢ <;> exact ok
  · rintro h ⟨i,s⟩ site
    have ok := h i s ((site_exact _ _ _).mp site)
    cases s <;> simp only [constructor_exact,Wraps,pick_exact] at ok ⊢ <;> exact ok

theorem heads_exact {d group r} (h : analyze d group = some r) (i x) :
    x ∈ headsAt r.bounds i ↔ Head d group i x :=
  (report_bounds h i x).trans (head_exact _ _ _ _)

end Fresh.BodySource
