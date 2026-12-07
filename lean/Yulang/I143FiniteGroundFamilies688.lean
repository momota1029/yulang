import Yulang.I143SplitSampling688
import Yulang.I143SymbolicFamilyRows688

/-! Explicit faithful specialization for the four base types only.
Per-valuation keys encode the resolved declaration and its base argument;
aliased centers are coalesced by invariant equality before numeric
declaration lookup. No code is assigned to a symbolic/unknown type. -/
namespace Yulang.I143.C688.FiniteGroundFamilies
open Yulang.I143.C687
open Common (Ty Equivalent)
open Yulang.Inference (Base)
open C685.ArrowShape (E probe_eq)
open CommonFinite (ProbeAt producerLeAt_iff_probe)
open SymbolicCenter (Ref GroundMatch)
open CommonEffectRequestGeneration (Declaration)

def digit : Base → Nat
  | .int => 0
  | .str => 1
  | .bool => 2
  | .unit => 3

theorem digit_inj {a b : Base} (p : digit a = digit b) : a = b := by
  cases a <;> cases b <;> simp_all [digit]

theorem digit_lt (a : Base) : digit a < 4 := by cases a <;> decide

theorem base_equivalent (a b : Base) :
    Equivalent (.base a) (.base b) ↔ a = b := by
  constructor
  · intro h
    let e : E := ⟨fun _ => .top,fun _ => []⟩
    have probe : ProbeAt Common.rowLe 0 e (Common.observeTy 0 (.base b)) (.base b) := rfl
    have yes := (producerLeAt_iff_probe _ _ _).mp (h.1 0 0) e _ probe
    exact yes
  · rintro rfl
    exact ⟨Common.subtype_refl _,Common.subtype_refl _⟩

structure Class where
  declaration : Nat
  argument : Base
  deriving DecidableEq

def Class.key (c : Class) : Nat := 4*c.declaration + digit c.argument

theorem code_injective (x y : Class) (same : x.key = y.key) : x = y := by
  have hx := digit_lt x.argument
  have hy := digit_lt y.argument
  unfold Class.key at same
  have before : x.declaration = y.declaration := by omega
  have after : digit x.argument = digit y.argument := by omega
  have b := digit_inj after
  cases x; cases y
  congr

def specialise (e : Fin n → Base) (x : Ref n) : Class :=
  ⟨x.declaration,e x.center⟩

def value (e : Fin n → Base) (i : Fin n) : Ty := .base (e i)

theorem code_faithful (e : Fin n → Base) :
    SymbolicFamilyRows.codesFaithfully (value e) (fun x => (specialise e x).key) := by
  intro a b
  constructor
  · intro h
    have cls := code_injective (specialise e a) (specialise e b) h
    exact ⟨congrArg Class.declaration cls,(base_equivalent _ _).mpr (congrArg Class.argument cls)⟩
  · rintro ⟨d,t⟩
    have same := (base_equivalent _ _).mp t
    have cls : specialise e a = specialise e b := by simp [specialise,d,same]
    exact congrArg Class.key cls

def unique [DecidableEq β] : List β → List β
  | [] => []
  | a :: tail =>
    let u := unique tail
    if a ∈ u then u else a :: u

theorem member_unique [DecidableEq β] (x : β) (xs : List β) : x ∈ unique xs ↔ x ∈ xs := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    simp only [unique]
    split
    · rename_i duplicate
      exact ⟨fun x => List.mem_cons_of_mem _ (ih.mp x),fun q =>
        (List.mem_cons.mp q).elim (fun same => same ▸ duplicate) ih.mpr⟩
    · simp only [List.mem_cons,ih]

theorem unique_nodup [DecidableEq β] (xs : List β) : (unique xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a tail ih =>
    simp only [unique]
    split
    · exact ih
    · rename_i missing
      exact List.nodup_cons.mpr ⟨missing,ih⟩

theorem mapped_nodup {β γ : Type} (g : β → γ) (injective : ∀ a b, g a = g b → a = b)
    (xs : List β) (no : xs.Nodup) : (xs.map g).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a tail ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp no
    refine List.nodup_cons.mpr ⟨?_,ih rest⟩
    intro h
    obtain ⟨b,member,same⟩ := List.mem_map.mp h
    exact absent (injective b a same ▸ member)

def classes (e : Fin n → Base) (refs : List (Ref n)) : List Class :=
  unique (refs.map (specialise e))

def Class.operation (x : Class) : Declaration Empty :=
  FixedSend.operation x.key (.base x.argument)

def groundDeclarations (e : Fin n → Base) (refs : List (Ref n)) : List (Declaration Empty) :=
  (classes e refs).map Class.operation

theorem one_decl_per_ground_key (e : Fin n → Base) (refs : List (Ref n)) :
    ((groundDeclarations e refs).map Declaration.key).Nodup := by
  rw [groundDeclarations,List.map_map]
  exact mapped_nodup Class.key code_injective _ (unique_nodup _)

theorem represented (e : Fin n → Base) (refs : List (Ref n)) (x : Ref n) (here : x ∈ refs) :
    (specialise e x).operation ∈ groundDeclarations e refs :=
  List.mem_map.mpr ⟨specialise e x,(member_unique _ _).mpr (List.mem_map.mpr ⟨x,here,rfl⟩),rfl⟩

open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input)
open CommonEffectRequestGeneration (Declarations)

def findAt (x : Class) : List Class → Nat
  | [] => 0
  | a :: tail => if x = a then 0 else (findAt x tail) + 1

theorem findAt_exact (x : Class) (xs : List Class) (there : x ∈ xs) :
    xs[findAt x xs]? = some x := by
  induction xs with
  | nil => cases there
  | cons a tail ih =>
    unfold findAt
    split
    · rename_i same
      simp [same]
    · rename_i different
      have p := (List.mem_cons.mp there).resolve_left different
      exact ih p

def resolve (e : Fin n → Base) (refs : List (Ref n)) (x : Ref n) : Nat :=
  findAt (specialise e x) (classes e refs)

theorem resolve_exact (e : Fin n → Base) (refs : List (Ref n)) (x : Ref n) (p : x ∈ refs) :
    (groundDeclarations e refs)[resolve e refs x]? = some ((specialise e x).operation) := by
  have hit : specialise e x ∈ classes e refs :=
    (member_unique _ _).mpr (List.mem_map.mpr ⟨x,p,rfl⟩)
  have decoded := findAt_exact _ _ hit
  unfold groundDeclarations resolve
  rw [List.getElem?_map,decoded]
  rfl

theorem same_class_same_position (e : Fin n → Base) (refs : List (Ref n)) (x y : Ref n)
    (h : GroundMatch (value e) x y) : resolve e refs x = resolve e refs y := by
  have k := (code_faithful e x y).mpr h
  have eq := code_injective _ _ k
  simp [resolve,eq]

theorem different_class_different_position (e : Fin n → Base) (refs : List (Ref n)) (x y : Ref n)
    (px : x ∈ refs) (py : y ∈ refs) (no : ¬ GroundMatch (value e) x y) :
    resolve e refs x ≠ resolve e refs y := by
  intro same
  have ha := resolve_exact e refs x px
  rw [same,resolve_exact e refs y py] at ha
  have codeEq := congrArg Declaration.key (Option.some.inj ha).symm
  exact no ((code_faithful e x y).mp codeEq)

def sourceBody (idx : Nat) : Resolved 1 :=
  .lam (.handler .all idx (.request idx (.lit .unit)) (.var 0) (.app (.var 1) (.var 2)))

def groundInput (e : Fin n → Base) (refs : List (Ref n)) (active : Ref n) : Input 1 :=
  ⟨groundDeclarations e refs,[],sourceBody (resolve e refs active)⟩

theorem ground_admissible (e : Fin n → Base) (refs : List (Ref n)) (active : Ref n) :
    (groundInput e refs active).Admissible := by
  constructor
  · unfold groundInput groundDeclarations Declarations.wellKinded
    apply List.all_eq_true.mpr
    intro t p
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp p
    cases h : x.argument <;> rfl
  · exact one_decl_per_ground_key e refs

end Yulang.I143.C688.FiniteGroundFamilies
