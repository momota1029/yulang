import Yulang.GeneralDeclarativeI65I74SurfaceA2S4Kernel601

/-! Read the actual coalescer's layer template. The marker is a *syntactic*
hole in an auxiliary graph, not a type cast or a semantic identification
of an authored variant with a nominal type. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S4.Kernel
open RegularValueTypes RegularSchemeInference
open CommonNominalFullCarrier (Ty)
abbrev NRef := Nat ⊕ CommonNominalSyntax.State Common.Row
abbrev NLayer := CommonNominalSyntax.Layer Common.Row NRef

def marks (i : Fin n) : Layer Unit (Fin n) := .variant 0 i
def markerGraph (_ : Fin n) : Layer Unit (Fin n) := .bottom

def readTemplate (param : Fin n → Ty) : Layer Unit (Fin n ⊕ Fin n) → Option NLayer
  | .bottom => some .bottom
  | .top => some .top
  | .emptyRecord => some .emptyRecord
  | .union a b => do
    let l ← readTemplate param a
    let r ← readTemplate param b
    return .union l r
  | .inter a b => do
    let l ← readTemplate param a
    let r ← readTemplate param b
    return .inter l r
  | .record l (.inl i) tail => do
    let t ← readTemplate param tail
    return .record l (.inl i.val) t
  | .variant 0 (.inr i) => some ((param i).map Sum.inr)
  | _ => none

def actualTemplate (s : RegularSchemeInference.Scheme n Unit) (i : Fin n) : Layer Unit (Fin n ⊕ Fin n) :=
  s.instantiate markerGraph marks (.inl i)

def packSolvedAt (s : RegularSchemeInference.Scheme n Unit) (param : Fin n → Ty) (out : Fin n) : Option Ty := do
  let body ← (List.finRange n).mapM (fun i => readTemplate param (actualTemplate s i))
  return CommonNominalSyntax.graph Common.Row (.block body out.val)

def twoScheme (l : Nat) : RegularSchemeInference.Scheme 2 Unit := ⟨fieldGraph 0 1 l,twoCache,0⟩
def threeScheme (l : Nat) : RegularSchemeInference.Scheme 3 Unit := ⟨fieldGraph 0 1 l,threeCache,2⟩

theorem actual_two_state_template (l : Nat) :
    actualTemplate (twoScheme l) 0 =
      .union (.union (.record l (.inl 0) .emptyRecord) .bottom)
        (.union (.inter (.variant 0 (.inr 0)) .top) .bottom) ∧
    actualTemplate (twoScheme l) 1 = .record l (.inl 0) .emptyRecord :=
  ⟨rfl,rfl⟩

theorem actual_three_state_template (l : Nat) :
    actualTemplate (threeScheme l) 0 =
      .union (.union (.record l (.inl 0) .emptyRecord) (.union (.record l (.inl 0) .emptyRecord) .bottom))
        (.union (.inter (.variant 0 (.inr 0)) .top) (.union (.inter (.variant 0 (.inr 2)) .top) .bottom)) ∧
    actualTemplate (threeScheme l) 1 = .record l (.inl 0) .emptyRecord ∧
    actualTemplate (threeScheme l) 2 = actualTemplate (threeScheme l) 0 :=
  ⟨rfl,rfl,rfl⟩

def twoRetLayer (l : Nat) (p : Ty) : NLayer :=
  .union (.union (.record l (.inl 0) .emptyRecord) .bottom)
    (.union (.inter (p.map Sum.inr) .top) .bottom)

def threeRetLayer (l : Nat) (p q : Ty) : NLayer :=
  .union (.union (.record l (.inl 0) .emptyRecord)
      (.union (.record l (.inl 0) .emptyRecord) .bottom))
    (.union (.inter (p.map Sum.inr) .top) (.union (.inter (q.map Sum.inr) .top) .bottom))

def twoBody (l : Nat) (p : Ty) : List NLayer :=
  [twoRetLayer l p,.record l (.inl 0) .emptyRecord]

def threeBody (l : Nat) (p q : Ty) : List NLayer :=
  [threeRetLayer l p q,.record l (.inl 0) .emptyRecord,threeRetLayer l p q]

def pack (body : List NLayer) (i : Nat) : Ty :=
  CommonNominalSyntax.graph Common.Row (.block body i)

theorem actual_solver_emits_literal_packed_templates (l : Nat)
    (p₂ : Fin 2 → Ty) (p₃ : Fin 3 → Ty) :
    ((RegularSchemeInference.infer rowCheck (fieldGraph 0 1 l) twoEdges 0).bind
      fun s => packSolvedAt s p₂ 0) = some (pack (twoBody l (p₂ 0)) 0) ∧
    ((RegularSchemeInference.infer rowCheck (fieldGraph 0 1 l) threeEdges 2).bind
      fun s => packSolvedAt s p₃ 2) = some (pack (threeBody l (p₃ 0) (p₃ 2)) 2) := by
  have rhs := actual_regular_schemes_for_arbitrary_original_field l
  rw [rhs.1,rhs.2]
  exact ⟨rfl,rfl⟩

theorem actual_three_packed_return_and_item_share_the_layer (l : Nat) (p q : Ty) :
    pack (threeBody l p q) 0 = pack (threeBody l p q) 2 := rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S4.Kernel
