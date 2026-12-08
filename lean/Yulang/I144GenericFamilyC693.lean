import Yulang.I144ClosedSignatureC693

/-! A packet is exact in an arbitrary semantic environment decoder. A saved
value may be a pair, record, variant, or variable, not just a lambda.
Witness types are fixed before a valuation is selected. -/
namespace Yulang.I144.C693.GenericFamily
open Yulang.I144.C692
open C690.FamilySemantics (le_trans)
open CommonEffectRecursiveSource (Typing Expr Binding BindingTyping)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I143.C688 Yulang.I143.C689
open Yulang.I141.C675 (Resolved)

abbrev Decoder (n s : Nat) (E : Type) := (Fin n → Common.Ty) → E → List (Binding s)

structure Packet (table : List (Decl n)) (E : Type)
    (Γ : Decoder n s E) (e : Expr s) where
  Param : Type
  check : (Fin n → Common.Ty) → E → Param → Prop
  read : (Fin n → Common.Ty) → E → Param → Computation
  exact : ∀ v x out, Typing (semantics table v) (Γ v x) e out ↔
    ∃ w, check v x w ∧ Comp.le Common.model (read v x w) out

def Saved (table : List (Decl n)) (s : Nat) (E : Type) :=
  Σ Γ : Decoder n s E, Σ rhs : Resolved s, Packet table E Γ rhs.embed

inductive Slot (table : List (Decl n)) (s : Nat) (E : Type) where
  | mono (value : (Fin n → Common.Ty) → E → Computation)
  | poly (capture : Saved table s E)

variable {table : List (Decl n)}
def Slot.decode : Slot table s E → (Fin n → Common.Ty) → E → Binding s
  | .mono value,v,e => .mono (value v e)
  | .poly saved,v,e => .poly saved.2.1.embed (saved.1 v e)

def decode (env : List (Slot table s E)) : Decoder n s E :=
  fun v e => env.map (fun slot => slot.decode v e)

def widen {Γ : Decoder n s E} (p : Packet table E Γ term) (f : A → E) :
    Packet table A (fun v a => Γ v (f a)) term :=
  ⟨p.Param,fun v e => p.check v (f e),fun v e => p.read v (f e),fun v e => p.exact v (f e)⟩

def Slot.shift : Slot table s E → Slot table s (Computation × E)
  | .mono value => .mono (fun v e => value v e.2)
  | .poly ⟨_Γ,rhs,p⟩ => .poly ⟨_,rhs,widen p Prod.snd⟩

def mono (env : List (Slot table s E)) : List (Slot table s (Computation × E)) :=
  .mono (fun _ p => p.1) :: env.map Slot.shift

def monoΓ (Γ : Decoder n s E) : Decoder n s (Computation × E) :=
  fun v e => .mono e.1 :: Γ v e.2

theorem shift_decode (env : List (Slot table s E)) :
    decode (env.map Slot.shift) = fun v p => decode env v p.2 := by
  funext v p
  induction env with
  | nil => rfl
  | cons a as ih =>
    cases a with
    | mono f => exact congrArg (List.cons (Binding.mono (f v p.2))) ih
    | poly z => obtain ⟨Δ,b,q⟩ := z; exact congrArg (List.cons (Binding.poly b.embed (Δ v p.2))) ih

theorem mono_decode (env : List (Slot table s E)) :
    decode (mono env) = monoΓ (decode env) := by
  funext v p
  exact congrArg (List.cons (.mono p.1)) (congrFun (congrFun (shift_decode env) v) p)

def castEnv {Γ Δ : Decoder n s E} (eq : Γ = Δ) (p : Packet table E Γ a) :
    Packet table E Δ a := eq ▸ p

theorem lookup_decode (env : List (Slot table s E)) (j : Nat) (slot : Slot table s E)
    (h : env[j]? = some slot) (v : Fin n → Common.Ty) (e : E) (out : Computation) :
    Typing (semantics table v) (decode env v e) (.var j) out ↔
      BindingTyping (semantics table v) (slot.decode v e) out := by
  rw [Typing.var_iff,CommonEffectRecursiveSource.BindingLookup]
  have look : (decode env v e)[j]? = some (slot.decode v e) := by simp [decode,List.getElem?_map,h]
  rw [look]
  constructor
  · rintro ⟨b,h,typed⟩
    obtain rfl := Option.some.inj h.symm
    exact typed
  · intro typed
    exact ⟨_,rfl,typed⟩

def useMono (env : List (Slot table s E)) (j : Nat) (value : (Fin n → Common.Ty) → E → Computation)
    (h : env[j]? = some (.mono value)) : Packet table E (decode env) (.var j) :=
  ⟨Unit,fun _ _ _ => True,fun v e _ => value v e,fun v e out =>
    (lookup_decode env j (.mono value) h v e out).trans
      ((BindingTyping.mono_iff _ _ _).trans ⟨fun h => ⟨(),trivial,h⟩,fun ⟨_,_,h⟩ => h⟩)⟩

def usePoly (env : List (Slot table s E)) (j : Nat) (z : Saved table s E)
    (h : env[j]? = some (.poly z)) : Packet table E (decode env) (.var j) :=
  ⟨z.2.2.Param,fun v e w => z.2.2.check v e w ∧ Common.rowLe (z.2.2.read v e w).2 Common.rowEmpty,
   fun v e w => pure (z.2.2.read v e w).1,
   by
    intro v e out
    apply (lookup_decode env j (.poly z) h v e out).trans
    change BindingTyping _ (.poly z.2.1.embed (z.1 v e)) out ↔ _
    rw [BindingTyping.poly_iff]
    constructor
    · rintro ⟨value,row⟩
      obtain ⟨w,valid,lower⟩ := (z.2.2.exact v e (pure out.1)).mp value
      exact ⟨w,⟨valid,lower.2⟩,lower.1,row⟩
    · rintro ⟨w,⟨valid,purity⟩,higher⟩
      exact ⟨(z.2.2.exact v e _).mpr ⟨w,valid,higher.1,purity⟩,higher.2⟩⟩

def chooseSlot (env : List (Slot table s E)) (j : Nat) :
    (x : Option (Slot table s E)) → env[j]? = x → Option (Packet table E (decode env) (.var j))
  | none, _ => none
  | some (.mono point), h => some (useMono env j point h)
  | some (.poly value), h => some (usePoly env j value h)

def var (env : List (Slot table s E)) (j : Nat) : Option (Packet table E (decode env) (.var j)) :=
  chooseSlot env j _ rfl

theorem chooseSlot_presence (env : List (Slot table s E)) (j : Nat) (slot : Option (Slot table s E))
    (h : env[j]? = slot) : (chooseSlot env j slot h).isSome = slot.isSome := by
  cases slot with
  | none => rfl
  | some s => cases s <;> rfl

theorem var_presence (env : List (Slot table s E)) (j : Nat) :
    (var env j).isSome = env[j]?.isSome := chooseSlot_presence env j _ rfl

end Yulang.I144.C693.GenericFamily
