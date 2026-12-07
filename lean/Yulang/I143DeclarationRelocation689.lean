import Yulang.I143FamilyFrame689

/-! Moving declaration positions is separate from renaming family
binders. Only the resolver's two relevant table lookups need agree;
unread declarations and presentation order do not enter the scheme. -/
namespace Yulang.I143.C689.DeclarationRelocation
open Yulang.I143.C688
open SymbolicEntry (Input Sites Outcome author readSites discover infer)
open Common (Ty)

def move (σ : Nat → Nat) (a : Sites) : Sites := ⟨σ a.request,σ a.handler⟩

def placed (σ : Nat → Nat) (newTable : List (SymbolicCenter.Ref n)) (a : Sites) : Input n :=
  ⟨newTable,author (move σ a)⟩

def relocate (σ : Nat → Nat) (newTable : List (SymbolicCenter.Ref n)) (i : Input n) : Option (Input n) :=
  (readSites i.ast).map (placed σ newTable)

def moveReturn (σ : Nat → Nat) (a : SymbolicEntry.Alternative n) : SymbolicEntry.Alternative n :=
  ⟨a.active,move σ a.sites,author (move σ a.sites)⟩

def carry (σ : Nat → Nat) (fresh : Input n) : Outcome n → Outcome n
  | .symbolic a => .symbolic (moveReturn σ a)
  | .deferred _ => .deferred fresh

def preserves (σ : Nat → Nat) (a : Sites) (orig newTable : List (SymbolicCenter.Ref n)) : Prop :=
  newTable[σ a.request]? = orig[a.request]? ∧ newTable[σ a.handler]? = orig[a.handler]?

theorem returns_unchanged_reference (σ : Nat → Nat) (table : List (SymbolicCenter.Ref n))
    (i : Input n) (a : Sites) (read : readSites i.ast = some a)
    (stable : preserves σ a i.table table) :
    infer (placed σ table a) = carry σ (placed σ table a) (infer i) := by
  have newRead : readSites (placed σ table a).ast = some (move σ a) :=
    SymbolicEntry.read_written _
  have hn : (placed σ table a).table[(move σ a).request]? = i.table[a.request]? := stable.1
  have hh : (placed σ table a).table[(move σ a).handler]? = i.table[a.handler]? := stable.2
  unfold infer
  simp only [discover,read,newRead,hn,hh]
  cases x : i.table[a.request]? <;> cases y : i.table[a.handler]? <;> try rfl
  rename_i left right
  by_cases same : left = right
  · simp [same,moveReturn,placed,carry]
  · simp [same,carry]

theorem same_symbols (σ : Nat → Nat) (a : SymbolicEntry.Alternative n) (v : Fin n → Ty) :
    (moveReturn σ a).scheme v = a.scheme v := rfl

theorem uniform_invariant (σ : Nat → Nat) (table : List (SymbolicCenter.Ref n))
    (i : Input n) (a : Sites) (read : readSites i.ast = some a) (stable : preserves σ a i.table table) :
    SymbolicTyping.Uniform (placed σ table a) ↔ SymbolicTyping.Uniform i := by
  rw [← SymbolicTyping.returns_iff_uniform,← SymbolicTyping.returns_iff_uniform,
    returns_unchanged_reference σ table i a read stable]
  cases h : infer i with
  | symbolic b => exact ⟨fun _ => ⟨b,rfl⟩,fun _ => ⟨moveReturn σ b,rfl⟩⟩
  | deferred j =>
    constructor <;> rintro ⟨w,bad⟩ <;> cases bad

end Yulang.I143.C689.DeclarationRelocation
