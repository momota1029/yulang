import Yulang.GeneralDeclarativeI65I74SurfaceA2I118Syntax620
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RoleOrder613

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
open SurfaceA1Goal570 (Span Located Head Operand key listKey receiverType itemType)

inductive Demand where
  | root (method : String)
  | child (role item : String)
  deriving DecidableEq, Repr

structure SeatMark where
  owner : Nat
  ordinal : Nat
  hit : Bool
  deriving DecidableEq, Repr

def WrittenImplAt (f : File2) (i : Nat) (a : Located Row) (d : Impl) : Prop :=
  f.rows[i]? = some a ∧ a.value.base = .impl d

def AtSeat (f : File2) (demand : Demand) (m : SeatMark) : Prop :=
  ∃ a d, WrittenImplAt f m.owner a d ∧ m.ordinal = I116.priorImplCount f.base m.owner ∧
    match demand with
    | .root method =>
      (∃ i r, atStmt f.base i = some (.role r) ∧ r.name = d.role ∧ r.method = method) ∧
      (m.hit = true ↔ ∃ v, d.head = .list v)
    | .child role item => d.role = role ∧ (m.hit = true ↔ d.head = .named item)

/-- No output text or preselected role is used to define seats. The root
retains the false seats even of a method owner with no matching head. -/
def ExactTape (f : File2) (g : Demand) (ms : List SeatMark) : Prop :=
  ms.Pairwise (fun a b => a.owner < b.owner) ∧
  ∀ m, m ∈ ms ↔ AtSeat f g m

/-- The selected seat is the only head match in its complete source
roster. Competing method owners are therefore handled before output. -/
def SourceWinner (f : File2) (g : Demand) (i : Nat) : Prop :=
  (∃ m, m.owner = i ∧ m.hit = true ∧ AtSeat f g m) ∧
  ∀ m, AtSeat f g m → m.hit = true → m.owner = i

def readImpl (f : File2) (i : Nat) : Option (Located Row × Impl) := do
  let a ← f.rows[i]?
  let .impl d := a.value.base | none
  return (a,d)

def scanMark (f : File2) (g : Demand) (i : Nat) : Option SeatMark := do
  let (_,d) ← readImpl f i
  let m := I116.priorImplCount f.base i
  match g with
  | .root method =>
    if (roles f.base).any (fun r => r.name == d.role && r.method == method) then
      return ⟨i,m,(match d.head with | .list _ => true | _ => false)⟩
    else none
  | .child role item =>
    if d.role == role then return ⟨i,m,d.head == .named item⟩ else none

def tape (f : File2) (g : Demand) : List SeatMark :=
  (List.range f.rows.length).filterMap (scanMark f g)

def winner (t : List SeatMark) : Option Nat :=
  match t.filter SeatMark.hit with
  | [m] => some m.owner
  | _ => none

inductive SiteIndex where
  | parent | first | second
  deriving DecidableEq, Repr

/-- The complete older band is untouched. The second literal where
gets a disjoint per-owner band; source clauses are not merged. -/
def address (n i : Nat) : SiteIndex → Nat
  | .parent => S2.slotId n i .implResult
  | .first => S2.slotId n i .whereResult
  | .second => 6*n+i

theorem first_site_has_original_address (n i : Nat) :
    address n i .first = S2.slotId n i .whereResult := rfl

theorem addresses_are_fresh {n i : Nat} (_hi : i < n) (s : SiteIndex) :
    4*n ≤ address n i s := by
  cases s <;> simp [address,S2.slotId,S2.OutputKind.bit] <;> omega

theorem ground_input_slots_are_separate {n i q : Nat} (hq : q < n) (s : SiteIndex) :
    address n i s ≠ receiverType q ∧ address n i s ≠ itemType q := by
  cases s <;> simp [address,S2.slotId,S2.OutputKind.bit,receiverType,itemType] <;> omega

theorem reservation_is_injective {n i j : Nat} (hi : i < n) (hj : j < n) {s t : SiteIndex}
    (h : address n i s = address n j t) : i = j ∧ s = t := by
  cases s <;> cases t <;> simp [address,S2.slotId,S2.OutputKind.bit] at * <;> omega

structure ClaimedWrite where
  owner : Nat
  site : SiteIndex
  span : Span
  slot : Nat
  value : Nat
  deriving DecidableEq, Repr

def whereWrite (n owner : Nat) (second : Bool) (span : Span) (value : Nat) : ClaimedWrite :=
  let s := if second then SiteIndex.second else SiteIndex.first
  ⟨owner,s,span,address n owner s,value⟩

def rootWrite (n owner : Nat) (span : Span) (value : Nat) : ClaimedWrite :=
  ⟨owner,.parent,span,address n owner .parent,value⟩

inductive Ground where
  | nominal (row : Nat)
  | singletonList (itemRow : Nat)
  deriving DecidableEq, Repr

abbrev AfterState := List (Nat × Ground)

def stateAfter (q item : Nat) (ws : List ClaimedWrite) : AfterState :=
  [(receiverType q,.singletonList item),(itemType q,.nominal item)] ++
    ws.map (fun w => (w.slot,.nominal w.value))

def lookup (st : AfterState) (slot : Nat) : Option Ground :=
  (st.find? (fun x => x.1 == slot)).map Prod.snd

/-- Read actual assigned values at each raw destination after the
nominal writes, rather than assuming the state fits. -/
def Fits (q item : Nat) (ws : List ClaimedWrite) (st : AfterState) : Prop :=
  lookup st (receiverType q) = some (.singletonList item) ∧
  lookup st (itemType q) = some (.nominal item) ∧
  ∀ w ∈ ws, lookup st w.slot = some (.nominal w.value)

def fitCheck (q item : Nat) (ws : List ClaimedWrite) (st : AfterState) : Bool :=
  lookup st (receiverType q) == some (.singletonList item) &&
  lookup st (itemType q) == some (.nominal item) &&
  ws.all (fun w => lookup st w.slot == some (.nominal w.value))

theorem fit_check_iff {q item : Nat} {ws : List ClaimedWrite} {st : AfterState} :
    fitCheck q item ws st = true ↔ Fits q item ws st := by
  simp [fitCheck,Fits,List.all_eq_true,Bool.and_eq_true,and_assoc]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
