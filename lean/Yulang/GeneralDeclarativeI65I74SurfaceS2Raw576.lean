import Yulang.GeneralDeclarativeI65I74SurfaceS2Source576
import Yulang.GeneralDeclarativeI65I74SurfaceS2Boundary575

/-! Literal constraints before solving; every row is enumerated from the
unmodified located file. The source judgments below are the C570 ones. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.Raw576
open Yulang.GeneralDeclarativeHead320 (Equation)
open Source576

def recursiveRowAt (x : Located Statement × Nat) : Option (Nat × Located Statement × RecBinder) :=
  match x.1.value with
  | .recursive r => some (x.2,x.1,r)
  | _ => none

def recursiveRows (f : File) : List (Nat × Located Statement × RecBinder) :=
  f.statements.zipIdx.filterMap recursiveRowAt

theorem recursiveRows_exact {f : File} {i : Nat} {s : Located Statement} {r : RecBinder} :
    (i,s,r) ∈ recursiveRows f ↔ f.statements[i]? = some s ∧ s.value = .recursive r := by
  unfold recursiveRows
  constructor
  · rintro h
    obtain ⟨⟨row,j⟩,mem,tag⟩ := List.mem_filterMap.mp h
    cases hr : row.value <;> simp [recursiveRowAt,hr] at tag
    obtain ⟨rfl,rfl,rfl⟩ := tag
    exact ⟨List.mem_zipIdx_iff_getElem?.mp mem,hr⟩
  · rintro ⟨loc,tag⟩
    exact List.mem_filterMap.mpr ⟨(s,i),List.mem_zipIdx_iff_getElem?.mpr loc,by simp [recursiveRowAt,tag]⟩

theorem original_get_row {f : File} {i : Nat} {v : Statement} (hv : atStmt f i = some v) :
    ∃ s, f.statements[i]? = some s ∧ s.value = v := by
  unfold atStmt at hv
  cases h : f.statements[i]? with
  | none => simp [h] at hv
  | some s => exact ⟨s,rfl,by simpa only [h,Option.map_some,Option.some.injEq] using hv⟩

theorem original_rec_row {f : File} {i : Nat} {r : RecBinder} :
    RecAt f i r ↔ ∃ s, (i,s,r) ∈ recursiveRows f := by
  constructor
  · intro h
    obtain ⟨s,loc,isr⟩ := original_get_row h
    exact ⟨s,recursiveRows_exact.mpr ⟨loc,isr⟩⟩
  · rintro ⟨s,h⟩
    obtain ⟨hl,hr⟩ := recursiveRows_exact.mp h
    simp [RecAt,atStmt,hl,hr]

def recursiveReceipt (i : Nat) (s : Located Statement) (r : RecBinder) : RecTyping :=
  ⟨i,r.param,intAnnotationSpan s r,.intParam,returned i,rhsType i,labelKey r.field⟩

def recursiveReceipts (f : File) : List RecTyping :=
  (recursiveRows f).map fun (i,s,r) => recursiveReceipt i s r

theorem recursiveReceipt_written {f : File} {i : Nat} {s : Located Statement} {r : RecBinder}
    (sc : SyntaxScope f) (loc : f.statements[i]? = some s) (hr : s.value = .recursive r) :
    WrittenRec f (recursiveReceipt i s r) := by
  have ⟨hs,hb⟩ := actual_recursive_int_written sc loc hr
  refine ⟨s,r,loc,hr,rfl,rfl,hs,hb,rfl,rfl,rfl,?_,rfl⟩
  simp only [returned,rhsType,recursiveReceipt]
  omega

theorem recursiveReceipts_exact {f : File} (sc : SyntaxScope f) (entry : RecTyping) :
    entry ∈ recursiveReceipts f ↔ WrittenRec f entry := by
  constructor
  · intro h
    obtain ⟨⟨i,s,r⟩,hm,rfl⟩ := List.mem_map.mp h
    obtain ⟨loc,hr⟩ := recursiveRows_exact.mp hm
    exact recursiveReceipt_written sc loc hr
  · intro h
    have hwritten := h
    obtain ⟨s,r,loc,hr,_⟩ := h
    have hw := recursiveReceipt_written sc loc hr
    have he := one_written_recursive_receipt_per_owner hwritten hw (by rfl)
    exact List.mem_map.mpr ⟨(entry.owner,s,r),recursiveRows_exact.mpr ⟨loc,hr⟩,he.symm⟩

theorem recursiveReceipts_nodup (f : File) : (recursiveReceipts f).Nodup := by
  have hp : (recursiveRows f).Pairwise (fun a b => a.1 < b.1) := by
    unfold recursiveRows
    refine (Emit574.zip_original_ordinal_order f.statements).filterMap recursiveRowAt ?_
    intro a b hab ga ha gb hb
    cases h₀ : a.1.value <;> simp [recursiveRowAt,h₀] at ha
    cases h₁ : b.1.value <;> simp [recursiveRowAt,h₁] at hb
    subst ga; subst gb
    exact hab
  unfold recursiveReceipts
  refine hp.map _ ?_
  rintro ⟨i,s,r⟩ ⟨j,t,q⟩ hij eq
  have same : i = j := congrArg RecTyping.owner eq
  omega

def itemEquation (q : Nat) : Nat ⊕ Nat → Option Equation
  | .inl i => some (NamedItemRow q i)
  | .inr _ => none

def itemIntervals (q : Nat) : Nat ⊕ Nat → List (Nat × Nat)
  | .inl _ => []
  | .inr i => [(returned i,itemType q),(itemType q,returned i)]

def equations (f : File) (q : Nat) (c : Call) : List Equation :=
  RootRow q :: ((sourceItems f c.item.value).filterMap (itemEquation q) ++
    (recursiveRows f).map fun (i,_,r) => RecRhsRow i r)

def intervals (f : File) (q : Nat) (c : Call) : List (Nat × Nat) :=
  ((recursiveRows f).map fun (i,_,_) => (rhsType i,returned i)) ++
    (sourceItems f c.item.value).flatMap (itemIntervals q)

private theorem exact_named_equation {f : File} {q : Nat} {o : Operand} {e : Equation} :
    e ∈ (sourceItems f o).filterMap (itemEquation q) ↔
      ∃ i, SourceItem f o (.inl i) ∧ e = NamedItemRow q i := by
  constructor
  · intro h
    obtain ⟨a,mem,tag⟩ := List.mem_filterMap.mp h
    cases a with
    | inl i => exact ⟨i,mem,(Option.some.inj tag).symm⟩
    | inr i => contradiction
  · rintro ⟨i,h,rfl⟩
    exact List.mem_filterMap.mpr ⟨.inl i,h,rfl⟩

theorem equations_exact (f : File) (q : Nat) (c : Call) (e : Equation) :
    e ∈ equations f q c ↔ SourceEquation f q c e := by
  simp only [equations,SourceEquation,List.mem_cons,List.mem_append,exact_named_equation]
  suffices h : (e ∈ (recursiveRows f).map fun (i,_,r) => RecRhsRow i r) ↔
      ∃ i r, RecAt f i r ∧ e = RecRhsRow i r from or_congr Iff.rfl (or_congr Iff.rfl h)
  constructor
  · intro h
    obtain ⟨⟨i,s,r⟩,hm,he⟩ := List.mem_map.mp h
    exact ⟨i,r,original_rec_row.mpr ⟨s,hm⟩,he.symm⟩
  · rintro ⟨i,r,hr,rfl⟩
    obtain ⟨s,hs⟩ := original_rec_row.mp hr
    exact List.mem_map.mpr ⟨(i,s,r),hs,rfl⟩

private theorem exact_item_intervals {f : File} {q : Nat} {o : Operand} {e : Nat × Nat} :
    e ∈ (sourceItems f o).flatMap (itemIntervals q) ↔
      ∃ i, SourceItem f o (.inr i) ∧ (e = (returned i,itemType q) ∨ e = (itemType q,returned i)) := by
  constructor
  · intro h
    obtain ⟨a,mem,tag⟩ := List.mem_flatMap.mp h
    cases a with
    | inl i => simp [itemIntervals] at tag
    | inr i => exact ⟨i,mem,by simpa [itemIntervals] using tag⟩
  · rintro ⟨i,h,k⟩
    exact List.mem_flatMap.mpr ⟨.inr i,h,by simpa [itemIntervals] using k⟩

theorem intervals_exact (f : File) (q : Nat) (c : Call) (e : Nat × Nat) :
    e ∈ intervals f q c ↔ SourceInterval f q c e := by
  simp only [intervals,SourceInterval,List.mem_append,exact_item_intervals]
  suffices a : (e ∈ (recursiveRows f).map fun (i,_,_) => (rhsType i,returned i)) ↔
      ∃ i r, RecAt f i r ∧ e = (rhsType i,returned i) from or_congr a Iff.rfl
  constructor
  · intro h
    obtain ⟨⟨i,s,r⟩,hm,he⟩ := List.mem_map.mp h
    exact ⟨i,r,original_rec_row.mpr ⟨s,hm⟩,he.symm⟩
  · rintro ⟨i,r,hr,rfl⟩
    obtain ⟨s,hs⟩ := original_rec_row.mp hr
    exact List.mem_map.mpr ⟨(i,s,r),hs,rfl⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.Raw576
