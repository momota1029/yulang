import FallbackExact657

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
open I133

namespace C657Fallback

/-- Separate optional source-body observation. It requires a unique
selected physical head; it never participates in election. No compiler
dictionary, earlier producer, or value wire is manufactured here. -/
def readClosedFallbackMember657 (files : List OriginalFile) (q : OriginalOccurrence) :
    Option LiteralMember654 := do
  let .kept h ← runClosedLiteralFallback657 files q | none
  let f ← readFrontier655 files q
  let st ← readUpperStatic655 files f.entry q
  let m ← unique ((binaryStaticImpls st.methods).filter fun m =>
    readClosedFallbackHead f.entry m == some h)
  selectLiteralMember files f.entry ⟨h,[],m⟩ st.terminal.parts.method

/-- Inductive exact filter which preserves the authored order and the
physical row identity rather than matching by a short name. -/
inductive ClosedImplForHead (e : ReadEntry) (h : HeadRead) :
    List ImplMethods → List ImplMethods → Prop where
  | nil : ClosedImplForHead e h [] []
  | keep {m ms out} : ClosedFallbackHeadWritten e m h →
      ClosedImplForHead e h ms out → ClosedImplForHead e h (m::ms) (m::out)
  | skip {m ms out} : ¬ClosedFallbackHeadWritten e m h →
      ClosedImplForHead e h ms out → ClosedImplForHead e h (m::ms) out

theorem closed_impl_for_head_exact657 (e : ReadEntry) (h : HeadRead) (ms out : List ImplMethods) :
    ms.filter (fun m => readClosedFallbackHead e m == some h) = out ↔
      ClosedImplForHead e h ms out := by
  constructor
  · intro eq
    subst out
    induction ms with
    | nil => exact .nil
    | cons m rest ih =>
      cases test : readClosedFallbackHead e m == some h with
      | false =>
        rw [List.filter_cons_of_neg (by simp [test])]
        exact .skip (fun w => by
          have yes := (closed_fallback_head_exact657 _ _ _).mpr w
          simp [yes] at test) ih
      | true =>
        have k := ClosedImplForHead.keep ((closed_fallback_head_exact657 _ _ _).mp (beq_iff_eq.mp test)) ih
        simpa [List.filter_cons,test] using k
  · intro proof
    induction proof with
    | nil => rfl
    | @keep m _ _ source _ ih =>
      have eq := (closed_fallback_head_exact657 _ _ _).mpr source
      simp [eq,ih]
    | @skip m _ _ source _ ih =>
      have no : ¬ (readClosedFallbackHead e m == some h) = true := fun w =>
        source ((closed_fallback_head_exact657 _ _ _).mp (beq_iff_eq.mp w))
      simp [no,ih]

def ClosedFallbackMemberWritten657 (files : List OriginalFile) (q : OriginalOccurrence)
    (out : LiteralMember654) : Prop :=
  ∃ h f st m, ClosedLiteralFallbackWritten657 files q (.kept h) ∧
    FrontierWritten655 files q f ∧ UpperStaticWritten655 files f.entry q st ∧
    ClosedImplForHead f.entry h (binaryStaticImpls st.methods) [m] ∧
    LiteralSelectionWritten files f.entry ⟨h,[],m⟩ st.terminal.parts.method out

theorem closed_fallback_member_exact657 (files : List OriginalFile) (q : OriginalOccurrence)
    (out : LiteralMember654) :
    readClosedFallbackMember657 files q = some out ↔ ClosedFallbackMemberWritten657 files q out := by
  constructor
  · intro report
    unfold readClosedFallbackMember657 at report
    obtain ⟨r,rr,rest⟩ := Option.bind_eq_some_iff.mp report
    cases r <;> try contradiction
    rename_i h
    obtain ⟨f,rf,a⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨st,rs,b⟩ := Option.bind_eq_some_iff.mp a
    obtain ⟨m,rm,c⟩ := Option.bind_eq_some_iff.mp b
    exact ⟨h,f,st,m,(closed_literal_fallback_exact657 _ _ _).mp rr,
      (frontier_exact655 _ _ _).mp rf,(upper_static_exact655 _ _ _ _).mp rs,
      (closed_impl_for_head_exact657 _ _ _ _).mp ((unique_exact _ _).mp rm),
      (select_literal_exact _ _ _ _ _).mp c⟩
  · rintro ⟨h,f,st,m,decision,front,static,head,member⟩
    have elected := (closed_literal_fallback_exact657 _ _ _).mpr decision
    have rf := (frontier_exact655 _ _ _).mpr front
    have rs := (upper_static_exact655 _ _ _ _).mpr static
    have rm := (unique_exact _ _).mpr ((closed_impl_for_head_exact657 _ _ _ _).mpr head)
    have body := (select_literal_exact _ _ _ _ _).mpr member
    simp [readClosedFallbackMember657,elected,rf,rs,rm,body]

#print axioms closed_impl_for_head_exact657
#print axioms closed_fallback_member_exact657
end C657Fallback
