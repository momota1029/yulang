import Fresh.EffectJointExecution

/-! A shallow arm covers one operation, resumes once with a typed
    reply and returns the continuation's result unchanged. It is
    reinstalled only when forwarding an unrelated operation. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint
open Defaults

structure Arm where
  op : Op
  answer : Int → op.Reply

variable {A : Type}

def Arm.handle (h : Arm) : Tree A → Tree A
  | .fail => .fail
  | .done a => .done a
  | .request o i k =>
    if e : h.op = o then k (e ▸ h.answer i)
    else .request o i fun x => h.handle (k x)

theorem Arm.matches_op (h : Arm) (i : Int) (k : h.op.Reply → Tree A) :
    h.handle (.request h.op i k) = k (h.answer i) := by
  simp [handle]

theorem Arm.pass (h : Arm) {o} (i : Int) (k : Op.Reply o → Tree A) (ne : h.op ≠ o) :
    h.handle (.request o i k) = .request o i fun x => h.handle (k x) := by
  simp [handle,ne]

theorem Arm.preserve (h : Arm) {row post} {t : Tree A} (ok : Tree.Safe row post t) :
    Tree.Safe row post (h.handle t) := by
  induction t with
  | fail => contradiction
  | done => exact ok
  | request o i k ih =>
    by_cases e : h.op = o
    · subst o
      rw [matches_op]
      exact ok.2 _
    · rw [pass _ _ _ e]
      exact ⟨ok.1,fun x => ih x (ok.2 x)⟩

theorem Arm.path (h : Arm) {t : Tree A} {ops v} (p : Path (h.handle t) ops v) :
    ∃ xs, Path t xs v ∧ ops = xs.erase h.op := by
  induction t generalizing ops with
  | fail => rw [handle] at p; cases p
  | done => rw [handle] at p; cases p; exact ⟨_,.done,rfl⟩
  | request o i k ih =>
    by_cases e : h.op = o
    · subst o
      rw [matches_op] at p
      exact ⟨_,.ask (h.answer i) p,(List.erase_cons_head _ _).symm⟩
    · rw [pass _ _ _ e] at p
      cases p with
      | ask x rest =>
        obtain ⟨xs,hit,rfl⟩ := ih x rest
        exact ⟨_,.ask x hit,(List.erase_cons_tail (by simpa using Ne.symm e)).symm⟩

theorem Bounded.handle (h : Arm) {row post} {t : Tree A} (ok : Bounded row post t) :
    Bounded (row.erase h.op) post (h.handle t) := by
  have bound {ops v} (p : Path (h.handle t) ops v) : ops.Sublist (row.erase h.op) := by
    obtain ⟨xs,path,rfl⟩ := h.path p
    exact (ok.order path).erase h.op
  exact ⟨tighten (h.preserve ok.safe) (fun p => (bound p).subset),fun p => bound p⟩

def handleAll (t : Tree A) : List Arm → Tree A
  | [] => t
  | h :: hs => handleAll (h.handle t) hs

def residual (ops : List Op) : List Arm → List Op
  | [] => ops
  | h :: hs => residual (ops.erase h.op) hs

theorem Bounded.stack (hs : List Arm) {row post} {t : Tree A} (ok : Bounded row post t) :
    Bounded (residual row hs) post (handleAll t hs) := by
  induction hs generalizing t row with
  | nil => exact ok
  | cons h _ ih => exact ih (ok.handle h)

theorem Bounded.empty {post} {t : Tree A} (ok : Bounded [] post t) :
    ∃ v, t = .done v ∧ post v := by
  have safe := ok.safe
  cases t with
  | fail => contradiction
  | done => exact ⟨_,rfl,safe⟩
  | request => cases safe.1

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint
