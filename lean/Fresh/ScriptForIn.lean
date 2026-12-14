import Fresh.ScriptCollectorCheck
import Yulang.LoopEffects

/-! §3c.1–2, §5. A loop consumes only visible control operations. The
    graph connects the Fold item to the callback input. Every execution
    prefix, including re-entry on redo and a suspended external request,
    respects the residual of the callback's signed row. -/
namespace Fresh.Effect.ScriptRows.ForIn
open CollectorCheck Yulang.LoopEffects Yulang.SignatureRequests
variable {n : Nat} {I C S E V : Type} {ext : Yulang.SignatureRequests.Signature Key}

structure Ops where
  stop : Key
  advance : Key
  restart : Key

def Ops.keys (s : Ops) := [s.stop,s.advance,s.restart]

def Ops.decode (s : Ops) (k : Key) : Operation Key :=
  if k = s.stop then .last else if k = s.advance then .next
  else if k = s.restart then .redo else .external k

variable (r : CollectorCheck.Report) (s : Ops)

def check :=
  r.check && decide s.keys.Nodup && CollectorCheck.Report.agrees r.removed (s.keys.filter r.mask.allows)

abbrev Occ (n : Nat) := Yulang.Directed.Occurrence (n+1) (Operation Key)

def encode (x : Mark n) : Occ n := ⟨s.decode x.key,(admit r.mask x).weight⟩

theorem capture (x : Mark n) :
    Yulang.Directed.Capturable Yulang.LoopEffects.handled (encode r s x) ↔
      ∃ k ∈ s.keys.filter r.mask.allows, x = raw k := by
  have member (k : Key) : s.decode k ∈ Yulang.LoopEffects.handled ↔ k ∈ s.keys := by
    unfold Ops.decode
    split
    · next a => simp [a,Ops.keys,Yulang.LoopEffects.handled]
    split
    · next b => simp [b,Ops.keys,Yulang.LoopEffects.handled]
    split <;> simp_all [Ops.keys,Yulang.LoopEffects.handled]
  change (s.decode x.key ∈ Yulang.LoopEffects.handled ∧ ∀ i, (admit r.mask x).weight i = 0) ↔ _
  rw [member]
  constructor
  · rintro ⟨m,w⟩
    obtain ⟨eq,allowed⟩ := (admit_raw r.mask x x.key).mp (Mark.ext rfl w)
    exact ⟨x.key,List.mem_filter.mpr ⟨m,allowed⟩,eq⟩
  · rintro ⟨k,m,h⟩
    obtain ⟨ok,allowed⟩ := List.mem_filter.mp m
    have eq := (admit_raw r.mask x k).mpr ⟨h,allowed⟩
    rw [eq,h]
    exact ⟨ok,fun _ => rfl⟩

theorem residual (ok : check r s = true) (row : Row n) (x : Mark n) :
    r.forced row x ↔ row x ∧ ¬ Yulang.Directed.Capturable Yulang.LoopEffects.handled (encode r s x) := by
  simp only [check,Bool.and_eq_true,CollectorCheck.Report.agrees_iff] at ok
  rw [r.rows_exact ok.1.1,capture]
  simp [Report.printed,ok.2]

def allowed (row : Row n) (o : Occ n) := ∃ x, row x ∧ encode r s x = o

abbrev Config (n : Nat) (ext : Yulang.SignatureRequests.Signature Key) (I C S V : Type) :=
  Configuration (n+1) ext I C S V

variable (m : Machine (n+1) ext I C S E V) (row : Row n) (item : I → Prop)

def valid (c : Config n ext I C S V) :=
  match c.control with
  | .body i _ t => item i ∧ t.AllRequests (allowed r s row)
  | _ => True

def suspended (c : Config n ext I C S V) :=
  match c.control with
  | .body _ _ (.request o _ _) => allowed r s (r.forced row) o
  | _ => False

def accepts (out : Outcome (n+1) ext I C S V) :=
  match out with
  | .exhausted c => valid r s row item c
  | .blocked c => suspended r s row c
  | .returned _ _ => True

theorem pending (ok : check r s = true) {c : Config n ext I C S V}
    (stuck : Pending m c) (inv : valid r s row item c) : suspended r s row c := by
  have pass (o : Occ n) (hidden : ¬ Yulang.Directed.Capturable Yulang.LoopEffects.handled o)
      (a : allowed r s row o) : allowed r s (r.forced row) o := by
    obtain ⟨x,mem,rfl⟩ := a
    exact ⟨x,(residual r s ok row x).mpr ⟨mem,hidden⟩,rfl⟩
  cases stuck with
  | last _ _ _ h | next _ _ _ h | redo _ _ _ h => exact pass _ h inv.2.1
  | external => exact pass _ (by simp [Yulang.Directed.Capturable,Yulang.LoopEffects.handled]) inv.2.1

/-- An arbitrary responder may keep mutable state. Every emitted event
    must witness a permitted external operation. The cursor need not be
    finite, and the observation bound is never a termination premise. -/
theorem execution (ok : check r s = true) (domain : I → Prop)
    (elements : r.elements item domain)
    (pull : ∀ c i rest, m.nextItem c = some (i,rest) → item i)
    (body : ∀ i, domain i → (m.body i).AllRequests (allowed r s row))
    (observed : E → Prop)
    (reply : ∀ k w p st a, m.interpret ⟨k,w⟩ p st = some a →
      allowed r s (r.forced row) ⟨.external k,w⟩ → observed a.event)
    (fuel : Nat) (state : S) (cursor : C) :
    let report := m.run fuel ⟨state,.pull cursor⟩
    (∀ e ∈ report.trace, observed e) ∧ accepts r s row item report.outcome := by
  have inside := (r.elements_exact (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).1 item domain).mp elements
  have all {c : Config n ext I C S V} {steps trace out} (run : Prefix m steps c trace out)
      (inv : valid r s row item c) :
      (∀ e ∈ trace, observed e) ∧ accepts r s row item out := by
    induction run with
    | cutoff => exact ⟨by simp,inv⟩
    | returned => exact ⟨by simp,trivial⟩
    | blocked h => exact ⟨by simp,pending r s m row item ok h inv⟩
    | progress step _ ih =>
      cases step with
      | exhausted | returned | last | next => exact ih trivial
      | enter h =>
        have mem := pull _ _ _ h
        exact ih ⟨mem,body _ (inside _ mem)⟩
      | redo => exact ih ⟨inv.1,body _ (inside _ inv.1)⟩
      | external k w p _ a h =>
        have rest := ih ⟨inv.1,inv.2.2 a.value⟩
        have extOk : allowed r s (r.forced row) ⟨.external k,w⟩ := by
          obtain ⟨x,hx,eq⟩ := inv.2.1
          refine ⟨x,(residual r s ok row x).mpr ⟨hx,?_⟩,eq⟩
          rw [eq]
          simp [Yulang.Directed.Capturable,Yulang.LoopEffects.handled]
        exact ⟨List.forall_mem_cons.mpr ⟨reply k w p _ a h extOk,rest.1⟩,rest.2⟩
  exact all (run_prefix m fuel ⟨state,.pull cursor⟩) trivial

end Fresh.Effect.ScriptRows.ForIn
