import Fresh.EffectCatchArms

/-! Dispatch uses a single ordered table for the entire catch.
    A hit gets the unmodified resumption. Only forwarding preserves
    the handler and the still pending normal return. -/
namespace Fresh.Effect.Branch
variable {n : Nat}

namespace Ops

def run (z : Zone n) (σ : Store n) (o : Mark n) (x : Nat) (next : Run n) : Ops n → Run n
  | [] => next
  | a :: as =>
    let tail := run z σ o x next as
    if o = origin z a.key then a.arm.run σ (payload x) tail else tail

theorem Typing.safe {Γ allow as s σ} (ty : Typing (n := n) Γ allow as s)
    (ok : Valid Γ σ) (z o x) {r : Summary n} {next : Run n}
    (fallback : removes as z o = false → r.OK next) :
    (s.merge r).OK (run z σ o x next as) := by
  induction ty with
  | nil => exact (fallback rfl).right _
  | @cons a as b rest perm head tail ih =>
    rw [show (b.merge rest).merge r = b.merge (rest.merge r) by
      simp [Summary.merge,List.append_assoc],run]
    split
    · rename_i hit
      apply a.arm.safe (x := payload x) head ok (bit_mem (x != 0))
      intro miss
      exact ih fun h => fallback (by simp [removes,Operation.not_total a miss] at h ⊢; exact h)
    · rename_i ne
      exact (ih fun h => fallback (by simp [removes,ne] at h ⊢; exact h)).right _

end Ops

structure Handler (n : Nat) where
  zone : Zone n
  allow : Permission
  ops : Ops n
  values : Option (Cases n) := none

namespace Handler
variable (h : Handler n)

def run (σ : Store n) : Run n → Run n
  | .ret x => Returns.run h.values σ x
  | .ask o v k =>
    Ops.run h.zone (σ.push k) o v (.ask o v fun i => run σ (k i)) h.ops

def result (input values arms : Summary n) : Summary n :=
  ⟨values.vals ++ arms.vals,
    Ops.residual h.ops h.zone input.row ++ (values.row ++ arms.row)⟩

theorem from_value {s a b : Summary n} {t} (ok : a.OK t) : (h.result s a b).OK t :=
  Trace.Fits.mono ok
    (fun _ m => List.mem_append_right _ (List.mem_append_left _ m))
    (fun _ ⟨v,eq,m⟩ => ⟨v,eq,List.mem_append_left _ m⟩)

theorem from_operation {s a b : Summary n} {t} (ok : (b.merge (h.result s a b)).OK t) :
    (h.result s a b).OK t := by
  apply Trace.Fits.mono ok
  · intro _ m
    exact (List.mem_append.mp m).elim
      (fun x => List.mem_append_right _ (List.mem_append_right _ x)) id
  · rintro _ ⟨v,eq,m⟩
    exact ⟨v,eq,(List.mem_append.mp m).elim (fun x => List.mem_append_right _ x) id⟩

theorem safe {Γ : Ctx n} {σ} {s a b : Summary n} (values : Returns.Typing Γ s.vals h.values a)
    (ops : Ops.Typing (Γ.push s) h.allow h.ops b) (ok : Valid Γ σ)
    {t} (input : s.OK t) : (h.result s a b).OK (h.run σ t) := by
  induction t with
  | ret x =>
    obtain ⟨v,rfl,m⟩ := input
    exact h.from_value (Returns.safe values ok m)
  | ask o v k ih =>
    apply h.from_operation
    apply ops.safe (ok.push input.2)
    intro miss
    exact ⟨List.mem_append_left _ ((Ops.retained ..).mpr ⟨input.1,miss⟩),
      fun i => ih i (input.2 i)⟩

end Handler
end Fresh.Effect.Branch
