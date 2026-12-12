import Fresh.EffectLinkRecSource
import Fresh.EffectLinkEmbed

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
open Yulang Fresh.Interval

open Defaults
variable {S : Type}

theorem embed_instance (e : Joint.Block) (ρ n) (tg : Graph 0 S) (target : Layer 0 S) (row) :
    (embed e).Instance ρ n tg target row ↔ e.Instance n tg target row := by
  constructor
  · rintro ⟨T,m,v,f,z,emb,h,sub⟩
    exact ⟨T,m,_,f,_,emb,(embed_typing ..).mp h,sub⟩
  · rintro ⟨T,m,v,f,z,emb,h,sub⟩
    exact ⟨T,m,v ∘ move (embed_size e),f,move (embed_size e).symm z,emb,
      (embed_typing ..).mpr h,sub⟩

theorem embed_principal (e : Joint.Block) (ρ n) (tg : Graph 0 S) (target : Layer 0 S) (row) :
    (∃ r ∈ (embed e).pruned, r.Offers ρ ∧ r.report.remaining = n ∧
      r.report.answer.types.Instance Structural.rowLe tg target ∧ r.report.row ⊆ row) ↔
      ∃ a, e.infer = some a ∧ a.remaining = n ∧
        a.answer.types.Instance Structural.rowLe tg target ∧ a.row ⊆ row := by
  rw [Block.pruned_eq,Block.principal,e.principal,embed_instance]

theorem embed_rejection (e : Joint.Block) : (embed e).pruned = [] ↔ e.infer = none := by
  rw [Block.pruned_eq,Block.failed,e.failed]
  exact not_congr (embed_hasSolution e)

theorem assoc {α β γ} (t : Tree α) (f : α → Tree β) (g : β → Tree γ) :
    (t.bind f).bind g = t.bind (fun v => (f v).bind g) := by
  induction t with
  | fail | done => rfl
  | request o i k ih => exact congrArg (Tree.request o i) (funext ih)

theorem embed_exec (f : Joint.Function) (b : Poly.Uses) (impl env frame) :
    (embedUses f b).run impl env frame =
      (Joint.execute f env frame b).bind (fun r => .done (some r)) := by
  induction b generalizing frame with
  | result i => simp only [embedUses,Uses.run,Joint.execute]; cases frame i <;> rfl
  | call _ _ _ ih | letVal _ _ _ ih | apply _ _ _ _ ih =>
    simp only [embedUses,Uses.run,Joint.execute,assoc,ih] <;> rfl

theorem embed_run (e : Joint.Block) (impl) :
    (embed e).run impl = e.run.bind (fun r => .done (some r)) :=
  embed_exec e.fn e.body impl _ _

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
