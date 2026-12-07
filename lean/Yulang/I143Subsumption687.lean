import Yulang.I143CapturedReadback687

/-! Weakening the final computation does not change the source
judgment's resolution, local binder identities, permission or row
transport. Neither inference nor a model candidate is a premise. -/
namespace Yulang.I143.C687.Subsumption
open CommonEffectRecursiveSource (Expr Typing Binding BindingTyping SemanticSignature)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I142.C677 (Input Declarative)

theorem comp_trans {a b c : Computation} (h : Comp.le Common.model a b) (k : Comp.le Common.model b c) :
    Comp.le Common.model a c :=
  ⟨Common.subtype_trans h.1 k.1,Common.rowLe_trans h.2 k.2⟩

theorem typing {S : List SemanticSignature} {Γ : List (Binding s)} {t : Expr s} {a b : Computation}
    (first : Typing S Γ t a) (le : Comp.le Common.model a b) : Typing S Γ t b := by
  revert le
  refine fun le => ?_
  refine Typing.rec (motive_1 := fun Γ t a _ => ∀ b, Comp.le Common.model a b → Typing S Γ t b)
    (motive_2 := fun bind a _ => ∀ b, Comp.le Common.model a b → BindingTyping S bind b)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ first b le
  · intros; rename_i lookup bind ih1 q le
    exact .var lookup (ih1 _ le)
  · intros; rename_i bound q le
    exact .lit (comp_trans bound le)
  · intros; rename_i body bound ih1 q le
    exact .lam body (comp_trans bound le)
  · intros; rename_i f x bound ih1 ih2 q le
    exact .app f x (comp_trans bound le)
  · intros; rename_i side v body ih1 ih2 q le
    exact .letValue side v (ih2 _ le)
  · intros; rename_i value body bound ih1 ih2 q le
    exact .letComputed value body (comp_trans bound le)
  · intros; rename_i c y n bound ih1 ih2 ih3 q le
    exact .branch c y n (comp_trans bound le)
  · intros; rename_i l r bound ih1 ih2 q le
    exact .pair l r (comp_trans bound le)
  · intros; rename_i body bound ih1 q le
    exact .fst body (comp_trans bound le)
  · intros; rename_i body bound ih1 q le
    exact .snd body (comp_trans bound le)
  · intros; rename_i bound q le
    exact .emptyRecord (comp_trans bound le)
  · intros; rename_i payload rest seen bound ih1 ih2 q le
    exact .record payload rest seen (comp_trans bound le)
  · intros; rename_i src fallback seen bound ih1 ih2 q le
    exact .recordDefault src fallback seen (comp_trans bound le)
  · intros; rename_i body bound ih1 q le
    exact .field body (comp_trans bound le)
  · intros; rename_i body bound ih1 q le
    exact .variant body (comp_trans bound le)
  · intros; rename_i decl payload val rows ih1 q le
    exact .request decl payload (Common.subtype_trans val le.1) (Common.rowLe_trans rows le.2)
  · intros; rename_i decl val rows ih1 q le
    exact .boundary decl (Common.subtype_trans val le.1) (Common.rowLe_trans rows le.2)
  · intros; rename_i decl allow closed returned cases result rows ih1 ih2 ih3 q le
    exact .handler decl allow closed returned cases (fun ls => Common.subtype_trans (result ls) le.1)
      (fun ls => Common.rowLe_trans (rows ls) le.2)
  · intros; rename_i decl allow closed returned cases result rows arms ih1 ih2 ih3 q le
    exact .multiHandler decl allow closed returned cases (Common.subtype_trans result le.1)
      (Common.rowLe_trans rows le.2) (fun k ls => comp_trans (arms k ls) le)
  · intros; rename_i decl allow closed returned cases result rows arms ih1 ih2 ih3 q le
    exact .partialHandler decl allow closed returned cases (Common.subtype_trans result le.1)
      (Common.rowLe_trans rows le.2) (fun k ls => comp_trans (arms k ls) le)
  · intros; rename_i bound q le; exact .mono (comp_trans bound le)
  · intros; rename_i value rows ih q le
    exact .poly (ih _ ⟨le.1,Common.rowLe_refl _⟩) (Common.rowLe_trans rows le.2)
  · intros; rename_i bound q le; exact .signature (comp_trans bound le)

theorem declarative (i : Input s) (a b : Computation) (h : Declarative i a)
    (le : Comp.le Common.model a b) : Declarative i b :=
  typing h le

theorem equivalent (i : Input s) (a b : Computation) (same : Common.CompEquivalent a b) :
    Declarative i a ↔ Declarative i b :=
  ⟨fun h => declarative i a b h ⟨same.1.1,same.2.1⟩,
    fun h => declarative i b a h ⟨same.1.2,same.2.2⟩⟩

end Yulang.I143.C687.Subsumption
