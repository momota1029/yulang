import Yulang.GeneralDeclarativeI65I74SurfaceLexicalOrdering592

/-! A focused equality check for the recorded link field, separate
from both typing and selection. It does not check the other tape fields. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
namespace Lexical592

def ValidLinkField (f : File) (ls : List Link) : Prop :=
  ls.Pairwise Link.before ∧ ∀ l, l ∈ ls ↔ OriginalLink f l

def checkLinkField (f : File) (t : Tape) : Bool :=
  decide (t.links = Emit574.linkCatalog f)

private theorem before_asym (a b : Link) (ab : a.before b) (ba : b.before a) : False := by
  unfold Link.before at ab ba
  rcases ab with h | ⟨h,h'⟩ <;> rcases ba with k | ⟨k,k'⟩ <;> omega

theorem valid_link_field_iff_exact_catalog (f : File) (ls : List Link) :
    ValidLinkField f ls ↔ ls = Emit574.linkCatalog f := by
  constructor
  · rintro ⟨order,full⟩
    have canonical := Emit574.link_catalog_order f
    have inj : ∀ {a b : Link}, a.before b → a ≠ b := by
      intro a b h e
      subst b
      exact before_asym a a h h
    have both (a : Link) := (full a).trans (Emit574.link_catalog_exact f a).symm
    have perm := (List.perm_ext_iff_of_nodup (order.imp inj) (canonical.imp inj)).mpr both
    exact perm.eq_of_pairwise (fun a b _ _ ab ba => (before_asym a b ab ba).elim) order canonical
  · rintro rfl
    exact ⟨Emit574.link_catalog_order f,Emit574.link_catalog_exact f⟩

theorem link_field_check_is_exact (f : File) (t : Tape) :
    checkLinkField f t = true ↔ ValidLinkField f t.links := by
  rw [checkLinkField,decide_eq_true_eq,valid_link_field_iff_exact_catalog]

theorem authentic_tape_passes_the_link_field_check
    {f : File} {q : Nat} {c : Call} {t : Tape} (ex : ExactTape f q c t) :
    checkLinkField f t = true :=
  (link_field_check_is_exact f t).mpr ⟨ex.linkOrder,ex.allLinks⟩

theorem unique_accepted_replacement_for_a_known_exact_tape
    {f : File} {q : Nat} {c : Call} {t : Tape} (ex : ExactTape f q c t) (ls : List Link) :
    checkLinkField f {t with links := ls} = true ↔ ls = t.links := by
  have canonical := (valid_link_field_iff_exact_catalog f _).mp ⟨ex.linkOrder,ex.allLinks⟩
  simp only [checkLinkField,decide_eq_true_eq]
  rw [← canonical]

theorem deleting_a_written_link_fails_the_link_check
    {f : File} {t : Tape} {a : Link} (actual : OriginalLink f a) (notThere : a ∉ t.links) :
    checkLinkField f t = false := by
  cases pass : checkLinkField f t with
  | false => rfl
  | true => exact False.elim (notThere (((link_field_check_is_exact f t).mp pass).2 a |>.mpr actual))

theorem supplying_a_nonwritten_link_fails_the_link_check
    {f : File} {t : Tape} {a : Link} (there : a ∈ t.links) (notActual : ¬ OriginalLink f a) :
    checkLinkField f t = false := by
  cases pass : checkLinkField f t with
  | false => rfl
  | true => exact False.elim (notActual (((link_field_check_is_exact f t).mp pass).2 a |>.mp there))

end Lexical592
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
