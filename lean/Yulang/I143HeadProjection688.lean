import Yulang.I143PolarMeet688

/-! Project observations to selected root heads. Only the outer lattice
spine is affected: payloads, signed rows, and contextual argument terms
are untouched. Root roles see the corresponding filtered role environment. -/
namespace Yulang.I143.C688.HeadProjection
open Common (rowLe)
open CommonFinite (MaskedProbeStep ProbeAt ProducerLeAt)
open C681.Rectangles (T)
open C681.AdaptiveTags (tags)
open C685.ArrowShape (O E atStep probe_eq)
open C685.HeadDecision (eval role)
open C685.DeliverDecision (bottomLike)
open ProducerContextual (Head)

def project (keep : Head → Bool) : T → T
  | .union a b => .union (project keep a) (project keep b)
  | .inter a b => .inter (project keep a) (project keep b)
  | .mask labels t => .mask labels (project keep t)
  | .base b => if keep (.base b) then .base b else .top
  | .pair a b => if keep .pair then .pair a b else .top
  | .variant l a => if keep (.variant l) then .variant l a else .top
  | .record l a b => if keep .records then .record l a b else .top
  | .recordDefault l a b => if keep .records then .recordDefault l a b else .top
  | .emptyRecord => if keep .records then .emptyRecord else .top
  | .exactEmpty => if keep .records then .exactEmpty else .top
  | .arrow a ir b or => if keep .arrow then .arrow a ir b or else .top
  | .bottom => .bottom
  | .top => .top

def testHead : O → Option Head
  | .base b => some (.base b)
  | .pairFirst _ | .pairLast _ => some .pair
  | .records | .field .. | .optional .. => some .records
  | .variant l _ => some (.variant l)
  | .arrowArgument _ | .arrowResult _ | .arrowInputRow _ | .arrowOutputRow _ => some .arrow
  | .role _ | .trivial | .impossible => none

theorem tags_subset (keep : Head → Bool) (q : T) : tags (project keep q) ⊆ tags q := by
  induction q <;> simp_all [project,tags] <;> split <;> simp_all [tags] <;>
    exact Set.Subset.rfl

theorem role_eval (keep f : Head → Bool) (q : T) :
    eval f (project keep q) = eval (fun h => keep h && f h) q := by
  induction q <;> simp_all only [project,eval] <;> split <;> simp_all [eval]

def restricted (e : E) (keep : Head → Bool) : E :=
  ⟨e.types,fun k => (e.roles k).filter keep⟩

theorem selected_role (keep : Head → Bool) (Q : T) (e : E) (r k : Nat) :
    ProbeAt rowLe r e (project keep Q) (.role k) ↔ ProbeAt rowLe r (restricted e keep) Q (.role k) := by
  rw [role,role,role_eval]
  have funEq : (fun h : Head => keep h && decide (h ∈ e.roles k)) =
      fun h => decide (h ∈ (restricted e keep).roles k) := by
    funext h
    by_cases b : keep h = true <;> simp [restricted,b]
  rw [funEq]

theorem unproject_role (keep : Head → Bool) (Q : T) (e : E) (r k : Nat) :
    ProbeAt rowLe r (restricted e keep) Q (.role k) → ProbeAt rowLe r e Q (.role k) := by
  rw [role,role]
  exact C685.HeadDecision.eval_mono _ _ _ (fun h _ yes =>
    decide_eq_true (List.mem_filter.mp (of_decide_eq_true yes)).1)

theorem bottom_exact (keep : Head → Bool) (Q : T) : bottomLike (project keep Q) = bottomLike Q := by
  induction Q <;> simp_all only [project,bottomLike] <;> split <;> rfl

theorem impossible_not (Q : T) (e : E) (r : Nat) (no : bottomLike Q = false) :
    ¬ ProbeAt rowLe r e Q .impossible := by
  intro h
  rw [probe_eq] at h
  have all := FreshRootRemoval.impossible_every Q e _ [] h
  have isBottom : ProducerLeAt rowLe r Q .bottom :=
    (CommonFinite.producerLeAt_iff_probe _ _ _).mpr (fun env o _ => by rw [probe_eq]; exact all env _ [] o)
  have yes := (C686.RootExtrema.bottom_exact _ _).mp isBottom
  rw [no] at yes
  contradiction

theorem selected (keep : Head → Bool) (Q : T) (e : E) (order : T → T → Prop)
    (mask : List Nat) (o : O) (k : Head) (what : testHead o = some k) (yes : keep k = true) :
    MaskedProbeStep rowLe e order mask (project keep Q) o ↔ MaskedProbeStep rowLe e order mask Q o := by
  induction Q generalizing mask with
  | union a b ia ib | inter a b ia ib =>
    cases o <;> first | contradiction | (simp only [project,MaskedProbeStep]; rw [ia mask,ib mask])
  | mask ls q ih =>
    cases o <;> first | contradiction | (simp only [project,MaskedProbeStep]; rw [ih])
  | bottom | top => rfl
  | _ =>
    all_goals
      cases o <;> simp only [testHead,Option.some.injEq] at what
      all_goals first | contradiction | simp_all [project,MaskedProbeStep]
      all_goals split <;> simp_all [MaskedProbeStep]
      all_goals intro same; subst_vars; simp_all

theorem excluded (keep : Head → Bool) (Q : T) (e : E) (order : T → T → Prop)
    (mask : List Nat) (o : O) (k : Head) (what : testHead o = some k) (no : keep k = false) :
    MaskedProbeStep rowLe e order mask (project keep Q) o ↔ bottomLike Q = true := by
  induction Q generalizing mask with
  | union a b ia ib | inter a b ia ib =>
    cases o <;> first | contradiction | simp only [project,MaskedProbeStep,bottomLike,Bool.and_eq_true,Bool.or_eq_true,ia mask,ib mask]
  | mask ls q ih =>
    cases o <;> first | contradiction | (simp only [project,MaskedProbeStep,bottomLike]; rw [ih])
  | bottom | top => cases o <;> first | contradiction | simp [project,MaskedProbeStep,bottomLike]
  | _ =>
    all_goals
      cases o <;> simp only [testHead,Option.some.injEq] at what
      all_goals first | contradiction | simp_all [project,MaskedProbeStep,bottomLike]
      all_goals split <;> simp_all [MaskedProbeStep]
      all_goals intro same; subst_vars; simp_all

end Yulang.I143.C688.HeadProjection
