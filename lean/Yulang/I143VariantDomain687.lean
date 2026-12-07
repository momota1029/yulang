import Yulang.I143FinalCheckedEntry687
open Yulang.I143.C685.ArrowShape (probe_eq)

namespace Yulang.I143.C687.VariantDomain
open Common (rowLe)
open CommonFinite (MaskedProbeStep)
open C681.Rectangles (T)
open C681.AdaptiveTags (tags)
open C685.ArrowShape (E O atStep)

inductive Edge where
  | first
  | last
  | tagged (label : Nat)

def read (path : List Edge) (p : O) : O :=
  match path with
  | [] => p
  | .first :: tail => .pairFirst (read tail p)
  | .last :: tail => .pairLast (read tail p)
  | .tagged label :: tail => .variant label (read tail p)

theorem retarget (D : T) (e : E) (r : Nat) (m : List Nat) (path : List Edge) (tag : Nat)
    (fresh : tag ∉ tags D) (yes : MaskedProbeStep rowLe e (atStep r) m D (read path (.variant tag .trivial)))
    (p : O) : MaskedProbeStep rowLe e (atStep r) m D (read path p) := by
  induction D generalizing m path with
  | bottom =>
    cases path with
    | nil => cases p <;> trivial
    | cons edge tail => cases edge <;> trivial
  | union a b ia ib =>
    cases path with
    | nil =>
      cases p <;> first | trivial | exact ⟨ia m [] (fun h => fresh (List.mem_append_left _ h)) yes.1,
        ib m [] (fun h => fresh (List.mem_append_right _ h)) yes.2⟩
    | cons edge tail =>
      have al : tag ∉ tags a := fun h => fresh (List.mem_append_left _ h)
      have bl : tag ∉ tags b := fun h => fresh (List.mem_append_right _ h)
      cases edge with
      | first => exact ⟨ia m (.first::tail) al yes.1,ib m (.first::tail) bl yes.2⟩
      | last => exact ⟨ia m (.last::tail) al yes.1,ib m (.last::tail) bl yes.2⟩
      | tagged l => exact ⟨ia m (.tagged l::tail) al yes.1,ib m (.tagged l::tail) bl yes.2⟩
  | inter a b ia ib =>
    cases path with
    | nil =>
      change MaskedProbeStep rowLe e (atStep r) m a (.variant tag .trivial) ∨
        MaskedProbeStep rowLe e (atStep r) m b (.variant tag .trivial) at yes
      cases p <;> try trivial
      all_goals exact (yes.elim
        (fun h => Or.inl (ia m [] (fun k => fresh (List.mem_append_left _ k)) h))
        (fun h => Or.inr (ib m [] (fun k => fresh (List.mem_append_right _ k)) h)))
    | cons edge tail =>
      have al : tag ∉ tags a := fun h => fresh (List.mem_append_left _ h)
      have bl : tag ∉ tags b := fun h => fresh (List.mem_append_right _ h)
      cases edge with
      | first => exact yes.elim (fun h => Or.inl (ia m (.first::tail) al h)) (fun h => Or.inr (ib m (.first::tail) bl h))
      | last => exact yes.elim (fun h => Or.inl (ia m (.last::tail) al h)) (fun h => Or.inr (ib m (.last::tail) bl h))
      | tagged l => exact yes.elim (fun h => Or.inl (ia m (.tagged l::tail) al h)) (fun h => Or.inr (ib m (.tagged l::tail) bl h))
  | pair a b ia ib =>
    cases path with
    | nil => contradiction
    | cons edge tail =>
      cases edge with
      | first => exact ia [] tail (fun h => fresh (List.mem_append_left _ h)) yes
      | last => exact ib [] tail (fun h => fresh (List.mem_append_right _ h)) yes
      | tagged _ => contradiction
  | variant k t it =>
    cases path with
    | nil => exact False.elim (fresh (List.mem_cons.mpr (Or.inl yes.1.symm)))
    | cons edge tail =>
      cases edge with
      | first | last => contradiction
      | tagged l => exact ⟨yes.1,it [] tail (fun h => fresh (List.mem_cons_of_mem _ h)) yes.2⟩
  | mask x t it =>
    cases path with
    | nil => cases p <;> first | trivial | exact it (m ++ x) [] fresh yes
    | cons edge tail =>
      cases edge with
      | first => exact it (m ++ x) (.first::tail) fresh yes
      | last => exact it (m ++ x) (.last::tail) fresh yes
      | tagged l => exact it (m ++ x) (.tagged l::tail) fresh yes
  | _ =>
    all_goals
      cases path with
      | nil => contradiction
      | cons edge rem => cases edge <;> contradiction

inductive Shape where
  | constant (ty : Common.Ty)
  | slot
  | pair (left right : Shape)
  | tagged (label : Nat) (shape : Shape)

def fill (A : Common.Ty) : Shape → Common.Ty
  | .constant B => B
  | .slot => A
  | .pair l r => Common.pair (fill A l) (fill A r)
  | .tagged k v => .variant k (.node (fill A v))

open Common (Ty)
open CommonFinite (ProbeAt)
open C685.ArrowShape (probe_eq)

def port (d : Nat) (o : O) (s : Shape) : Option (List Edge × Nat) :=
  match s,d,o with
  | .slot, d, _ => some ([],d)
  | .pair l _, d+1, .pairFirst p => (port d p l).map (fun x => (.first :: x.1,x.2))
  | .pair _ r, d+1, .pairLast p => (port d p r).map (fun x => (.last :: x.1,x.2))
  | .tagged l inner, d+1, .variant k p =>
    if k = l then (port d p inner).map (fun x => (.tagged l :: x.1,x.2)) else none
  | _,_,_ => none

theorem not_port (s : Shape) (d r : Nat) (e : E) (o : O) (off : port d o s = none) (A B : Ty) :
    ProbeAt rowLe r e (Common.observeTy d (fill A s)) o ↔
      ProbeAt rowLe r e (Common.observeTy d (fill B s)) o := by
  induction s generalizing d o with
  | constant => rfl
  | slot => simp [port] at off
  | tagged l inner ih =>
    cases d with
    | zero => rfl
    | succ d =>
      cases o with
      | variant k p =>
        by_cases h : k = l
        · subst k
          have clear : port d p inner = none := by simpa [port] using off
          have move := ih d p clear
          rw [probe_eq,probe_eq] at move ⊢
          exact ⟨fun z => ⟨rfl,move.mp z.2⟩,fun z => ⟨rfl,move.mpr z.2⟩⟩
        · rw [probe_eq,probe_eq]
          exact ⟨fun z => False.elim (h z.1.symm),fun z => False.elim (h z.1.symm)⟩
      | _ =>
        all_goals rw [probe_eq,probe_eq]; rfl
  | pair l w il iw =>
    cases d with
    | zero => rfl
    | succ d =>
      cases o with
      | pairFirst p =>
        have clear : port d p l = none := by
          simpa [port] using off
        have move := il d p clear
        rw [probe_eq,probe_eq] at move ⊢
        exact move
      | pairLast p =>
        have clear : port d p w = none := by
          simpa [port] using off
        have move := iw d p clear
        rw [probe_eq,probe_eq] at move ⊢
        exact move
      | _ =>
        all_goals rw [probe_eq,probe_eq]; rfl

theorem at_port (s : Shape) (d r : Nat) (e : E) (o : O) (path : List Edge) (depth : Nat)
    (yes : port d o s = some (path,depth)) :
    (∃ p, o = read path p) ∧
      (∀ A p, ProbeAt rowLe r e (Common.observeTy d (fill A s)) (read path p) ↔
        ProbeAt rowLe r e (Common.observeTy depth A) p) := by
  induction s generalizing d o path depth with
  | constant => simp [port] at yes
  | slot =>
    simp only [port,Option.some.injEq,Prod.mk.injEq] at yes
    obtain ⟨rfl,rfl⟩ := yes
    exact ⟨⟨o,rfl⟩,fun _ _ => Iff.rfl⟩
  | tagged l inner ih =>
    cases d with
    | zero => cases o <;> contradiction
    | succ d =>
      cases o with
      | variant k p =>
        by_cases h : k = l
        · subst k
          cases found : port d p inner with
          | none => simp [port,found] at yes
          | some data =>
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (by simpa [port,found] using yes))
            obtain ⟨⟨q,rfl⟩,g⟩ := ih d p data.1 data.2 found
            refine ⟨⟨q,rfl⟩,fun A p => ?_⟩
            have a := g A p
            rw [probe_eq,probe_eq] at a ⊢
            exact ⟨fun z => a.mp z.2, fun z => ⟨rfl,a.mpr z⟩⟩
        · simp [port,h] at yes
      | _ => all_goals contradiction
  | pair l w il iw =>
    cases d with
    | zero => cases o <;> contradiction
    | succ d =>
      cases o with
      | pairFirst p =>
        cases found : port d p l with
        | none => simp [port,found] at yes
        | some data =>
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (by simpa [port,found] using yes))
          obtain ⟨⟨q,rfl⟩,g⟩ := il d p data.1 data.2 found
          refine ⟨⟨q,rfl⟩,fun A p => ?_⟩
          have a := g A p
          rw [probe_eq,probe_eq] at a ⊢
          exact a
      | pairLast p =>
        cases found : port d p w with
        | none => simp [port,found] at yes
        | some data =>
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (by simpa [port,found] using yes))
          obtain ⟨⟨q,rfl⟩,g⟩ := iw d p data.1 data.2 found
          refine ⟨⟨q,rfl⟩,fun A p => ?_⟩
          have a := g A p
          rw [probe_eq,probe_eq] at a ⊢
          exact a
      | _ => all_goals contradiction

theorem argument (s : Shape) (D : T) (d r tag : Nat) (fresh : tag ∉ tags D)
    (yes : atStep r D (Common.observeTy d (fill (.variant tag (.node .top)) s))) :
    atStep r D (Common.observeTy d (fill .bottom s)) := by
  cases r with
  | zero => trivial
  | succ r =>
    intro e o h
    cases q : port d o s with
    | none => exact yes e o ((not_port s d r e o q _ _).mp h)
    | some prs =>
      obtain ⟨⟨p,rfl⟩,m⟩ := at_port s d r e o prs.1 prs.2 q
      have inarg := (m (.variant tag (.node .top)) (.variant tag .trivial)).mpr (by
        rw [probe_eq]; cases prs.2 <;> exact ⟨rfl,trivial⟩)
      have visible := yes e _ inarg
      rw [probe_eq] at visible ⊢
      exact retarget D e r [] prs.1 tag fresh visible p


open Common (Row Subtype)
open CommonFinite (ProducerLeAt producerLeAt_iff_probe)
open C681.AdaptiveTags (next next_fresh)
open IndependentResult (write write_self)
theorem monotone (s : Shape) (A B : Ty) (h : Subtype A B) : Subtype (fill A s) (fill B s) := by
  induction s with
  | slot => exact h
  | tagged l x ih => exact (Common.common_variant_iff l _ _).mpr ih
  | constant => exact Common.subtype_refl _
  | pair l w il iw => exact (Common.common_pair_iff _ _ _ _).mpr ⟨il,iw⟩

def fn (A : Ty) (B : Shape) (C : Ty) (ri ro : Row) : Ty := Common.arrow (fill A B) ri C ro
def cell (A : Ty) (B : Shape) (C : Ty) (ri ro : Row) : Ty := .inter A (fn A B C ri ro)

theorem fn_succ (d : Nat) (A : Ty) (B : Shape) (C : Ty) (ri ro : Row) :
    Common.observeTy (d+1) (fn A B C ri ro) =
      .arrow (Common.observeTy d (fill A B)) ri (Common.observeTy d C) ro := rfl

theorem bounds (A : Ty) (B : Shape) (C : Ty) (ri ro : Row) : Subtype (cell A B C ri ro) (fn .bottom B C ri ro) := by
  have right := ((Common.common_inter_is_meet A (fn A B C ri ro) (cell A B C ri ro)).mp
    (Common.subtype_refl _)).2
  have d : Subtype (fill .bottom B) (fill A B) :=
    monotone B .bottom A (CommonEffectTypeNormalisation.bottom_subtype _)
  exact Common.subtype_trans right ((Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
    ⟨d,Common.rowLe_refl _,Common.subtype_refl _,Common.rowLe_refl _⟩)

theorem transfer (B : Shape) (Result : Ty → Ty) (ri ro : Row) (d r : Nat) (Q : T)
    (all : ∀ A, ProducerLeAt rowLe r (Common.observeTy d (cell A B (Result A) ri ro)) Q) :
    ProducerLeAt rowLe r (Common.observeTy d (fn .bottom B (Result .top) ri ro)) Q := by
  apply (producerLeAt_iff_probe _ _ _).mpr
  intro e o h
  cases d with
  | zero =>
    have yes := (producerLeAt_iff_probe _ _ _).mp (all .top) e o h
    change ProbeAt rowLe r e (.inter (Common.observeTy 0 (.top : Ty))
      (Common.observeTy 0 (fn .top B (Result .top) ri ro))) o at yes
    rcases (CommonFinite.probeAt_inter _ _ _ _).mp yes with z | f
    · rw [probe_eq] at z ⊢
      cases o <;> first | contradiction | trivial
    · exact f
  | succ d =>
    cases o with
    | arrowArgument k =>
      let D := e.types k
      let tag := next (tags D)
      let A : Ty := .variant tag (.node .top)
      have yes := (producerLeAt_iff_probe _ _ _).mp (all A) e (.arrowArgument k) h
      change ProbeAt rowLe r e (.inter (Common.observeTy (d+1) A)
        (Common.observeTy (d+1) (fn A B (Result A) ri ro))) (.arrowArgument k) at yes
      rcases (CommonFinite.probeAt_inter _ _ _ _).mp yes with invalid | focus
      · rw [probe_eq] at invalid; contradiction
      · rw [fn_succ,probe_eq] at focus ⊢
        change atStep r D (Common.observeTy d (fill A B)) at focus
        change atStep r D (Common.observeTy d (fill .bottom B))
        exact argument B D d r tag (next_fresh (tags D)) focus
    | _ =>
      all_goals
        have yes := (producerLeAt_iff_probe _ _ _).mp (all .top) e _ h
        change ProbeAt rowLe r e (.inter (Common.observeTy (d+1) (.top : Ty))
          (Common.observeTy (d+1) (fn .top B (Result .top) ri ro))) _ at yes
        rcases (CommonFinite.probeAt_inter _ _ _ _).mp yes with z | f
        · rw [probe_eq] at z ⊢
          first | contradiction | trivial
        · rw [fn_succ,probe_eq] at f ⊢
          exact f


def envelope {ι : Type} [DecidableEq ι] (j : ι) (B : (ι → Ty) → Shape) (R : (ι → Ty) → Ty)
    (dB : ∀ e a, B (write e j a) = B e)
    (dC : ∀ e, Subtype (R e) (R (write e j .top)))
    (ri ro : Row) (U : C684.UniversalEnvelope.Bound ι)
    (value : ∀ e, U.value e = fn .bottom (B e) (R (write e j .top)) ri ro) :
    C684.UniversalEnvelope.Bound ι where
  value e := cell (e j) (B e) (R e) ri ro
  lower := .bottom
  upper := U.upper
  brackets e := by
    refine ⟨CommonEffectTypeNormalisation.bottom_subtype _,?_⟩
    refine Common.subtype_trans (bounds _ _ _ _ _) ?_
    have widened : Subtype (fn .bottom (B e) (R e) ri ro) (fn .bottom (B e) (R (write e j .top)) ri ro) :=
      (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
        ⟨Common.subtype_refl _,Common.rowLe_refl _,dC e,Common.rowLe_refl _⟩
    exact Common.subtype_trans widened (by rw [← value]; exact (U.brackets e).2)
  transfer d r Q := by
    constructor
    · intro all
      let e : ι → Ty := fun _ => .bottom
      apply (producerLeAt_iff_probe _ _ _).mpr
      intro q o _
      exact (producerLeAt_iff_probe _ _ _).mp (all e) q o
        ((CommonFinite.probeAt_inter _ _ _ _).mpr (Or.inl (CommonFinite.probeAt_bottom _ _)))
    · intro all
      apply (U.transfer d r Q).2
      intro e
      rw [value]
      apply transfer (B e) (fun A => R (write e j A)) ri ro d r Q
      intro A
      have h := all (write e j A)
      rwa [write_self,dB] at h


end Yulang.I143.C687.VariantDomain
