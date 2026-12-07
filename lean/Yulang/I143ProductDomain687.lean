import Yulang.I143CompoundDecoder687

/-! A single finite observation enters at most one slot of a product-shaped
domain. One fresh variant can therefore be shared by all the occurrences,
including products with the same local in more than one coordinate. -/
namespace Yulang.I143.C687.ProductDomain
open Common (Ty Row Subtype rowLe)
open CommonFinite (ProbeAt MaskedProbeStep ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T)
open C681.AdaptiveTags (tags next next_fresh)
open C685.ArrowShape (E O atStep probe_eq)

inductive Shape where
  | constant (ty : Ty)
  | slot
  | pair (left right : Shape)

def fill (A : Ty) : Shape → Ty
  | .constant B => B
  | .slot => A
  | .pair l r => Common.pair (fill A l) (fill A r)

def lead (path : List Bool) (p : O) : O :=
  match path with
  | [] => p
  | false :: tail => .pairFirst (lead tail p)
  | true :: tail => .pairLast (lead tail p)

theorem port_retarget (D : T) (e : E) (r : Nat) (m : List Nat) (path : List Bool) (tag : Nat)
    (fresh : tag ∉ tags D) (yes : MaskedProbeStep rowLe e (atStep r) m D (lead path (.variant tag .trivial)))
    (p : O) : MaskedProbeStep rowLe e (atStep r) m D (lead path p) := by
  induction D generalizing m path with
  | bottom => cases path with
    | nil => cases p <;> trivial
    | cons step rem => cases step <;> trivial
  | union a b ia ib =>
    cases path with
    | nil =>
      change MaskedProbeStep rowLe e (atStep r) m a (.variant tag .trivial) ∧
        MaskedProbeStep rowLe e (atStep r) m b (.variant tag .trivial) at yes
      cases p <;> first | trivial | exact ⟨ia m [] (fun h => fresh (List.mem_append_left _ h)) yes.1,
        ib m [] (fun h => fresh (List.mem_append_right _ h)) yes.2⟩
    | cons dir rem =>
      cases dir
      · exact ⟨ia m (false::rem) (fun h => fresh (List.mem_append_left _ h)) yes.1,
          ib m (false::rem) (fun h => fresh (List.mem_append_right _ h)) yes.2⟩
      · exact ⟨ia m (true::rem) (fun h => fresh (List.mem_append_left _ h)) yes.1,
          ib m (true::rem) (fun h => fresh (List.mem_append_right _ h)) yes.2⟩
  | inter a b ia ib =>
    cases path with
    | nil =>
      change MaskedProbeStep rowLe e (atStep r) m a (.variant tag .trivial) ∨
        MaskedProbeStep rowLe e (atStep r) m b (.variant tag .trivial) at yes
      cases p <;> try trivial
      all_goals exact (yes.elim
        (fun h => Or.inl (ia m [] (fun k => fresh (List.mem_append_left _ k)) h))
        (fun h => Or.inr (ib m [] (fun k => fresh (List.mem_append_right _ k)) h)))
    | cons dir rem =>
      cases dir
      · exact yes.elim (fun h => Or.inl (ia m (false::rem) (fun k => fresh (List.mem_append_left _ k)) h))
          (fun h => Or.inr (ib m (false::rem) (fun k => fresh (List.mem_append_right _ k)) h))
      · exact yes.elim (fun h => Or.inl (ia m (true::rem) (fun k => fresh (List.mem_append_left _ k)) h))
          (fun h => Or.inr (ib m (true::rem) (fun k => fresh (List.mem_append_right _ k)) h))
  | pair a b ia ib =>
    cases path with
    | nil => contradiction
    | cons dir rem =>
      cases dir
      · exact ia [] rem (fun h => fresh (List.mem_append_left _ h)) yes
      · exact ib [] rem (fun h => fresh (List.mem_append_right _ h)) yes
  | mask x t it =>
    cases path with
    | nil =>
      cases p <;> first | trivial | exact it (m ++ x) [] fresh yes
    | cons dir rem =>
      cases dir
      · exact it (m ++ x) (false::rem) fresh yes
      · exact it (m ++ x) (true::rem) fresh yes
  | variant k t _ =>
    cases path with
    | nil => exact False.elim (fresh (List.mem_cons.mpr (Or.inl yes.1.symm)))
    | cons dir rem => cases dir <;> contradiction
  | _ =>
    all_goals
      cases path with
      | nil => contradiction
      | cons dir rem => cases dir <;> contradiction

def port (d : Nat) (o : O) (s : Shape) : Option (List Bool × Nat) :=
  match s,d,o with
  | .slot, d, _ => some ([],d)
  | .pair l _, d+1, .pairFirst p => (port d p l).map (fun x => (false :: x.1,x.2))
  | .pair _ r, d+1, .pairLast p => (port d p r).map (fun x => (true :: x.1,x.2))
  | _,_,_ => none

theorem not_port (s : Shape) (d r : Nat) (e : E) (o : O) (off : port d o s = none) (A B : Ty) :
    ProbeAt rowLe r e (Common.observeTy d (fill A s)) o ↔
      ProbeAt rowLe r e (Common.observeTy d (fill B s)) o := by
  induction s generalizing d o with
  | constant => rfl
  | slot => simp [port] at off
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

theorem at_port (s : Shape) (d r : Nat) (e : E) (o : O) (path : List Bool) (depth : Nat)
    (yes : port d o s = some (path,depth)) :
    (∃ p, o = lead path p) ∧
      (∀ A p, ProbeAt rowLe r e (Common.observeTy d (fill A s)) (lead path p) ↔
        ProbeAt rowLe r e (Common.observeTy depth A) p) := by
  induction s generalizing d o path depth with
  | constant => simp [port] at yes
  | slot =>
    simp only [port,Option.some.injEq,Prod.mk.injEq] at yes
    obtain ⟨rfl,rfl⟩ := yes
    exact ⟨⟨o,rfl⟩,fun _ _ => Iff.rfl⟩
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
      exact port_retarget D e r [] prs.1 tag fresh visible p

theorem monotone (s : Shape) (A B : Ty) (h : Subtype A B) : Subtype (fill A s) (fill B s) := by
  induction s with
  | slot => exact h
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

theorem transfer (B : Shape) (C : Ty) (ri ro : Row) (d r : Nat) (Q : T)
    (all : ∀ A, ProducerLeAt rowLe r (Common.observeTy d (cell A B C ri ro)) Q) :
    ProducerLeAt rowLe r (Common.observeTy d (fn .bottom B C ri ro)) Q := by
  apply (producerLeAt_iff_probe _ _ _).mpr
  intro e o h
  cases d with
  | zero =>
    have yes := (producerLeAt_iff_probe _ _ _).mp (all .top) e o h
    change ProbeAt rowLe r e (.inter (Common.observeTy 0 (.top : Ty))
      (Common.observeTy 0 (fn .top B C ri ro))) o at yes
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
        (Common.observeTy (d+1) (fn A B C ri ro))) (.arrowArgument k) at yes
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
          (Common.observeTy (d+1) (fn .top B C ri ro))) _ at yes
        rcases (CommonFinite.probeAt_inter _ _ _ _).mp yes with z | f
        · rw [probe_eq] at z ⊢
          first | contradiction | trivial
        · rw [fn_succ,probe_eq] at f ⊢
          exact f

theorem exact_upper (B : Shape) (C : Ty) (ri ro : Row) (d r : Nat) (Q : T) :
    (∀ A, ProducerLeAt rowLe r (Common.observeTy d (cell A B C ri ro)) Q) ↔
      ProducerLeAt rowLe r (Common.observeTy d (fn .bottom B C ri ro)) Q := by
  refine ⟨transfer B C ri ro d r Q,?_⟩
  intro p A
  apply (producerLeAt_iff_probe _ _ _).mpr
  intro e o yes
  exact (producerLeAt_iff_probe _ _ _).mp (bounds A B C ri ro d r) e o
    ((producerLeAt_iff_probe _ _ _).mp p e o yes)

open IndependentResult (write write_self unused)

def envelope {ι : Type} [DecidableEq ι] (j : ι) (B : (ι → Ty) → Shape) (C : (ι → Ty) → Ty) (dB : ∀ e a, B (write e j a) = B e)
    (dC : ∀ e a, C (write e j a) = C e) (ri ro : Row) (U : C684.UniversalEnvelope.Bound ι)
    (value : ∀ e, U.value e = fn .bottom (B e) (C e) ri ro) : C684.UniversalEnvelope.Bound ι where
  value e := cell (e j) (B e) (C e) ri ro
  lower := .bottom
  upper := U.upper
  brackets e := ⟨CommonEffectTypeNormalisation.bottom_subtype _,
    Common.subtype_trans (bounds _ _ _ _ _) (by rw [← value]; exact (U.brackets e).2)⟩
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
      apply transfer (B e) (C e) ri ro d r Q
      intro A
      have h := all (write e j A)
      rwa [write_self,dB,dC] at h

end Yulang.I143.C687.ProductDomain
