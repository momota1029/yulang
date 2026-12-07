import Yulang.I143Rectangles681

/-! Exactly n rectangles are needed for the diagonal on n selected
tags at the fixed observation depth/rank. This is not a lower bound
on total syntax size or a theorem about principal types. -/
namespace Yulang.I143.C681.FiniteDiagonal

open Common (Row rowLe)
open CommonFinite (ProbeAt ProbeStep MaskedProbeStep)
open Rectangles (T branches branchHolds accepts probe_exact rectangles)
open C680.DiagonalObservation (env observedTag question sees)
open Yulang.I143.C679.NoFiniteProbes (tagged tagged_exact inner varying)

theorem rectangles_for (t : T) (i j : Nat) :
    sees t i j ↔
      ∃ C ∈ branches t,
        branchHolds 1 (.arrow (observedTag i) Common.rowEmpty .bottom Common.rowEmpty) C ∧
        branchHolds 1 (.arrow .top Common.rowEmpty (observedTag j) Common.rowEmpty) C :=
  (probe_exact t 1 (env (question i j)) 0).trans
    (rectangles t 1 Common.rowEmpty Common.rowEmpty _ _)

private theorem inject_bound (f : Fin n → Fin m) (inj : ∀ i j, f i = f j → i = j) : n ≤ m := by
  have nd : ((List.finRange n).map f).Nodup := List.Pairwise.map f (fun a b ne eq => ne (inj a b eq)) (List.nodup_finRange n)
  have lens := nd.length_le_of_subset (l₂ := List.finRange m) (fun k _ => List.mem_finRange k)
  simpa using lens

theorem lower (t : T) (n : Nat)
    (correct : ∀ i j : Fin n, sees t i.val j.val ↔ i = j) :
    n ≤ (branches t).length := by
  classical
  let bs := branches t
  let L := fun (i : Fin n) C => branchHolds 1
    (.arrow (observedTag i.val) Common.rowEmpty .bottom Common.rowEmpty) C
  let R := fun (j : Fin n) C => branchHolds 1
    (.arrow .top Common.rowEmpty (observedTag j.val) Common.rowEmpty) C
  have index (i : Fin n) : ∃ k : Fin bs.length, L i (bs.get k) ∧ R i (bs.get k) := by
    obtain ⟨C,mem,l,r⟩ := (rectangles_for t i.val i.val).mp ((correct i i).mpr rfl)
    obtain ⟨k,h,rfl⟩ := List.mem_iff_getElem.mp mem
    exact ⟨⟨k,h⟩,l,r⟩
  let choice (i : Fin n) : Fin bs.length := Classical.choose (index i)
  have does (i : Fin n) : L i (bs.get (choice i)) ∧ R i (bs.get (choice i)) := Classical.choose_spec (index i)
  apply inject_bound choice
  intro i j same
  have kLeft := (does i).1
  have kRight := (does j).2
  have kRightAt : R j (bs.get (choice i)) := (congrArg (fun c => R j (bs.get c)) same).mpr kRight
  exact (correct i j).mp ((rectangles_for t i.val j.val).mpr
    ⟨bs.get (choice i),List.get_mem _ _,kLeft,kRightAt⟩)

private theorem tag_literal (k l : Nat) (rank : Nat) (e : CommonFinite.Environment Row) :
    ProbeAt rowLe rank e (observedTag k) (.variant l .trivial) ↔ l = k := by
  cases rank <;> simp [observedTag,tagged,Common.variant,Common.observeTy,
    CommonSyntax.Layer.evalAt,CommonSyntax.observe,CommonSyntax.graph,ProbeAt,ProbeStep,MaskedProbeStep,eq_comm]

def singleton (k : Nat) : T := Common.observeTy 3 (varying (tagged k))

theorem singleton_exact (k i j : Nat) :
    sees (singleton k) i j ↔ i = k ∧ j = k := by
  constructor
  · intro h
    change ∀ e o, ProbeAt rowLe 1 e (Common.observeTy 2 (inner (tagged k))) o →
      ProbeAt rowLe 1 e (question i j) o at h
    let e := env (observedTag k)
    have input : ProbeAt rowLe 1 e (Common.observeTy 2 (inner (tagged k))) (.arrowArgument 0) :=
      fun _ _ yes => yes
    have inputOf := h e (.arrowArgument 0) input
    change ∀ e' o, ProbeAt rowLe 0 e' (observedTag i) o →
      ProbeAt rowLe 0 e' (observedTag k) o at inputOf
    have ik := (tag_literal _ _ 0 e).mp
      (inputOf e (.variant i .trivial) ((tag_literal _ _ 0 e).mpr rfl))
    have output : ProbeAt rowLe 1 e (Common.observeTy 2 (inner (tagged k)))
        (.arrowResult (.variant k .trivial)) := (tag_literal _ _ 1 e).mpr rfl
    have outputOf := h e (.arrowResult (.variant k .trivial)) output
    exact ⟨ik,((tag_literal j k 1 e).mp outputOf).symm⟩
  · rintro ⟨rfl,rfl⟩
    exact fun _ _ yes => yes

def finite : List Nat → T
  | [] => .top
  | k :: rest => .inter (singleton k) (finite rest)

theorem finite_exact (points : List Nat) (i j : Nat) :
    sees (finite points) i j ↔ i = j ∧ i ∈ points := by
  induction points with
  | nil => simp [finite,sees,ProbeAt,ProbeStep,MaskedProbeStep]
  | cons k rest ih =>
    have share : sees (finite (k :: rest)) i j ↔ sees (singleton k) i j ∨ sees (finite rest) i j :=
      CommonFinite.probeAt_inter _ _ _ _
    rw [share,singleton_exact,ih]
    constructor
    · rintro (⟨rfl,rfl⟩ | ⟨eq,inside⟩)
      · exact ⟨rfl,List.mem_cons_self⟩
      · exact ⟨eq,List.mem_cons_of_mem _ inside⟩
    · rintro ⟨rfl,inside⟩
      rcases List.mem_cons.mp inside with rfl | m
      · exact Or.inl ⟨rfl,rfl⟩
      · exact Or.inr ⟨rfl,m⟩

theorem finite_count (points : List Nat) : (branches (finite points)).length = points.length := by
  induction points with
  | nil => rfl
  | cons k rest ih =>
    change ([[Common.observeTy 2 (inner (tagged k))]] ++ branches (finite rest)).length = rest.length + 1
    simp [ih]

theorem sharp (n : Nat) :
    ∃ t : T, (branches t).length = n ∧
      ∀ i j : Fin n, sees t i.val j.val ↔ i = j := by
  refine ⟨finite (List.range n),by rw [finite_count,List.length_range],?_⟩
  intro i j
  rw [finite_exact]
  exact ⟨fun h => Fin.ext h.1,fun h => ⟨congrArg Fin.val h,List.mem_range.mpr i.isLt⟩⟩

end Yulang.I143.C681.FiniteDiagonal
