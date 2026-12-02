import Yulang.GeneralDeclarativeI65I74SurfaceIndependentReport589

/-! Ordered independent marks are canonical even without proving
how the corresponding executable comparisons were implemented. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
namespace Acceptance589

open InputCoordinates475 (registryAt rawAt)
open RetainedFull445 (FullProblem)
open GeneralDeclarations (Declaration)

private theorem root_mark_unique {f : File} {role : String} {item : Nat ⊕ Nat} {j : Nat}
    {m n : CandidateMark} (ready : ReadRootSeat f role item j)
    (hm : RootMarkMeaning f role item j m) (hn : RootMarkMeaning f role item j n) : m = n := by
  cases m <;> cases n <;> simp_all [RootMarkMeaning]

private theorem child_mark_unique {f : File} {role : String} {item j : Nat}
    {m n : CandidateMark} (hm : LeafMarkMeaning f role item j m)
    (hn : LeafMarkMeaning f role item j n) : m = n := by
  cases m <;> cases n <;> simp_all [LeafMarkMeaning]

private theorem keyed_lists_unique {a b : List (Nat × CandidateMark)}
    (keys : a.map Prod.fst = b.map Prod.fst)
    (atKey : ∀ j m n, (j,m) ∈ a → (j,n) ∈ b → m = n) : a = b := by
  induction a generalizing b with
  | nil => simpa using keys
  | cons x xs ih =>
    cases b with
    | nil => simp at keys
    | cons y ys =>
      obtain ⟨j,m⟩ := x
      obtain ⟨k,n⟩ := y
      have e : j = k ∧ xs.map Prod.fst = ys.map Prod.fst := by simpa using keys
      have ek := e.1
      subst k
      have me := atKey j m n (by simp) (by simp)
      subst n
      rw [ih e.2]
      intro l m n h h'
      exact atKey l m n (List.mem_cons_of_mem _ h) (List.mem_cons_of_mem _ h')

private theorem membership_of_singleton_eq {α : Type} {l : List α} {a b : α}
    (e : l = [a]) (h : b ∈ l) : b = a := by simpa [e] using h

theorem independent_root_mark_sequences_agree
    {f : File} {c : Call} {s : Election} {w w' : SurfaceWire}
    (selected : Selects f c s)
    (keys : w.rootMarks.map Prod.fst = w'.rootMarks.map Prod.fst)
    (h : ReadsMarks f c s w) (h' : ReadsMarks f c s w') : w.rootMarks = w'.rootMarks := by
  obtain ⟨root,role,item,hr,hi,ready,_⟩ := positive_source_determines_one_role_item_and_election selected
  obtain ⟨ra,rna,ia,roleA,itemA,marksA,_⟩ := h
  obtain ⟨rb,rnb,ib,roleB,itemB,marksB,_⟩ := h'
  have A : (ra,rna) = (root,role) := List.cons.inj (roleA.symm.trans hr) |>.1
  have B : (rb,rnb) = (root,role) := List.cons.inj (roleB.symm.trans hr) |>.1
  have ar : rna = role := congrArg Prod.snd A
  have br : rnb = role := congrArg Prod.snd B
  have air := membership_of_singleton_eq hi itemA
  have bir := membership_of_singleton_eq hi itemB
  subst rna
  subst rnb
  subst ia
  subst ib
  exact keyed_lists_unique keys fun j m n a b =>
    root_mark_unique (ready j) (marksA (j,m) a) (marksB (j,n) b)

theorem independent_child_mark_sequences_agree
    {f : File} {c : Call} {s : Election} {w w' : SurfaceWire}
    (selected : Selects f c s)
    (keys : w.childMarks.map Prod.fst = w'.childMarks.map Prod.fst)
    (h : ReadsMarks f c s w) (h' : ReadsMarks f c s w') : w.childMarks = w'.childMarks := by
  obtain ⟨_,_,item,_,hi,_,_⟩ := positive_source_determines_one_role_item_and_election selected
  obtain ⟨_,_,ia,_,itemA,_,marksA⟩ := h
  obtain ⟨_,_,ib,_,itemB,_,marksB⟩ := h'
  have air := membership_of_singleton_eq hi itemA
  have bir := membership_of_singleton_eq hi itemB
  subst ia
  subst ib
  cases ch : s.childOrdinal with
  | none =>
    cases item <;> rw [ch] at marksA marksB <;> exact marksA.trans marksB.symm
  | some j =>
    cases item with
    | inr i =>
      rw [ch] at marksA
      exact False.elim marksA
    | inl i =>
      rw [ch] at marksA marksB
      obtain ⟨p,d,cl,lookup,slot,ma⟩ := marksA
      obtain ⟨p',d',cl',lookup',slot',mb⟩ := marksB
      have equal := (lookup_impl_agrees lookup lookup').1
      subst d'
      have cc := Option.some.inj (slot.symm.trans slot')
      subst cl'
      exact keyed_lists_unique keys fun k m n a b => child_mark_unique (ma (k,m) a) (mb (k,n) b)

end Acceptance589
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
