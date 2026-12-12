import Fresh.EffectFromPacking

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source
variable {k : Nat} {S : Type}

def packed (xs : List (Arg Term)) := Arguments.explicit (namedRow xs) (positions xs) true

namespace Program

theorem packedAt (ps ns body) (xs : List (Arg Term)) (ne : names xs ≠ [])
    (Γ : Context k) (a tag z) (m : Graph 0 S) (v) :
    (Program.mk ps ns body (.ordinary (.c xs))).TypesAt Γ a tag z m v ↔
      (Program.mk ps ns body (packed xs)).TypesAt Γ a tag z m v := by
  constructor
  · rintro ⟨sig,act,i,defn,⟨ys,h,rfl⟩,used,real,typed,app⟩
    obtain ⟨_,rfl⟩ := ordinary_supplies used
    obtain ⟨row,vs⟩ := h.unpack
    refine ⟨sig,_,⟨namedShape ys,positions ys⟩,defn,⟨_,row,_,vs,rfl⟩,?_,
      real,(named_pattern ys _ _).mpr typed,app⟩
    apply (prepare_exact ..).mp
    simp [written,prepare,takeRecord]
  · rintro ⟨sig,act,i,defn,⟨d,row,ts,vs,rfl⟩,used,real,typed,app⟩
    have eq := (prepare_exact ..).mpr used
    have same : i = ⟨d,ts⟩ := by simpa [written,prepare,takeRecord,eq_comm] using eq
    subst i
    obtain ⟨ys,h,rfl,rfl,nonempty⟩ := repack row vs
    exact ⟨sig,_,_,defn,⟨ys,h,rfl⟩,.named (nonempty ne),real,(named_pattern ys _ _).mp typed,app⟩

theorem packed_instance (ps ns body) (xs : List (Arg Term)) (ne : names xs ≠ [])
    (tg : Graph 0 S) (target : Layer 0 S) :
    (Program.mk ps ns body (.ordinary (.c xs))).Instance tg target ↔
      (Program.mk ps ns body (packed xs)).Instance tg target := by
  constructor
  · rintro ⟨T,m,v,f,z,emb,h,sub⟩
    exact ⟨T,m,v,f,z,emb,(packedAt ps ns body xs ne ..).mp h,sub⟩
  · rintro ⟨T,m,v,f,z,emb,h,sub⟩
    exact ⟨T,m,v,f,z,emb,(packedAt ps ns body xs ne ..).mpr h,sub⟩

end Program

/-- Equivalence of pure results only. The evaluator for the original
    call continues to traverse the interleaved argument list in order. -/
theorem packed_values (env : Store) (xs : List (Arg Term)) :
    collect env xs = (packed xs).run env := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have p (t : Term) : positions (.pos t :: xs) = t :: positions xs := rfl
    have n (l : Nat) (t : Term) : positions (.named l t :: xs) = positions xs := rfl
    cases x <;> rename_i t <;>
      simp only [collect,Arg.value,ih,packed,Arguments.run,namedRow,Record.run,
        p,n,values] <;>
      cases t.run env <;> cases (namedRow xs).run env empty <;>
      cases values env (positions xs) <;> rfl

theorem Program.packed_run (ps ns body) (xs : List (Arg Term)) (ne : names xs ≠ [])
    (env : Store) :
    (Program.mk ps ns body (.ordinary (.c xs))).runAt env =
      (Program.mk ps ns body (packed xs)).runAt env := by
  cases xs with
  | nil => exact False.elim (ne rfl)
  | cons x xs =>
    have eq : (Arguments.ordinary (.c (x :: xs))).run env = (packed (x :: xs)).run env :=
      packed_values env (x :: xs)
    simp only [runAt,eq]

end Fresh.Effect.Branch.Regular.Nested.Args.Source
