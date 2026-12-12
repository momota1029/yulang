import Fresh.EffectFromSafety

/-! Elaboration of a nonempty positional C-style call, including all
    the constraints contributed by the argument expressions. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source
variable {k : Nat}

theorem Defines.optional {le : Order k} {xs body Γ ps a r}
    (h : Defines le xs body Γ ps a r) :
    Pattern.optional r.params = ps.all (fun p => p.fallback.isSome) := by
  induction ps generalizing Γ r with
  | nil =>
    obtain ⟨_,_,rfl⟩ := h
    rfl
  | cons p ps ih =>
    obtain ⟨d,deflt,tail,rest,rfl⟩ := h
    have same : d.isSome = p.fallback.isSome := by
      generalize e : p.fallback = v at deflt ⊢
      cases deflt <;> rfl
    simp only [Pattern.optional,List.all_cons,Decl.param,same]
    rw [← Pattern.optional,ih rest]

theorem positional_build (Γ : Context k) (xs : List Term) :
    cArgs Γ (xs.map Arg.pos) =
      (scalarArgs Γ xs).map (fun p => (p.1.map Arg.pos,p.2)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,cArgs,Arg.value,ih,scalarArgs,Build.bind]
    cases x.generate Γ <;> cases scalarArgs Γ xs <;> rfl

theorem positional_values (env : Store) (xs : List Term) :
    collect env (xs.map Arg.pos) = (values env xs).map (fun vs => (empty,vs)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,collect,Arg.value,ih,values]
    cases x.run env <;> cases values env xs <;> rfl

namespace Program

def implicitCall (x : Term) (xs : List Term) :=
  Arguments.ordinary (.c ((x :: xs).map Arg.pos))

theorem omitted (ps : List Decl) (ns : List Nat) (body x xs)
    (optional : ps.all (fun p => p.fallback.isSome) = true) :
    (Program.mk ps ns body (implicitCall x xs)).infer =
      (Program.mk ps ns body (.explicit .empty (x :: xs) false)).infer := by
  let a := fresh (ns.length + ps.length)
  simp only [infer,lower,lowerAt,generateAt,count,implicitCall,Arguments.generate,
    Record.generate,positional_build]
  generalize gen : defineFn ns body empty ps a = sig
  cases sig with
  | none => rfl
  | some pair =>
    obtain ⟨s,cs⟩ := pair
    have good := (define_exact (fun _ _ => True) ns body empty ps a s).mp
      ⟨cs,gen,fun _ _ => trivial⟩
    have opt := good.optional.trans optional
    rw [scalarArgs]
    cases x.generate (k := width (ns.length + ps.length)) empty with
    | none => rfl
    | some first =>
      cases scalarArgs (k := width (ns.length + ps.length)) empty xs with
      | none => rfl
      | some rest =>
        simp only [Build.bind,Build.pure,Option.bind_some,Option.map_some,List.nil_append,
          List.append_nil,Site.infer,Site.compile,ordinary,written,Bool.false_eq_true,
          ↓reduceIte,by_position,opt]

theorem omitted_run (ps : List Decl) (ns : List Nat) (body x xs) (env : Store) :
    (Program.mk ps ns body (implicitCall x xs)).runAt env =
      (Program.mk ps ns body (.explicit .empty (x :: xs) false)).runAt env := by
  have eq := positional_values env (x :: xs)
  rw [List.map_cons] at eq
  simp only [runAt,implicitCall,List.map_cons,Arguments.run,eq,Record.run]
  cases values env (x :: xs) <;> rfl

end Program
end Fresh.Effect.Branch.Regular.Nested.Args.Source
