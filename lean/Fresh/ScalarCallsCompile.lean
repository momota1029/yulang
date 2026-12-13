import Fresh.ScalarCalls

/-! Pointwise source typing, without enumerating signatures in the
    judgment. Different calls share captures, including across SCCs. -/
namespace Fresh.Mono.Calls
open Fresh.Effect.Branch.Regular.Nested.Args
open Source
open Link Link.Rec Fresh.Interval Defaults

def Typed (ds : Definitions) (s : Store) (b : Body) (ρ : Named.Env) (v : Scalar) :=
  ∃ plan, Scc.Online.Resolves ds.group [] ds.group.dots plan ∧
    ds.Valid plan ρ ∧ Types (ds.Accepts plan ρ) (Local.initial s) b v

def compile (ds s b) := Compact.compile ds s (lower b)

theorem principal (ds s b ρ v) :
    Typed ds s b ρ v ↔ ∃ r,
      Scc.Online.Meets ds.group (requests r) ρ ∧
      Local.run (Local.initial s) (lower b) r = some v := by
  simp only [Typed,← exact,Checks,Scc.Online.Meets,meets,Allows]
  constructor
  · rintro ⟨plan,h,valid,r,ok,hit⟩
    exact ⟨r,⟨plan,h,(ds.valid_exact h _).mpr valid,by rw [ds.accepts_eq h]; exact ok⟩,hit⟩
  · rintro ⟨r,⟨plan,h,valid,ok⟩,hit⟩
    rw [ds.accepts_eq h] at ok
    exact ⟨plan,h,(ds.valid_exact h _).mp valid,r,ok,hit⟩

theorem selected {ds s b p} (out : compile ds s b = some p) :
    p.captured = s ∧ ∃ r ρ, Scc.Online.Meets ds.group (requests r) ρ ∧
      Local.run (Local.initial s) (lower b) r = some p.output ∧
      Mono.lower (lower b) r = some p.body := by
  rw [compile,Compact.compile_eq,fast_eq] at out
  obtain ⟨u,h,rfl⟩ := Option.map_eq_some_iff.mp out
  simp only [direct,resolve_eq,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at h
  obtain ⟨x,ok,c,choice,k,code,rfl⟩ := h
  rw [Local.choose_first _ _ ok] at choice
  obtain ⟨_,r,_,_,hit,_⟩ := List.findSome?_eq_some_iff.mp choice
  obtain ⟨ρ,valid⟩ := (available_exact ok r).mp (Local.accepts _ _ _ _ _ hit)
  simp only [Local.accept,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at hit
  obtain ⟨_,run,_,_,rfl⟩ := hit
  unfold refresh
  split <;> exact ⟨rfl,r,ρ,valid,run,code⟩

theorem generated {ds s b p} (out : compile ds s b = some p) :
    ∃ ρ, Typed ds s b ρ p.output := by
  obtain ⟨_,r,ρ,valid,run,_⟩ := selected out
  exact ⟨ρ,(principal ..).mpr ⟨r,valid,run⟩⟩

theorem complete (ds s b) : (∃ p, compile ds s b = some p) ↔ ∃ ρ v, Typed ds s b ρ v := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨ρ,t⟩ := generated h
    exact ⟨ρ,p.output,t⟩
  · rintro ⟨ρ,v,t⟩
    obtain ⟨r,met,run⟩ := (principal ..).mp t
    obtain ⟨_,res,ok⟩ := met
    have found := res.accept ((meets ..).mp ok).1
    have avail := (available_exact found r).mpr ⟨ρ,_,res,ok⟩
    obtain ⟨a,mem,_⟩ := (Local.inferred ds.group s (lower b) r found).mp
      ⟨Option.isSome_iff_exists.mpr ⟨v,run⟩,avail⟩
    have has : (scalarModule ds s (lower b)).block.HasSolution :=
      (Link.Block.feasible _).mp ⟨a,mem⟩
    obtain ⟨_,code⟩ := (compiled _).mpr has
    rw [← fast_program] at code
    obtain ⟨p,h,_⟩ := Option.map_eq_some_iff.mp code
    exact ⟨p,by rw [compile,Compact.compile_eq,h]⟩

end Fresh.Mono.Calls
