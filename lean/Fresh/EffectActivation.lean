import Fresh.EffectEscape

/-! Non-capture for the actual higher-order adapter, without assuming
    a fresh origin for the callback. Allocate one site after all of its
    internal sites. The consumer may invoke a returned adapter with any
    suspension, zero or more times, in a handler of any result type. -/
namespace Fresh.Effect
namespace Expr
variable {i : Nat} {a : Shape}

def receiving (i : Nat) (mask : Permission) : Zone (i+1) :=
  enter root (Fin.last i) mask

def imported (f : Expr [] (.plain .atom a) i) (mask : Permission) : Run (i+1) (.plain .atom a) :=
  cross root (receiving i mask) _ (f.compile Fin.castSucc root Env.empty)

def Misses (key : Key) : Row n := fun o => o ≠ raw key

theorem imported_origin (f : Expr [] (.plain .atom a) i) (mask : Permission) (key : Key)
    (no : mask.allows key = false) :
    (f.imported mask).Fits (Misses key) (fun u =>
      ∀ x, (u x).Fits (Misses key) (fun _ => True)) := by
  let s : Layout i (i+1) := Fin.castSucc
  let q := receiving i mask
  let r := Based root (Fin.last i)
  have outside : Outside s (Fin.last i) := fun j eq =>
    Nat.ne_of_lt j.isLt (congrArg Fin.val eq)
  have excludes : Below (relocate root q r) (Misses key) := by
    intro o h eq
    subst o
    have back : move q root (raw key) = origin q key := by
      rw [← relative q key,roundtrip]
    unfold relocate at h
    rw [back] at h
    exact Based.apart no h rfl
  have env : Env.across (root : Zone (i+1)) root Env.empty = Env.empty := by
    funext _ j; cases j
  have eq := f.correct s root Env.empty
  rw [cross_self,env] at eq
  unfold imported
  change (cross root q _ (f.compile s root Env.empty)).Fits _ _
  rw [← eq]
  have t := (Trace.Fits.cross_iff root q _ _ _ _).mpr (f.caller s root outside)
  apply t.mono excludes
  intro u ok x
  have h := (Trace.Fits.cross_iff root q _ _ _ _).mpr (ok x trivial)
  have step : cross root q a (carry q root (.plain .atom a) u x) = u x := by
    change cross root q a (cross q root a (u x)) = _
    exact cross_back _ _ _ _
  rw [step] at h
  exact h.mono excludes (fun _ _ => trivial)

/-- The immediate requests from obtaining the closure and the latent
    requests it emits are both protected. The argument may emit exactly
    the same operation. No bound on that argument is assumed here. -/
theorem adapter_isolation (f : Expr [] (.plain .atom a) i) (mask : Permission) (key : Key)
    (no : mask.allows key = false) (body : Events (i+1)) (d : Demand (i+1))
    (check : (Offer.mk none body).check d = true) :
    (f.imported mask).Fits (Misses key) (fun u =>
      ∃ g, (Offer.mk none body).insert (P := Nat) (Q := Val (i+1) a) d u = some g ∧
        ∀ (β : Type) (arg : Trace (i+1) Nat) (test : Nat → Bool)
          (value : Val (i+1) a → Trace (i+1) β) (arm),
          (g arg).handle (raw key) test value arm =
            arg.handle (raw key) test (fun x => (u x).bind value)
              (fun x resume => arm x (fun y => g (resume y)))) := by
  apply (f.imported_origin mask key no).mono (fun _ => id)
  intro u owned
  refine ⟨force u,?_,?_⟩
  · exact (Offer.insert_exact _ _ _ _).mpr ⟨(Offer.check_exact _ _).mp check,rfl⟩
  · intro β arg test value arm
    exact Trace.split_force arg u owned (fun _ => id) test value arm

end Expr
end Fresh.Effect
