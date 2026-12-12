import Fresh.EffectLocal

/-! A handler surrounding a strict pipe can intercept the local argument.
    For a hidden family it cannot intercept any request from the imported
    function, even after a payload miss or an arbitrary resumption. -/
namespace Fresh.Effect
variable {n i j l : Nat} {a : Shape}

theorem Trace.bind_congr {α β : Type} {t : Trace n α} {r P}
    (h : t.Fits r P) {f g : α → Trace n β} (ok : ∀ x, P x → f x = g x) :
    t.bind f = t.bind g := by
  induction t with
  | ret x => exact ok x h
  | ask o v k ih => exact congrArg (ask o v) (funext fun i => ih i (h.2 i))

namespace Expr
open Env (put empty)

variable (f : Expr [] (.plain .atom a) i)
    (arg : Expr [.plain .atom a] .atom j)
    (arm : Expr [.atom,.plain .atom a,.plain .atom a] a l)
    (mask : Permission) (key : Key) (test : Nat → Bool)

def probe : Expr [] a (i+(j+0+l+1)) :=
  .bind f (.region mask (.handle key test (.pipe arg (.var .here)) arm))

/-- On the right-hand side a successful argument leaves the handler
    before the strict function starts. A shallow resumption still has
    to run that function on the eventual value of the argument. -/
def isolated (s : Layout (j+0+l+1) n) (p : Zone n) (u : Val n (.plain .atom a)) : Run n a :=
  let q := enter p (s 0) mask
  let σ := put empty (a := .plain .atom a) (.ret u)
  let x := arg.reference (left (left (nested s))) q σ
  x.handle (origin q key) test u fun v k =>
    arm.reference (right (nested s)) q (put (put σ (.ret (fun y => force u (k y)))) (.ret v))

theorem probe_exact (s : Layout (i+(j+0+l+1)) n) (p : Zone n)
    (ds : Distinct s) (no : mask.allows key = false) :
    (probe f arg arm mask key test).reference s p empty =
      (f.reference (left s) p empty).bind (isolated arg arm mask key test (right s) p) := by
  have h := f.caller (left s) p (fun x => separate ds x (0 : Fin (j+0+l+1)))
  apply Trace.bind_congr h
  intro u ok
  let t : Layout (j+0+l+1) n := right s
  let q := enter p (t 0) mask
  let σ := put empty (a := .plain .atom a) (.ret u)
  let x := arg.reference (left (left (nested t))) q σ
  let A := fun (v : Nat) (k : Nat → Run n a) =>
    arm.reference (right (nested t)) q (put (put σ (.ret k)) (.ret v))
  change (force u x).handle (origin q key) test .ret A = _
  rw [Trace.split_force x u (fun x => ok x trivial) (fun _ h => Based.apart no h)]
  simp only [Trace.bind_ret]
  rfl

theorem probe_closed (no : mask.allows key = false) :
    (probe f arg arm mask key test).run =
      (f.reference (left id) root empty).bind (isolated arg arm mask key test (right id) root) := by
  rw [closed]
  exact probe_exact _ _ _ _ _ _ id root (allocated _) no

end Expr
end Fresh.Effect
