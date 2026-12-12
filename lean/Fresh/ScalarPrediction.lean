import Fresh.ScalarProfiles

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
open Fresh.Interval Fresh.Mono Yulang

/-- Only a unique remaining choice can commit a call without
    backtracking. Ambiguity delegates to the complete solver. -/
inductive Prediction where
  | impossible
  | fixed (r : Route)
  | ambiguous
  deriving DecidableEq, Repr

def Prediction.push (i : Nat) (s : Signature) : Prediction → Prediction
  | .fixed r => .fixed ((i,s)::r)
  | .impossible => .impossible
  | .ambiguous => .ambiguous

def Prediction.Permits (r : Route) : Prediction → Prop
  | .impossible => False
  | .fixed path => path = r
  | .ambiguous => True

theorem Prediction.extend {p : Prediction} {r} (h : p.Permits r) (i s) :
    (p.push i s).Permits ((i,s)::r) := by
  cases p with
  | impossible => contradiction
  | ambiguous => trivial
  | fixed path => exact congrArg (List.cons (i,s)) h

namespace Uses
variable {fs : Functions}

def predict (table : Profiles) (t : Facts) : Uses fs → Prediction
  | .result _ => .fixed []
  | .letVal x arg b => b.predict table (t.write x (shape t arg))
  | .call x _ _ b | .apply x _ _ b => b.predict table (t.write x none)
  | .invoke x i arg b =>
    let input := shape t arg
    match (offered table i).filter (fits input) with
    | [] => .impossible
    | [s] => (b.predict table (t.write x (some s.out))).push i s
    | _::_::_ => .ambiguous

theorem predicted {table : Profiles} {t : Facts} {b : Uses fs} {r}
    (found : b.predict table t = .fixed r) : r ∈ b.routes := by
  induction b generalizing t r with
  | result =>
    cases found
    exact .head _
  | letVal _ _ _ ih | apply _ _ _ _ ih | call _ _ _ _ ih => exact ih found
  | invoke x i arg b ih =>
    simp only [predict] at found
    split at found
    · contradiction
    next s _ =>
      cases e : b.predict table (t.write x (some s.out)) <;> rw [e] at found <;> cases found
      exact (invoke_routes ..).mpr ⟨s,_,ih e,rfl⟩
    · contradiction

variable {k : Nat} {S : Type}

theorem predict_safe {Γ : Context k} {tag} {m : Graph 0 S} {v : Ref k → S}
    {s : Poly.Locals k} {b : Uses fs} {a : Slots k b.count} {z rows r}
    (mem : r ∈ b.routes) (model : Poly.Models (b.compile Γ tag s a r) rows m v z)
    (uniq : Unique a) (ok : Proper (order m v))
    {table : Profiles} (choices : ∀ d ∈ r, d.2 ∈ offered table d.1)
    {t : Facts} (known : Agrees t (Poly.ctx s)) :
    (b.predict table t).Permits r := by
  induction b generalizing t s r with
  | result =>
    exact (List.mem_singleton.mp mem).symm
  | letVal x arg b ih =>
    rw [compile,Poly.before_exact] at model
    obtain ⟨u,h,rest⟩ := model
    have ty := (Term.exact ..).mp h
    exact ih mem rest uniq choices (known.save fun c hc =>
      congrArg Poly.plain (shape_exact known ty c hc))
  | apply x fn arg b ih =>
    rw [compile,Poly.before_exact] at model
    obtain ⟨_,_,rest⟩ := model
    exact ih mem rest uniq choices (known.save (resolved := none) (by simp))
  | call x i args b ih =>
    have u : Unique (a : Slots k ((fs.get i).erase.count + b.count)) := uniq
    simp only [compile,Poly.join_exact a u _ _
      (fun _ h => (fs.get i).erase.owned _ _ _ _ _ h) (fun _ => b.owns _ _ _ _ _)] at model
    obtain ⟨_,_,_,rest⟩ := model
    exact ih mem rest u.split.2 choices (known.save (resolved := none) (by simp))
  | invoke x i arg b ih =>
    obtain ⟨sig,tail,hit,rfl⟩ := (invoke_routes ..).mp mem
    rw [compile,Poly.before_exact] at model
    obtain ⟨_,h,rest⟩ := model
    obtain ⟨u,ty,sub⟩ := (argument_exact ..).mp h
    have here : sig ∈ (offered table i).filter (fits (shape t arg)) :=
      List.mem_filter.mpr ⟨choices _ (.head _),fits_of_argument known ok ty sub⟩
    simp only [predict]
    split
    next eq => rw [eq] at here; contradiction
    next sel eq =>
      rw [eq,List.mem_singleton] at here
      subst sel
      exact Prediction.extend (p := b.predict table (t.write x (some sig.out))) (ih hit rest uniq (fun d m => choices _ (.tail _ m))
        (known.save (resolved := some sig.out) (by simp))) i sig
    · trivial

end Uses

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
