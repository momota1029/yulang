import Fresh.EffectMachineTrace

/-! Saved segments stand for functions in the source semantics. No
    one-shot hypothesis is used. A local can retrieve a segment at
    any index and interpret it at any number of different replies. -/
namespace Fresh.Effect.Branch.Machine
variable {n : Nat}

def Aligned (s : Locals n) (σ : Store n) :=
  s.vars = σ.vars ∧ ∀ j : Nat, match s.saved[j]?, σ.cont[j]? with
    | none, none => True
    | some rev, some k => ∀ i, Executes (reply rev i) (k i)
    | _, _ => False

theorem empty (n) : Aligned (n := n) {} {} := by simp [Aligned]

variable {s : Locals n} {σ : Store n}

theorem Aligned.put (h : Aligned s σ) (v) : Aligned (s.put v) (σ.put v) :=
  ⟨congrArg (v :: ·) h.1,h.2⟩

theorem Aligned.push (h : Aligned s σ) {rev} {k : Resume n}
    (ok : ∀ i, Executes (reply rev i) (k i)) : Aligned (s.push rev) (σ.push k) := by
  refine ⟨h.1,?_⟩
  rintro (_|j)
  · exact ok
  · simpa only [Scope.push,Store.push,List.getElem?_cons_succ] using h.2 j

def Compiles (p : Instr n) (e : Code n) :=
  ∀ {s σ}, Aligned s σ → Executes (.eval p s,[]) (e.run σ)

namespace Compiles
variable {a b : Instr n} {x y : Code n}

theorem lit (v) : Compiles (n := n) (.lit v) (.lit v) :=
  fun _ => .eval .done

theorem read (i) : Compiles (n := n) (.read i) (.var i) := by
  intro s σ eq
  apply Executes.eval
  rw [enterCode,eq.1]
  exact .done

theorem send (o : Mark n) (b) : Compiles (.send o (encode b)) (.send o b) :=
  fun _ => .eval (.request fun _ => .done)

theorem resume (j i) : Compiles (n := n) (.resume j i) (.resume j i) := by
  intro s σ eq
  apply Executes.eval
  have h := eq.2 j
  simp only [enterCode,Code.resume]
  cases a : s.saved[j]? <;> cases b : σ.cont[j]? <;> simp only [a,b] at h
  · exact .done
  · exact h i

theorem resumeVar (j i) : Compiles (n := n) (.resumeVar j i) (.resumeVar j i) := by
  intro s σ eq
  apply Executes.eval
  have h := eq.2 j
  simp only [enterCode,eq.1,Code.resumeVar,Code.resume]
  cases σ.vars[i]? with
  | none => exact .done
  | some x =>
    cases x with
    | int v =>
      cases a : s.saved[j]? <;> cases b : σ.cont[j]? <;> simp only [a,b] at h
      · exact .done
      · exact h v
    | _ => exact .done

theorem seq (l : Compiles a x) (r : Compiles b y) :
    Compiles (.seq a b) (.bind x y) := by
  intro s σ eq
  apply Executes.eval
  refine (l eq).bind (.seq b s) _ (by intros; rfl) ?_
  rintro (_|v)
  · exact .done
  · exact r (eq.put v)

theorem tag (k) (h : Compiles a x) : Compiles (.tag k a) (.tagged k x) := by
  intro s σ eq
  apply Executes.eval
  exact (h eq).bind (.tag k) _ (by intros; rfl) fun _ => .done

theorem zero (h : Compiles a x) : Compiles (.zero a) (.isZero x) := by
  intro s σ eq
  apply Executes.eval
  refine (h eq).bind .zero _ (by intros; rfl) ?_
  rintro (_|v)
  · exact .done
  · cases v <;> exact .done

end Compiles
end Fresh.Effect.Branch.Machine
