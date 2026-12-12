import Fresh.EffectMachineArms

/-! Emit instructions from resolved syntax, including the operation
    marks at their original zones. Only the compiler reads permission
    masks. Acceptance and execution use the same input term. -/
namespace Fresh.Effect.Branch.Machine
variable {n : Nat}

mutual
  def emit : Term n → Instr n
    | .lit v => .lit v
    | .var i => .read i
    | .bind x y => .seq (emit x) (emit y)
    | .tagged k x => .tag k (emit x)
    | .isZero x => .zero (emit x)
    | .send o b => .send o (encode b)
    | .resume j i => .resume j i
    | .resumeVar j i => .resumeVar j i
    | .casesOf x arms => .cases (emit x) (emitValues arms)
    | .handle x z _ ops vals => .install (emit x) (emitOps z ops) (emitValues vals)

  def emitValues : ValueArms n → Table n
    | .nil => .nil
    | .cons p b g rest => .cons none p (emit b) (emitTest g) (emitValues rest)

  def emitOps (z : Zone n) : OpArms n → Table n
    | .nil => .nil
    | .cons key l b g rest =>
      .cons (some (origin z key)) (pattern l) (emit b) (emitTest g) (emitOps z rest)

  def emitTest : Option (Term n) → Option (Instr n)
    | none => none
    | some g => some (emit g)
end

theorem emit_exact (x : Term n) : Compiles (emit x) x.compile := by
  refine Term.rec
    (motive_1 := fun e => Compiles (emit e) e.compile)
    (motive_2 := fun as => Values (emitValues as) as.compile)
    (motive_3 := fun as => ∀ z, Operations z (emitOps z as) as.compile)
    (motive_4 := fun g => Test (emitTest g) (g.map Term.compile))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ x
  · intro v; rw [emit,Term.compile]; exact Compiles.lit _
  · intro i; rw [emit,Term.compile]; exact Compiles.read _
  · intro a b l r; rw [emit,Term.compile]; exact l.seq r
  · intro k a h; rw [emit,Term.compile]; exact h.tag k
  · intro a h; rw [emit,Term.compile]; exact h.zero
  · intro o b; rw [emit,Term.compile]; exact Compiles.send o b
  · intro j i; rw [emit,Term.compile]; exact Compiles.resume j i
  · intro j i; rw [emit,Term.compile]; exact Compiles.resumeVar j i
  · intro a as c h; rw [emit,Term.compile]; exact c.cases h
  · intro a z mask ops vals c h v
    rw [emit,Term.compile]
    exact c.install (h z) v
  · rw [emitValues,ValueArms.compile]; exact Values.empty
  · intro p b g as c t tail
    cases g <;> rw [emitValues,ValueArms.compile] <;> exact tail.cons c t
  · intro z; rw [emitOps,OpArms.compile]; exact Operations.empty z
  · intro key l b g as c t tail z
    cases g <;> rw [emitOps,OpArms.compile] <;> refine Operations.cons (tail z) c ?_ <;> exact t
  · rw [emitTest]; trivial
  · intro g h; rw [emitTest]; exact h

def start (p : Instr n) : State n := (.eval p {},[])

theorem simulation (x : Term n) : Executes (start (emit x)) (x.run {}) :=
  emit_exact x (empty n)

def compile (x : Term n) := (x.summarize {}).map fun s => (s,emit x)

theorem compile_exact (x : Term n) (u) :
    (∃ s p, compile x = some (s,p) ∧ s.check u = true) ↔ x.Admits {} u := by
  rw [← x.principal]
  cases e : x.summarize {} <;> simp [compile,e]

theorem compile_safe {x : Term n} {s p} (ok : compile x = some (s,p)) :
    s.OK (x.run {}) ∧ Executes (start p) (x.run {}) := by
  obtain ⟨r,h,eq⟩ := Option.map_eq_some_iff.mp ok
  cases eq
  exact ⟨x.summarized h (by simp [Valid]),simulation x⟩

theorem pure_result {x : Term n} {s p} (ok : compile x = some (s,p)) (pure : s.row = []) :
    ∃ fuel v, run fuel (start p) = some (.ret (some v)) ∧
      x.run {} = .ret (some v) ∧ point v ∈ s.vals := by
  obtain ⟨safe,exec⟩ := compile_safe ok
  obtain ⟨v,eq,m⟩ := safe.closed pure
  rw [eq] at exec
  obtain ⟨fuel,c,out,obs⟩ := exec.finite
  cases obs
  exact ⟨_,_,out,eq,m⟩

end Fresh.Effect.Branch.Machine
