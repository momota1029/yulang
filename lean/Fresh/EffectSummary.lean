import Fresh.EffectContracts

/-! Abstract values carry latent row transformers. They never inspect a
    runtime value or enumerate responses to a request. Rows still contain
    symbolic act arguments. -/
namespace Fresh.Effect

def Abstract (n : Nat) : Shape → Type
  | .atom => Unit
  | .pair a b => Abstract n a × Abstract n b
  | .plain a b => Abstract n a → Groups n × Abstract n b
  | .handler a b => (Groups n × Abstract n a) → Groups n × Abstract n b

abbrev Estimate (n a) := Groups n × Abstract n a

variable {n : Nat} {a b : Shape}

def Models : (s : Shape) → Abstract n s → Val n s → Prop
  | .atom, _, _ => True
  | .pair a b, x, u => Models a x.1 u.1 ∧ Models b x.2 u.2
  | .plain a b, f, g => ∀ x u, Models a x u →
      (g u).Fits ((f x).1.Has) (Models b (f x).2)
  | .handler a b, f, g => ∀ x u, u.Fits (x.1.Has) (Models a x.2) →
      (g u).Fits ((f x).1.Has) (Models b (f x).2)

def Bounds (x : Estimate n a) (t : Run n a) :=
  t.Fits (x.1.Has) (Models a x.2)

def pureVal (x : Abstract n a) : Estimate n a := (.empty,x)

def seqRows (x : Estimate n a) (f : Abstract n a → Estimate n b) : Estimate n b :=
  let y := f x.2
  (x.1.merge y.1,y.2)

def combine : (a : Shape) → Abstract n a → Abstract n a → Abstract n a
  | .atom, _, _ => ()
  | .pair a b, x, y => (combine a x.1 y.1,combine b x.2 y.2)
  | .plain _ b, f, g => fun x => ((f x).1.merge (g x).1,combine b (f x).2 (g x).2)
  | .handler _ b, f, g => fun x => ((f x).1.merge (g x).1,combine b (f x).2 (g x).2)


theorem Models.combine_ok (s : Shape) {x y : Abstract n s} {u : Val n s}
    (h : Models s x u ∨ Models s y u) : Models s (combine s x y) u := by
  induction s with
  | atom => trivial
  | pair a b l r =>
    exact ⟨l (h.imp And.left And.left),r (h.imp And.right And.right)⟩
  | plain a b _ ih | handler a b _ ih =>
    intro z v ok
    rcases h with left | right
    · exact (left z v ok).mono
        (fun _ m => (Groups.merge_exact _ _ _).mpr (.inl m))
        (fun _ m => ih (.inl m))
    · exact (right z v ok).mono
        (fun _ m => (Groups.merge_exact _ _ _).mpr (.inr m))
        (fun _ m => ih (.inr m))

theorem Bounds.seq {x : Estimate n a} {t : Run n a} (h : Bounds x t)
    {f : Abstract n a → Estimate n b} {g : Val n a → Run n b}
    (ok : ∀ u, Models a x.2 u → Bounds (f x.2) (g u)) :
    Bounds (seqRows x f) (t.bind g) := by
  exact (Trace.Fits.bind h ok).mono
    (fun _ m => (Groups.merge_exact _ _ _).mpr (Or.symm m)) (fun _ => id)

theorem force_bound {f : Abstract n (.plain a b)} {g : Val n (.plain a b)}
    (h : Models (.plain a b) f g) :
    Models (.handler a b) (fun x => seqRows x f) (force g) :=
  fun _ _ ok => Bounds.seq ok (h _)

def handled (z : Place n) (k : Key) (pat : Pattern) (x y : Estimate n a) : Estimate n a :=
  ((x.1.subtract z k pat).merge y.1,combine a x.2 y.2)

theorem Bounds.handle {x y : Estimate n a} {t : Run n a} (h : Bounds x t)
    (z : Place n) (k : Key) (pat : Pattern)
    (arm : Nat → (Nat → Run n a) → Run n a)
    (ok : ∀ v resume, (∀ i, Bounds x (resume i)) → Bounds y (arm v resume)) :
    Bounds (handled z k pat x y)
      (t.handle (origin z.zone k) pat.matchesPayload .ret arm) := by
  have bound := Trace.Fits.handle_bound (Q := Models a (combine a x.2 y.2))
    (values := fun _ => False) (arms := y.1.Has) h (origin z.zone k) pat .ret arm
    (fun _ m => Models.combine_ok a (.inl m))
    (fun v resume _ good => Trace.Fits.mono (ok v resume good) (fun _ => id)
      (fun _ m => Models.combine_ok a (.inr m)))
  apply bound.mono _ (fun _ => id)
  intro o m
  simp only [handled,Groups.merge_exact,Groups.subtract_exact]
  exact m.imp id (fun h => h.elim False.elim id)

end Fresh.Effect
