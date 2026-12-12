import Fresh.EffectLinkEmbedUses

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
open Fresh.Interval
variable {k : Nat} {S : Type}

def noGroup : Scc.Group :=
  ⟨fun _ => .covariant,[],[],fun _ => .plain .any,fun _ => [],[],[]⟩

theorem noGroup_valid (ρ : Named.Env) :
    Scc.Online.Resolves noGroup [] noGroup.dots [] ∧ (noGroup.program []).Valid ρ :=
  ⟨.done (fun _ bad => by contradiction),fun _ bad => by contradiction,
    fun _ bad => by contradiction⟩

def embed (e : Joint.Block) : Block :=
  ⟨noGroup,[e.fn],embedUses e.fn e.body,e.captured⟩

theorem embed_ops (e : Joint.Block) : (embed e).body.ops = e.operations :=
  embedUses_ops e.fn e.body

theorem embed_count (e : Joint.Block) : (embed e).count = e.erase.count :=
  congrArg (e.fn.erase.count + ·) (embedUses_count e.fn e.body)

theorem embed_size (e : Joint.Block) : (embed e).size = e.size :=
  congrArg width (embed_count e)

theorem one_decl (f : Joint.Function) (Γ : Context k) (m : Graph 0 S) (v a) :
    Declarations Γ m v [f] a ↔ Joint.Declares f Γ a m v := by
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h,((Joint.declares_iff ..).mp h).bare⟩

def atBank (e : Joint.Block) (a : Slots k e.erase.count) (tag z : Ref k) (n : Nat)
    (m : Graph 0 S) (v : Ref k → S) (row : List Nat) :=
  Joint.Declares e.fn (Poly.frozen e.captured) (first a) m v ∧
    Joint.Types e.fn (Poly.frozen e.captured) tag m v row
      (Poly.initial e.captured) e.body (last a) ⟨z,n⟩

theorem embed_at (e : Joint.Block) (ρ : Named.Env) (a : Slots k (embed e).count)
    (tag z : Ref k) (n) (m : Graph 0 S) (v row) :
    (Declarations (Poly.frozen e.captured) m v [e.fn] (first a) ∧
    ∃ plan, Scc.Online.Resolves noGroup [] noGroup.dots plan ∧
      (noGroup.program plan).Valid ρ ∧
      (embedUses e.fn e.body).Types (noGroup.program plan) ρ (Poly.frozen e.captured)
        tag m v row (Poly.initial e.captured) (last a) ⟨z,n⟩) ↔
      atBank e (resize (embed_count e) a) tag z n m v row := by
  rw [one_decl,atBank]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨plan,_,_,ty⟩
    exact (embedUses_types ..).mp ty
  · intro ty
    have valid := noGroup_valid ρ
    exact ⟨[],valid.1,valid.2,(embedUses_types ..).mpr ty⟩

def move {a b : Nat} (h : a = b) (z : Ref a) : Ref b :=
  Fin.cast (congrArg (· + 2) h) z

theorem atBank_cast (e : Joint.Block) {i} (h : i = e.erase.count)
    (z : Ref (width i)) (n) (m : Graph 0 S) (v row) :
    atBank e (resize h (fresh i)) (token i) z n m v row ↔
      e.Typing (move (congrArg width h) z) n m (v ∘ move (congrArg width h).symm) row := by
  subst i
  rfl

theorem embed_typing (e : Joint.Block) (ρ : Named.Env)
    (z : Ref (embed e).size) (n) (m : Graph 0 S) (v row) :
    (embed e).Typing ρ z n m v row ↔
      e.Typing (move (embed_size e) z) n m (v ∘ move (embed_size e).symm) row :=
  (embed_at e ρ (fresh _) (token _) z n m v row).trans (atBank_cast e (embed_count e) z n m v row)

theorem embed_solution (e : Joint.Block) (ρ : Named.Env) :
    (∃ (T : Type) (m : Graph 0 T) (v : Ref (embed e).size → T),
      ∃ z n row, (embed e).Typing ρ z n m v row) ↔ e.HasSolution := by
  constructor
  · rintro ⟨T,m,v,z,n,row,h⟩
    exact ⟨T,m,_,_,n,row,(embed_typing ..).mp h⟩
  · rintro ⟨T,m,v,z,n,row,h⟩
    exact ⟨T,m,v ∘ move (embed_size e),move (embed_size e).symm z,n,row,
      (embed_typing ..).mpr h⟩

theorem embed_hasSolution (e : Joint.Block) :
    (∃ (ρ : Named.Env) (T : Type) (m : Graph 0 T) (v : Ref (embed e).size → T),
      ∃ z n row, (embed e).Typing ρ z n m v row) ↔ e.HasSolution := by
  constructor
  · rintro ⟨ρ,h⟩
    exact (embed_solution e ρ).mp h
  · exact fun h => ⟨fun _ => .any,(embed_solution ..).mpr h⟩

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
