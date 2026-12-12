import Fresh.EffectRouteSource

/-! Lower every expression without knowing a single capture site.
    Only expansion, performed on the other path, inserts compositions.
    The two paths use identical lexical layouts. -/
namespace Fresh.Effect.Route.Flow
variable {h : Nat} {Γ : List Shape} {a : Shape}

abbrev Code (h : Nat) := Flow h Nat Plan

def build {Γ a} : Script h Γ a → Option (Code h Γ a)
  | .done e => return .done (← e.lower)
  | .install f x => return .install f (← x.build)
  | .invoke o f x => return .invoke o (← f.lower) (← x.build)
  | .branch test e l r => return .branch test (← e.lower) (← l.build) (← r.build)

def width {Γ a} : Code h Γ a → Nat
  | .done p => p.sites
  | .install _ x => x.width
  | .invoke _ p x => p.sites + x.width
  | .branch _ p l r => p.sites + (l.width + r.width)

inductive Compiles : {Γ : List Shape} → {a : Shape} →
    Code h Γ a → Stack h Nat → Plan Γ a → Prop where
  | done : Compiles (.done p) s p
  | install (inner : Compiles x (f :: s) p) : Compiles (.install f x) s p
  | invoke (first : First o s g t) (next : Compiles x t p) :
      Compiles (.invoke o f x) s (.bind (Twice.plan f g.arm) p)
  | branch (yes : Compiles l s p) (no : Compiles r s q) :
      Compiles (.branch test e l r) s (.branch test e p q)

theorem Compiles.size {x : Code h Γ a} {s p} (ok : Compiles x s p) :
    x.width = p.sites := by
  induction ok with
  | done => rfl
  | install _ ih => exact ih
  | invoke _ _ ih => simp [width,Plan.bind,Twice.plan,Twice.composePlan,Plan.fn,Twice.sites,ih]
  | branch _ _ l r => simp [width,Plan.branch,l,r]

theorem Expands.compile {x : Script h Γ a} {s j e p} (expanded : Expands x s j e)
    (low : e.lower = some p) : ∃ raw, x.build = some raw ∧ Compiles raw s p := by
  induction expanded with
  | done => exact ⟨_,by rw [build,low]; rfl,.done⟩
  | install _ ih =>
    obtain ⟨_,ok,m⟩ := ih low
    exact ⟨_,by rw [build,ok]; rfl,.install m⟩
  | invoke first _ ih =>
    rw [Source.lower,Twice.lower] at low
    obtain ⟨_,mk,rest⟩ := Option.bind_eq_some_iff.mp low
    obtain ⟨f,m,rfl⟩ := Option.map_eq_some_iff.mp mk
    obtain ⟨q,n,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨_,ok,next⟩ := ih n
    exact ⟨_,by rw [build,m,ok]; rfl,.invoke first next⟩
  | branch _ _ l r =>
    rw [Source.lower] at low
    obtain ⟨u,m,rest⟩ := Option.bind_eq_some_iff.mp low
    obtain ⟨p,left,sub⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨q,right,eq⟩ := Option.bind_eq_some_iff.mp sub
    cases eq
    obtain ⟨_,a,yes⟩ := l left
    obtain ⟨_,b,no⟩ := r right
    exact ⟨_,by rw [build,m,a,b]; rfl,.branch yes no⟩

end Fresh.Effect.Route.Flow
