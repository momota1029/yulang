import Goal.LiteralLet
import Goal.ClosedCaseJoin
import Goal.SingleCase

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.DefaultCase

theorem wildcard {enums : List EnumDecl} {ctx : List Binding} {s b : Expr} {input out : MonoTy}
    (scrutinee : LocalTyping enums ctx s input) (body : LocalTyping enums ctx b out) :
    LocalTyping enums ctx (.caseE s [(.wildcard,b)]) out := by
  apply LocalTyping.caseE scrutinee (by simp)
  · exact Or.inl ⟨(.wildcard,b),List.mem_cons_self,rfl⟩
  · exact ArmsTyping.cons (locals := []) rfl body ArmsTyping.nil

theorem bind {enums : List EnumDecl} {ctx : List Binding} {s b : Expr} {input out : MonoTy}
    (scrutinee : LocalTyping enums ctx s input)
    (body : LocalTyping enums (.mono input::ctx) b out) :
    LocalTyping enums ctx (.caseE s [(.bind,b)]) out := by
  apply LocalTyping.caseE scrutinee (by simp)
  · exact Or.inl ⟨(.bind,b),List.mem_cons_self,rfl⟩
  · exact ArmsTyping.cons (locals := [input]) rfl body ArmsTyping.nil

theorem wildcard_body {enums : List EnumDecl} {ctx : List Binding} {b : Expr} {input out : MonoTy}
    (arms : ArmsTyping enums ctx input [(.wildcard,b)] out) :
    LocalTyping enums ctx b out := by
  cases arms with
  | cons selected check rest =>
    change _ = [] at selected
    subst_vars
    exact check

theorem bind_body {enums : List EnumDecl} {ctx : List Binding} {b : Expr} {input out : MonoTy}
    (arms : ArmsTyping enums ctx input [(.bind,b)] out) :
    LocalTyping enums (.mono input::ctx) b out := by
  cases arms with
  | cons selected check rest =>
    change _ = [input] at selected
    subst_vars
    exact check

theorem arms_subsume {enums : List EnumDecl} {ctx : List Binding} {input lower target : MonoTy}
    {arms : List (Pattern × Expr)} (typed : ArmsTyping enums ctx input arms lower)
    (below : Subtype lower target) : ArmsTyping enums ctx input arms target := by
  induction arms with
  | nil => exact ArmsTyping.nil
  | cons hd tl ih =>
    cases typed with
    | cons ready head tail => exact ArmsTyping.cons ready (LocalTyping.subsume head below) (ih tail)

/-- The existing branch compiler for wildcards does not use the
nominal family argument, because a wildcard binds no value. -/
def wildcardArm (arm : Pattern × Expr) : Bool :=
  match arm.1 with | .wildcard => true | _ => false

def allWildcards (arms : List (Pattern × Expr)) : Bool :=
  arms.all wildcardArm

def nonemptyWildcards (arms : List (Pattern × Expr)) : Bool :=
  !arms.isEmpty && allWildcards arms

theorem nonemptyWildcards_all {arms : List (Pattern × Expr)}
    (good : nonemptyWildcards arms = true) : allWildcards arms = true := by
  change (!arms.isEmpty && allWildcards arms) = true at good
  exact (Bool.and_eq_true_iff.mp good).2

theorem wildcard_of_member {arms : List (Pattern × Expr)} (only : allWildcards arms = true)
    (arm : Pattern × Expr) (inside : arm ∈ arms) : arm.1 = .wildcard := by
  have flag := List.all_eq_true.mp only arm inside
  rcases arm with ⟨pat,expr⟩
  cases pat <;> simp_all [wildcardArm]

theorem retarget_wildcards {enums : List EnumDecl} {ctx : List Binding}
    {old new out : MonoTy} {arms : List (Pattern × Expr)}
    (only : allWildcards arms = true)
    (typed : ArmsTyping enums ctx old arms out) :
    ArmsTyping enums ctx new arms out := by
  induction arms with
  | nil => exact ArmsTyping.nil
  | cons h tail ih =>
    rcases h with ⟨pat,body⟩
    have hPat := wildcard_of_member only (pat,body) List.mem_cons_self
    change pat = .wildcard at hPat
    subst pat
    have rest : allWildcards tail = true := by simpa [allWildcards,wildcardArm] using only
    cases typed with
    | cons binds head kept =>
      change _ = [] at binds
      subst_vars
      exact ArmsTyping.cons rfl head (ih rest kept)

theorem wildcard_case_of_retargeted_arms {enums : List EnumDecl} {ctx : List Binding}
    {src : Expr} {actual phantom out : MonoTy} {arms : List (Pattern × Expr)}
    (only : nonemptyWildcards arms = true) (scrutinee : LocalTyping enums ctx src actual)
    (branches : ArmsTyping enums ctx phantom arms out) :
    LocalTyping enums ctx (.caseE src arms) out := by
  cases arms with
  | nil => simp [nonemptyWildcards] at only
  | cons head tail =>
    have wholly := nonemptyWildcards_all only
    have first := wildcard_of_member wholly head List.mem_cons_self
    apply LocalTyping.caseE scrutinee (by simp) _ (retarget_wildcards wholly branches)
    exact Or.inl ⟨head,List.mem_cons_self,by rw [first]; rfl⟩

/- A contextual compiler for default-only cases with no bindings.
The caller supplies its actual leaf compiler. In a polymorphic value
scope, each leaf may take independent fresh instances as usual. -/
mutual
  def runTree (leaf : Expr → Option Scheme) : Expr → Option Scheme
    | e@(.caseE source arms) =>
      if nonemptyWildcards arms then
        (runTree leaf source).bind (fun _ => runTreeArms leaf arms)
      else leaf e
    | e => leaf e
  termination_by structural e => e

  def runTreeArms (leaf : Expr → Option Scheme) : List (Pattern × Expr) → Option Scheme
    | [] => some ClosedCase.initial
    | (_,body)::rest => do
      let a ← runTree leaf body
      let b ← runTreeArms leaf rest
      some (ClosedCase.join a b)
  termination_by structural arms => arms
end

def LocalSound (enums : List EnumDecl) (ctx : List Binding) (compile : Expr → Option Scheme)
    (e : Expr) : Prop :=
  ∀ out, compile e = some out →
    (∃ t, out.Instance t) ∧
    ∀ t, out.Instance t → LocalTyping enums ctx e t

def LocalCovers (enums : List EnumDecl) (ctx : List Binding) (compile : Expr → Option Scheme)
    (e : Expr) : Prop :=
  ∀ out, compile e = some out → ∀ t, LocalTyping enums ctx e t →
    ∃ u, out.Instance u ∧ Subtype u t

theorem runTree_sound (enums : List EnumDecl) (ctx : List Binding) (leaf : Expr → Option Scheme)
    (leafSound : ∀ e, LocalSound enums ctx leaf e) (source : Expr) :
    LocalSound enums ctx (runTree leaf) source := by
  apply Expr.rec
    (motive_1 := LocalSound enums ctx (runTree leaf))
    (motive_2 := fun _ => True)
    (motive_3 := fun arms => allWildcards arms = true →
      ∀ out, runTreeArms leaf arms = some out →
        (∃ t, out.Instance t) ∧
        ∀ input t, out.Instance t → ArmsTyping enums ctx input arms t)
    (motive_4 := fun _ => True)
    (motive_5 := fun arm => LocalSound enums ctx (runTree leaf) arm.2)
    (t := source)
  all_goals try (intros; exact True.intro)
  case var => intro i; exact leafSound (.var i)
  case lit => intro v; exact leafSound (.lit v)
  case lam => intro body _; exact leafSound (.lam body)
  case app => intro f x _ _; exact leafSound (.app f x)
  case letE => intro a b _ _; exact leafSound (.letE a b)
  case record => intro fields _; exact leafSound (.record fields)
  case field => intro src label _; exact leafSound (.field src label)
  case ctor => intro f t; exact leafSound (.ctor f t)
  case caseE =>
    intro src arms srcIH armsIH out found
    by_cases flag : nonemptyWildcards arms = true
    · cases scrutinee : runTree leaf src with
      | none => simp [runTree,flag,scrutinee] at found
      | some sp =>
        have armResult : runTreeArms leaf arms = some out := by
          simpa [runTree,flag,scrutinee] using found
        obtain ⟨⟨input,one⟩,allSrc⟩ := srcIH sp scrutinee
        obtain ⟨existsType,allArms⟩ := armsIH (nonemptyWildcards_all flag) out armResult
        exact ⟨existsType,fun t member =>
          wildcard_case_of_retargeted_arms flag (allSrc input one) (allArms input t member)⟩
    · exact leafSound _ _ (by simpa [runTree,flag] using found)
  case nil =>
    intro _ result returned
    have eq : ClosedCase.initial = result := Option.some.inj returned
    subst result
    exact ⟨⟨.never,ClosedCase.initial_instance⟩,fun _ _ _ => ArmsTyping.nil⟩
  case cons =>
    intro arm rest headIH tailIH only result returned
    rcases arm with ⟨pat,body⟩
    have pw := wildcard_of_member only (pat,body) List.mem_cons_self
    change pat = .wildcard at pw
    subst pat
    have tailOnly : allWildcards rest = true := by simpa [allWildcards,wildcardArm] using only
    cases head : runTree leaf body with
    | none => simp [runTreeArms,head] at returned
    | some a =>
      cases tail : runTreeArms leaf rest with
      | none => simp [runTreeArms,head,tail] at returned
      | some b =>
        have eq : ClosedCase.join a b = result := by simpa [runTreeArms,head,tail] using returned
        subst result
        obtain ⟨⟨u,hl⟩,headTypes⟩ := headIH a head
        obtain ⟨⟨v,hr⟩,tailTypes⟩ := tailIH tailOnly b tail
        refine ⟨⟨.union u v,ClosedCase.pack a b u v hl hr⟩,?_⟩
        intro input t model
        obtain ⟨x,y,xm,ym,rfl⟩ := ClosedCase.unpack a b t model
        obtain ⟨xl,yl⟩ := (Order.union_is_join x y (.union x y)).mp (Order.subtype_refl _)
        exact ArmsTyping.cons (locals := []) rfl (LocalTyping.subsume (headTypes x xm) xl)
          (arms_subsume (tailTypes input y ym) yl)
  case mk => intro _ _ ih; exact ih

theorem runTree_covers (enums : List EnumDecl) (ctx : List Binding) (leaf : Expr → Option Scheme)
    (leafCovers : ∀ e, LocalCovers enums ctx leaf e) (source : Expr) :
    LocalCovers enums ctx (runTree leaf) source := by
  apply Expr.rec
    (motive_1 := LocalCovers enums ctx (runTree leaf))
    (motive_2 := fun _ => True)
    (motive_3 := fun arms => allWildcards arms = true →
      ∀ out, runTreeArms leaf arms = some out →
      ∀ input t, ArmsTyping enums ctx input arms t →
        ∃ u, out.Instance u ∧ Subtype u t)
    (motive_4 := fun _ => True)
    (motive_5 := fun arm => LocalCovers enums ctx (runTree leaf) arm.2)
    (t := source)
  all_goals try (intros; exact True.intro)
  case var => intro i; exact leafCovers (.var i)
  case lit => intro v; exact leafCovers (.lit v)
  case lam => intro body _; exact leafCovers (.lam body)
  case app => intro f x _ _; exact leafCovers (.app f x)
  case letE => intro a b _ _; exact leafCovers (.letE a b)
  case record => intro fields _; exact leafCovers (.record fields)
  case field => intro src label _; exact leafCovers (.field src label)
  case ctor => intro f t; exact leafCovers (.ctor f t)
  case caseE =>
    intro src arms _ armsIH out found target typed
    by_cases flag : nonemptyWildcards arms = true
    · cases scrutinee : runTree leaf src with
      | none => simp [runTree,flag,scrutinee] at found
      | some sp =>
        have armResult : runTreeArms leaf arms = some out := by
          simpa [runTree,flag,scrutinee] using found
        obtain ⟨input,result,_,typing,less⟩ := SingleCase.local_case_view src arms target typed
        obtain ⟨u,valid,below⟩ := armsIH (nonemptyWildcards_all flag) out armResult input result typing
        exact ⟨u,valid,Order.subtype_trans below less⟩
    · exact leafCovers _ _ (by simpa [runTree,flag] using found) target typed
  case nil =>
    intro _ result returned input target _
    have eq : ClosedCase.initial = result := Option.some.inj returned
    subst result
    exact ⟨.never,ClosedCase.initial_instance,Order.never_is_bottom _⟩
  case cons =>
    intro arm rest headIH tailIH only result returned input target typed
    rcases arm with ⟨pat,body⟩
    have pw := wildcard_of_member only (pat,body) List.mem_cons_self
    change pat = .wildcard at pw
    subst pat
    have tailOnly : allWildcards rest = true := by simpa [allWildcards,wildcardArm] using only
    cases head : runTree leaf body with
    | none => simp [runTreeArms,head] at returned
    | some a =>
      cases tail : runTreeArms leaf rest with
      | none => simp [runTreeArms,head,tail] at returned
      | some b =>
        have eq : ClosedCase.join a b = result := by simpa [runTreeArms,head,tail] using returned
        subst result
        cases typed with
        | cons binds first later =>
          change _ = [] at binds
          subst_vars
          obtain ⟨u,hm,hl⟩ := headIH a head target first
          obtain ⟨v,tm,tl⟩ := tailIH tailOnly b tail input target later
          exact ⟨.union u v,ClosedCase.pack a b u v hm tm,(Order.union_is_join _ _ _).mpr ⟨hl,tl⟩⟩
  case mk => intro _ _ ih; exact ih

/-- The case node itself adds no search obligation. For an arbitrary
local typing context, the children can be handled inductively. -/
theorem runTree_case_complete (enums : List EnumDecl) (ctx : List Binding)
    (leaf : Expr → Option Scheme) (src : Expr) (arms : List (Pattern × Expr))
    (flag : nonemptyWildcards arms = true)
    (srcIH : ∀ t : MonoTy, LocalTyping enums ctx src t → ∃ s, runTree leaf src = some s)
    (armsIH : ∀ arm ∈ arms, ∀ t : MonoTy, LocalTyping enums ctx arm.2 t →
      ∃ s, runTree leaf arm.2 = some s)
    (target : MonoTy) (typed : LocalTyping enums ctx (.caseE src arms) target) :
    ∃ s, runTree leaf (.caseE src arms) = some s := by
  obtain ⟨input,result,read,checked,_⟩ := SingleCase.local_case_view src arms target typed
  obtain ⟨value,sourceRan⟩ := srcIH input read
  have branches : ∃ joined, runTreeArms leaf arms = some joined := by
    have only := nonemptyWildcards_all flag
    clear flag srcIH sourceRan typed
    induction arms with
    | nil => exact ⟨_,rfl⟩
    | cons arm tail ih =>
      rcases arm with ⟨pat,body⟩
      have pw := wildcard_of_member only (pat,body) List.mem_cons_self
      change pat = .wildcard at pw
      subst pat
      have rest : allWildcards tail = true := by simpa [allWildcards,wildcardArm] using only
      cases checked with
      | cons assigned head remaining =>
        change _ = [] at assigned
        subst_vars
        obtain ⟨a,gotA⟩ := armsIH (.wildcard,body) List.mem_cons_self result head
        obtain ⟨b,gotB⟩ := ih (fun e mem => armsIH e (List.mem_cons_of_mem _ mem)) remaining rest
        exact ⟨ClosedCase.join a b,by simp [runTreeArms,gotA,gotB]⟩
  obtain ⟨joined,armsRan⟩ := branches
  exact ⟨joined,by simp [runTree,flag,sourceRan,armsRan]⟩

end Yulang.Goal.DefaultCase
