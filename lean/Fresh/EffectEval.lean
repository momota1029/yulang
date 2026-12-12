import Fresh.EffectSyntax

/-! The reference interpreter emits absolute origins and compares
    them with lexical handler positions. Compilation emits only raw
    requests and raw handlers. It inserts the cast at both demand
    sites and transports the environment and result of a paired region. -/
namespace Fresh.Effect.Expr
open Env (put across)
variable {n k : Nat} {Γ : List Shape} {a : Shape}

def reference {Γ : List Shape} {a : Shape} {k : Nat} (e : Expr Γ a k) : Layout k n → Zone n → Env n Γ → Run n a :=
  match e with
  | .var i => fun _ _ σ => σ _ i
  | .lit x => fun _ _ _ => .ret x
  | .send key x => fun s z σ =>
    (reference x s z σ).bind fun v => .ask (origin z key) v .ret
  | .branch test x yes no => fun s z σ =>
    (reference x (left s) z σ).bind fun v =>
      if test v then reference yes (left (right s)) z σ
      else reference no (right (right s)) z σ
  | .pair x y => fun s z σ =>
    (reference x (left s) z σ).bind fun u =>
      (reference y (right s) z σ).bind fun v => .ret (u,v)
  | .fst x => fun s z σ => (reference x s z σ).bind fun u => .ret u.1
  | .snd x => fun s z σ => (reference x s z σ).bind fun u => .ret u.2
  | .bind x y => fun s z σ =>
    (reference x (left s) z σ).bind fun u => reference y (right s) z (put σ (.ret u))
  | .fn body => fun s z σ => .ret fun u => reference body s z (put σ (.ret u))
  | .consumer body => fun s z σ => .ret fun t => reference body s z (put σ t)
  | .call f x => fun s z σ =>
    (reference f (left s) z σ).bind fun h => h (reference x (right s) z σ)
  | .pipe x f => fun s z σ =>
    (reference f (right s) z σ).bind fun h => (reference x (left s) z σ).bind h
  | .pass use f => fun s z σ =>
    (reference use (left s) z σ).bind fun h =>
      (reference f (right s) z σ).bind fun g => h (fun arg => arg.bind g)
  | .region mask body => fun s z σ =>
    let q := enter z (s 0) mask
    reference body (nested s) q σ
  | .handle key test x arm => fun s z σ =>
    (reference x (left s) z σ).handle (origin z key) test .ret fun payload resume =>
      reference arm (right s) z (put (put σ (.ret resume)) (.ret payload))

def compile {Γ : List Shape} {a : Shape} {k : Nat} (e : Expr Γ a k) : Layout k n → Zone n → Env n Γ → Run n a :=
  match e with
  | .var i => fun _ _ σ => σ _ i
  | .lit x => fun _ _ _ => .ret x
  | .send key x => fun s z σ =>
    (compile x s z σ).bind fun v => .ask (raw key) v .ret
  | .branch test x yes no => fun s z σ =>
    (compile x (left s) z σ).bind fun v =>
      if test v then compile yes (left (right s)) z σ
      else compile no (right (right s)) z σ
  | .pair x y => fun s z σ =>
    (compile x (left s) z σ).bind fun u =>
      (compile y (right s) z σ).bind fun v => .ret (u,v)
  | .fst x => fun s z σ => (compile x s z σ).bind fun u => .ret u.1
  | .snd x => fun s z σ => (compile x s z σ).bind fun u => .ret u.2
  | .bind x y => fun s z σ =>
    (compile x (left s) z σ).bind fun u => compile y (right s) z (put σ (.ret u))
  | .fn body => fun s z σ => .ret fun u => compile body s z (put σ (.ret u))
  | .consumer body => fun s z σ => .ret fun t => compile body s z (put σ t)
  | .call f x => fun s z σ =>
    (compile f (left s) z σ).bind fun h => h (compile x (right s) z σ)
  | .pipe x f => fun s z σ =>
    (compile f (right s) z σ).bind fun h => force h (compile x (left s) z σ)
  | .pass use f => fun s z σ =>
    (compile use (left s) z σ).bind fun h =>
      (compile f (right s) z σ).bind fun g => h (force g)
  | .region mask body => fun s z σ =>
    let q := enter z (s 0) mask
    cross q z _ (compile body (nested s) q (across z q σ))
  | .handle key test x arm => fun s z σ =>
    (compile x (left s) z σ).handle (raw key) test .ret fun payload resume =>
      compile arm (right s) z (put (put σ (.ret resume)) (.ret payload))

def run (e : Expr [] a k) : Run k a := compile e id root Env.empty

end Fresh.Effect.Expr
