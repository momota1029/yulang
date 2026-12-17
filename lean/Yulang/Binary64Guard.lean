import Yulang.Binary64Scale

/-!
# Rounding with one guard bit and a nonzero-remainder flag

Read `nearest_eq` first. The bit-length estimate left at most two
possible spacings. The extra bit in the quotient and the sticky flag
settle ties without ever rounding an intermediate value.
-/
namespace Yulang.Binary64Bands

open Binary64Rounding

def Chunk.keep (c : Chunk) (r : Nat) : Bool :=
  let remainder := c.leading % (2*r)
  decide (remainder < r ∨
    (remainder = r ∧ c.sticky = false ∧ c.leading / (2*r) % 2 = 0))

def finish (s r : Nat) (c : Chunk) : Nat :=
  let rank := s*hidden + c.leading / (2*r)
  min finiteLimit (if c.keep r then rank else rank+1)

private theorem half (a b t : Nat) (hb : 0 < b) :
    ((divide a b).leading < t ↔ a < t * b) ∧
    ((divide a b).leading = t ∧ (divide a b).sticky = false ↔ a = t * b) := by
  refine ⟨Nat.div_lt_iff_lt_mul hb,?_⟩
  simp only [divide,decide_eq_false_iff_not]
  constructor
  · rintro ⟨rfl,zero⟩
    have h := Nat.mod_add_div a b
    have ze : a%b = 0 := by omega
    rw [ze,Nat.zero_add,Nat.mul_comm] at h
    exact h.symm
  · intro h
    rw [h,Nat.mul_div_cancel _ hb]
    simp

theorem interval (a b r : Nat) (hb : 0 < b) (hr : 0 < r) :
    let k := (divide (2*a) b).leading / (2*r)
    k * (b*r) ≤ a ∧ a < (k+1) * (b*r) := by
  let k := 2*a / b / (2*r)
  have pos : 0 < 2*r := Nat.mul_pos (by decide) hr
  have low : k * (2*r) * b ≤ 2*a :=
    (Nat.le_div_iff_mul_le hb).mp (Nat.div_mul_le_self _ _)
  have high : 2*a < (k+1) * (2*r) * b :=
    (Nat.div_lt_iff_lt_mul hb).mp ((Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _))
  rw [show k * (2*r) * b = 2 * (k*(b*r)) by ac_rfl] at low
  rw [show (k+1)*(2*r)*b = 2 * ((k+1)*(b*r)) by ac_rfl] at high
  change k * (b*r) ≤ a ∧ a < (k+1) * (b*r)
  omega

theorem keep_iff (a b r : Nat) (hb : 0 < b) :
    let c := divide (2*a) b
    let k := c.leading / (2*r)
    c.keep r ↔ 2*a < k*(b*r) + (k+1)*(b*r) ∨
      (2*a = k*(b*r) + (k+1)*(b*r) ∧ k%2 = 0) := by
  let c := divide (2*a) b
  let k := c.leading / (2*r)
  have cross : k*(b*r) + (k+1)*(b*r) = (k*(2*r)+r)*b := by
    rw [Nat.add_mul,Nat.add_mul]
    simp only [Nat.one_mul]
    rw [show k * (2*r) * b = k*(b*r) + k*(b*r) by
      rw [show 2*r = r+r by omega, Nat.mul_add, Nat.add_mul]
      ac_rfl]
    ac_rfl
  have rem : c.leading % (2*r) + k*(2*r) = c.leading := by
    rw [Nat.mul_comm k]; exact Nat.mod_add_div _ _
  obtain ⟨lt,eq⟩ := half (2*a) b (k*(2*r)+r) hb
  dsimp only
  rw [cross,←lt,←eq,Chunk.keep,decide_eq_true_eq]
  change c.leading % (2*r) < r ∨
      (c.leading % (2*r) = r ∧ c.sticky = false ∧ k%2 = 0) ↔
    c.leading < k*(2*r)+r ∨ (c.leading = k*(2*r)+r ∧ c.sticky = false) ∧ k%2 = 0
  have first : c.leading % (2*r) < r ↔ c.leading < k*(2*r)+r := by omega
  have second : c.leading % (2*r) = r ↔ c.leading = k*(2*r)+r := by omega
  rw [first, second,and_assoc]

private theorem adjacent (s d k : Nat) (lo : s = 0 ∨ hidden ≤ k) (hi : k < 2*hidden) :
    grid d (s*hidden+k) = k*scale d s ∧ grid d (s*hidden+k+1) = (k+1)*scale d s := by
  have lo' : s = 0 ∨ hidden ≤ k+1 := by omega
  rw [grid,grid,band s k lo (by omega),Nat.add_assoc _ k,band s (k+1) lo' hi,scale]
  constructor <;> ac_rfl

theorem nearest_eq (n b d s r : Nat) (hb : 0 < b) (hd : 0 < d) (hr : r = 1 ∨ r = 2)
    (power : b*r = scale d s)
    (lo : s = 0 ∨ hidden ≤ (divide (2*n) b).leading / (2*r))
    (hi : (divide (2*n) b).leading / (2*r) < 2*hidden) :
    finish s r (divide (2*n) b) = reference n d := by
  let c := divide (2*n) b
  let k := c.leading / (2*r)
  obtain ⟨l,u⟩ := interval n b r hb (by omega)
  obtain ⟨v,w⟩ := adjacent s d k lo hi
  rw [←power] at v w
  have lower : grid d (s*hidden+k) ≤ n := v.symm ▸ l
  have upper : n < grid d (s*hidden+k+1) := w.symm ▸ u
  rw [from_bracket n d _ hd lower upper, nearest, v,w]
  have answer := keep_iff n b r hb
  have parity : (s*hidden+k)%2 = k%2 := by unfold hidden; omega
  dsimp only [finish,distance]
  congr 1
  apply ite_congr _ (fun _ => rfl) (fun _ => rfl)
  dsimp only at answer
  rw [parity,answer]
  change k*(b*r) ≤ n at l
  change n < (k+1)*(b*r) at u
  apply propext
  change 2*n < k*(b*r) + (k+1)*(b*r) ∨ (2*n = k*(b*r) + (k+1)*(b*r) ∧ k%2=0) ↔ _
  omega

end Yulang.Binary64Bands
