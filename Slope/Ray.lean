module
public import Slope.Levels
public import Slope.Universal
public import Mathlib.Data.Nat.Log

/-! The ray n, floor(x²n) and a finite bound in terms of the nearby rationals. -/
@[expose] public section
namespace Slope

open Finset
variable {r s a b n m k j i t l u v z p q Q h A K L M N : ℕ} {x y w d : ℝ}

noncomputable def secondPart (x : ℝ) (n : ℕ) : ℕ := ⌊x^2*n⌋₊
noncomputable def rayGap (x : ℝ) (n : ℕ) :=
  target n (secondPart x n) - excess n (secondPart x n)
def bits (n : ℕ) := Nat.log 2 n + 1

lemma min_size (o : 1 ≤ x) (n : ℕ) : n ≤ secondPart x n := by
  apply Nat.le_floor
  simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=2) o) (Nat.cast_nonneg (α := ℝ) n)

lemma max_size (o : 1 ≤ x) (u : x ≤ K) (n : ℕ) : secondPart x n ≤ K^2*n := by
  have g := Nat.floor_le (show 0 ≤ x^2*n by positivity)
  exact_mod_cast g.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith) u 2) (Nat.cast_nonneg n))

lemma gap_nonneg (x : ℝ) (n : ℕ) : 0 ≤ rayGap x n :=
  sub_nonneg.mpr (excess_upper ..)

theorem cube_floor (o : 1 ≤ x) (p : 0 < n) :
    (n:ℝ) ≤ (8192*rayGap x n)^3 := by
  have l := min_size o n
  exact le_trans (by exact_mod_cast l : (n:ℝ) ≤ secondPart x n) (universal_size p l)

lemma rounded (o : 1 ≤ x) (p : 0 < n) :
    target n (secondPart x n) ≤ base x n (secondPart x n) + 2 := by
  let s := secondPart x n
  have f : (s:ℝ) ≤ x^2*n := Nat.floor_le (by positivity)
  have g : x^2*n < (s:ℝ)+1 := Nat.lt_floor_add_one _
  have xp : 0 < x := by linarith
  have sp : (1:ℝ) ≤ s := by exact_mod_cast (p.trans_le (min_size o n) : 0 < s)
  have sp' : (0:ℝ) < s := by linarith
  have q : ((s:ℝ)-x^2*n)^2 ≤ x*s := by
    nlinarith [mul_le_mul o sp (by norm_num) xp.le]
  change target n s ≤ base x n s + 2
  unfold base offset
  field_simp
  linarith [mul_le_mul_of_nonneg_right (tangent xp n s) sp'.le]

lemma fee_gap (o : 1 ≤ x) (u : x ≤ K) (p : 0 < n) (ap : 0 < A)
    (e : 8 ≤ b) (v : 3*b ≤ j) (f : secondPart x n ≤ sizeAt K A j)
    (g : ∀ i, b < i → i ≤ j → Spaced x K A (side i) (2*i)) :
    rayGap x n ≤ 32*feeAt K A j := by
  have h := accumulate o u ap e (by omega : b ≤ j) g n (secondPart x n)
    (p.trans_le (min_size o n)) f
  have z : (sizeAt K A b:ℝ) ≤ feeAt K A j := by exact_mod_cast start_paid v
  have kp : 1 ≤ K := by exact_mod_cast o.trans u
  have r : (1:ℝ) ≤ feeAt K A j := by exact_mod_cast fee_pos kp ap j
  unfold rayGap
  linarith [rounded o p]

def upperC (K : ℕ) := 2^87 * K^8

theorem local_upper (o : 1 ≤ x) (u : x ≤ K) (p : 0 < n) (ap : 0 < A)
    (e : 8 ≤ b) (v : 3*b ≤ j) (f : secondPart x n ≤ sizeAt K A j)
    (w : sizeAt K A j ≤ 192*K^2*n)
    (g : ∀ i, b < i → i ≤ j → Spaced x K A (side i) (2*i)) :
    rayGap x n ^ 3 ≤ ((upperC K * A^2 * n:ℕ):ℝ) := by
  have a := pow_le_pow_left₀ (gap_nonneg x n) (fee_gap o u p ap e v f g) 3
  apply a.trans
  have t := Nat.mul_le_mul_left (32^3*multiplier K A ^ 2) w
  have h : (32*feeAt K A j)^3 ≤ upperC K*A^2*n := by
    rw [mul_pow,fee_cube]
    unfold upperC multiplier at *
    linarith [show 0 ≤ K^8*A^2*n by omega]
  exact_mod_cast h

end Slope
