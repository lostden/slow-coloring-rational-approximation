module
public import Slope.Rounding

/-! Good enough approximations force large gaps at explicit scales. -/
@[expose] public section
namespace Slope

open Finset
variable {r s a b n m k j i t l u v z p q Q h A K L M N : ℕ} {x y w d : ℝ}

lemma long_lower (o : 1 ≤ x) (h : 2^42 ≤ n) : 2 ≤ rayGap x n := by
  have f := cube_floor o (by omega : 0 < n)
  have u : (2:ℝ)^42 ≤ n := by exact_mod_cast h
  by_contra! a
  have e := pow_lt_pow_left₀ (by linarith : 8192*rayGap x n < 16384)
    (mul_nonneg (by norm_num) (gap_nonneg x n)) (by decide : (3:ℕ) ≠ 0)
  linarith

lemma bit_limit (jp : 0 < j) (u : n ≤ level j) : bits n ≤ 35*j := by
  have w := Nat.log_mono_right (b := 2) (u.trans (level_upper j))
  rw [Nat.log_pow (by decide)] at w
  unfold bits
  omega

def lowerC (K : ℕ) := 2^72 * K^3

theorem near_rational (o : 1 ≤ x) (v : x+1 ≤ K) (qp : 0 < q) (e : K*q ≤ j)
    (l : 2^42 ≤ j) (a : |x-(p:ℝ)/q| * side (40*j) ≤ 1) :
    ∃ n, j ≤ n ∧ bits n ≤ 35*j ∧
      (n:ℝ)*j^2 ≤ lowerC K*(q:ℝ)^2*rayGap x n^3 := by
  have f := ratio_near o v qp e a
  obtain ⟨m,y,t,g,h⟩ := sample f e
  have j0 : 0 < j := by omega
  have n0 := y.trans (Nat.le_mul_of_pos_left m (show 0 < q^2 by positivity))
  refine ⟨q^2*m,n0,bit_limit j0 t,?_⟩
  obtain ⟨u,w⟩ := rounding_interval o (by linarith : x ≤ K) f e t a
  have z := gap_monotone (Nat.mul_le_mul_right m (Nat.pow_le_pow_left f.lo 2)) u w
  have gl := long_lower o (l.trans n0)
  have br : target (q^2*m) (p^2*m) - (excess (q^2*m) (p^2*m):ℝ) ≤ 2*rayGap x (q^2*m) := by
    unfold rayGap at *
    linarith
  have b := pow_le_pow_left₀ (sub_nonneg.mpr (excess_upper ..)) br 3
  have c := mul_le_mul_of_nonneg_left b (show (0:ℝ) ≤ 2^69*(K:ℝ)^3*q^2 by positivity)
  unfold lowerC
  push_cast
  have y' := matched_cube f j0 g h
  push_cast at y'
  linarith

theorem large_peaks (o : 1 ≤ x) (v : x+1 ≤ K) (ak : K ≤ A)
    (h : ¬Exponential x (40*A)) (m : ℕ) :
    ∃ n ≥ m, 0 < n ∧ (n:ℝ)*A^2 ≤ lowerC K*rayGap x n^3 := by
  unfold Exponential at h
  push Not at h
  obtain ⟨p,q,qp,z⟩ := h (40*(m+2^42))
  let j := A*q+(m+2^42)
  rw [show 40*A*q+40*(m+2^42)=40*j by unfold j; ring] at z
  have aq : A*q ≤ j := by unfold j; omega
  have l : m+2^42 ≤ j := by unfold j; omega
  obtain ⟨n,nj,_,g⟩ := near_rational o v qp ((Nat.mul_le_mul_right q ak).trans aq)
    (by omega : 2^42 ≤ j) z.le
  refine ⟨n,by omega,by omega,?_⟩
  have u : (A:ℝ)*q ≤ j := by exact_mod_cast aq
  have t := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) u 2)
    (Nat.cast_nonneg (α := ℝ) n)
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < (q:ℝ)^2 by positivity)).mp
  linarith

end Slope
