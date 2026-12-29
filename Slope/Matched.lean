module
public import Slope.Tilt

/-! A lower bound uniform in the denominator for the rational ray. -/
@[expose] public section
namespace Slope

open Finset
variable {r s a b n m k j i t l u v z p q Q h A K L M N : ℕ} {x y w d : ℝ}

lemma matched (qp : 0 < q) (p m : ℕ) :
    horiz p q (q^2*m) = ((p^2*q*m:ℕ):ℝ) ∧ vert q (p^2*m) = ((p^2*q*m:ℕ):ℝ) := by
  unfold horiz vert slope
  push_cast
  constructor
  · field_simp
  · ring

lemma target_match (p q m : ℕ) :
    target (q^2*m) (p^2*m) = 2*(p:ℝ)*q*m := by
  have h := target_sq (q^2*m) (p^2*m)
  push_cast at h
  nlinarith [target_nn (q^2*m) (p^2*m),show 0 ≤ 2*(p:ℝ)*q*m by positivity]

lemma tilt_match (qp : 0 < q) (p m : ℕ) :
    tilt p q (q^2*m) (p^2*m) =
      p*(target (q^2*m) (p^2*m) - (excess (q^2*m) (p^2*m):ℝ)) := by
  rw [tilt,(matched qp p m).1,(matched qp p m).2,target_match]
  push_cast
  ring

lemma matched_lower (f : Ratio K p q) (jp : 0 < j) (lo : level j ≤ 16*K*(p^2*q*m))
    (hi : K*(p^2*q*m) ≤ level j) :
    (j:ℝ)*side j ≤ 8192*(K:ℝ)*p*(target (q^2*m) (p^2*m) - (excess (q^2*m) (p^2*m):ℝ)) := by
  obtain ⟨e,g⟩ := matched f.qp p m
  have a : K*horiz p q (q^2*m) ≤ level j := by rw [e]; exact_mod_cast hi
  have b : K*vert q (p^2*m) ≤ level j := by rw [g]; exact_mod_cast hi
  have w := tilt_wall jp f a b (by rw [e,g,sub_self,abs_zero]; positivity)
  rw [tilt_match f.qp,wall,e,g,sub_self,abs_zero,mul_zero,Real.exp_zero] at w
  have l : (level j:ℝ) ≤ 16*K*((p^2*q*m:ℕ):ℝ) := by exact_mod_cast lo
  have u := mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α := ℝ) K)
  linarith [mul_le_mul_of_nonneg_left l (rate_pos j).le,rate_level j]

lemma matched_cube (f : Ratio K p q) (jp : 0 < j) (lo : level j ≤ 16*K*(p^2*q*m))
    (hi : K*(p^2*q*m) ≤ level j) :
    ((q^2*m:ℕ):ℝ)*j^2 ≤ 2^69*(K:ℝ)^3*q^2*
      (target (q^2*m) (p^2*m) - (excess (q^2*m) (p^2*m):ℝ))^3 := by
  let D := target (q^2*m) (p^2*m) - (excess (q^2*m) (p^2*m):ℝ)
  have h := pow_le_pow_left₀ (by positivity) (matched_lower f jp lo hi) 3
  have u : (K:ℝ)*(p^2*q*m) ≤ C*j*(side j:ℝ)^3 := by exact_mod_cast hi
  have z := mul_le_mul_of_nonneg_right u (sq_nonneg (j:ℝ))
  rw [← big_C,Nat.cast_ofNat] at z
  have a : (p:ℝ) ≤ K*(q:ℝ) := by exact_mod_cast f.hi
  have n : 0 ≤ D := sub_nonneg.mpr (excess_upper ..)
  have v := mul_le_mul_of_nonneg_left a (show 0 ≤ (K:ℝ)^3*p^2*q*D^3 by positivity)
  have w := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) q)
  have e := mul_le_mul_of_nonneg_right z (Nat.cast_nonneg (α := ℝ) q)
  have kp := f.kp
  have pp := f.pp
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < K*(p:ℝ)^2 by positivity)).mp
  push_cast
  unfold D at v
  linarith

end Slope
