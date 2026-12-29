module
public import Slope.Drop

/-! The discount stops when either part reaches one quarter of its initial size. -/
@[expose] public section
namespace Slope
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

variable {d e w f g : ℝ}

noncomputable def clipped (w : ℝ) (r s : ℕ) := min (r:ℝ) (w*s)
noncomputable def ceiling (d w x : ℝ) (n r s : ℕ) :=
  (target r s+3*support x r s)/4 - d*clipped w r s + d*n/4

lemma clip_x (a' : a ≤ r) (w : ℝ) (s : ℕ) :
    clipped w r s ≤ clipped w (r-a) s + a := by
  unfold clipped
  rw [Nat.cast_sub a',← sub_le_iff_le_add]
  exact le_min (by linarith [min_le_left (r:ℝ) (w*s)])
    (by linarith [min_le_right (r:ℝ) (w*s),Nat.cast_nonneg (α := ℝ) a])

lemma clip_y (p : 0 < s) (l : 0 < L) (h : L^2*r = s) (b' : b ≤ s) (w : ℝ) :
    clipped w r s ≤ clipped w r (s-b) + b / L^2 := by
  have u := min_le_left (r:ℝ) (w*s)
  have v := min_le_right (r:ℝ) (w*s)
  have e : (s:ℝ)/L^2 = r := (div_eq_iff (by positivity)).mpr (by linarith)
  unfold clipped
  rw [Nat.cast_sub b',← sub_le_iff_le_add]
  apply le_min
  · linarith [show 0 ≤ (b:ℝ)/L^2 by positivity]
  apply (mul_le_mul_iff_left₀ (show (0:ℝ) < s by positivity)).mp
  have z : (b:ℝ)/L^2*s = b*(r:ℝ) := by rw [div_mul_eq_mul_div, mul_div_assoc, e]
  have t : 0 ≤ (s:ℝ)-b := by exact sub_nonneg.mpr (by exact_mod_cast b')
  linarith [mul_le_mul_of_nonneg_right v t,mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α := ℝ) b)]

lemma ceiling_x (a' : a ≤ r)
    (dp : 0 < d) (w x : ℝ) (n : ℕ) :
    (target r s-target (r-a) s+3*x*a)/4-d*a ≤
      ceiling d w x n r s-ceiling d w x n (r-a) s := by
  unfold ceiling support
  rw [Nat.cast_sub a']
  linarith [mul_le_mul_of_nonneg_left (clip_x a' w s) dp.le]

lemma ceiling_y (p : 0 < s) (l : 0 < L) (h : L^2*r = s) (b' : b ≤ s)
    (dp : 0 < d) (w x : ℝ) (n : ℕ) :
    b*((1/L+3/x)/4-d/L^2) ≤ ceiling d w x n r s-ceiling d w x n r (s-b) := by
  have u := mul_le_mul_of_nonneg_left (clip_y p l h b' w) dp.le
  have v := tangent_y l h b'
  unfold ceiling support
  rw [Nat.cast_sub b',sub_div (s:ℝ)]
  simp only [div_eq_mul_inv] at u v ⊢
  linarith

end Slope
