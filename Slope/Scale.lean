module
public import Slope.Rate

/-! Square-root potential and the upper response inequalities. -/
@[expose] public section
namespace Slope
open Finset
variable {n m j k r t : ℕ}

variable {x y z : ℝ}

noncomputable def scale (r : ℕ) := Real.sqrt (2 * (r:ℝ))

lemma scale_nn (r : ℕ) : 0 ≤ scale r := Real.sqrt_nonneg _

lemma scale_sq (r : ℕ) : scale r ^ 2 = 2 * (r:ℝ) := Real.sq_sqrt (by positivity)

lemma scale_mono (h : m ≤ n) : scale m ≤ scale n := by
  apply Real.sqrt_le_sqrt
  have : (m:ℝ) ≤ n := by exact_mod_cast h
  linarith

lemma drop_scale (p : n + t = r) :
    (t:ℝ) ≤ (scale r - scale n)*scale r := by
  have a : (n:ℝ) + t = r := by exact_mod_cast p
  nlinarith [scale_sq r,scale_sq n,sq_nonneg (scale r - scale n)]

lemma less_scale (p : n + t = r) (b : m ≤ x*(x-y)) (h : (x-y)*scale r < t)
    (u : 0 ≤ x) : x * scale n + m ≤ x * scale r := by
  have a := drop_scale p
  have d : x-y < scale r - scale n :=
    lt_of_mul_lt_mul_right (lt_of_lt_of_le h a) (scale_nn r)
  have := mul_le_mul_of_nonneg_left d.le u
  linarith

lemma saved_square (p : 0 < m) (u : 0 < x) (v : 0 ≤ y)
    (h : rise m y ≤ x) : y*y + m ≤ x*x := by
  have a := (rise_le p u).mp h
  have t := lt_of_lt_of_le (rise_gt p _) h
  nlinarith

end Slope
