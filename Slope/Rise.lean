module
public import Slope.Join
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-! The inverse of a step in the leading coefficient. -/
@[expose] public section
namespace Slope
open Finset
variable {n m j k r t : ℕ}

variable {x y a b : ℝ}

/-- For positive m, this is the positive solution of z(z-x) = m. -/
noncomputable def rise (m : ℕ) (x : ℝ) : ℝ :=
  (x + Real.sqrt (x^2 + 4*m)) / 2

lemma rise_eq (m : ℕ) (x : ℝ) : rise m x * (rise m x - x) = m := by
  unfold rise
  nlinarith [Real.sq_sqrt (show 0 ≤ x^2 + 4 * (m:ℝ) by positivity)]

lemma rise_pos (p : 0 < m) (x : ℝ) : 0 < rise m x := by
  unfold rise
  have a : (0:ℝ) < m := by exact_mod_cast p
  have w := Real.sq_sqrt (show 0 ≤ x^2 + 4 * (m:ℝ) by positivity)
  have z := Real.sqrt_nonneg (x^2 + 4 * (m:ℝ))
  by_contra h
  have : Real.sqrt (x^2 + 4 * (m:ℝ)) ≤ -x := by linarith
  nlinarith [mul_self_le_mul_self z this]

lemma rise_gt (p : 0 < m) (x : ℝ) : x < rise m x := by
  have := rise_pos p x
  have : (0:ℝ) < m := by exact_mod_cast p
  by_contra h
  nlinarith [rise_eq m x]

lemma rise_mono (p : 0 < m) (g : x ≤ y) : rise m x ≤ rise m y := by
  by_contra h
  push Not at h
  have q := mul_lt_mul_of_pos_left
    (show rise m y - y < rise m x - x by linarith) (rise_pos p y)
  have t := mul_lt_mul_of_pos_right h (sub_pos.mpr (rise_gt p x))
  nlinarith [rise_eq m y,rise_eq m x]

lemma le_rise (p : 0 < m) (q : 0 < a) :
    a ≤ rise m x ↔ a * (a-x) ≤ m := by
  constructor
  · intro h
    have t := mul_le_mul_of_nonneg_left (sub_le_sub_right h x) q.le
    have := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (rise_gt p x).le)
    linarith [rise_eq m x]
  · intro h
    by_contra w
    push Not at w
    have t := mul_lt_mul_of_pos_right w (sub_pos.mpr (rise_gt p x))
    have := mul_lt_mul_of_pos_left (sub_lt_sub_right w x) q
    linarith [rise_eq m x]

lemma rise_le (p : 0 < m) (q : 0 < a) :
    rise m x ≤ a ↔ (m:ℝ) ≤ a * (a-x) := by
  constructor
  · intro h
    have t := mul_le_mul_of_nonneg_left (sub_le_sub_right h x) q.le
    have := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (rise_gt p x).le)
    linarith [rise_eq m x]
  · intro h
    by_contra w
    push Not at w
    have t := mul_lt_mul_of_pos_right w (sub_pos.mpr (rise_gt p x))
    have := mul_lt_mul_of_pos_left (sub_lt_sub_right w x) q
    linarith [rise_eq m x]

end Slope
