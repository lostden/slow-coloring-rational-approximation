module
public import Slope.Lower

/-! The edgeless coefficient and its diminishing increments. -/
@[expose] public section
namespace Slope
open Finset
variable {n m j k r t : ℕ}

noncomputable def weight : ℕ → ℝ
  | 0 => 0
  | n+1 => rise 1 (weight n)

@[simp] lemma weight_zero : weight 0 = 0 := by rw [weight]

lemma weight_next (n : ℕ) : weight (n+1) = rise 1 (weight n) := by rw [weight]

lemma weight_lt (n : ℕ) : weight n < weight (n+1) := by
  rw [weight_next]
  exact rise_gt (by omega) _

lemma weight_mono (h : m ≤ n) : weight m ≤ weight n :=
  (strictMono_nat_of_lt_succ weight_lt).monotone h

lemma weight_pos (p : 0 < n) : 0 < weight n := by
  simpa using strictMono_nat_of_lt_succ weight_lt p

lemma weight_nn (n : ℕ) : 0 ≤ weight n := by
  simpa using weight_mono (Nat.zero_le n)

lemma weight_step (n : ℕ) : weight (n+1) * (weight (n+1) - weight n) = 1 := by
  rw [weight_next,rise_eq,Nat.cast_one]

lemma weight_drop (h : m ≤ n) :
    (n:ℝ) - m ≤ weight n * (weight n - weight m) := by
  induction h with
  | refl => simp
  | @step k h ih =>
    have := mul_le_mul_of_nonneg_right (weight_lt k).le
      (sub_nonneg.mpr (weight_mono h))
    push_cast
    linarith [weight_step k]

lemma weight_card (p : m + t = n) :
    (t:ℝ) ≤ weight n * (weight n - weight m) := by
  have a : (m:ℝ) + t = n := by exact_mod_cast p
  linarith [weight_drop (show m ≤ n by omega)]

lemma weight_size (n : ℕ) : (n:ℝ) ≤ weight n * weight n := by
  simpa using weight_drop (Nat.zero_le n)

lemma weight_at_one : weight 1 = 1 := by
  have := weight_step 0
  rw [weight_zero, sub_zero] at this
  nlinarith [weight_nn 1]

end Slope
