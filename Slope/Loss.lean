module
public import Slope.Bipartite

/-! The deficit in the square of the independent-set coefficient. -/
@[expose] public section
namespace Slope
open Finset
variable {n m j k r t : ℕ}

/-- The harmonic sum H_n. -/
noncomputable def harmonic (n : ℕ) : ℝ := 2 * allowance n

noncomputable def loss (n : ℕ) : ℝ := 2*n - (weight n)^2

@[simp] lemma harmonic_zero : harmonic 0 = 0 := by
  simp [harmonic,allowance]

lemma harmonic_add (n : ℕ) : harmonic (n+1) = harmonic n + 1/((n+1:ℕ):ℝ) := by
  unfold harmonic
  rw [allowance]
  have h : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
  field_simp

lemma harmonic_nn (n : ℕ) : 0 ≤ harmonic n := by
  have a := allowance_mono (Nat.zero_le n)
  rw [allowance] at a
  unfold harmonic
  linarith

lemma harmonic_le (n : ℕ) : harmonic n ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_add]
    have h : (1:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos n
    have a := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) h
    rw [div_one] at a
    push_cast at *
    linarith

lemma harmonic_sq (n : ℕ) : (harmonic n)^2 ≤ 2*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have p : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
    have a : (harmonic (n+1) - harmonic n) * ((n+1:ℕ):ℝ) = 1 := by
      rw [harmonic_add,add_sub_cancel_left,div_mul_cancel₀ _ p.ne']
    have h : harmonic n ≤ harmonic (n+1) := by
      rw [harmonic_add]
      exact le_add_of_nonneg_right (by positivity)
    have u := mul_le_mul_of_nonneg_left (harmonic_le (n+1)) (sub_nonneg.mpr h)
    push_cast at *
    nlinarith [sq_nonneg (harmonic (n+1)-harmonic n)]

@[simp] lemma loss_zero : loss 0 = 0 := by simp [loss]

lemma loss_add (n : ℕ) : loss (n+1) = loss n + 1/(weight (n+1))^2 := by
  have a := weight_step n
  have b : weight (n+1) - weight n = 1/weight (n+1) := by
    exact (eq_div_iff (weight_pos (Nat.succ_pos n)).ne').mpr (by linarith)
  have c := congrArg (fun x : ℝ => x^2) b
  change (weight (n+1) - weight n)^2 = (1/weight (n+1))^2 at c
  rw [div_pow,one_pow] at c
  unfold loss
  push_cast
  linarith

lemma loss_basic (n : ℕ) : 0 ≤ loss n ∧ loss n ≤ harmonic n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [loss_add,harmonic_add]
    have p : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
    have a := weight_size (n+1)
    rw [← sq] at a
    have u := one_div_le_one_div_of_le p a
    exact ⟨add_nonneg ih.1 (by positivity),add_le_add ih.2 u⟩

lemma half_loss (n : ℕ) : harmonic n / 2 ≤ loss n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [loss_add,harmonic_add]
    have p : weight (n+1) ^ 2 ≤ 2 * ((n+1:ℕ):ℝ) :=
      sub_nonneg.mp (loss_basic (n+1)).1
    have h := weight_pos (Nat.succ_pos n)
    have a := one_div_le_one_div_of_le (by positivity : 0 < weight (n+1)^2) p
    rw [mul_comm 2,← div_div] at a
    linarith

lemma weight_upper (n : ℕ) : weight n ≤ scale n := by
  have a : weight n ^ 2 ≤ 2 * (n:ℝ) := sub_nonneg.mp (loss_basic n).1
  nlinarith [weight_nn n,scale_sq n,scale_nn n]

end Slope
