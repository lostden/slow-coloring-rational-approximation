module
public import Slope.Loss

/-! An absolute error term in the harmonic approximation to the square deficit. -/
@[expose] public section
namespace Slope
open Finset
variable {n m j k r t : ℕ}

variable {x y h : ℝ}

lemma loss_compare (p : 1 ≤ y) (u : y ≤ x) (v : 2*y - x ≤ h) (q : 0 ≤ h) :
    1/x - 1/(2*y) ≤ h/(y*(y+1)) := by
  have a : 0 < y := by linarith
  have b : 0 < x := by linarith
  calc
    _ = (2*y-x)/(2*y*x) := by field_simp
    _ ≤ h/(2*y*x) := div_le_div_of_nonneg_right v (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left q (by positivity) (by nlinarith)

lemma loss_pay (p : 1 ≤ y) (h : ℝ) :
    h/(y*(y+1)) + (h+2)/(y+1) ≤ (h-1/y+2)/y := by
  have a : 0 < y := by linarith
  field_simp
  linarith

lemma telescope (n : ℕ) :
    loss n - harmonic n / 2 + (harmonic n + 2) / (n + (1:ℝ)) ≤ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a : (1:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos n
    have b := weight_size (n+1)
    rw [← sq] at b
    have t := loss_compare a b (loss_basic (n+1)).2 (harmonic_nn _)
    have j := loss_pay a (harmonic (n+1))
    have e := harmonic_add n
    have y : harmonic (n+1) - 1/((n+1:ℕ):ℝ) = harmonic n := by linarith
    rw [y] at j
    rw [loss_add]
    rw [mul_comm 2,← div_div] at t
    rw [Nat.cast_add,Nat.cast_one] at j t e ⊢
    linarith

theorem loss_window (n : ℕ) :
    harmonic n / 2 ≤ 2*(n:ℝ) - (weight n)^2 ∧
    2*(n:ℝ) - (weight n)^2 ≤ harmonic n / 2 + 2 := by
  refine ⟨half_loss n,?_⟩
  have p := harmonic_nn n
  have t : 0 ≤ (harmonic n + 2)/(n + (1:ℝ)) := by positivity
  have := telescope n
  unfold loss at this
  linarith

lemma scale_gap (n : ℕ) : scale n - weight n ≤ 1 := by
  rcases n with _|n
  · simp [scale]
  have a : 0 < scale (n+1) := lt_of_lt_of_le (weight_pos (Nat.succ_pos n)) (weight_upper _)
  have b : harmonic (n+1) ≤ scale (n+1) := by
    nlinarith [harmonic_sq (n+1),scale_sq (n+1)]
  have c := (loss_basic (n+1)).2
  unfold loss at c
  have d := mul_nonneg (weight_nn (n+1)) (sub_nonneg.mpr (weight_upper (n+1)))
  exact le_of_mul_le_mul_right (by nlinarith [scale_sq (n+1)]) a

theorem correction_window (n : ℕ) :
    harmonic n / 4 ≤ (scale n - weight n)*scale n ∧
    (scale n - weight n)*scale n ≤ harmonic n / 4 + 3/2 := by
  obtain ⟨u,v⟩ := loss_window n
  have e := scale_sq n
  have h := mul_self_le_mul_self (sub_nonneg.mpr (weight_upper n)) (scale_gap n)
  constructor <;> nlinarith [sq_nonneg (scale n-weight n)]

end Slope
