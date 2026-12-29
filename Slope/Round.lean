module
public import Slope.Scale

/-! Lister rounds a real-valued mark down and charges the error once per turn on the fixed side. -/
@[expose] public section
namespace Slope
open Finset
variable {n m j k r t : ℕ}

variable {x y z d : ℝ}

noncomputable def allowance : ℕ → ℝ
  | 0 => 0
  | n+1 => allowance n + 1 / (2*((n+1:ℕ):ℝ))

lemma allowance_mono (p : m ≤ n) : allowance m ≤ allowance n := by
  induction p with
  | refl => exact le_rfl
  | step _ ih =>
    rw [allowance]
    exact le_trans ih (le_add_of_nonneg_right (by positivity))

lemma allowance_step (p : m < n) :
    allowance m + 1 / (2*(n:ℝ)) ≤ allowance n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [allowance]
    exact add_le_add_left (allowance_mono (by omega)) _

lemma correction (u : 0 < m) (w : m ≤ n) (p : (n:ℝ) ≤ x*x) (q : 0 < x) :
    1 + ((m:ℝ)/x)^2 / 2 ≤ m + 1/(2*(n:ℝ)) := by
  have a : (0:ℝ) < m := by exact_mod_cast u
  have b : (m:ℝ) ≤ n := by exact_mod_cast w
  have c := a.trans_le b
  rw [div_pow]
  by_cases k : m = 1
  · subst m
    rw [Nat.cast_one,one_pow]
    have v : 1 / x^2 ≤ 1 / (n:ℝ) := one_div_le_one_div_of_le c (by nlinarith)
    have f : 1 / (2*(n:ℝ)) = 1 / n / 2 := by rw [div_div, mul_comm (n:ℝ)]
    rw [f]
    linarith
  · have t : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
    have j : (m:ℝ)^2 / x^2 ≤ m := by
      apply (div_le_iff₀ (by positivity : 0 < x^2)).mpr
      have := mul_le_mul_of_nonneg_left (le_trans b p) a.le
      nlinarith
    have v : 0 ≤ 1/(2*(n:ℝ)) := by positivity
    linarith

lemma round_move (u : 0 < m) (w : m ≤ n) (p : (n:ℝ) ≤ x*x) (q : 0 < x) (r : ℕ) :
    ∃ t ≤ r, (0 < t → x * scale r ≤ x * scale (r-t) + m) ∧
      (m:ℝ)/x * scale r ≤ m + (t:ℝ) + 1/(2*(n:ℝ)) := by
  let d := (m:ℝ)/x
  let z := d * scale r - d^2 / 2
  let t := ⌊z⌋₊
  have a : z ≤ (r:ℝ) := by
    unfold z
    nlinarith [scale_sq r,sq_nonneg (scale r-d)]
  have b : t ≤ r := by
    by_cases h : 0 ≤ z
    · have l : (t:ℝ) ≤ r := le_trans (Nat.floor_le h) a
      exact_mod_cast l
    · have l : t = 0 := Nat.floor_of_nonpos (le_of_not_ge h)
      omega
  refine ⟨t,b,?_,?_⟩
  · intro j
    have h : 0 ≤ z := by
      by_contra h
      have l : t = 0 := Nat.floor_of_nonpos (le_of_not_ge h)
      omega
    have l : (t:ℝ) ≤ d * scale r - d^2 / 2 := Nat.floor_le h
    have i := scale_sq (r-t)
    rw [Nat.cast_sub b] at i
    have f : scale r - d ≤ scale (r-t) := by
      by_contra f
      have e := lt_of_not_ge f
      have := mul_self_lt_mul_self (scale_nn _) e
      nlinarith [scale_sq r]
    have v := mul_le_mul_of_nonneg_left f q.le
    have c : x*d = m := mul_div_cancel₀ _ q.ne'
    linarith
  · have a : d * scale r - d^2 / 2 < (t:ℝ)+1 := Nat.lt_floor_add_one z
    have c := correction u w p q
    change 1 + d^2 / 2 ≤ _ at c
    change d * scale r ≤ _
    linarith

end Slope
