module
public import Slope.Tier
public import Mathlib.Analysis.Complex.Exponential

/-! A real exponential permits nonintegral step multipliers. -/
@[expose] public section
namespace Slope

open Finset
variable {r s a b n m k j i t l u v z p q Q h A K L M N : ℕ} {x y w d : ℝ}

open Real

lemma exp_taylor (p : 0 ≤ x) : 1+x+x^2/4 ≤ exp x := by
  have m := pow_le_pow_left₀ (by positivity) (add_one_le_exp (x/2)) 2
  rw [sq (exp _),← exp_add, add_halves] at m
  linarith

lemma exp_inv (x : ℝ) : exp x - 1 ≤ x * exp x := by
  have m := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
  rw [← exp_add,neg_add_cancel,exp_zero] at m
  linarith

lemma exp_quarter : exp (1/4) ≤ 2 := by linarith [exp_inv (1/4)]

noncomputable def rateAt (j : ℕ) : ℝ := 1/(4*C*((side j:ℝ)^2))

noncomputable def grad (j : ℕ) (x : ℝ) := rateAt j * exp (rateAt j * x)
noncomputable def wall (j : ℕ) (x y : ℝ) :=
  rateAt j*(x+y)/256 + exp (rateAt j*|x-y|) - 1

lemma wall_symm (j : ℕ) (x y : ℝ) : wall j x y = wall j y x := by
  unfold wall
  rw [abs_sub_comm x y,add_comm x y]

lemma rate_pos (j : ℕ) : 0 < rateAt j := by
  have := side_pos j
  have := C_pos
  unfold rateAt
  positivity

lemma rate_limit (j : ℕ) : 1024*rateAt j*side j^2 ≤ 1 := by
  have := side_pos j
  have z : (C:ℝ) = 1073741824 := by exact_mod_cast big_C.symm
  unfold rateAt
  rw [z]
  field_simp
  norm_num

lemma rate_small (j : ℕ) : rateAt j ≤ 1 := by
  have r := rate_pos j
  have u : (1:ℝ) ≤ side j := by exact_mod_cast side_pos j
  have q := mul_le_mul_of_nonneg_left (show 1 ≤ (side j:ℝ)^2 by nlinarith) r.le
  linarith [rate_limit j]


lemma exp_limit (h : x ≤ tube j) : exp (rateAt j * x) ≤ (side j:ℝ) := by
  have e := side_pos j
  have u := C_pos
  have q : rateAt j * tube j = j * (1/4:ℝ) := by
    unfold rateAt tube
    push_cast
    field_simp
  have g := exp_monotone (mul_le_mul_of_nonneg_left h (rate_pos j).le)
  rw [q,exp_nat_mul] at g
  simpa only [side,Nat.cast_pow,Nat.cast_ofNat] using g.trans
    (pow_le_pow_left₀ (exp_pos _).le exp_quarter j)

lemma slope_ok (p : 0 ≤ x) (h : x ≤ tube j) :
    rateAt j ≤ grad j x ∧ grad j x ≤ 1/8 ∧ 1024*(grad j x)^2 ≤ rateAt j := by
  have r := rate_pos j
  have d := rate_small j
  have m := one_le_exp (mul_nonneg r.le p)
  have e := exp_limit h
  have n : rateAt j ≤ grad j x := by unfold grad; nlinarith
  have a : 1024*(grad j x)^2 ≤ rateAt j := by
    have q := pow_le_pow_left₀ (exp_pos _).le e 2
    have g := mul_le_mul_of_nonneg_left q (sq_nonneg (rateAt j))
    have l := mul_le_mul_of_nonneg_right (rate_limit j) r.le
    unfold grad
    linarith
  exact ⟨n,by nlinarith,a⟩

lemma rate_level (j : ℕ) : rateAt j * level j = (j:ℝ)*side j/4 := by
  have := C_pos
  have := side_pos j
  unfold level rateAt
  push_cast
  field_simp


lemma wall_low (p : 0 < j) (u : x ≤ level j) (v : y ≤ level j) (t : |x-y| ≤ tube j) :
    wall j x y ≤ (spread j:ℝ)/16 := by
  have q : x+y ≤ 2*(level j:ℝ) := by linarith
  have e := mul_le_mul_of_nonneg_left q (rate_pos j).le
  have a : 64 * (side j:ℝ) ≤ spread j := by exact_mod_cast side_in_spread p
  have b : (j:ℝ)*side j ≤ spread j := by exact_mod_cast j_in_spread j
  unfold wall
  linarith [rate_level j,exp_limit t,Nat.cast_nonneg (α := ℝ) (spread j)]

lemma wall_base (u : 0 ≤ x) (v : 0 ≤ y) (h : |x-y| ≤ tube j) :
    wall j x y ≤ x+y := by
  have a := exp_inv (rateAt j * |x-y|)
  have e := (slope_ok (abs_nonneg _) h).2.1
  have b : |x-y| ≤ x+y := by rw [abs_le]; constructor <;> linarith
  have t := mul_le_mul_of_nonneg_left e (abs_nonneg (x-y))
  have f := mul_le_mul_of_nonneg_right (rate_small j) (add_nonneg u v)
  unfold grad at t
  unfold wall
  linarith

end Slope
