module
public import Slope.Exponential

/-! The cost of an inward step and the quadratic gain on an outward step. -/
@[expose] public section
namespace Slope

open Finset
variable {r s a b n m k j i t l u v z p q Q h A K L M N : ℕ} {x y w d : ℝ}

open Real


lemma wall_fall (j : ℕ) (x y d : ℝ) (p : 0 ≤ d) :
    wall j x y - d*(grad j |x-y|+rateAt j/256) ≤ wall j (x-d) y := by
  have h : |x-y| + -d ≤ |x-d-y| := by
    have a := abs_sub_le x (x-d) y
    rw [sub_sub_cancel,abs_of_nonneg p] at a
    linarith
  have g := exp_monotone (mul_le_mul_of_nonneg_left h (rate_pos j).le)
  rw [mul_add,exp_add] at g
  have b := mul_le_mul_of_nonneg_left (add_one_le_exp (rateAt j * -d))
    (exp_pos (rateAt j * |x-y|)).le
  unfold wall grad
  linarith

lemma wall_rise (j : ℕ) (u : x ≤ y) (p : 0 ≤ d) :
    wall j x y + d*(grad j |x-y|-rateAt j/256) + d^2*grad j |x-y| * rateAt j/4 ≤
    wall j (x-d) y := by
  have h : |x-d-y| = |x-y|+d := by
    rw [abs_of_nonpos (by linarith : x-d-y ≤ 0), abs_of_nonpos (by linarith : x-y ≤ 0)]
    ring
  have b := mul_le_mul_of_nonneg_left (exp_taylor (mul_nonneg (rate_pos j).le p))
    (exp_pos (rateAt j * |x-y|)).le
  unfold wall grad
  rw [h,mul_add (rateAt j) |x-y| d,exp_add]
  linarith

lemma wall_out (j : ℕ) (u : x ≤ y) (p : 0 ≤ d) :
    wall j x y ≤ wall j (x-d) y := by
  have a := wall_rise j u p
  have z := one_le_exp (mul_nonneg (rate_pos j).le (abs_nonneg (x-y)))
  have zp : rateAt j ≤ grad j |x-y| := le_mul_of_one_le_right (rate_pos j).le z
  have n := rate_pos j
  have t := n.trans_le zp
  linarith [mul_le_mul_of_nonneg_left zp p,mul_nonneg p n.le,
    show 0 ≤ d^2*grad j |x-y| * rateAt j by positivity]

lemma slope_budget {d p a b : ℝ} (h : 0 < d) (p0 : d ≤ p) (u : p ≤ 1/8) (v : 1024*p^2 ≤ d)
    (t : 1 ≤ a-b) (k : a-b < 2*p*a) (y : 0 ≤ b) :
    d/256*(a+b)+p*(a-b) ≤ b^2*p*d/4 := by
  have nz : 0 < p := by linarith
  have ap : 0 < a := by linarith
  have mb : a/2 ≤ b := by nlinarith
  have prod := pow_le_pow_left₀ (by positivity) mb 2
  have prod' := mul_le_mul_of_nonneg_right prod (mul_nonneg nz.le h.le)
  have lt := mul_le_mul_of_nonneg_right k.le nz.le
  have s := mul_le_mul_of_nonneg_right v ap.le
  have big := mul_le_mul_of_nonneg_right (show 1 ≤ 2*p*a by linarith) (mul_nonneg ap.le h.le)
  have eq := mul_le_mul_of_nonneg_left (show b ≤ a by linarith) h.le
  linarith [mul_pos ap h]

end Slope
