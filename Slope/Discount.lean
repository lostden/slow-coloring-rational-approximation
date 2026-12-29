module
public import Slope.Clip

/-! Every pair of integer marks allows one of the two discounts to be paid. -/
@[expose] public section
namespace Slope
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

variable {d e w f g : ℝ}

noncomputable def mixed (L x : ℝ) := (L+3*x)/4

lemma inverse_mixed (lp : 0 < L) (xp : 0 < x) :
    1/mixed L x ≤ (1/L+3/x)/4 := by
  unfold mixed
  field_simp
  nlinarith [sq_nonneg (L-x)]

lemma inverse_discount (dp : 0 < d) (l : 1024*d ≤ L) (xp : 0 < x) (h : x ≤ L+16*d) :
    1/(mixed L x + 4*d) ≤ (1/L+3/x)/4-d/L^2 := by
  have lp : 0 < L := by linarith
  have u : 0 < mixed L x := by unfold mixed; positivity
  have a : mixed L x+4*d ≤ 2*L := by unfold mixed; linarith
  have b : mixed L x*(mixed L x+4*d) ≤ 4*L^2 := by nlinarith
  have e : 1/(mixed L x+4*d) ≤ 1/mixed L x - d/L^2 := by
    field_simp
    linarith [mul_le_mul_of_nonneg_left b dp.le]
  linarith [inverse_mixed lp xp]

lemma large_mark (dp : 0 < d) (l : 0 < L) (a : ℕ)
    (h : 2^34*d^3*(r:ℝ)^2 ≤ L^2) (u : 1 ≤ 256*d*(a:ℝ)^2) :
    80*d*r ≤ L*a := by
  have y := mul_le_mul_of_nonneg_right h (sq_nonneg (a:ℝ))
  have w := mul_le_mul_of_nonneg_left u (show 0 ≤ d^2*(r:ℝ)^2 by positivity)
  have t : (80*d*r)^2 ≤ (L*a)^2 := by linarith [show 0 ≤ d^2*(r:ℝ)^2 by positivity]
  nlinarith [show 0 ≤ L*a by positivity,show 0 ≤ 80*d*r by positivity]

lemma ceiling_reply (p : 0 < r) (q : 0 < s) (lp : 0 < L) (h : L^2*r = s)
    (dp : 0 < d) (l : 1024*d ≤ L) (z : 2^34*d^3*(r:ℝ)^2 ≤ L^2)
    (xp : 0 < x) (y : Safe d x) (xl : L ≤ x+16*d) (xh : x ≤ L+16*d)
    (pa : 0 < a) (ha : a ≤ r) (hb : b ≤ s) (w : ℝ) (n : ℕ) :
    ceiling d w x n (r-a) s + b ≤ ceiling d w x n r s ∨
    ceiling d w x n r (s-b) + a ≤ ceiling d w x n r s := by
  by_cases e : (mixed L x + 4*d)*a ≤ b
  · have pos : 0 < mixed L x + 4*d := by unfold mixed; positivity
    have v : (a:ℝ) ≤ b*(1/(mixed L x + 4*d)) := by
      rw [← div_eq_mul_one_div]
      exact (le_div_iff₀ pos).mpr (by linarith)
    have t := mul_le_mul_of_nonneg_left (inverse_discount dp l xp xh) (Nat.cast_nonneg (α := ℝ) b)
    exact .inr (by linarith [ceiling_y q lp h hb dp w x n])
  left
  have f := ceiling_x (s := s) ha dp w x n
  have ap : (0:ℝ) < a := by exact_mod_cast pa
  unfold mixed at e
  by_cases u : 256*d*(a:ℝ)^2 ≤ 1
  · rcases y a b pa u with v|v
    · have t : (b:ℝ)/a ≤ x-8*d := by linarith
      have t' := (div_le_iff₀ ap).mp t
      linarith [tangent_x lp h ha,mul_le_mul_of_nonneg_right xh ap.le,mul_pos dp ap]
    have t := (le_div_iff₀ ap).mp v
    linarith [mul_le_mul_of_nonneg_right xl ap.le]
  have t := large_mark dp lp a z (le_of_not_ge u)
  have wt : 20*d*a ≤ target r s-L*a-target (r-a) s := by
    apply (mul_le_mul_iff_right₀ (show (0:ℝ) < r by positivity)).mp
    linarith [mul_le_mul_of_nonneg_right t ap.le,quadratic_x lp h ha]
  linarith

end Slope
