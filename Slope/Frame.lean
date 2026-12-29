module
public import Slope.Discount
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Scale parameters at interior states of a rectangle of positions. -/
@[expose] public section
namespace Slope
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

variable {d e w f g : ℝ}

structure Frame (n m : ℕ) (d w : ℝ) : Prop where
  np : 0 < n
  size : n ≤ m
  dp : 0 < d
  wp : 0 < w
  cube : (4096*d*n)^3 = m
  prop : w*m = n

lemma Frame.start (f : Frame n m d w) : clipped w n m = n := by
  rw [clipped,f.prop,min_self]

lemma Frame.inner (f : Frame n m d w) (u : r ≤ n) (a : (n:ℝ)/4 < clipped w r s) :
    0 < r ∧ 0 < s ∧ ∃ L : ℝ, 0 < L ∧ L^2*r = s ∧ 1024*d ≤ L ∧
      2^34*d^3*(r:ℝ)^2 ≤ L^2 := by
  have nm : (n:ℝ) ≤ m := by exact_mod_cast f.size
  have np : (0:ℝ) < n := by exact_mod_cast f.np
  have ur : (r:ℝ) ≤ n := by exact_mod_cast u
  obtain ⟨b,c⟩ := lt_min_iff.mp a
  have h : (m:ℝ) < 4*s := by
    apply (mul_lt_mul_iff_right₀ f.wp).mp
    linarith [f.prop]
  have rp : (0:ℝ) < r := by linarith
  have sp : (0:ℝ) < s := by linarith
  have pr : 0 < r := by exact_mod_cast rp
  have ps : 0 < s := by exact_mod_cast sp
  obtain ⟨L,lp,eq⟩ := root_exists pr ps
  have t : 1 ≤ 4*L^2 := by
    apply (mul_le_mul_iff_left₀ rp).mp
    linarith
  have dp := f.dp
  have z : 2^34*d^3*(r:ℝ)^2 ≤ L^2 := by
    have g := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp.le ur 3) (show 0 ≤ d^3 by positivity)
    apply (mul_le_mul_iff_left₀ rp).mp
    linarith [f.cube]
  refine ⟨pr,ps,L,lp,eq,?_,z⟩
  have atLeast : (1:ℝ) ≤ r := by exact_mod_cast pr
  by_cases v : d ≤ 1/2048
  · nlinarith
  have e := mul_le_mul_of_nonneg_left (show 1 ≤ (r:ℝ)^2 by nlinarith)
    (show 0 ≤ d^3 by positivity)
  have i := mul_le_mul_of_nonneg_left (le_of_not_ge v) (sq_nonneg d)
  have l : (1024*d)^2 ≤ L^2 := by linarith [sq_nonneg d]
  nlinarith

lemma Frame.outer (f : Frame n m d w) (a : clipped w r s ≤ (n:ℝ)/4) (xp : 0 < x) :
    (excess r s:ℝ) ≤ ceiling d w x n r s := by
  unfold ceiling
  linarith [excess_upper r s,support_upper xp r s,mul_le_mul_of_nonneg_left a f.dp.le]

lemma Frame.exists (u : 0 < n) (v : n ≤ m) : ∃ d w, Frame n m d w := by
  have mp : 0 < m := u.trans_le v
  let z := (m:ℝ)^((↑(3:ℕ):ℝ)⁻¹)
  have zp : 0 < z := by unfold z; positivity
  refine ⟨z/(4096*n), (n:ℝ)/m, u,v,by positivity,by positivity,?_,div_mul_cancel₀ _ (by positivity)⟩
  rw [show 4096*(z/(4096*n))*n = z by field_simp]
  exact Real.rpow_inv_natCast_pow (by positivity) (by decide)

end Slope
