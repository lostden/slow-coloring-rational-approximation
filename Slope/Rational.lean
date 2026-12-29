module
public import Slope.Blocks
public import Slope.Quiet

/-! The order on every reduced rational ray with uniform dependence on the denominator. -/
@[expose] public section
namespace Slope

open Finset
variable {r s a b n m k j i t l u v z p q Q h A K L M N : ℕ} {x y w d : ℝ}

lemma rational_lower (f : Ratio K p q) (n : ℕ) (l : level 1 ≤ n)
    (g : (16384*p*q)^3 ≤ n) :
    (n:ℝ)*(bits n:ℝ)^2 ≤ 2^83*(K:ℝ)^3*q^2*rayGap (slope p q) n^3 := by
  obtain ⟨m,a,b⟩ := block_cut f.qp n
  have v : q^2*(m+1) ≤ K*(p^2*q*(m+1)) := by
    have h : q ≤ p^2 := f.lo.trans (by rw [sq]; exact Nat.le_mul_of_pos_left _ f.pp)
    have s := Nat.mul_le_mul_right (q*(m+1)) h
    linarith [Nat.le_mul_of_pos_left (p^2*q*(m+1)) f.kp]
  obtain ⟨j,jp,u,w⟩ := covered_sample (l.trans (b.trans v))
  have z : level j ≤ 16*K*(p^2*q*(m+1)) := by linarith
  have y := matched_cube f jp z u
  have t : (bits n:ℝ) ≤ 35*j := by exact_mod_cast bit_limit jp (b.trans (v.trans u))
  have d := block_compare f.qp p a b
  have np := (level_pos (by decide : 0 < 1)).trans_le l
  have r := wide_jump f.bounds.1 np g
  have e := pow_le_pow_left₀ (sub_nonneg.mpr (excess_upper ..))
    (show target (q^2*(m+1)) (p^2*(m+1)) - (excess (q^2*(m+1)) (p^2*(m+1)):ℝ)
        ≤ 2*rayGap (slope p q) n by linarith) 3
  have e' := mul_le_mul_of_nonneg_left e
    (show 0 ≤ (K:ℝ)^3*q^2 by positivity)
  have t' := mul_le_mul (by exact_mod_cast b : (n:ℝ) ≤ ((q^2*(m+1):ℕ):ℝ))
    (pow_le_pow_left₀ (by positivity) t 2) (by positivity) (by positivity)
  have v0 := gap_nonneg (slope p q) n
  linarith [show 0 ≤ (K:ℝ)^3*q^2*rayGap (slope p q) n^3 by positivity]

lemma minimal_width (f : Ratio K p q) (h : Nat.Coprime p q) :
    ∃ b, 8 ≤ b ∧ ∀ i > b, ∀ a d : ℕ, 0 < d → d < q →
      32*(K:ℝ) < |slope p q-(a:ℝ)/d| * side i := by
  refine ⟨8+32*K*q^2,by omega,fun i e a d dp u => ?_⟩
  have qp := f.qp
  have b := (show 32*K*q^2 < i by omega).trans (lower_side i)
  have w := Nat.mul_le_mul_left (32*K*q) u.le
  have v : 32*(K:ℝ)*(q*d:ℝ) < side i :=
    by exact_mod_cast (show 32*K*(q*d) < side i by linarith)
  by_contra! z
  have p0 := side_pos i
  have g : |(p:ℝ)/q-(a:ℝ)/d| * (q*d:ℝ) < 1 := by
    unfold slope at z
    apply (mul_lt_mul_iff_right₀ (show (0:ℝ) < side i by exact_mod_cast p0)).mp
    linarith [mul_le_mul_of_nonneg_right z (show (0:ℝ) ≤ q*d by positivity)]
  have e' := distance_integer qp dp g
  rw [div_eq_div_iff (by positivity) (by positivity)] at e'
  have eq : p*d = a*q := by exact_mod_cast e'
  have t : q ∣ d := h.symm.dvd_of_dvd_mul_left (by rw [eq]; exact dvd_mul_left _ _)
  exact u.not_ge (Nat.le_of_dvd dp t)

theorem rational_order (f : Ratio K p q) (h : Nat.Coprime p q) :
    ∃ N : ℕ, ∀ n ≥ N,
      (n:ℝ)*(bits n:ℝ)^2 ≤ 2^83*(K:ℝ)^3*q^2*rayGap (slope p q) n^3 ∧
      (q:ℝ)^2*rayGap (slope p q) n ^ 3 ≤ 9*upperC K*n*(bits n:ℝ)^2 := by
  obtain ⟨m,w⟩ := adjusted_upper f.bounds.1 f.bounds.2 f.qp (minimal_width f h)
  exact ⟨m+level 1+(16384*p*q)^3,fun n u =>
    ⟨rational_lower f n (by omega) (by omega), w n (by omega)⟩⟩

end Slope
