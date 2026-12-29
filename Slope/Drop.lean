module
public import Slope.Safe

/-! First-order and quadratic drop estimates for the square-root term. -/
@[expose] public section
namespace Slope
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

variable {d e w f g : ℝ}

noncomputable def support (x : ℝ) (r s : ℕ) := x*r+(s:ℝ)/x

lemma root_exists (p : 0 < r) (q : 0 < s) :
    ∃ L : ℝ, 0 < L ∧ L^2*r = s := by
  refine ⟨Real.sqrt ((s:ℝ)/r),by positivity,?_⟩
  rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]

lemma exact_tangent (p : 0 < L) (h : L^2*r = s) : target r s = 2*L*r := by
  have u := target_sq r s
  have z : target r s ^ 2 = (2*L*r)^2 := by
    linarith [congrArg (fun x => x * (r:ℝ)) h]
  nlinarith [target_nn r s,show 0 ≤ 2*L*r by positivity]

lemma support_upper (p : 0 < x) (r s : ℕ) : target r s ≤ support x r s := by
  have a : (target r s*x)^2 = 4*(r:ℝ)*s*x^2 := by rw [mul_pow,target_sq]
  have b : 0 ≤ x^2*r+s := by positivity
  have c : 0 ≤ target r s*x := mul_nonneg (target_nn _ _) p.le
  unfold support
  field_simp
  nlinarith [sq_nonneg (x^2*r-s)]

lemma closer_support (l : 0 < L) (h : L^2*r = s)
    (xp : 0 < x) (yp : 0 < y) (u : (L ≤ y ∧ y ≤ x) ∨ (x ≤ y ∧ y ≤ L)) :
    support y r s ≤ support x r s := by
  have t : 0 ≤ (x-y)*(x*y-L^2) := by
    rcases u with ⟨a,b⟩|⟨a,b⟩
    · exact mul_nonneg (by linarith) (by nlinarith [mul_le_mul (a.trans b) a l.le xp.le])
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
      (by nlinarith [mul_le_mul (a.trans b) b yp.le l.le])
  unfold support
  rw [← h]
  field_simp
  linarith [mul_nonneg t (Nat.cast_nonneg (α := ℝ) r)]

lemma tangent_x (l : 0 < L) (h : L^2*r = s) (a' : a ≤ r) :
    target (r-a) s + L*a ≤ target r s := by
  have v := support_upper l (r-a) s
  rw [support,Nat.cast_sub a',← h,show L^2*r/L=L*r by field_simp] at v
  rw [exact_tangent l h]
  linarith

lemma tangent_y (l : 0 < L) (h : L^2*r = s) (b' : b ≤ s) :
    target r (s-b) + b/L ≤ target r s := by
  have v := support_upper l r (s-b)
  rw [support,Nat.cast_sub b',sub_div,← h,show L^2*r/L=L*r by field_simp] at v
  rw [exact_tangent l h]
  linarith

lemma quadratic_x (l : 0 < L) (h : L^2*r = s) (a' : a ≤ r) :
    L*(a:ℝ)^2 ≤ 4*r*(target r s-L*a-target (r-a) s) := by
  have f := target_sq (r-a) s
  rw [Nat.cast_sub a',← h] at f
  have y := tangent_x l h a'
  rw [exact_tangent l h] at y ⊢
  have nn : 0 ≤ 2*L*r-L*a-target (r-a) s := by linarith
  have u : (2*L*r-L*a+target (r-a) s) ≤ 4*L*r := by
    linarith [mul_nonneg l.le (Nat.cast_nonneg (α := ℝ) a)]
  apply (mul_le_mul_iff_right₀ l).mp
  linarith [mul_le_mul_of_nonneg_left u nn]

end Slope
