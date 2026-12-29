module
public import Slope.Classification
public import Mathlib.NumberTheory.Real.Irrational

/-! The usual irrationality predicate and the case of rational size ratios. -/
@[expose] public section
namespace Slope

open Finset
variable {r s a b n m k j i t l u v z p q Q h A K L M N : ℕ} {x y w d : ℝ}

lemma nonrat_iff (o : 1 ≤ x) : Nonrat x ↔ Irrational x := by
  constructor
  · intro g
    apply (irrational_iff_ne_rational x).mpr
    intro a b bp eq
    have h := congrArg (fun t : ℝ => |t|) eq
    change |x| = |(a:ℝ)/(b:ℝ)| at h
    rw [abs_of_nonneg (show 0 ≤ x by linarith),abs_div] at h
    apply g a.natAbs b.natAbs (Int.natAbs_pos.mpr bp)
    simpa using h
  intro w p q _ h
  exact w.ne_rat ((p:ℚ)/q) (by simpa using h)

theorem irrational_iff (o : 1 ≤ x) : Sublog x ↔ Irrational x :=
  (sublog_iff o).trans (nonrat_iff o)

theorem infinite_troughs (o : 1 ≤ x) (f : x ≤ K) (w : Irrational x) (m : ℕ) :
    ∃ n ≥ m, 0 < n ∧ rayGap x n ^ 3 ≤ ((upperC K * n:ℕ):ℝ) :=
  troughs o f ((nonrat_iff o).mpr w) m

lemma quad_bound (o : 1 ≤ x) (t : Irrational x) (h : 0 < v) (e : x^2*v = u) :
    Exponential x 2 := by
  obtain ⟨K,g⟩ := ceiling_nat x
  have kp : 0 < K := by exact_mod_cast (show (0:ℝ) < K by linarith)
  refine ⟨2*v*K,fun p q qp => ?_⟩
  have qa : (0:ℝ) < q := by exact_mod_cast qp
  have va : (0:ℝ) < v := by exact_mod_cast h
  have sx : 0 < x := by linarith
  have u0 := (nonrat_iff o).mpr t p q qp
  have h0 : 0 < |x-(p:ℝ)/q| := abs_pos.mpr (sub_ne_zero.mpr u0)
  by_cases big : 1 ≤ |x-(p:ℝ)/q|
  · exact one_le_mul_of_one_le_of_one_le big (by exact_mod_cast side_pos _)
  have a : x+(p:ℝ)/q ≤ 2*K := by linarith [neg_le_abs (x-(p:ℝ)/q)]
  have b : |(u:ℝ)*q^2-v*(p:ℝ)^2| =
      |x-(p:ℝ)/q| * (x+(p:ℝ)/q) * v * (q:ℝ)^2 := by
    rw [← e,show x^2*v*(q:ℝ)^2-v*(p:ℝ)^2 =
      (x-(p:ℝ)/q)*(x+(p:ℝ)/q)*v*q^2 by field_simp; ring]
    simp only [abs_mul,abs_of_nonneg (show 0 ≤ x+(p:ℝ)/q by positivity),
      abs_of_nonneg va.le,abs_pow,abs_of_nonneg qa.le]
  have l : 0 < |(u:ℝ)*q^2-v*(p:ℝ)^2| := by rw [b]; positivity
  have m : 1 ≤ |(u:ℝ)*q^2-v*(p:ℝ)^2| := by
    have ne : u*q^2 ≠ v*p^2 := by
      intro z
      have : (u:ℝ)*q^2 = v*(p:ℝ)^2 := by exact_mod_cast z
      rw [this,sub_self,abs_zero] at l
      exact lt_irrefl _ l
    rcases lt_or_gt_of_ne ne with z|z
    · have z' : (u:ℝ)*q^2+1 ≤ v*(p:ℝ)^2 := by exact_mod_cast (show u*q^2+1 ≤ v*p^2 by omega)
      linarith [neg_le_abs ((u:ℝ)*q^2-v*(p:ℝ)^2)]
    · have z' : (v:ℝ)*p^2+1 ≤ u*(q:ℝ)^2 := by exact_mod_cast (show v*p^2+1 ≤ u*q^2 by omega)
      linarith [le_abs_self ((u:ℝ)*q^2-v*(p:ℝ)^2)]
  have w : 2*v*K*q^2 ≤ side (2*q+2*v*K) := by
    rw [side_add,show side (2*q) = (side q)^2 by unfold side; rw [mul_comm 2 q,pow_mul],mul_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (lower_side q).le 2) (lower_side _).le
  have w' : 2*(v:ℝ)*K*q^2 ≤ side (2*q+2*v*K) := by exact_mod_cast w
  rw [b] at m
  linarith [mul_le_mul_of_nonneg_right a
    (show 0 ≤ |x-(p:ℝ)/q| * v*q^2 by positivity),mul_le_mul_of_nonneg_left w' h0.le]

theorem irrational_square (o : 1 ≤ x) (t : Irrational x) (h : 0 < v) (e : x^2*v = u) :
    CubeBound x := (growth_iff o).mpr ⟨2,by decide,quad_bound o t h e⟩

theorem sqrt_two : CubeBound (Real.sqrt 2) :=
  irrational_square (x := Real.sqrt 2) (v := 1) (u := 2)
    (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2])
    irrational_sqrt_two (by decide) (by simp [Real.sq_sqrt])

end Slope
