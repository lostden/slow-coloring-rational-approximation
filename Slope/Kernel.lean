module
public import Slope.Mass

/-! A short kernel with extra second difference at the three central indices. -/
@[expose] public section
namespace Slope

open Finset
variable {r s a b n m k j i t l u v z p q Q h A K L M N : ℕ} {x y w d : ℝ}

noncomputable def tent (l i k : ℕ) : ℝ :=
  (max 0 ((l:ℝ)-|(i:ℝ)-k|))^2

noncomputable def bump (l i k : ℕ) : ℝ :=
  tent l i (k+1) + tent l (i+1) (k+1) + tent l (i+2) (k+1)

lemma tent_nn (l i k : ℕ) : 0 ≤ tent l i k := sq_nonneg _

lemma tent_le (l i k : ℕ) : tent l i k ≤ (l:ℝ)^2 := by
  apply pow_le_pow_left₀ (le_max_left _ _) _ 2
  exact max_le (by positivity) (sub_le_self _ (abs_nonneg _))

lemma bump_bounds (l i k : ℕ) :
    0 ≤ bump l i k ∧ bump l i k ≤ 3*(l:ℝ)^2 := by
  constructor
  · exact add_nonneg (add_nonneg (tent_nn ..) (tent_nn ..)) (tent_nn ..)
  unfold bump
  linarith [tent_le l i (k+1),tent_le l (i+1) (k+1),tent_le l (i+2) (k+1)]

lemma tent_off (h : i+l ≤ k ∨ k+l ≤ i) : tent l i k = 0 := by
  have : (l:ℝ) ≤ |(i:ℝ)-k| := by
    rcases h with h|h
    · have u : (i:ℝ)+l ≤ k := by exact_mod_cast h
      linarith [neg_le_abs ((i:ℝ)-k)]
    · have u : (k:ℝ)+l ≤ i := by exact_mod_cast h
      linarith [le_abs_self ((i:ℝ)-k)]
  simp [tent,max_eq_left (sub_nonpos.mpr this)]

lemma bump_off (h : i+l+1 ≤ k ∨ k+l+1 ≤ i) : bump l i k = 0 := by
  unfold bump
  rw [tent_off (by omega),tent_off (by omega),tent_off (by omega)]
  ring

lemma convex_clip (x : ℝ) :
    max 0 (x-1)^2 + max 0 (x+1)^2 ≤ 2*(max 0 x)^2 + 2 := by
  rcases le_total x 0 with a|a
  · rw [max_eq_left a,max_eq_left (show x-1 ≤ 0 by linarith)]
    have e := max_le (by norm_num : (0:ℝ) ≤ 1) (by linarith : x+1 ≤ 1)
    nlinarith [le_max_left (0:ℝ) (x+1)]
  rw [max_eq_right a,max_eq_right (show 0 ≤ x+1 by linarith)]
  rcases le_total x 1 with b|b
  · rw [max_eq_left (show x-1 ≤ 0 by linarith)]
    nlinarith [sq_nonneg (x-1)]
  rw [max_eq_right (show 0 ≤ x-1 by linarith)]
  linarith

lemma tent_second (p : 1 ≤ l) (i k : ℕ) :
    tent l (i+2) k + tent l i k + (if i+1=k then 4*(l:ℝ) else 0)
        ≤ 2*tent l (i+1) k + 2 := by
  have lp : (1:ℝ) ≤ l := by exact_mod_cast p
  unfold tent
  push_cast
  rcases lt_trichotomy (i+1) k with a|a|a
  · have d : (i:ℝ)+2 ≤ k := by exact_mod_cast (show i+2 ≤ k by omega)
    rw [ite_eq_right a.ne,abs_of_nonpos (show (i:ℝ)+2-k ≤ 0 by linarith),
      abs_of_nonpos (show (i:ℝ)-k ≤ 0 by linarith),abs_of_nonpos (show (i:ℝ)+1-k ≤ 0 by linarith)]
    convert convex_clip ((l:ℝ)-(k-(i+1:ℝ))) using 1 <;> ring_nf
  · subst k
    push_cast
    rw [ite_eq_left rfl,show (i:ℝ)+2-((i:ℝ)+1)=1 by ring,show (i:ℝ)-((i:ℝ)+1)= -1 by ring,
      sub_self,abs_one,abs_neg,abs_one,abs_zero,sub_zero,max_eq_right (by linarith : 0 ≤ (l:ℝ)-1),
      max_eq_right (by positivity : 0 ≤ (l:ℝ))]
    linarith
  · have d : (k:ℝ) ≤ i := by exact_mod_cast (show k ≤ i by omega)
    rw [ite_eq_right a.ne',abs_of_nonneg (show 0 ≤ (i:ℝ)+2-k by linarith),
      abs_of_nonneg (show 0 ≤ (i:ℝ)-k by linarith),abs_of_nonneg (show 0 ≤ (i:ℝ)+1-k by linarith)]
    convert convex_clip ((l:ℝ)-((i:ℝ)+1-k)) using 1; ring_nf

lemma bump_second (p : 1 ≤ l) (i k : ℕ) :
    bump l (i+2) k + bump l i k +
      (if i ≤ k ∧ k ≤ i+2 then 4*(l:ℝ) else 0)
      ≤ 2*bump l (i+1) k + 6 := by
  have x := tent_second p i (k+1)
  have y := tent_second p (i+1) (k+1)
  have z := tent_second p (i+2) (k+1)
  have u : (if i ≤ k ∧ k ≤ i+2 then 4*(l:ℝ) else 0) =
      (if i+1=k+1 then 4*(l:ℝ) else 0) + (if i+1+1=k+1 then 4*(l:ℝ) else 0) +
      (if i+2+1=k+1 then 4*(l:ℝ) else 0) := by
    split_ifs <;> first | omega | ring
  rw [u]
  unfold bump
  linarith

end Slope
