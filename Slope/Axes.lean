module
public import Slope.Reply

/-! The scaling is chosen to lose only the square of the denominator in the final cubed estimate. -/
@[expose] public section
namespace Slope

open Finset
variable {r s a b n m k j i t l u v z p q Q h A K L M N : ℕ} {x y w d : ℝ}

structure Ratio (K p q : ℕ) : Prop where
  qp : 0 < q
  lo : q ≤ p
  hi : p ≤ K*q

noncomputable def slope (p q : ℕ) : ℝ := (p:ℝ)/q
noncomputable def horiz (p q r : ℕ) := slope p q * p * r
noncomputable def vert (q s : ℕ) : ℝ := q*(s:ℝ)
noncomputable def tilt (p q r s : ℕ) :=
  horiz p q r + vert q s - p*(excess r s:ℝ)

lemma Ratio.pp (f : Ratio K p q) : 0 < p := f.qp.trans_le f.lo

lemma Ratio.kp (f : Ratio K p q) : 1 ≤ K := by
  by_contra! u
  have e := f.hi
  rw [show K=0 by omega,zero_mul] at e
  have := f.pp
  omega

lemma Ratio.bounds (f : Ratio K p q) : 1 ≤ slope p q ∧ slope p q ≤ K := by
  have a : (0:ℝ) < q := by exact_mod_cast f.qp
  unfold slope
  rw [le_div_iff₀ a,div_le_iff₀ a,one_mul]
  exact_mod_cast And.intro f.lo f.hi

lemma slope_nn (p q : ℕ) : 0 ≤ slope p q := by unfold slope; positivity
lemma horiz_nn (p q r : ℕ) : 0 ≤ horiz p q r := by have := slope_nn p q; unfold horiz; positivity
lemma vert_nn (q s : ℕ) : 0 ≤ vert q s := by unfold vert; positivity

lemma tilt_sq (qp : 0 < q) (p r s : ℕ) :
    ((p:ℝ)*excess r s)^2 ≤ 4*horiz p q r*vert q s := by
  have a := pow_le_pow_left₀ (Nat.cast_nonneg _) (excess_upper r s) 2
  rw [target_sq] at a
  rw [show 4*horiz p q r*vert q s = (p:ℝ)^2*(4*r*s) by
    unfold horiz slope vert; field_simp]
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left a (sq_nonneg _)

lemma tilt_nn (qp : 0 < q) (p r s : ℕ) : 0 ≤ tilt p q r s := by
  unfold tilt
  have u := horiz_nn p q r
  have v := vert_nn q s
  nlinarith [tilt_sq qp p r s,sq_nonneg (horiz p q r - vert q s)]

lemma tilt_outside (qp : 0 < q) (jp : 0 < j)
    (u : K*horiz p q r ≤ level j) (v : K*vert q s ≤ level j)
    (t : (tube j:ℝ) ≤ |horiz p q r-vert q s|) :
    (K:ℝ)*spread j / 4 ≤ tilt p q r s := by
  have n : (0:ℝ) < level j := by exact_mod_cast level_pos jp
  have h := tilt_nn qp p r s
  have w : (K:ℝ)*(horiz p q r + vert q s + (p:ℝ)*excess r s) ≤ 4*level j := by
    have f := mul_nonneg (Nat.cast_nonneg (α := ℝ) K) h
    unfold tilt at f
    linarith
  have d := pow_le_pow_left₀ (Nat.cast_nonneg _) t 2
  rw [sq_abs,show (tube j:ℝ)^2 = (level j:ℝ)*spread j by exact_mod_cast tube_eq j] at d
  have z := mul_le_mul_of_nonneg_right w h
  have e := mul_le_mul_of_nonneg_left (tilt_sq qp p r s) (Nat.cast_nonneg (α := ℝ) K)
  have l := mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α := ℝ) K)
  apply (mul_le_mul_iff_right₀ n).mp
  unfold tilt at z ⊢
  linarith

lemma Ratio.exit {P D d X Y : ℝ} (f : Ratio K p q) (hp : 0 ≤ P)
    (nnX : 0 ≤ X) (nnY : 0 ≤ Y)
    (ab : X+slope p q*d ≤ D) (ba : Y-d ≤ D)
    (out : (K:ℝ)*P/4 ≤ X ∨ (K:ℝ)*P/4 ≤ Y) : P/16 ≤ D := by
  obtain ⟨l,u⟩ := f.bounds
  have sp := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) l
  have h := mul_le_mul_of_nonneg_left ba sp.le
  have a := mul_le_mul_of_nonneg_right l nnY
  have g := mul_le_mul_of_nonneg_right (show 1+slope p q ≤ 2*K by linarith) hp
  apply (mul_le_mul_iff_right₀ (show 0 < 1+slope p q by linarith)).mp
  have e := mul_nonneg (Nat.cast_nonneg (α := ℝ) K) hp
  rcases out with t|t <;> linarith

end Slope
