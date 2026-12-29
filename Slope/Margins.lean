module
public import Slope.Size

/-! Known bounds for the bipartite score in terms of the two counts. -/
@[expose] public section
namespace Slope
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

noncomputable def target (r s : ℕ) := scale r * scale s

noncomputable def deficit (r s : ℕ) := (r:ℝ)+s-excess r s

lemma target_swap (r s : ℕ) : target r s = target s r :=
  mul_comm _ _

lemma target_diag (r : ℕ) : target r r = 2*r := by
  rw [target,←sq,scale_sq]

lemma target_sq (r s : ℕ) : target r s ^ 2 = 4*(r:ℝ)*s := by
  rw [target,mul_pow,scale_sq,scale_sq]
  ring

lemma target_nn (r s : ℕ) : 0 ≤ target r s := mul_nonneg (scale_nn _) (scale_nn _)

lemma target_le (r s : ℕ) : target r s ≤ (r:ℝ)+s := by
  unfold target
  nlinarith [scale_sq r,scale_sq s,sq_nonneg (scale r-scale s)]

lemma excess_upper (r s : ℕ) : (excess r s : ℝ) ≤ target r s := by
  obtain ⟨G,A,B,g,h,j⟩ := example_parts r s
  have t := g.product ((bip_iff g).mpr (top _ _))
  rw [h,j] at t
  exact t.trans (mul_le_mul (weight_upper _) (weight_upper _) (weight_nn _) (scale_nn _))

lemma deficit_nn (r s : ℕ) : 0 ≤ deficit r s :=
  sub_nonneg.mpr ((excess_upper r s).trans (target_le _ _))

lemma deficit_symm (r s : ℕ) : deficit r s = deficit s r := by
  unfold deficit
  rw [symmetric r s,add_comm]

lemma baseline (u : (r:ℝ) ≤ x) (v : (s:ℝ) ≤ x) :
    ((r:ℝ)-s)^2 ≤ 4*x*deficit r s := by
  have e := excess_upper r s
  have a := mul_self_le_mul_self (Nat.cast_nonneg _) e
  have h := deficit_nn r s
  have l : (r:ℝ) + s + excess r s ≤ 4*x := by linarith [target_le r s]
  have q := mul_le_mul_of_nonneg_right l h
  rw [←sq,←sq,target_sq] at a
  unfold deficit at *
  linarith

lemma skew (p : 0 < s) :
    target r s ≤ excess r s + (scale r / scale s) * (harmonic s / 4 + 3/2)
      + (s:ℝ) + harmonic s / 2 := by
  obtain ⟨G,A,B,g,h,j⟩ := example_parts s r
  have t := (second_order g (exact_game g) h j p).2
  rw [h,j,symmetric s r] at t
  push_cast at t
  unfold target
  linarith

lemma harmonic_mono (p : a ≤ b) : harmonic a ≤ harmonic b :=
  mul_le_mul_of_nonneg_left (allowance_mono p) (by norm_num : (0:ℝ) ≤ 2)

lemma harmonic_block (p : 0 < n) (t : ℕ) :
    harmonic (n+t) ≤ harmonic n + (t:ℝ)/n := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc,harmonic_add,Nat.cast_add t 1,Nat.cast_one,add_div]
    have j : (0:ℝ) < n := by exact_mod_cast p
    have v := one_div_le_one_div_of_le j
      (by exact_mod_cast (show n ≤ n+t+1 by omega) : (n:ℝ) ≤ ((n+t+1:ℕ):ℝ))
    linarith

lemma harmonic_pow (j : ℕ) : harmonic (2^j) ≤ (j:ℝ) + 1 := by
  induction j with
  | zero => simpa using harmonic_le 1
  | succ j ih =>
    rw [pow_succ,mul_two,Nat.cast_add,Nat.cast_one]
    have p : 0 < (2:ℕ)^j := by positivity
    have h := harmonic_block p (2^j)
    rw [div_self (by positivity)] at h
    linarith

end Slope
