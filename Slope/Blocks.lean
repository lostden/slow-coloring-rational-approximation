module
public import Slope.Peaks

/-! Comparison with the two surrounding multiples of the denominator squared. -/
@[expose] public section
namespace Slope

open Finset
variable {r s a b n m k j i t l u v z p q Q h A K L M N : ℕ} {x y w d : ℝ}

lemma covered_sample (p : level 1 ≤ n) :
    ∃ j, 1 ≤ j ∧ n ≤ level j ∧ level j ≤ 16*n := by
  have e : ∃ j, n ≤ level j := by
    have w := lower_side (n+1)
    have t := side_in_spread (by omega : 0 < n+1)
    exact ⟨n+1,le_trans (by omega) (spread_level _)⟩
  classical
  let j := Nat.find e
  have h : n ≤ level j := Nat.find_spec e
  have q : 1 ≤ j := by
    by_contra! z
    rw [show j = 0 by omega] at h
    have := (by decide : level 0 < level 1)
    omega
  refine ⟨j,q,h,?_⟩
  by_cases a : j=1
  · rw [a]
    omega
  have t : level (j-1) < n := lt_of_not_ge (Nat.find_min e (by change j-1 < j; omega))
  have r := (level_ratio (j := j-1) (by omega)).2
  rw [Nat.sub_add_cancel q] at r
  omega


lemma second_mono (x : ℝ) (u : a ≤ b) : secondPart x a ≤ secondPart x b :=
  Nat.floor_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast u : (a:ℝ) ≤ b) (sq_nonneg x))

lemma second_exact (qp : 0 < q) (p m : ℕ) : secondPart (slope p q) (q^2*m) = p^2*m := by
  unfold secondPart
  rw [show slope p q ^ 2 * ((q^2*m:ℕ):ℝ) = ((p^2*m:ℕ):ℝ) by
    unfold slope; push_cast; field_simp,Nat.floor_natCast]

lemma total_mono (u : r ≤ n) (v : s ≤ m) : excess r s ≤ excess n m := by
  exact reach.mp ((((top r s).flip.extend u).flip).extend v)

lemma target_mono (u : r ≤ n) (v : s ≤ m) : target r s ≤ target n m := by
  have e : (r:ℝ)*s ≤ n*(m:ℝ) := by exact_mod_cast Nat.mul_le_mul u v
  nlinarith [target_sq r s,target_sq n m,target_nn n m]

lemma block_compare (qp : 0 < q) (p : ℕ) (u : q^2*m ≤ n) (v : n ≤ q^2*(m+1)) :
    target (q^2*(m+1)) (p^2*(m+1)) - (excess (q^2*(m+1)) (p^2*(m+1)):ℝ) ≤
      rayGap (slope p q) n + 2*p*q := by
  have l := second_mono (slope p q) u
  have h := second_mono (slope p q) v
  rw [second_exact qp] at l h
  have e := target_mono u l
  have f := total_mono v h
  have g : (excess n (secondPart (slope p q) n):ℝ) ≤
      excess (q^2*(m+1)) (p^2*(m+1)) := by exact_mod_cast f
  rw [target_match] at e ⊢
  unfold rayGap
  push_cast
  linarith

lemma block_cut (qp : 0 < q) (n : ℕ) :
    ∃ m : ℕ, q^2*m ≤ n ∧ n ≤ q^2*(m+1) := by
  refine ⟨n/q^2, Nat.mul_div_le _ _,?_⟩
  rw [Nat.mul_add,mul_one]
  have := Nat.mod_add_div n (q^2)
  have := Nat.mod_lt n (show 0 < q^2 by positivity)
  omega

lemma wide_jump (o : 1 ≤ x) (p0 : 0 < n) (g : (16384*p*q)^3 ≤ n) :
    2*(p:ℝ)*q ≤ rayGap x n := by
  have b : (16384*(p:ℝ)*q)^3 ≤ n := by exact_mod_cast g
  have h := cube_floor o p0
  by_contra! a
  have e := pow_lt_pow_left₀ (by linarith : 8192*rayGap x n < 16384*(p:ℝ)*q)
    (mul_nonneg (by norm_num) (gap_nonneg x n)) (by decide : (3:ℕ) ≠ 0)
  linarith

end Slope
