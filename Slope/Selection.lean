module
public import Slope.Ray

/-! Choosing a scale when the parameter is allowed to vary with the scale. -/
@[expose] public section
namespace Slope

open Finset
variable {r s a b n m k j i t l u v z p q Q h A K L M N : ℕ} {x y w d : ℝ}

lemma scale_large (kp : 1 ≤ K) (ap : 0 < A) (j : ℕ) :
    192*K^2*(side j) ≤ sizeAt K A j := by
  have z := side_pos j
  have h := Nat.mul_le_mul_left (K^2*side j) (show 0 < K*A*(side j)^5 by positivity)
  unfold sizeAt multiplier
  linarith [show 0 ≤ K^2*side j by omega]

lemma selection (o : 1 ≤ x) (f : x ≤ K) (D : ℕ → ℕ) (dp : ∀ j, 0 < D j)
    (d : ∀ j, D (j+1) ≤ 3*D j) (u : sizeAt K (D (3*b)) (3*b) ≤ n) :
    ∃ j, 3*b ≤ j ∧ j ≤ bits n ∧ secondPart x n ≤ sizeAt K (D j) j ∧
      sizeAt K (D j) j ≤ 192*K^2*n := by
  have kp : 1 ≤ K := by exact_mod_cast o.trans f
  have kn : 0 < 192*K^2 := by positivity
  have e : ∃ j, 3*b ≤ j ∧ secondPart x n ≤ sizeAt K (D j) j := by
    let j := 3*b+secondPart x n
    have v := Nat.le_mul_of_pos_left (side j) kn
    have a := v.trans (scale_large kp (dp j) j)
    refine ⟨j,by unfold j; omega,?_⟩
    have g := lower_side j
    unfold j at *
    omega
  let j := Nat.find e
  obtain ⟨hj,m⟩ := (Nat.find_spec e : 3*b ≤ j ∧ secondPart x n ≤ sizeAt K (D j) j)
  have z : sizeAt K (D j) j ≤ 192*K^2*n := by
    by_cases q : j = 3*b
    · rw [q]
      exact u.trans (Nat.le_mul_of_pos_left _ kn)
    have a : sizeAt K (D (j-1)) (j-1) < secondPart x n := by
      by_contra! g
      exact Nat.find_min e (by change j-1 < j; omega) ⟨by omega,g⟩
    have w := a.le.trans (max_size o f n)
    have t : sizeAt K (D j) j ≤ 192*sizeAt K (D (j-1)) (j-1) := by
      rw [show j=(j-1)+1 by omega, Nat.add_sub_cancel, size_succ]
      unfold sizeAt multiplier
      linarith [Nat.mul_le_mul_left (K^3*side (j-1)^6) (d (j-1))]
    linarith
  have a := (scale_large kp (dp j) j).trans z
  have y : side j ≤ n := Nat.le_of_mul_le_mul_left a kn
  have g : j ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) y
  exact ⟨j,hj,g.trans (Nat.le_succ _),m,z⟩

theorem upper_rule (o : 1 ≤ x) (f : x ≤ K) (D : ℕ → ℕ) (dp : ∀ j, 0 < D j)
    (d : ∀ j, D (j+1) ≤ 3*D j) (e : 8 ≤ b) (u : sizeAt K (D (3*b)) (3*b) ≤ n)
    (g : ∀ i j, b < i → i ≤ j → Spaced x K (D j) (side i) (2*i)) :
    ∃ j ≤ bits n, rayGap x n ^ 3 ≤ ((upperC K * (D j)^2 * n:ℕ):ℝ) := by
  have kp : 1 ≤ K := by exact_mod_cast o.trans f
  have p := scale_large kp (dp (3*b)) (3*b)
  have np : 0 < n :=
    lt_of_lt_of_le (by have := side_pos (3*b); positivity) (p.trans u)
  obtain ⟨j,a,b,r,w⟩ := selection o f D dp d u
  exact ⟨j,b,local_upper o f np (dp j) e a r w (fun _ l y => g _ _ l y)⟩

end Slope
