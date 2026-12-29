module
public import Slope.Peaks
public import Slope.Quiet

/-! The two classifications in explicit quantified form. -/
@[expose] public section
namespace Slope

open Finset
variable {r s a b n m k j i t l u v z p q Q h A K L M N : ℕ} {x y w d : ℝ}

lemma ceiling_nat (x : ℝ) : ∃ K : ℕ, x+1 ≤ K := by
  obtain ⟨K,h⟩ := exists_nat_gt (x+1)
  exact ⟨K,h.le⟩

theorem growth_iff (o : 1 ≤ x) :
    CubeBound x ↔ ∃ A : ℕ, 0 < A ∧ Exponential x A := by
  obtain ⟨K,f⟩ := ceiling_nat x
  constructor
  · rintro ⟨c,N,g⟩
    let A := K+lowerC K*c+1
    have e : K ≤ A := by unfold A; omega
    refine ⟨40*A,by unfold A; omega,?_⟩
    by_contra h
    obtain ⟨n,nm,np,t⟩ := large_peaks o f e h N
    have l : lowerC K * c < A^2 := by
      have z : 0 < A := by unfold A; omega
      rw [sq]
      exact lt_of_lt_of_le (by unfold A; omega : lowerC K * c < A) (Nat.le_mul_of_pos_left _ z)
    have a : (lowerC K:ℝ)*c < (A:ℝ)^2 := by exact_mod_cast l
    have b := mul_le_mul_of_nonneg_left (g n nm) (Nat.cast_nonneg (lowerC K))
    linarith [mul_lt_mul_of_pos_right a (show (0:ℝ) < n by exact_mod_cast np)]
  · rintro ⟨A,p,u⟩
    obtain ⟨N,g⟩ := finite_upper o (by linarith : x ≤ K) p u
    exact ⟨upperC K*(4*A)^2,N,fun n h => by simpa only [Nat.cast_mul] using g n h⟩

theorem sublog_iff (o : 1 ≤ x) : Sublog x ↔ Nonrat x := by
  obtain ⟨K,f⟩ := ceiling_nat x
  refine ⟨?_,irrational_upper o (by linarith : x ≤ K)⟩
  intro g p q qp eq
  let c := 35^2*(lowerC K*q^2)+1
  obtain ⟨N,u⟩ := g c
  let j := K*q + N + 2^42
  have l : K*q ≤ j := by unfold j; omega
  have e : 2^42 ≤ j := by unfold j; omega
  obtain ⟨n,w,t,h⟩ := near_rational o f qp l e
    (by rw [eq,sub_self,abs_zero,zero_mul]; norm_num :
      |x-(p:ℝ)/q| * side (40*j) ≤ 1)
  have a : (bits n:ℝ) ≤ 35*j := by exact_mod_cast t
  have v := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a 2)
    (Nat.cast_nonneg n)
  have b := u n (by unfold j at w; omega)
  have zp : 0 < rayGap x n := by linarith [long_lower o (e.trans w)]
  unfold c at b
  push_cast at b
  linarith [show 0 < rayGap x n ^ 3 by positivity]

end Slope
