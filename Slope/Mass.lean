module
public import Slope.Clusters

/-! Up to one final group, the successive dyadic costs form a geometric series. -/
@[expose] public section
namespace Slope

open Finset
variable {r s a b n m k j i t l u v z p q Q h A K L M N : ℕ} {x y w d : ℝ}

variable {S : Finset ℕ}
noncomputable def capped (S : Finset ℕ) (l Q : ℕ) := ∑ i ∈ S, min (den l i) Q

lemma step_cap (w : 2*l ≤ Q) (e : 8 ≤ l)
    (r : ∀ i ∈ S, a ≤ i ∧ i < b) (f : ∀ i ∈ S, Clear l h A i) :
    capped S l (2*Q) * h * Q ≤ capped S l Q * h * Q + 6*l^2*(b-a)*h + 3*l^2*A*Q := by
  let U := S.filter (fun i => Q < den l i)
  have t := local_count w e (S := U) (a := a) (b := b)
    (fun _ g => r _ (mem_filter.mp g).1) (fun _ g => (mem_filter.mp g).2)
    (fun _ g => f _ (mem_filter.mp g).1)
  have x : capped S l (2*Q) ≤
      ∑ i ∈ S, (min (den l i) Q + if Q < den l i then Q else 0) := by
    apply sum_le_sum
    intro i _
    split <;> omega
  rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at x
  change capped S l (2*Q) ≤ capped S l Q + U.card * Q at x
  linarith [Nat.mul_le_mul_right (h*Q) x]

lemma cap_telescopes (e : 8 ≤ l) (r : ∀ i ∈ S, a ≤ i ∧ i < b)
    (f : ∀ i ∈ S, Clear l h A i) (t : ℕ) :
    ∀ Q : ℕ, Q=2*l*2^t →
      capped S l Q * h * Q + 12*l^2*(b-a)*h ≤ (8*l*(b-a)*h+3*l^2*A*t)*Q := by
  induction t with
  | zero =>
    intro Q q
    rw [pow_zero,mul_one] at q
    subst Q
    have x : S ⊆ Ico a b := fun i g => mem_Ico.mpr (r i g)
    have c : S.card ≤ b-a := by simpa using card_le_card x
    have y : capped S l (2*l) ≤ ∑ _i ∈ S, 2*l :=
      sum_le_sum (fun _ _ => min_le_right _ _)
    rw [sum_const,smul_eq_mul] at y
    have u := y.trans (Nat.mul_le_mul_right (2*l) c)
    linarith [Nat.mul_le_mul_right (h*(2*l)) u]
  | succ t ih =>
    intro Q q
    let R := 2*l*2^t
    have z : 2*l ≤ R := Nat.le_mul_of_pos_right _ (by positivity)
    have y : Q = 2*R := by rw [q,pow_succ]; unfold R; ring
    rw [y]
    have b := step_cap z e r f
    linarith [ih R rfl]

lemma local_mass (e : 8 ≤ l) (k : l=2^h) (ap : 1 ≤ A)
    (r : ∀ i ∈ S, a ≤ i ∧ i < b) (u : b-a ≤ 6*l) (f : ∀ i ∈ S, Clear l h A i) :
    ∑ i ∈ S, den l i ≤ 64*A*l^2 := by
  let Q := 2*l*2^h
  have w := cap_telescopes e r f h Q rfl
  have y : Q = 2*l^2 := by unfold Q; rw [← k]; ring
  have eq : capped S l Q = ∑ i ∈ S, den l i := by
    apply sum_congr rfl
    intro i _
    exact min_eq_left ((den_max (by omega : 0 < l) _).trans (by omega))
  have hp : 0 < h := by
    by_contra! z
    rw [show h=0 by omega,pow_zero] at k
    omega
  have qp : 0 < Q := by unfold Q; positivity
  rw [← eq]
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hp qp)
  have c := Nat.mul_le_mul_left (8*l*h*Q) u
  have d := Nat.mul_le_mul_left (48*l^2*h*Q) ap
  linarith [show 0 ≤ 12*l^2*(b-a)*h by omega, show 0 ≤ A*l^2*h*Q by omega]

end Slope
