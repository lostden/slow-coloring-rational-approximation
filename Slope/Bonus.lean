module
public import Slope.Kernel

/-! A bounded modification of the square with prescribed discrete curvature. -/
@[expose] public section
namespace Slope

open Finset
variable {r s a b n m k j i t l u v z p q Q h A K L M N : ℕ} {x y w d : ℝ}

variable {S : Finset ℕ}

def Local (l i : ℕ) (S : Finset ℕ) :=
  S.filter (fun k => i < k+l+1 ∧ k < i+l+3)

structure Bank (l A : ℕ) (S : Finset ℕ) : Prop where
  size : 8 ≤ l
  factor : 1 ≤ A
  limit : ∀ i, (∑ k ∈ Local l i S, (den l k:ℝ)) ≤ 64*A*(l:ℝ)^2

lemma bank_of (e : 8 ≤ l) (h0 : l=2^h) (ap : 1 ≤ A)
    (f : ∀ i ∈ S, Clear l h A i) : Bank l A S := by
  refine ⟨e,ap,fun i => ?_⟩
  have s : Local l i S ⊆ S := filter_subset _ _
  have r : ∀ k ∈ Local l i S, i-l ≤ k ∧ k < i+l+3 := by
    intro k u
    have := (mem_filter.mp u).2
    omega
  exact_mod_cast local_mass e h0 ap r (by omega) (fun k u => f _ (s u))

noncomputable def impact (l : ℕ) (S : Finset ℕ) (i : ℕ) : ℝ :=
  ∑ k ∈ S, (den l k:ℝ)*bump l i k

noncomputable def budgetUnit (l A : ℕ) : ℝ := 65536*(A:ℝ)*(l:ℝ)^2
noncomputable def bonus (l A : ℕ) (S : Finset ℕ) (i : ℕ) :=
  impact l S i / budgetUnit l A

lemma Bank.pos (c : Bank l A S) : 0 < budgetUnit l A := by
  have al := c.factor
  have el := c.size
  unfold budgetUnit
  positivity

lemma Bank.bounds (c : Bank l A S) (i : ℕ) :
    0 ≤ bonus l A S i ∧ bonus l A S i ≤ (l:ℝ)^2 := by
  have el : impact l S i = ∑ k ∈ Local l i S, (den l k:ℝ)*bump l i k := by
    apply (sum_subset (filter_subset _ _) ?_).symm
    intro k u v
    have d : ¬ (i < k+l+1 ∧ k < i+l+3) := fun h => v (mem_filter.mpr ⟨u,h⟩)
    rw [bump_off (by omega),mul_zero]
  have lo : 0 ≤ impact l S i :=
    sum_nonneg (fun k _ => mul_nonneg (by positivity) (bump_bounds l i k).1)
  have up : impact l S i ≤ (∑ k ∈ Local l i S, (den l k:ℝ)) * (3*(l:ℝ)^2) := by
    rw [el,sum_mul]
    exact sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (bump_bounds l i k).2 (by positivity))
  refine ⟨div_nonneg lo c.pos.le, (div_le_iff₀ c.pos).mpr ?_⟩
  unfold budgetUnit
  linarith [mul_le_mul_of_nonneg_right (c.limit i) (show 0 ≤ 3*(l:ℝ)^2 by positivity),
    show 0 ≤ (A:ℝ)*(l:ℝ)^4 by positivity]

lemma Bank.curve (c : Bank l A S) (i : ℕ) :
    bonus l A S (i+2) + bonus l A S i +
    ((∑ k ∈ S.filter (fun k => i ≤ k ∧ k ≤ i+2), (den l k:ℝ)) * (4*l)) /
        budgetUnit l A ≤ 2*bonus l A S (i+1) + 1 := by
  have ap := c.size
  have f (k : ℕ) :
      (den l k:ℝ)*bump l (i+2) k + (den l k:ℝ)*bump l i k +
        (if i ≤ k ∧ k ≤ i+2 then (den l k:ℝ) * (4*l) else 0) ≤
      2*((den l k:ℝ)*bump l (i+1) k) +
        (if i < k+l+1 ∧ k < i+l+3 then (den l k:ℝ)*6 else 0) := by
    by_cases w : i < k+l+1 ∧ k < i+l+3
    · have h := mul_le_mul_of_nonneg_left (bump_second (by omega : 1 ≤ l) i k)
        (Nat.cast_nonneg (α := ℝ) (den l k))
      rw [ite_eq_left w]
      split_ifs at * <;> linarith
    rw [ite_eq_right w,ite_eq_right (show ¬ (i ≤ k ∧ k ≤ i+2) by omega),
      bump_off (by omega),bump_off (by omega),bump_off (by omega)]
    ring_nf
    exact le_rfl
  have g := sum_le_sum (s := S) (fun k _ => f k)
  simp only [sum_add_distrib,← sum_filter,← mul_sum,← sum_mul] at g
  have z := mul_le_mul_of_nonneg_right (c.limit i) (by norm_num : (0:ℝ) ≤ 6)
  unfold Local at z
  unfold bonus impact
  have hp := c.pos
  field_simp
  unfold budgetUnit
  linarith [show 0 ≤ (A:ℝ)*(l:ℝ)^2 by positivity]

end Slope
