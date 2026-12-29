module
public import Slope.Bonus

/-! The minimizer changes by at most one when a mark is removed. -/
@[expose] public section
namespace Slope

open Finset
variable {r s a b n m k j i t l u v z p q Q h A K L M N : ℕ} {x y w d : ℝ}

variable {S : Finset ℕ}
noncomputable def lossAt (l A : ℕ) (S : Finset ℕ) (x : ℝ) (i : ℕ) :=
  (x-i)^2 - bonus l A S i

def Least (l A : ℕ) (S : Finset ℕ) (x : ℝ) (i : ℕ) : Prop :=
  ∀ k, lossAt l A S x i ≤ lossAt l A S x k

noncomputable def changeAt (l A : ℕ) (S : Finset ℕ) (i : ℕ) :=
  2*(i:ℝ)+1 + bonus l A S i - bonus l A S (i+1)

lemma change_eq (l A : ℕ) (S : Finset ℕ) (x : ℝ) (i : ℕ) :
    changeAt l A S i - 2*x = lossAt l A S x (i+1) - lossAt l A S x i := by
  unfold changeAt lossAt
  push_cast
  ring

lemma Bank.closest (c : Bank l A S) (p : 0 ≤ x) : ∃ i, Least l A S x i := by
  let q := ⌊x⌋₊
  have f : (q:ℝ) ≤ x := Nat.floor_le p
  have g : x < q+ (1:ℝ) := Nat.lt_floor_add_one x
  have z : lossAt l A S x q ≤ 1 := by
    unfold lossAt
    nlinarith [(c.bounds q).1]
  have v : q ∈ Icc 0 (q+l+2) := mem_Icc.mpr ⟨by omega,by omega⟩
  obtain ⟨i,e,h⟩ := exists_min_image (Icc 0 (q+l+2)) (lossAt l A S x) ⟨q,v⟩
  refine ⟨i,fun k => ?_⟩
  by_cases w : k ≤ q+l+2
  · exact h k (mem_Icc.mpr ⟨by omega,w⟩)
  have u : (q:ℝ)+l+2 ≤ k := by exact_mod_cast (show q+l+2 ≤ k by omega)
  refine (h q v).trans (z.trans ?_)
  unfold lossAt
  have t := pow_le_pow_left₀ (by positivity : 0 ≤ (l:ℝ)+1)
    (by linarith : (l:ℝ)+1 ≤ k-x) 2
  linarith [(c.bounds k).2,Nat.cast_nonneg (α := ℝ) l]

lemma Least.near (h : Least l A S x i) (c : Bank l A S) (p : 0 ≤ x) :
    |(i:ℝ)-x| ≤ 2*l ∧ lossAt l A S x i ≤ 1 := by
  have f := Nat.floor_le p
  have g := Nat.lt_floor_add_one x
  have u := h ⌊x⌋₊
  have z : lossAt l A S x i ≤ 1 := by
    unfold lossAt at *
    nlinarith [(c.bounds ⌊x⌋₊).1]
  refine ⟨?_,z⟩
  have lp : (1:ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l from le_trans (by decide) c.size)
  unfold lossAt at z
  have w : ((i:ℝ)-x)^2 ≤ (2*(l:ℝ))^2 := by nlinarith [(c.bounds i).2]
  rw [abs_le]
  constructor <;> nlinarith

lemma Bank.increase (c : Bank l A S) : Monotone (changeAt l A S) := by
  apply monotone_nat_of_le_succ
  intro i
  have f := c.curve i
  have t := c.pos
  unfold changeAt
  push_cast
  linarith [show 0 ≤ ((∑ k ∈ S.filter (fun k => i ≤ k ∧ k ≤ i+2),
    (den l k:ℝ)) * (4*l)) / budgetUnit l A by positivity]

lemma Bank.jump (c : Bank l A S) (u : k ∈ S) (p : i ≤ k) (q : k ≤ i+2) :
    changeAt l A S i + (den l k:ℝ)*(4*l)/budgetUnit l A <
    changeAt l A S (i+1) := by
  have f := c.curve i
  have e : k ∈ S.filter (fun k => i ≤ k ∧ k ≤ i+2) := mem_filter.mpr ⟨u,p,q⟩
  have a := single_le_sum (f := fun k => (den l k:ℝ)) (fun k _ => by positivity) e
  have b := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right a (show (0:ℝ) ≤ 4*l by positivity)) c.pos.le
  unfold changeAt
  push_cast
  linarith

lemma Least.transfer (c : Bank l A S) (u : i ∈ S) (g : Least l A S x i)
    (f : Least l A S y k)
    (d : 2*|y-x| ≤ (den l i:ℝ)*(4*l)/budgetUnit l A) :
    i ≤ k+1 ∧ k ≤ i+1 := by
  have d0 := mul_le_mul_of_nonneg_left (neg_le_abs (y-x)) (by norm_num : (0:ℝ) ≤ 2)
  have d1 := mul_le_mul_of_nonneg_left (le_abs_self (y-x)) (by norm_num : (0:ℝ) ≤ 2)
  constructor
  · by_contra! z
    obtain ⟨v,rfl⟩ : ∃ v, i=v+2 := ⟨i-2,by omega⟩
    have a := c.increase (show k ≤ v by omega)
    have b := c.jump u (show v ≤ v+2 by omega) le_rfl
    linarith [g (v+1), f (k+1), change_eq l A S x (v+1), change_eq l A S y k]
  · by_contra! z
    obtain ⟨v,rfl⟩ : ∃ v, k=v+1 := ⟨k-1,by omega⟩
    have a := c.increase (show i+1 ≤ v by omega)
    have b := c.jump u le_rfl (show i ≤ i+2 by omega)
    linarith [g (i+1), f v, change_eq l A S x i,change_eq l A S y v]

end Slope
