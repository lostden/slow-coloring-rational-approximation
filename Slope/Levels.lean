module
public import Slope.Advance

/-! Summing the charges for successive scales. -/
@[expose] public section
namespace Slope

open Finset
variable {r s a b n m k j i t l u v z p q Q h A K L M N : ℕ} {x y w d : ℝ}

def multiplier (K A : ℕ) := 4294967296 * K^3 * A
def sizeAt (K A j : ℕ) := multiplier K A * (side j)^6
def feeAt (K A j : ℕ) := multiplier K A * (side j)^2

lemma fee_succ (K A j : ℕ) : feeAt K A (j+1) = 4*feeAt K A j := by
  unfold feeAt
  rw [next_side]
  ring

lemma size_succ (K A j : ℕ) : sizeAt K A (j+1) = 64*sizeAt K A j := by
  unfold sizeAt
  rw [next_side]
  ring

lemma fee_cube (K A j : ℕ) :
    feeAt K A j ^ 3 = multiplier K A ^ 2 * sizeAt K A j := by
  unfold feeAt sizeAt
  ring

lemma fee_pos (kp : 0 < K) (ap : 0 < A) (j : ℕ) : 0 < feeAt K A j := by
  have := side_pos j
  unfold feeAt multiplier
  positivity

lemma money (K A j : ℕ) :
    charge (sizeAt K A j) ((side j)^2) = (feeAt K A j:ℝ) := by
  have := side_pos j
  unfold charge sizeAt feeAt
  push_cast
  field_simp

lemma start_paid (u : 3*b ≤ j) : sizeAt K A b ≤ feeAt K A j := by
  apply Nat.mul_le_mul_left
  have g := side_mono u
  rw [side,mul_comm,pow_mul] at g
  change side b ^ 3 ≤ side j at g
  simpa only [← pow_mul] using Nat.pow_le_pow_left g 2

lemma layer_at (o : 1 ≤ x) (f : x ≤ K) (a : 1 ≤ A) (e : 8 ≤ j)
    (g : Spaced x K A (side j) (2*j)) :
    Layer x K A (side j) ((side j)^2) (sizeAt K A j) := by
  refine ⟨o,f,side_size e,a,rfl,?_,2*j,?_,g⟩
  · unfold sizeAt multiplier
    ring
  unfold side
  rw [mul_comm 2 j,pow_mul]

theorem accumulate (o : 1 ≤ x) (f : x ≤ K) (a : 1 ≤ A) (e : 8 ≤ b) (h : b ≤ j)
    (g : ∀ i, b < i → i ≤ j → Spaced x K A (side i) (2*i)) :
    Covered x (sizeAt K A j) (3*sizeAt K A b+24*(feeAt K A j:ℝ)) := by
  induction j,h using Nat.le_induction with
  | base =>
    intro r s p v
    have v' : (s:ℝ) ≤ sizeAt K A b := by exact_mod_cast v
    linarith [trivial_base o r p,Nat.cast_nonneg (α := ℝ) (excess r s),
      Nat.cast_nonneg (α := ℝ) (feeAt K A b)]
  | succ j h ih =>
    have c := layer_at o f a (by omega : 8 ≤ j+1) (g (j+1) (by omega) le_rfl)
    have t := ih (fun i q l => g i q (by omega))
    have p := c.raise (d := 3*sizeAt K A b+24*(feeAt K A j:ℝ)) (by positivity)
      (fun r s sp u => t r s sp (by rw [size_succ] at u; omega))
    rw [money,fee_succ,Nat.cast_mul,Nat.cast_ofNat] at p
    rw [fee_succ,Nat.cast_mul,Nat.cast_ofNat]
    convert p using 1
    ring

end Slope
