module
public import Slope.Margins

/-! Scales for the two estimates. The constants are chosen for simple arithmetic. -/
@[expose] public section
namespace Slope
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

def C : ℕ := 2^30
def side (j : ℕ) := 2^j
def spread (j : ℕ) := C*j*side j
def tube (j : ℕ) := C*j*(side j)^2
def level (j : ℕ) := C*j*(side j)^3

lemma big_C : 1073741824 = C := by decide
lemma C_pos : 0 < C := by decide
lemma side_pos (j : ℕ) : 0 < side j := by unfold side; positivity
lemma next_side (j : ℕ) : side (j+1) = side j * 2 := by rw [side,side,pow_succ]
lemma lower_side (j : ℕ) : j < side j := by
  induction j with
  | zero => exact side_pos _
  | succ j ih => rw [next_side]; omega

lemma side_mono (p : i ≤ j) : side i ≤ side j := by
  induction p with
  | refl => exact le_rfl
  | step _ ih => rw [next_side]; omega

lemma side_size (p : 8 ≤ j) : 256 ≤ side j := side_mono p

lemma spread_pos (p : 0 < j) : 0 < spread j :=
  Nat.mul_pos (Nat.mul_pos C_pos p) (side_pos j)

lemma level_pos (p : 0 < j) : 0 < level j :=
  Nat.mul_pos (Nat.mul_pos C_pos p) (pow_pos (side_pos j) _)

lemma spread_large (p : 0 < j) : C * side j ≤ spread j := by
  unfold spread
  have := Nat.mul_le_mul_left C (show 1 ≤ j from p)
  exact Nat.mul_le_mul_right _ (by omega)

lemma level_large (p : 0 < j) : C * (side j)^3 ≤ level j := by
  unfold level
  have := Nat.mul_le_mul_left C (show 1 ≤ j from p)
  exact Nat.mul_le_mul_right _ (by omega)

lemma level_eq (j : ℕ) : spread j * side j ^ 2 = level j := by
  unfold level spread
  ring

lemma tube_eq (j : ℕ) : tube j ^ 2 = level j * spread j := by
  unfold level tube spread
  ring

lemma level_upper (j : ℕ) : level j ≤ 2^(30+4*j) := by
  unfold level C
  have a := Nat.mul_le_mul_right (side j ^ 3) (Nat.mul_le_mul_left (2^30) (lower_side j).le)
  refine a.trans ?_
  rw [pow_add, Nat.mul_comm 4 j, pow_mul]
  unfold side
  exact le_of_eq (by ring)

lemma level_ratio (p : 0 < j) :
    8 * level j ≤ level (j+1) ∧ level (j+1) ≤ 16 * level j := by
  unfold level
  rw [next_side]
  have v : j+1 ≤ 2*j := by omega
  have a := Nat.mul_le_mul_right (side j^3) (Nat.mul_le_mul_left C v)
  constructor <;> nlinarith [show 0 ≤ C * (side j)^3 by omega]

lemma spread_ratio (j : ℕ) : 2 * spread j ≤ spread (j+1) := by
  unfold spread
  rw [next_side]
  nlinarith [show 0 ≤ C * side j by omega]

lemma level_mono (p : i ≤ j) : level i ≤ level j := by
  induction p with
  | refl => exact le_rfl
  | @step j _ ih =>
    rcases j with _|j
    · exact ih.trans (by decide)
    · change level i ≤ level ((j+1)+1)
      have := level_ratio (j := j+1) (by omega)
      omega

lemma spread_level (j : ℕ) : spread j ≤ level j := by
  rw [← level_eq]
  exact Nat.le_mul_of_pos_right _ (pow_pos (side_pos j) _)

lemma side_in_spread (p : 0 < j) : 64 * side j ≤ spread j :=
  le_trans (Nat.mul_le_mul_right _ (by decide : 64 ≤ C)) (spread_large p)

lemma j_in_spread (j : ℕ) : j * side j ≤ spread j := by
  unfold spread
  rw [mul_assoc]
  exact Nat.le_mul_of_pos_left _ C_pos

end Slope
