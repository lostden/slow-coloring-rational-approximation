module
public import Slope.Sequence

/-! A slope with arbitrarily large excursions from the cube-root scale. -/
@[expose] public section
namespace Slope

open Finset
variable {r s a b n m k j i t l u v z p q Q h A K L M N : ℕ} {x y w d : ℝ}

lemma special_bounds : 1 < exceptional ∧ exceptional ≤ 2 := by
  have w := (exceptional_range 0).1
  have v : exceptional ≤ upperSeq 0 := csSup_le (Set.range_nonempty _) (seq_upper 0)
  norm_num [upperSeq,approxSeq,slope,denSeq,numSeq] at w v
  exact ⟨w,v⟩

lemma special_distance (n : ℕ) :
    |exceptional - approxSeq n| * denSeq (n+1) ≤ 3 := by
  obtain ⟨g,h⟩ := exceptional_range n
  rw [abs_of_pos (sub_pos.mpr g)]
  have dp : (0:ℝ) < denSeq (n+1) := by exact_mod_cast (show 0 < denSeq (n+1) by
    have := den_size (n+1)
    omega)
  exact (le_div_iff₀ dp).mp (by linarith)

theorem special_irrational : Irrational exceptional := by
  apply (nonrat_iff special_bounds.1.le).mp
  intro p q qp y
  let n := 3*q
  have u := den_size n
  have v := lower_side ((denSeq n)^2)
  have k : 3*q < side (denSeq n ^ 2) := by unfold n at *; nlinarith
  have r : 0 < denSeq n := by omega
  have d := special_distance n
  rw [den_next,Nat.cast_mul] at d
  have z : |exceptional - approxSeq n| * (q * (denSeq n:ℝ)) < 1 := by
    have a : 3*(q:ℝ) < side (denSeq n ^ 2) := by exact_mod_cast k
    have g : (0:ℝ) < side (denSeq n ^ 2) := by exact_mod_cast side_pos _
    apply (mul_lt_mul_iff_right₀ g).mp
    linarith [mul_le_mul_of_nonneg_right d (Nat.cast_nonneg q)]
  rw [y,approxSeq,slope] at z
  have eq := distance_integer qp r z
  rw [← y] at eq
  exact (exceptional_range n).1.ne eq.symm

theorem special_no (A : ℕ) : ¬Exponential exceptional A := by
  rintro ⟨h,g⟩
  let n := A+h+2
  have t := den_size n
  have b : A*denSeq n+h ≤ denSeq n ^ 2 := by unfold n at *; nlinarith
  have l : 3 < denSeq n := by unfold n at *; omega
  have u := g (numSeq n) (denSeq n) (by omega)
  change 1 ≤ |exceptional-approxSeq n| * side (A*denSeq n+h) at u
  have m : (side (A*denSeq n+h):ℝ) ≤ side (denSeq n ^ 2) := by exact_mod_cast side_mono b
  have w := u.trans (mul_le_mul_of_nonneg_left m (abs_nonneg _))
  have d := special_distance n
  rw [den_next,Nat.cast_mul] at d
  linarith [mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (denSeq n)),
    show (3:ℝ) < denSeq n by exact_mod_cast l]

theorem oscillation : Irrational exceptional ∧ Sublog exceptional ∧ ¬CubeBound exceptional := by
  refine ⟨special_irrational,(irrational_iff special_bounds.1.le).mpr special_irrational,?_⟩
  intro w
  obtain ⟨A,_,h⟩ := (growth_iff special_bounds.1.le).mp w
  exact special_no A h

end Slope
