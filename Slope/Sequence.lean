module
public import Slope.Irrationals

/-! A concrete irrational slope built from nested dyadic intervals. -/
@[expose] public section
namespace Slope

open Finset
variable {r s a b n m k j i t l u v z p q Q h A K L M N : ℕ} {x y w d : ℝ}

noncomputable def denSeq : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 2 (fun _ d => d * side (d^2))

noncomputable def numSeq : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 2 (fun n a => a * side ((denSeq n)^2) + 1)

noncomputable def approxSeq (n : ℕ) := slope (numSeq n) (denSeq n)
noncomputable def upperSeq (n : ℕ) := approxSeq n + 2/denSeq n
noncomputable def exceptional := sSup (Set.range approxSeq)

lemma den_next (n : ℕ) : denSeq (n+1) = denSeq n * side ((denSeq n)^2) := rfl
lemma num_next (n : ℕ) : numSeq (n+1) = numSeq n * side ((denSeq n)^2) + 1 := rfl

lemma den_size (n : ℕ) : n+2 ≤ denSeq n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [den_next]
    have hi := lower_side (denSeq n ^ 2)
    have h := Nat.mul_le_mul_left (denSeq n) (show 2 ≤ side (denSeq n ^ 2) by nlinarith)
    omega

lemma den_grows (n : ℕ) : 2*denSeq n ≤ denSeq (n+1) := by
  have h := den_size n
  have hi := lower_side (denSeq n ^ 2)
  rw [den_next,mul_comm 2]
  exact Nat.mul_le_mul_left _ (by nlinarith)

lemma approx_next (n : ℕ) : approxSeq (n+1) = approxSeq n + 1/denSeq (n+1) := by
  have u : 0 < denSeq n := by have := den_size n; omega
  have v := side_pos (denSeq n ^ 2)
  unfold approxSeq slope
  rw [den_next,num_next]
  push_cast
  field_simp

lemma approx_up : StrictMono approxSeq := by
  apply strictMono_nat_of_lt_succ
  intro n
  have u : 0 < denSeq (n+1) := by have := den_size (n+1); omega
  rw [approx_next]
  exact lt_add_of_pos_right _ (by positivity)

lemma upper_down : Antitone upperSeq := by
  apply antitone_nat_of_succ_le
  intro n
  have a : 0 < denSeq n := by have := den_size n; omega
  have b : 0 < denSeq (n+1) := by have := den_size (n+1); omega
  have e : 2*(denSeq n:ℝ) ≤ denSeq (n+1) := by exact_mod_cast den_grows n
  unfold upperSeq
  rw [approx_next]
  field_simp
  linarith [Nat.cast_nonneg (α := ℝ) (denSeq n)]

lemma seq_upper (n : ℕ) : upperSeq n ∈ upperBounds (Set.range approxSeq) := by
  rintro _ ⟨i,rfl⟩
  have h (i : ℕ) : approxSeq i ≤ upperSeq i :=
    le_add_of_nonneg_right (by positivity)
  rcases le_total n i with e|e
  · exact (h i).trans (upper_down e)
  exact (approx_up.monotone e).trans (h n)

lemma exceptional_range (n : ℕ) :
    approxSeq n < exceptional ∧ exceptional ≤ approxSeq n + 3/denSeq (n+1) := by
  have lo : approxSeq (n+1) ≤ exceptional :=
    le_csSup ⟨_,seq_upper 0⟩ (Set.mem_range_self (n+1))
  have hi : exceptional ≤ upperSeq (n+1) :=
    csSup_le (Set.range_nonempty _) (seq_upper (n+1))
  refine ⟨(approx_up (Nat.lt_succ_self n)).trans_le lo,?_⟩
  unfold upperSeq at hi
  rw [approx_next] at hi
  simp only [div_eq_mul_inv] at hi ⊢
  linarith

end Slope
