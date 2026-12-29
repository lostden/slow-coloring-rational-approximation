module
public import Slope.Approx

/-! The least horizontal mark that approximates a slope on the grid. -/
@[expose] public section
namespace Slope
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

variable {p q Q : ℕ}

def Fits (l i a : ℕ) : Prop :=
  0 < a ∧ (l = 0 ∨ i < l ∨ ∃ b : ℕ,
    a*(i-3) ≤ l^2*b + a ∧ l^2*b ≤ a*(i-3) + a)

lemma fits_exists (l i : ℕ) : ∃ a, Fits l i a := by
  by_cases h : l = 0
  · exact ⟨1,by decide,.inl h⟩
  exact ⟨l^2,by positivity,.inr (.inr ⟨i-3,by omega,by omega⟩)⟩

noncomputable def den (l i : ℕ) : ℕ := by
  classical
  exact Nat.find (fits_exists l i)

lemma den_fits (l i : ℕ) : Fits l i (den l i) := by
  classical
  exact Nat.find_spec (fits_exists l i)

lemma den_min (h : Fits l i a) : den l i ≤ a := by
  classical
  exact Nat.find_min' (fits_exists l i) h

lemma den_pos (l i : ℕ) : 0 < den l i := (den_fits l i).1

lemma den_max (p : 0 < l) (i : ℕ) : den l i ≤ l^2 :=
  den_min ⟨by positivity,.inr (.inr ⟨i-3,by omega,by omega⟩)⟩

lemma den_mark (h : 8 ≤ l) (u : l ≤ i) :
    ∃ b : ℕ, 0 < b ∧ i * den l i ≤ l^2*b + 4 * den l i ∧ l^2*b+2 * den l i ≤ i * den l i := by
  obtain ⟨a,v⟩ := den_fits l i
  obtain ⟨b,f,g⟩ := (v.resolve_left (by omega)).resolve_left (by omega)
  have q : den l i * (i-3+3) = den l i * i := by rw [Nat.sub_add_cancel (by omega : 3 ≤ i)]
  have z : 5 * den l i ≤ i * den l i := Nat.mul_le_mul_right _ (by omega)
  refine ⟨b,?_,by linarith,by linarith⟩
  by_contra n
  have : b = 0 := by omega
  subst b
  linarith

lemma den_active (q : 0 < Q) (h : Q < den l i) : l ≤ i := by
  by_contra z
  have := den_min (l := l) (i := i) (a := 1) ⟨by decide,.inr (.inl (by omega))⟩
  omega

lemma hard_small (h : Q < den l i) (a : Approx (l^2) (i-3) Q q p) :
    q*Q < l^2 := by
  obtain ⟨u,v,c,d⟩ := a
  by_contra z
  have f : Fits l i q := by
    refine ⟨u,.inr (.inr ⟨p,?_,?_⟩)⟩
    · apply Nat.le_of_mul_le_mul_left _ (show 0 < Q by omega)
      linarith
    · apply Nat.le_of_mul_le_mul_left _ (show 0 < Q by omega)
      linarith
  have := den_min f
  omega

end Slope
