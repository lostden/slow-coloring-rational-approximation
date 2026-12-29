module
public import Slope.Selection

/-! Finite-denominator separation and the asymptotic predicates used below. -/
@[expose] public section
namespace Slope

open Finset
variable {r s a b n m k j i t l u v z p q Q h A K L M N : ℕ} {x y w d : ℝ}

/-- No nonnegative rational represents x. The applications have x ≥ 1. -/
def Nonrat (x : ℝ) : Prop :=
  ∀ p q : ℕ, 0 < q → x ≠ (p:ℝ)/q

/-- A lower bound by a constant times 2^(-Aq). -/
def Exponential (x : ℝ) (A : ℕ) : Prop :=
  ∃ h : ℕ, ∀ p q : ℕ, 0 < q → 1 ≤ |x-(p:ℝ)/q| * side (A*q+h)

def CubeBound (x : ℝ) : Prop :=
  ∃ c N : ℕ, ∀ n : ℕ, N ≤ n → rayGap x n ^ 3 ≤ (c:ℝ)*n

def Sublog (x : ℝ) : Prop :=
  ∀ c : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (c:ℝ)*rayGap x n ^ 3 ≤ n*(bits n:ℝ)^2

lemma side_add (a b : ℕ) : side (a+b) = side a * side b := pow_add 2 a b

lemma side_bound {y : ℝ} (p : 0 < y) (K : ℕ) :
    ∃ b : ℕ, ∀ i ≥ b, 32*(K:ℝ) < y*side i := by
  obtain ⟨b,e⟩ := exists_nat_gt (32*(K:ℝ)/y)
  refine ⟨b,fun i u => ?_⟩
  have f : (b:ℝ) ≤ side i := by exact_mod_cast u.trans (lower_side i).le
  rw [mul_comm y]
  exact (div_lt_iff₀ p).mp (e.trans_le f)

lemma fixed_denominator (o : 1 ≤ x) (w : Nonrat x) (p : 0 < q) (K : ℕ) :
    ∃ b, ∀ i ≥ b, ∀ a : ℕ, 32*(K:ℝ) < |x-(a:ℝ)/q| * side i := by
  let m := ⌊x*q⌋₊
  have px : 0 ≤ x := by linarith
  have lo : (m:ℝ) ≤ x*q := Nat.floor_le (by positivity)
  have hi : x*q < m+(1:ℝ) := Nat.lt_floor_add_one _
  have qp : (0:ℝ) < q := by exact_mod_cast p
  have a : (m:ℝ)/q < x := lt_of_le_of_ne ((div_le_iff₀ qp).mpr lo) (Ne.symm (w m q p))
  have z : x < (m+1:ℝ)/q := (lt_div_iff₀ qp).mpr hi
  obtain ⟨b,h⟩ := side_bound (sub_pos.mpr a) K
  obtain ⟨c,g⟩ := side_bound (sub_pos.mpr z) K
  refine ⟨max b c,fun i u v => ?_⟩
  rcases le_or_gt v m with r|r
  · have l := div_le_div_of_nonneg_right (by exact_mod_cast r : (v:ℝ) ≤ m) qp.le
    apply lt_of_lt_of_le (h i (by omega))
    exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self (x-(v:ℝ)/q)]) (by positivity)
  have l := div_le_div_of_nonneg_right
    (by exact_mod_cast (show m+1 ≤ v by omega) : (m:ℝ)+1 ≤ v) qp.le
  apply lt_of_lt_of_le (g i (by omega))
  exact mul_le_mul_of_nonneg_right (by linarith [neg_le_abs (x-(v:ℝ)/q)]) (by positivity)

lemma fixed_range (o : 1 ≤ x) (w : Nonrat x) (K Q : ℕ) :
    ∃ b, 8 ≤ b ∧ ∀ i > b, ∀ p q : ℕ, 0 < q → q < Q →
      32*(K:ℝ) < |x-(p:ℝ)/q| * side i := by
  induction Q with
  | zero => exact ⟨8,le_rfl,fun _ _ _ _ _ e => by omega⟩
  | succ Q ih =>
    obtain ⟨b,e,g⟩ := ih
    by_cases z : Q=0
    · exact ⟨8,le_rfl,fun _ _ _ _ d f => by omega⟩
    obtain ⟨a,f⟩ := fixed_denominator o w (by omega : 0 < Q) K
    refine ⟨max a b,by omega,fun i l p q u h => ?_⟩
    by_cases t : q=Q
    · exact t.symm ▸ f i (by omega) p
    exact g i (by omega) p q u (by omega)

end Slope
