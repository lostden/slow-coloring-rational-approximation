module
public import Slope.Arithmetic

/-! An exponential lower bound for approximation errors gives cube-root order. All irrational slopes save an unbounded factor relative to rational slopes. -/
@[expose] public section
namespace Slope

open Finset
variable {r s a b n m k j i t l u v z p q Q h A K L M N : ℕ} {x y w d : ℝ}

lemma exponential_space (g : Exponential x A) (K : ℕ) :
    ∃ b, 8 ≤ b ∧ ∀ i > b, Spaced x K (4*A) (side i) (2*i) := by
  obtain ⟨h,u⟩ := g
  refine ⟨2*(h+32*K)+8,by omega,fun i l p q qp z => ?_⟩
  by_contra! neg
  have a : A*q + h + 32*K ≤ i := by
    rw [show q*(4*A) = 4*(A*q) by ring] at neg
    omega
  have f := side_mono a
  rw [side_add] at f
  have e : (side (A*q+h):ℝ)*side (32*K) ≤ side i := by exact_mod_cast f
  have v : 32*(K:ℝ) < side (32*K) := by exact_mod_cast lower_side (32*K)
  linarith [mul_le_mul_of_nonneg_left e (abs_nonneg (x-(p:ℝ)/q)),
    mul_le_mul_of_nonneg_right (u p q qp) (Nat.cast_nonneg (side (32*K)))]

theorem finite_upper (o : 1 ≤ x) (f : x ≤ K) (ap : 0 < A) (g : Exponential x A) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → rayGap x n ^ 3 ≤ ((upperC K*(4*A)^2*n:ℕ):ℝ) := by
  obtain ⟨b,e,t⟩ := exponential_space g K
  refine ⟨sizeAt K (4*A) (3*b),fun n u => ?_⟩
  obtain ⟨_,_,v⟩ := upper_rule o f (fun _ => 4*A) (fun _ => by positivity)
    (fun _ => by omega) e u (fun i _ h _ => t i h)
  exact v

def adjust (Q j : ℕ) := 2*j/Q+1

lemma adjust_bounds (h : 0 < Q) (j : ℕ) : 2*j < Q*adjust Q j ∧ Q*adjust Q j ≤ 2*j+Q := by
  have a := Nat.mod_add_div (2*j) Q
  have b := Nat.mod_lt (2*j) h
  unfold adjust
  rw [Nat.mul_add,mul_one]
  omega

lemma adjust_growth (h : 0 < Q) (j : ℕ) : adjust Q (j+1) ≤ 3*adjust Q j := by
  apply Nat.le_of_mul_le_mul_left _ h
  have a := adjust_bounds h (j+1)
  have b := adjust_bounds h j
  have c := Nat.le_mul_of_pos_right Q (show 0 < adjust Q j by exact Nat.succ_pos _)
  linarith

lemma adjusted_upper (o : 1 ≤ x) (f : x ≤ K) (qp : 0 < Q)
    (w : ∃ b, 8 ≤ b ∧ ∀ i > b, ∀ p q : ℕ, 0 < q → q < Q →
      32*(K:ℝ) < |x-(p:ℝ)/q| * side i) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ((Q:ℝ)^2*rayGap x n ^ 3 ≤ 9*upperC K*n*(bits n:ℝ)^2) := by
  obtain ⟨b,e,t⟩ := w
  have g : ∀ i j, b < i → i ≤ j → Spaced x K (adjust Q j) (side i) (2*i) := by
    intro i j u v p q h z
    have l : Q ≤ q := le_of_not_gt (fun r => (t i u p q h r).not_ge z)
    have q' := Nat.mul_le_mul_right (adjust Q j) l
    have m := adjust_bounds qp j
    omega
  refine ⟨max (sizeAt K (adjust Q (3*b)) (3*b)) (side Q),fun n u => ?_⟩
  have y : Q ≤ bits n := le_trans (Nat.le_log_of_pow_le (by decide : 1 < 2)
    (show side Q ≤ n by omega)) (Nat.le_succ _)
  obtain ⟨j,h,l⟩ := upper_rule o f (adjust Q) (by intro; exact Nat.succ_pos _) (adjust_growth qp)
    e (by omega : sizeAt K (adjust Q (3*b)) (3*b) ≤ n) g
  have r : Q*adjust Q j ≤ 3*bits n := by have := adjust_bounds qp j; omega
  have z := Nat.mul_le_mul_left (upperC K*n) (Nat.pow_le_pow_left r 2)
  push_cast at l
  have z' : (upperC K:ℝ)*n*((Q:ℝ)*adjust Q j)^2 ≤
      (upperC K:ℝ)*n*(3*(bits n:ℝ))^2 := by exact_mod_cast z
  linarith [mul_le_mul_of_nonneg_left l (sq_nonneg (Q:ℝ))]

theorem irrational_upper (o : 1 ≤ x) (f : x ≤ K) (w : Nonrat x) : Sublog x := by
  intro c
  let Q := 9*upperC K*c+1
  obtain ⟨N,u⟩ := adjusted_upper o f (show 0 < Q by unfold Q; omega) (fixed_range o w K Q)
  refine ⟨N,fun n g => ?_⟩
  have v : 9*(upperC K:ℝ)*c ≤ (Q:ℝ)^2 := by
    exact_mod_cast (show 9*upperC K*c ≤ Q^2 by unfold Q; nlinarith [show 0 ≤ 9*upperC K*c by omega])
  have q : (0:ℝ) < Q := by unfold Q; positivity
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos q)).mp
  linarith [mul_le_mul_of_nonneg_left (u n g) (Nat.cast_nonneg c),
    mul_le_mul_of_nonneg_right v (show (0:ℝ) ≤ n*(bits n:ℝ)^2 by positivity)]

end Slope
