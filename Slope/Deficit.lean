module
public import Slope.Window

/-! Finite bounds on the deficit for complete bipartite graphs. -/
@[expose] public section
namespace Slope
open Finset
variable {V : Type*} [DecidableEq V] {G : Graph V} {A B S M I X Y : Finset V}
  {n m j k r t a b : ℕ}

theorem balanced (g : Bip G A B) (s : Exact G (A ∪ B) n)
    (l : A.card = r) (h : B.card = r) :
    (n:ℝ) + harmonic r / 2 ≤ 4 * (r:ℝ) := by
  have u := (bipartite g s).2
  rw [l,h] at u
  nlinarith [(loss_window r).1]

/-- Here x = sqrt(2r) / sqrt(2m), with m > 0. -/
theorem second_order (g : Bip G A B) (s : Exact G (A ∪ B) n)
    (l : A.card = m) (h : B.card = r) (p : 0 < m) :
    let x := scale r / scale m
    let d := (m:ℝ) + r + scale m * scale r - n
    x * (harmonic m / 4) ≤ d ∧
    d ≤ x * (harmonic m / 4 + 3 / 2) + m + harmonic m / 2 := by
  have a := bipartite g s
  rw [l,h] at a
  obtain ⟨a,b⟩ := a
  have pos := (weight_pos p).trans_le (weight_upper _)
  have q := div_nonneg (scale_nn r) pos.le
  have j : scale r / scale m * scale m = scale r := div_mul_cancel₀ _ pos.ne'
  obtain ⟨u,v⟩ := correction_window m
  have iu := mul_le_mul_of_nonneg_left u q
  have iv := mul_le_mul_of_nonneg_left v q
  have e : scale r / scale m * ((scale m - weight m) * scale m)
      = (scale m - weight m) * scale r := by
    rw [mul_left_comm,j]
  rw [e] at iu iv
  have kw := mul_le_mul_of_nonneg_left (weight_upper r) (weight_nn m)
  dsimp only
  constructor
  · linarith
  · unfold harmonic at *
    linarith

end Slope
