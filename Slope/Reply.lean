module
public import Slope.Wall

/-! The positive integer difference between mark weights pays for the necessary imbalance. -/
@[expose] public section
namespace Slope

open Finset
variable {r s a b n m k j i t l u v z p q Q h A K L M N : ℕ} {x y w d : ℝ}

variable {c e : ℝ}

lemma stronger (h : y ≤ x) (n : 1 ≤ c) (a : ℕ) (j : ℕ) :
    wall j x y + c*(a*(grad j |x-y| - rateAt j/256) +
      (a:ℝ)^2*grad j |x-y| * rateAt j/4) ≤ wall j x (y-c*a) := by
  have p : 0 < c := by linarith
  have u := wall_rise j h (show 0 ≤ c*a by positivity)
  rw [wall_symm j y x,wall_symm j (y-c*a) x,abs_sub_comm y x] at u
  have e := rate_pos j
  have g : 0 < grad j |x-y| := mul_pos e (Real.exp_pos _)
  have m := mul_le_mul_of_nonneg_right n
    (show 0 ≤ c*a^2*grad j |x-y| * rateAt j by positivity)
  linarith

lemma wall_order (pc : 1 ≤ c) (pe : 1 ≤ e) (t : |x-y| ≤ tube j) (w : b ≤ a) :
    wall j x y ≤ wall j (x-c*a) y + c*((a:ℝ)-b) ∨
    wall j x y ≤ wall j x (y-e*b) + e*((b:ℝ)-a) := by
  have p : 0 < c := by linarith
  have q : 0 < e := by linarith
  have wn : (b:ℝ) ≤ a := by exact_mod_cast w
  by_cases l : x ≤ y
  · left
    exact (wall_out j l (show 0 ≤ c*a by positivity)).trans
      (le_add_of_nonneg_right (mul_nonneg p.le (sub_nonneg.mpr wn)))
  have z := le_of_not_ge l
  by_cases eq : a = b
  · right
    subst a
    rw [sub_self,mul_zero,add_zero,wall_symm j x y,wall_symm j x (y-e*b)]
    exact wall_out j z (by positivity)
  have strict : (1:ℝ) ≤ (a:ℝ)-b := by
    have : (b:ℝ)+1 ≤ a := by exact_mod_cast (show b+1 ≤ a by omega)
    linarith
  obtain ⟨m,h,k⟩ := slope_ok (abs_nonneg _) t
  have d := rate_pos j
  have g := wall_fall j x y (c*a) (by positivity)
  by_cases r : wall j x y ≤ wall j (x-c*a) y + c*((a:ℝ)-b)
  · exact .inl r
  have f : (a:ℝ)-b < a*(grad j |x-y|+rateAt j/256) := by
    apply (mul_lt_mul_iff_right₀ p).mp
    linarith
  have a' := mul_le_mul_of_nonneg_right
    (show grad j |x-y|+rateAt j/256 ≤ 2*grad j |x-y| by linarith)
    (Nat.cast_nonneg a)
  have v : (a:ℝ)-b < 2*grad j |x-y| * a := by linarith
  have t' := slope_budget d m h k strict v (Nat.cast_nonneg _)
  have gain : 0 ≤ b*(grad j |x-y|-rateAt j/256)
      + (b:ℝ)^2*grad j |x-y| * rateAt j/4 + ((b:ℝ)-a) := by linarith
  exact .inr (by linarith [stronger z pe b j,mul_nonneg q.le gain])

lemma wall_reply (pc : 1 ≤ c) (pe : 1 ≤ e) (t : |x-y| ≤ tube j) (a b : ℕ) :
    wall j x y ≤ wall j (x-c*a) y + c*((a:ℝ)-b) ∨
    wall j x y ≤ wall j x (y-e*b) + e*((b:ℝ)-a) := by
  rcases le_total b a with w|w
  · exact wall_order pc pe t w
  have u := wall_order pe pc (j := j) (by rw [abs_sub_comm]; exact t : |y-x| ≤ tube j) w
  rw [wall_symm j y x,wall_symm j (y-e*b) x,wall_symm j y (x-c*a)] at u
  exact u.symm

end Slope
