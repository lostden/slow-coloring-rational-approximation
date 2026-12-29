module
public import Slope.Travel

/-! The affine score bounds differ little from a single quadratic expression. -/
@[expose] public section
namespace Slope

open Finset
variable {r s a b n m k j i t l u v z p q Q h A K L M N : ℕ} {x y w d : ℝ}

noncomputable def base (x : ℝ) (r s : ℕ) :=
  x*r + s/x - 2*s*(offset x r s)^2/x

noncomputable def unit (x : ℝ) (l i : ℕ) :=
  ((i:ℝ)-x*l^2)/(4*x*l^2)

noncomputable def height (x : ℝ) (K A t l i : ℕ) :=
  (1 - 4*unit x l i + 2*(unit x l i)^2 -
    bonus l A (activeSet x K t l) i/(8*x^2*l^4))/x

noncomputable def credit (x : ℝ) (K A t l i r s : ℕ) :=
  ((i:ℝ)-8)/l^2*r + height x K A t l i*s

noncomputable def charge (N l : ℕ) := (N:ℝ)/l^2

lemma Layer.form (c : Layer x K A t l N) (sp : 0 < s) (i r : ℕ) :
    credit x K A t l i r s =
      base x r s - 8*r/(l:ℝ)^2 +
      s*lossAt l A (activeSet x K t l) (point x l r s) i / (8*x^3*l^4) := by
  have xp := c.xp
  have lp := c.largeL
  unfold credit height unit base lossAt point offset
  field_simp
  ring

lemma Layer.compare (c : Layer x K A t l N) (sp : 0 < s)
    (g : Least l A (activeSet x K t l) (point x l r s) i) (k : ℕ) :
    credit x K A t l i r s ≤ credit x K A t l k r s := by
  have xp := c.xp
  rw [c.form sp, c.form sp]
  exact add_le_add_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (g k) (Nat.cast_nonneg s)) (by positivity)) _

lemma Layer.error (c : Layer x K A t l N) (v : s ≤ N)
    (p : 0 < s) (a : 0 ≤ point x l r s)
    (g : Least l A (activeSet x K t l) (point x l r s) i) :
    credit x K A t l i r s ≤ base x r s + charge N l := by
  have xp := c.xp
  have lp := c.largeL
  have q := (g.near c.bank a).2
  have m : (1:ℝ) ≤ x^3 := one_le_pow₀ c.one
  have w : (1:ℝ) ≤ (l:ℝ)^2 := by exact_mod_cast (show 0 < l^2 by positivity)
  have e : (s:ℝ) ≤ N := by exact_mod_cast v
  have b : (s:ℝ)*lossAt l A (activeSet x K t l) (point x l r s) i / (8*x^3*l^4) ≤
      charge N l := by
    have d := mul_le_mul_of_nonneg_left q (Nat.cast_nonneg s)
    have z := mul_le_mul_of_nonneg_right
      (mul_le_mul m w (by norm_num) (by positivity)) (Nat.cast_nonneg (α := ℝ) N)
    unfold charge
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) N]
  rw [c.form p]
  linarith [show 0 ≤ 8*(r:ℝ)/l^2 by positivity]

lemma Central.lower (c : Central x K A t l N r s) (i : ℕ) :
    base x r s ≤ credit x K A t l i r s + 17*charge N l := by
  have xp := c.xp
  have lp := c.largeL
  have m : (1:ℝ) ≤ x^3 := one_le_pow₀ c.one
  have e : (s:ℝ) ≤ N := by exact_mod_cast c.small
  have b : -(l:ℝ)^2 ≤ lossAt l A (activeSet x K t l) (point x l r s) i := by
    unfold lossAt
    linarith [(c.bank.bounds i).2,sq_nonneg (point x l r s - i)]
  have f : -charge N l ≤ s*lossAt l A (activeSet x K t l) (point x l r s) i / (8*x^3*l^4) := by
    have u := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg s)
    have d := mul_le_mul_of_nonneg_left e (sq_nonneg (l:ℝ))
    have z := mul_le_mul_of_nonneg_right m (show 0 ≤ (N:ℝ)*l^2 by positivity)
    unfold charge
    field_simp
    linarith [show 0 ≤ (N:ℝ)*l^2 by positivity]
  have u : 8*r/(l:ℝ)^2 ≤ 16*charge N l := by
    unfold charge
    field_simp
    linarith [c.ratio.2.2]
  rw [c.form c.sp]
  linarith

end Slope
