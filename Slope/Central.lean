module
public import Slope.Layer

/-! Coordinates in the cone about the fixed slope. -/
@[expose] public section
namespace Slope

open Finset
variable {r s a b n m k j i t l u v z p q Q h A K L M N : ℕ} {x y w d : ℝ}

noncomputable def offset (x : ℝ) (r s : ℕ) := 1 - x^2*r/s
noncomputable def point (x : ℝ) (l r s : ℕ) := x*l^2*(1+4*offset x r s)

structure Central (x : ℝ) (K A t l N r s : ℕ) : Prop extends Layer x K A t l N where
  small : s ≤ N
  big : N ≤ 64*s
  band : |offset x r s| * t ≤ 1

lemma Central.sp (c : Central x K A t l N r s) : 0 < s := by
  have := c.big
  have := c.np
  omega

lemma Central.tiny (c : Central x K A t l N r s) : |offset x r s| ≤ 1/256 := by
  have u : (256:ℝ) ≤ t := by exact_mod_cast c.large
  linarith [mul_le_mul_of_nonneg_left u (abs_nonneg (offset x r s)),c.band]

lemma Central.ratio (c : Central x K A t l N r s) :
    (s:ℝ) ≤ 2*x^2*r ∧ x^2*r ≤ 2*s ∧ (r:ℝ) ≤ 2*s := by
  have sp : (0:ℝ) < s := by exact_mod_cast c.sp
  obtain ⟨a,b⟩ := abs_le.mp c.tiny
  unfold offset at a b
  field_simp at a b
  have z := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) c.one 2)
    (Nat.cast_nonneg (α := ℝ) r)
  constructor
  · linarith
  exact ⟨by linarith,by linarith⟩

lemma Central.middle (c : Central x K A t l N r s) :
    x*l^2/2 ≤ point x l r s ∧
    |point x l r s - x*l^2| * t ≤ 4*x*l^2 := by
  have xp := c.xp
  have u : 0 ≤ x*l^2 := by positivity
  constructor
  · have h := mul_le_mul_of_nonneg_left (abs_le.mp c.tiny).1 u
    unfold point
    linarith
  rw [show point x l r s - x*l^2 = 4*(x*l^2)*offset x r s by unfold point; ring,
    abs_mul,abs_of_nonneg (show 0 ≤ 4*(x*l^2) by positivity)]
  linarith [mul_le_mul_of_nonneg_left c.band (show 0 ≤ 4*(x*l^2) by positivity)]

lemma Central.pp (c : Central x K A t l N r s) : 0 ≤ point x l r s :=
  le_trans (by have := c.xp; positivity) c.middle.1

lemma Central.index (c : Central x K A t l N r s)
    (u : Least l A (activeSet x K t l) (point x l r s) i) :
    i ∈ activeSet x K t l ∧ l ≤ i ∧ (i:ℝ)+1 ≤ 2*x*l^2 := by
  have p := (u.near c.bank c.pp).1
  have d := abs_sub_le (i:ℝ) (point x l r s) (x*l^2)
  have g : (t:ℝ) ≤ l := by exact_mod_cast c.tl
  have e : (256:ℝ) ≤ t := by exact_mod_cast c.large
  have m := mul_le_mul_of_nonneg_right c.one (sq_nonneg (l:ℝ))
  have b := mul_le_mul_of_nonneg_right c.high (sq_nonneg (l:ℝ))
  have f : |(i:ℝ)-x*l^2| * t ≤ 8*x*l^2 := by
    linarith [c.middle.2, mul_le_mul_of_nonneg_right d (Nat.cast_nonneg t),
      mul_le_mul_of_nonneg_right p (Nat.cast_nonneg t),
      mul_le_mul_of_nonneg_right g (Nat.cast_nonneg l),sq_nonneg (l:ℝ)]
  have w := mul_le_mul_of_nonneg_left e (abs_nonneg ((i:ℝ)-x*l^2))
  have hl := le_abs_self ((i:ℝ)-x*l^2)
  have hu := neg_le_abs ((i:ℝ)-x*l^2)
  have q : 256*(l:ℝ) ≤ (l:ℝ)^2 := by nlinarith
  have y : (i:ℝ)+1 ≤ 2*x*l^2 := by linarith
  have z : i ≤ 2*K*l^2 := by exact_mod_cast (show (i:ℝ) ≤ 2*K*(l:ℝ)^2 by linarith)
  exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,z⟩,f⟩,
    by exact_mod_cast (show (l:ℝ) ≤ i by linarith), y⟩

end Slope
