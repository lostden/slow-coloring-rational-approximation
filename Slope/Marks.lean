module
public import Slope.Central

/-! Existence, legality, and room for the selected marks. -/
@[expose] public section
namespace Slope

open Finset
variable {r s a b n m k j i t l u v z p q Q h A K L M N : ℕ} {x y w d : ℝ}

lemma Central.room (c : Central x K A t l N r s) : 64*K^2*l^2 ≤ s := by
  have e := c.big
  rw [c.scale] at e
  have k := c.kp
  have lp := c.largeL
  have ap := c.factor
  have a := Nat.mul_le_mul_left (K^2*l^2) (show 0 < K*A*l by positivity)
  linarith [show 0 ≤ K^2*l^2 by omega]

structure Mark (K l i a b : ℕ) : Prop where
  chosen : den l i = a
  pa : 0 < a
  pb : 0 < b
  size : a ≤ l^2
  rate : b ≤ 2*K*a
  left : i*a ≤ l^2*b+4*a
  right : l^2*b+2*a ≤ i*a

lemma Central.canMark (c : Central x K A t l N r s)
    (u : Least l A (activeSet x K t l) (point x l r s) i) : ∃ a b, Mark K l i a b := by
  have lp := c.largeL
  obtain ⟨g,h,_⟩ := c.index u
  obtain ⟨b,bp,a1,a2⟩ := den_mark (by omega) h
  have z := (mem_Icc.mp (mem_filter.mp g).1).2
  refine ⟨_,b,rfl,den_pos l i,bp,den_max (by omega) _,?_,a1,a2⟩
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < l^2)
  linarith [Nat.mul_le_mul_right (den l i) z]

lemma Central.legal (c : Central x K A t l N r s) (m : Mark K l i a b) :
    a ≤ r ∧ 2*b ≤ s := by
  have k := c.kp
  have d := c.room
  have g := Nat.mul_le_mul_left (64*K^2) m.size
  have eq : K ≤ K^2 := by nlinarith
  have u := Nat.mul_le_mul_right a eq
  have w : 2*K^2*a ≤ s := by linarith [show 0 ≤ K^2*a by omega]
  have e := m.rate
  have t : 2*b ≤ s := by linarith [show 0 ≤ K^2*a by omega]
  refine ⟨?_,t⟩
  have g : (2:ℝ)*K^2*a ≤ s := by exact_mod_cast w
  have f := pow_le_pow_left₀ c.xp.le c.high 2
  have a0 := mul_le_mul_of_nonneg_right f (Nat.cast_nonneg (α := ℝ) a)
  have r0 := c.ratio.1
  have q : (a:ℝ) ≤ r := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos c.xp)).mp
    linarith
  exact_mod_cast q

lemma Central.reserve (c : Central x K A t l N r s) (a : ℕ) :
    64*(K:ℝ)^3*l^2*a/s ≤ (a:ℝ)*(4*l)/budgetUnit l A := by
  have kp := c.kp
  have ap := c.factor
  have lp := c.largeL
  have sp := c.sp
  have n : (4294967296:ℝ)*K^3*A*l^3 ≤ 64*s := by
    exact_mod_cast (c.scale ▸ c.big : 4294967296 * K^3 * A * l^3 ≤ 64*s)
  have h := mul_le_mul_of_nonneg_right n (Nat.cast_nonneg (α := ℝ) a)
  unfold budgetUnit
  field_simp
  linarith [show (0:ℝ) ≤ a*s by positivity]

end Slope
