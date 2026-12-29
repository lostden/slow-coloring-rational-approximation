module
public import Slope.Marks

/-! Bounds for a horizontal or vertical change in the coordinate. -/
@[expose] public section
namespace Slope

open Finset
variable {r s a b n m k j i t l u v z p q Q h A K L M N : ℕ} {x y w d : ℝ}

lemma Central.goLeft (c : Central x K A t l N r s) (m : Mark K l i a b) :
    2*|point x l (r-a) s - point x l r s| ≤ (den l i:ℝ)*(4*l)/budgetUnit l A := by
  have xp := c.xp
  have sp := c.sp
  have ha := (c.legal m).1
  have eq : point x l (r-a) s - point x l r s = 4*x^3*l^2*a/s := by
    unfold point offset
    rw [Nat.cast_sub ha]
    ring
  rw [eq,abs_of_nonneg (by positivity),m.chosen]
  have k := pow_le_pow_left₀ xp.le c.high 3
  have u := mul_le_mul_of_nonneg_right k (show (0:ℝ) ≤ l^2*a/s by positivity)
  apply le_trans _ (c.reserve a)
  field_simp at u ⊢
  linarith [show 0 ≤ (K:ℝ)^3*l^2*a by positivity]

lemma Central.goRight (c : Central x K A t l N r s) (m : Mark K l i a b) :
    2*|point x l r (s-b) - point x l r s| ≤ (den l i:ℝ)*(4*l)/budgetUnit l A := by
  have xp := c.xp
  have sp := c.sp
  have hb := (c.legal m).2
  have sp' : (0:ℝ) < (s:ℝ)-b := sub_pos.mpr (by exact_mod_cast (show b < s by omega))
  have eq : point x l r s - point x l r (s-b) =
      4*x*l^2 * (x^2*r) * b / (s*((s:ℝ)-b)) := by
    unfold point offset
    rw [Nat.cast_sub (show b ≤ s by omega)]
    field_simp
    ring
  rw [abs_sub_comm,eq,abs_of_nonneg (by positivity),m.chosen]
  apply le_trans _ (c.reserve a)
  have z : (b:ℝ) ≤ 2*(K:ℝ)*a := by exact_mod_cast m.rate
  have v : 2*(b:ℝ) ≤ s := by exact_mod_cast hb
  have u := mul_le_mul (mul_le_mul c.high c.ratio.2.1 (by positivity) (by positivity))
    z (by positivity) (by positivity)
  have k : (K:ℝ)^2 ≤ (K:ℝ)^3 :=
    pow_le_pow_right₀ (by exact_mod_cast c.kp) (by decide)
  have p := mul_le_mul_of_nonneg_right k (show (0:ℝ) ≤ l^2*s*a by positivity)
  have q := mul_le_mul_of_nonneg_left v (show (0:ℝ) ≤ K^3*l^2*a by positivity)
  field_simp
  linarith [mul_le_mul_of_nonneg_left u (sq_nonneg (l:ℝ))]

lemma Central.nextCell (c : Central x K A t l N r s)
    (g : Least l A (activeSet x K t l) (point x l r s) i)
    (e : 2*|y-point x l r s| ≤ (den l i:ℝ)*(4*l)/budgetUnit l A) :
    0 ≤ y ∧ ∃ k, Least l A (activeSet x K t l) y k ∧ i ≤ k+1 ∧ k ≤ i+1 := by
  have el := c.largeL
  have al := c.factor
  have upper : (den l i:ℝ) ≤ (l:ℝ)^2 := by exact_mod_cast den_max (by omega : 0 < l) i
  have m : (den l i:ℝ)*(4*l)/budgetUnit l A ≤ (l:ℝ)^2 := by
    apply (div_le_iff₀ c.bank.pos).mpr
    unfold budgetUnit
    have z : (1:ℝ) ≤ (A:ℝ)*l := by
      exact_mod_cast (show 0 < A*l by positivity)
    linarith [mul_le_mul_of_nonneg_right z (show (0:ℝ) ≤ l^3 by positivity),
      mul_le_mul_of_nonneg_right upper (Nat.cast_nonneg l),show (0:ℝ) ≤ l^3 by positivity]
  have v : 0 ≤ y := by
    linarith [c.middle.1, neg_le_abs (y-point x l r s),
      mul_le_mul_of_nonneg_right c.one (sq_nonneg (l:ℝ))]
  obtain ⟨k,f⟩ := c.bank.closest v
  have b := (c.index g).1
  exact ⟨v,k,f,Least.transfer c.bank b g f e⟩

end Slope
