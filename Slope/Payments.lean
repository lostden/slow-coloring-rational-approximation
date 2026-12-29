module
public import Slope.Credit

/-! Both replies to the selected mark preserve the local estimate. -/
@[expose] public section
namespace Slope

open Finset
variable {r s a b n m k j i t l u v z p q Q h A K L M N : ℕ} {x y w d : ℝ}

lemma Layer.price (c : Layer x K A t l N)
    (u : (k:ℝ) ≤ 2*x*l^2) :
    (k:ℝ)*height x K A t l k ≤ (l:ℝ)^2 := by
  have xp := c.xp
  have lp := c.largeL
  have e : (k:ℝ) = x*l^2*(1+4*unit x l k) := by
    unfold unit
    field_simp
    ring
  have q : unit x l k ≤ 1 := by
    unfold unit
    field_simp
    linarith [show 0 ≤ x*l^2 by positivity]
  have z : 0 ≤ bonus l A (activeSet x K t l) k / (8*x^2*l^4) :=
    div_nonneg (c.bank.bounds k).1 (by positivity)
  have tri : (1+4*unit x l k) * (1-4*unit x l k+2*(unit x l k)^2) ≤ 1 := by
    linarith [mul_nonneg (sq_nonneg (unit x l k)) (show 0 ≤ 14-8*unit x l k by linarith)]
  let w := 1-4*unit x l k+2*(unit x l k)^2
  have h : height x K A t l k ≤ w/x :=
    div_le_div_of_nonneg_right (sub_le_self _ z) xp.le
  apply le_trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  calc
    _ = (l:ℝ)^2*((1+4*unit x l k)*w) := by
      rw [e]
      field_simp
    _ ≤ (l:ℝ)^2 := by simpa using mul_le_mul_of_nonneg_left tri (sq_nonneg (l:ℝ))

lemma Mark.costA (m : Mark K l i a b) (u : k ≤ i+1) (lp : 0 < l) :
    ((k:ℝ)-8)/l^2*a ≤ b := by
  have t : (k:ℝ) ≤ i+1 := by exact_mod_cast u
  have v : (i:ℝ)*a ≤ (l:ℝ)^2*b+4*a := by exact_mod_cast m.left
  field_simp
  linarith [mul_le_mul_of_nonneg_right t (Nat.cast_nonneg a), Nat.cast_nonneg (α := ℝ) a]

lemma Mark.costB (m : Mark K l i a b) (c : Layer x K A t l N)
    (u : i ≤ k+1) (g : (k:ℝ) ≤ 2*x*l^2) :
    height x K A t l k * b ≤ (a:ℝ) := by
  have e : (l:ℝ)^2*b ≤ k*(a:ℝ) := by
    have v := Nat.mul_le_mul_right a u
    have t := m.right
    exact_mod_cast (show l^2*b ≤ k*a by linarith)
  rcases le_total (height x K A t l k) 0 with z|z
  · exact (mul_nonpos_of_nonpos_of_nonneg z (by positivity)).trans (by positivity)
  have lp := c.largeL
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < (l:ℝ)^2 by positivity)).mp
  linarith [mul_le_mul_of_nonneg_left e z,
    mul_le_mul_of_nonneg_right (c.price g) (Nat.cast_nonneg a)]

lemma Central.left (c : Central x K A t l N r s)
    (g : Least l A (activeSet x K t l) (point x l r s) i) (m : Mark K l i a b) :
    0 ≤ point x l (r-a) s ∧ ∃ k, Least l A (activeSet x K t l) (point x l (r-a) s) k ∧
      credit x K A t l i r s ≤ credit x K A t l k (r-a) s + b := by
  obtain ⟨p,k,f,_,z⟩ := c.nextCell g (c.goLeft m)
  refine ⟨p,k,f,(c.compare c.sp g k).trans ?_⟩
  have u := m.costA z (by have := c.largeL; omega)
  unfold credit
  rw [Nat.cast_sub (c.legal m).1]
  linarith

lemma Central.right (c : Central x K A t l N r s)
    (g : Least l A (activeSet x K t l) (point x l r s) i) (m : Mark K l i a b) :
    0 ≤ point x l r (s-b) ∧ ∃ k, Least l A (activeSet x K t l) (point x l r (s-b)) k ∧
      credit x K A t l i r s ≤ credit x K A t l k r (s-b) + a := by
  obtain ⟨p,k,f,z,h⟩ := c.nextCell g (c.goRight m)
  refine ⟨p,k,f,(c.compare c.sp g k).trans ?_⟩
  have b := (c.legal m).2
  have y : (k:ℝ) ≤ i+1 := by exact_mod_cast h
  have u := m.costB c.toLayer z (y.trans (c.index g).2.2)
  unfold credit
  rw [Nat.cast_sub (by omega)]
  linarith

end Slope
