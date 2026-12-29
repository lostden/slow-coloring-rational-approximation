module
public import Slope.Triangles
public import Slope.Payments

/-! A bound for the next scale via induction on the sum of part sizes. -/
@[expose] public section
namespace Slope

open Finset
variable {r s a b n m k j i t l u v z p q Q h A K L M N : ℕ} {x y w d : ℝ}

lemma Layer.outside (c : Layer x K A t l N) (g : N ≤ 64*s)
    (w : 1 ≤ |offset x r s| * t) : base x r s ≤ excess r s := by
  have xp := c.xp
  have lp := c.largeL
  have ap := c.factor
  have kp := c.kp
  have tp := c.large
  have sp : 0 < s := by have := c.np; omega
  by_cases z : 4*s ≤ r
  · exact (negative_base c.one sp z).trans (by positivity)
  have d : 128*x^2*(t:ℝ)^4 ≤ s := by
    rw [c.scale] at g
    have f := Nat.mul_le_mul_left (K^2*l^2) (show 0 < K*A*l by positivity)
    have v : 128*K^2*l^2 ≤ s := by linarith [show 0 ≤ K^2*l^2 by omega]
    have m : (128:ℝ)*K^2*l^2 ≤ s := by exact_mod_cast v
    rw [c.length,Nat.cast_pow] at m
    linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ xp.le c.high 2)
      (show 0 ≤ (t:ℝ)^4 by positivity)]
  have b (u : ℕ) (h : u ≤ 4*s) : 4*x*(t:ℝ)^2*Slope.scale u ≤ s := by
    have e : (u:ℝ) ≤ 4*s := by exact_mod_cast h
    have l : (4*x*(t:ℝ)^2*Slope.scale u)^2 ≤ (s:ℝ)^2 := by
      rw [mul_pow,scale_sq]
      linarith [mul_le_mul_of_nonneg_right d (Nat.cast_nonneg s),
        mul_le_mul_of_nonneg_left e (show 0 ≤ x^2*(t:ℝ)^4 by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) s]
  have k := pow_le_pow_left₀ (by norm_num) w 2
  rw [mul_pow, sq_abs] at k
  have y : 2*(Slope.scale r+Slope.scale s) ≤ s*(offset x r s)^2/x := by
    apply (mul_le_mul_iff_right₀ (show 0 < x*(t:ℝ)^2 by positivity)).mp
    rw [show x*(t:ℝ)^2*(s*(offset x r s)^2/x) =
      s*(offset x r s)^2*(t:ℝ)^2 by field_simp]
    linarith [b r (by omega),b s (by omega),mul_le_mul_of_nonneg_left k (Nat.cast_nonneg s)]
  linarith [safety xp r sp,wu r s]

def Covered (x : ℝ) (N : ℕ) (D : ℝ) : Prop :=
  ∀ r s : ℕ, 0 < s → s ≤ N → base x r s ≤ excess r s + D

lemma Layer.local_bound (c : Layer x K A t l N) (dp : 0 ≤ d)
    (prior : ∀ r s : ℕ, 0 < s → 64*s ≤ N → base x r s ≤ excess r s + d)
    (p : 0 < s) (v : s ≤ N) (e : 0 ≤ point x l r s)
    (f : Least l A (activeSet x K t l) (point x l r s) i) :
    credit x K A t l i r s ≤ excess r s + (d+charge N l) := by
  generalize size : r+s=n
  induction n using Nat.strong_induction_on generalizing r s i with
  | h n ih =>
    have u := c.error v p e f
    by_cases a : 64*s ≤ N
    · linarith [prior r s p a]
    by_cases z : 1 ≤ |offset x r s| * t
    · linarith [c.outside (by omega) z]
    have h : Central x K A t l N r s := ⟨c,v,by omega,le_of_not_ge z⟩
    obtain ⟨a,b,m⟩ := h.canMark f
    obtain ⟨ha,hb⟩ := h.legal m
    obtain ⟨l,k,g,w⟩ := h.left f m
    obtain ⟨l',k',g',w'⟩ := h.right f m
    have pa := m.pa
    have pb := m.pb
    have r1 := ih (r-a+s) (by omega) p v l g rfl
    have r2 := ih (r+(s-b)) (by omega) (by omega : 0 < s-b) (by omega) l' g' rfl
    rw [← sub_le_iff_le_add]
    apply move pa ha pb (by omega) <;> linarith

theorem Layer.raise (c : Layer x K A t l N) (dp : 0 ≤ d)
    (prior : ∀ r s : ℕ, 0 < s → 64*s ≤ N → base x r s ≤ excess r s + d) :
    Covered x N (d+18*charge N l) := by
  intro r s p v
  have u : 0 ≤ charge N l := by unfold charge; positivity
  by_cases a : 64*s ≤ N
  · linarith [prior r s p a]
  by_cases z : 1 ≤ |offset x r s| * t
  · linarith [c.outside (by omega) z]
  have h : Central x K A t l N r s := ⟨c,v,by omega,le_of_not_ge z⟩
  obtain ⟨i,g⟩ := c.bank.closest h.pp
  linarith [h.lower i,c.local_bound dp prior p v h.pp g]

end Slope
