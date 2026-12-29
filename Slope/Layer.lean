module
public import Slope.Cells

/-! Only the rational approximations in a shrinking neighborhood of the fixed slope are needed. -/
@[expose] public section
namespace Slope

open Finset
variable {r s a b n m k j i t l u v z p q Q h A K L M N : ℕ} {x y w d : ℝ}

def Spaced (x : ℝ) (K A t h : ℕ) : Prop :=
  ∀ p q : ℕ, 0 < q → |x-(p:ℝ)/q| * t ≤ 32*K → h ≤ q*A

noncomputable def activeSet (x : ℝ) (K t l : ℕ) :=
  (Icc 0 (2*K*l^2) : Finset ℕ).filter (fun i : ℕ => |(i:ℝ) - x*l^2| * t ≤ 8*x*l^2)

structure Layer (x : ℝ) (K A t l N : ℕ) : Prop where
  one : 1 ≤ x
  high : x ≤ K
  large : 256 ≤ t
  factor : 1 ≤ A
  length : l = t^2
  scale : N = 4294967296 * K^3 * A * l^3
  spaced : ∃ h, l=2^h ∧ Spaced x K A t h

lemma Layer.kp (c : Layer x K A t l N) : 1 ≤ K := by
  exact_mod_cast c.one.trans c.high

lemma Layer.xp (c : Layer x K A t l N) : 0 < x :=
  lt_of_lt_of_le (by norm_num) c.one

lemma Layer.tl (c : Layer x K A t l N) : t ≤ l := by
  rw [c.length,sq]
  exact Nat.le_mul_of_pos_left _ (by have := c.large; omega)

lemma Layer.largeL (c : Layer x K A t l N) : 256 ≤ l := c.large.trans c.tl

lemma Layer.np (c : Layer x K A t l N) : 0 < N := by
  have := c.kp
  have := c.factor
  have := c.largeL
  rw [c.scale]
  positivity

lemma approx_dist (e : 8 ≤ l) (u : 2*l ≤ Q) (a : Approx (l^2) (i-3) Q q p) :
    |(i:ℝ) - (l:ℝ)^2 * ((p:ℝ)/q)| ≤ 2*l := by
  obtain ⟨qp,_,w,v⟩ := a
  have qp' : (0:ℝ) < q := by exact_mod_cast qp
  have u' : 2*(l:ℝ) ≤ Q := by exact_mod_cast u
  have lp : (8:ℝ) ≤ l := by exact_mod_cast e
  have q' : (1:ℝ) ≤ q := by exact_mod_cast qp
  have v' : (Q:ℝ)*(l^2*p:ℝ) ≤ Q*(q*(↑(i-3:ℕ):ℝ)) + (l:ℝ)^2 := by exact_mod_cast v
  have w' : (Q:ℝ)*(q*(↑(i-3:ℕ):ℝ)) ≤ Q*(l^2*p:ℝ) + (l:ℝ)^2 := by exact_mod_cast w
  have s : (↑(i-3:ℕ):ℝ) ≤ i := by exact_mod_cast Nat.sub_le _ _
  have b : (i:ℝ) ≤ (↑(i-3:ℕ):ℝ)+3 := by exact_mod_cast (show i ≤ (i-3)+3 by omega)
  have pq : (0:ℝ) < Q := by linarith
  have f : (l:ℝ)^2 ≤ Q*(q:ℝ)*l := by
    have x := mul_le_mul u' q' (by norm_num) pq.le
    nlinarith [mul_le_mul_of_nonneg_right x (Nat.cast_nonneg (α := ℝ) l)]
  have j := mul_le_mul_of_nonneg_left (show (3:ℝ) ≤ l by linarith) (mul_pos pq qp').le
  have m := mul_le_mul_of_nonneg_left s (mul_pos pq qp').le
  have n := mul_le_mul_of_nonneg_left b (mul_pos pq qp').le
  rw [abs_le]
  constructor <;> field_simp <;> apply (mul_le_mul_iff_right₀ pq).mp <;> linarith

lemma Layer.clear (c : Layer x K A t l N) (g : Spaced x K A t h)
    (u : i ∈ activeSet x K t l) : Clear l h A i := by
  intro Q q p w a
  apply g p q a.1
  have e := (mem_filter.mp u).2
  have f := approx_dist (by have := c.largeL; omega) w a
  have l0 : (0:ℝ) < l := by exact_mod_cast (show 0 < l by have := c.largeL; omega)
  have b : (t:ℝ) ≤ l := by exact_mod_cast c.tl
  have m := mul_le_mul_of_nonneg_left b l0.le
  have z := abs_sub_le (x*l^2) (i:ℝ) ((l:ℝ)^2*((p:ℝ)/q))
  rw [abs_sub_comm (x*l^2) (i:ℝ),mul_comm x,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg (l:ℝ))] at z
  rw [mul_comm ((l:ℝ)^2) x] at z
  have z' := mul_le_mul_of_nonneg_right z (Nat.cast_nonneg t)
  have k := mul_le_mul_of_nonneg_right f (Nat.cast_nonneg t)
  have u0 := mul_le_mul_of_nonneg_right c.one (sq_nonneg (l:ℝ))
  have u1 := mul_le_mul_of_nonneg_right c.high (sq_nonneg (l:ℝ))
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos l0)).mp
  linarith [sq_nonneg (l:ℝ)]

lemma Layer.bank (c : Layer x K A t l N) : Bank l A (activeSet x K t l) := by
  obtain ⟨h,e,g⟩ := c.spaced
  exact bank_of (by have := c.largeL; omega) e c.factor (fun _ u => c.clear g u)

end Slope
