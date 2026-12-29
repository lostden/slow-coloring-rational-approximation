module
public import Slope.Credit

/-! Wu's mark sizes and estimates for positions away from the chosen slope. -/
@[expose] public section
namespace Slope

open Finset
variable {r s a b n m k j i t l u v z p q Q h A K L M N : ℕ} {x y w d : ℝ}

lemma triangles (u : a*(a+1) ≤ 2*r) (v : b*(b+1) ≤ 2*s) :
    a*b ≤ excess r s := by
  induction a generalizing b r s with
  | zero => simp
  | succ a ih =>
    induction b generalizing r s with
    | zero => simp
    | succ b jh =>
      have ha : a+1 ≤ r := by nlinarith
      have hb : b+1 ≤ s := by nlinarith
      have ca : a*(a+1) ≤ 2*(r-(a+1)) := by
        have e := Nat.sub_add_cancel ha
        linarith
      have cb : b*(b+1) ≤ 2*(s-(b+1)) := by
        have e := Nat.sub_add_cancel hb
        linarith
      have e := ih ca v
      have f := jh u cb
      apply reach.mp
      apply Reach.mark (by omega : 0 < a+1) ha (by omega : 0 < b+1) hb
      · apply reach.mpr
        rw [Nat.add_mul,one_mul]
        omega
      · apply reach.mpr
        rw [Nat.mul_add,mul_one]
        omega

lemma approximate_triangle (r : ℕ) :
    ∃ a : ℕ, a*(a+1) ≤ 2*r ∧ (a:ℝ) ≤ scale r ∧ scale r ≤ a+2 := by
  let n := ⌊scale r⌋₊
  have lo : (n:ℝ) ≤ scale r := Nat.floor_le (scale_nn r)
  have hi : scale r < (n:ℝ)+1 := Nat.lt_floor_add_one _
  rcases n with _|a
  · exact ⟨0,by omega,by simpa using scale_nn r,by push_cast at *; linarith⟩
  have f := pow_le_pow_left₀ (by positivity) lo 2
  rw [scale_sq] at f
  have u : (a+1)^2 ≤ 2*r := by exact_mod_cast f
  push_cast at lo hi
  exact ⟨a,by nlinarith,by linarith,by linarith⟩

lemma wu (r s : ℕ) :
    target r s ≤ (excess r s:ℝ) + 2*(scale r + scale s) := by
  obtain ⟨a,u,f,g⟩ := approximate_triangle r
  obtain ⟨b,v,t,q⟩ := approximate_triangle s
  have z : (a:ℝ)*b ≤ excess r s := by exact_mod_cast triangles u v
  unfold target
  linarith [mul_le_mul_of_nonneg_right g (scale_nn s),
    mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α := ℝ) a)]

lemma tangent (p : 0 < x) (r s : ℕ) :
    x*target r s ≤ x^2*r+s := by
  have a := target_sq r s
  nlinarith [mul_le_mul_of_nonneg_left a.le (sq_nonneg x),
    sq_nonneg (x^2*r-s),show 0 ≤ x^2*r+(s:ℝ) by positivity]

lemma safety (p : 0 < x) (r : ℕ) (v : 0 < s) :
    base x r s + s*(offset x r s)^2/x ≤ target r s := by
  have h := sub_nonneg.mpr (tangent p r s)
  have q := mul_nonneg h (show 0 ≤ x^2*r+x*target r s from
    add_nonneg (by positivity) (mul_nonneg p.le (target_nn _ _)))
  have e := congrArg (fun z : ℝ => x^2*z) (target_sq r s)
  unfold base offset
  field_simp
  linarith

lemma trivial_base (a : 1 ≤ x) (r : ℕ) (p : 0 < s) :
    base x r s ≤ 3*s := by
  have xp : 0 < x := by linarith
  unfold base offset
  field_simp
  linarith [sq_nonneg (4*x^2*r-5*s),sq_nonneg (s:ℝ),mul_le_mul_of_nonneg_right a (sq_nonneg (s:ℝ))]

lemma negative_base (a : 1 ≤ x) (p : 0 < s) (g : 4*s ≤ r) :
    base x r s ≤ 0 := by
  have xp : 0 < x := by linarith
  have h : 4*(s:ℝ) ≤ r := by exact_mod_cast g
  have d := mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=2) a) (Nat.cast_nonneg (α := ℝ) r)
  have u : 0 ≤ x^2*r-4*s := by linarith
  unfold base offset
  field_simp
  linarith [mul_nonneg u (show 0 ≤ x^2*r by positivity), sq_nonneg (s:ℝ),
    show 0 ≤ x^2*r*s by positivity]

end Slope
