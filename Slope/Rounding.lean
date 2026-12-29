module
public import Slope.Samples

/-! Moving from a rational point to the prescribed integer rounding costs at most two points. -/
@[expose] public section
namespace Slope

open Finset
variable {r s a b n m k j i t l u v z p q Q h A K L M N : ℕ} {x y w d : ℝ}

lemma Reach.extend (g : Reach r s k) (v : s ≤ n) : Reach r n k := by
  induction g generalizing n with
  | zero => exact .zero _ _
  | mark p q u w _ _ left right =>
    exact .mark p q u (w.trans v) (left v) (right (Nat.sub_le_sub_right v _))

lemma gap_monotone (a : r ≤ s) (b : t ≤ s) (c : s ≤ t+1) :
    target r s - excess r s ≤ target r t - excess r t + 2 := by
  have f : (excess r t:ℝ) ≤ excess r s := by exact_mod_cast reach.mp ((top r t).extend b)
  have v : (s:ℝ) ≤ t+1 := by exact_mod_cast c
  have g : 2*(r:ℝ) ≤ target r s := by
    have h := mul_le_mul_of_nonneg_left (by exact_mod_cast a : (r:ℝ) ≤ s)
      (Nat.cast_nonneg (α := ℝ) r)
    nlinarith [target_sq r s,target_nn r s]
  by_cases z : target r s ≤ target r t + 2
  · linarith
  have u := mul_le_mul_of_nonneg_left v (Nat.cast_nonneg r)
  have w := mul_lt_mul_of_pos_right (lt_of_not_ge z)
    (by linarith [target_nn r t] : 0 < target r s+target r t)
  linarith [target_sq r t,target_sq r s,target_nn r t]

lemma rounding_interval (o : 1 ≤ x) (v : x ≤ K) (f : Ratio K p q) (e : K*q ≤ j)
    (u : q^2*m ≤ level j) (a : |x-(p:ℝ)/q| * side (40*j) ≤ 1) :
    secondPart x (q^2*m) ≤ p^2*m ∧ p^2*m ≤ secondPart x (q^2*m)+1 := by
  have qp := f.qp
  have kp := f.kp
  obtain ⟨jp,kh,_⟩ := f.boundsAt e
  have nr : 4*(K:ℝ)*((q^2*m:ℕ):ℝ) ≤ side (40*j) :=
    by exact_mod_cast (Nat.mul_le_mul_left (4*K) u).trans (power_room jp kh)
  have d : x+(p:ℝ)/q ≤ 2*K := by have h := f.bounds.2; unfold slope at h; linarith
  have a1 := mul_le_mul_of_nonneg_right d (Nat.cast_nonneg (α := ℝ) (q^2*m))
  have t : |x^2*((q^2*m:ℕ):ℝ)-((p^2*m:ℕ):ℝ)| ≤ 1/2 := by
    rw [show x^2*((q^2*m:ℕ):ℝ)-((p^2*m:ℕ):ℝ) =
        (x-(p:ℝ)/q)*((x+(p:ℝ)/q)*((q^2*m:ℕ):ℝ)) by push_cast; field_simp; ring,abs_mul,
        abs_of_nonneg (show 0 ≤ (x+(p:ℝ)/q)*((q^2*m:ℕ):ℝ) by
          have : 0 < x := by linarith
          positivity)]
    have h : 2*((x+(p:ℝ)/q)*((q^2*m:ℕ):ℝ)) ≤ side (40*j) := by linarith
    linarith [mul_le_mul_of_nonneg_left h (abs_nonneg (x-(p:ℝ)/q))]
  obtain ⟨l,h⟩ := abs_le.mp t
  have y : (secondPart x (q^2*m):ℝ) ≤ x^2*((q^2*m:ℕ):ℝ) := Nat.floor_le (by positivity)
  have z : x^2*((q^2*m:ℕ):ℝ) < secondPart x (q^2*m)+(1:ℝ) := Nat.lt_floor_add_one _
  have u1 : secondPart x (q^2*m) < (p^2*m)+1 :=
    by exact_mod_cast (show (secondPart x (q^2*m):ℝ) < ((p^2*m:ℕ):ℝ)+1 by linarith)
  have u2 : p^2*m < secondPart x (q^2*m)+2 :=
    by exact_mod_cast (show ((p^2*m:ℕ):ℝ) < secondPart x (q^2*m)+(2:ℝ) by linarith)
  omega

end Slope
