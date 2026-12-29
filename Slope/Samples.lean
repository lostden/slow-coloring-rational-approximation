module
public import Slope.Matched
public import Slope.Arithmetic

/-! Selecting a multiple of q² in the central range of the exponential bound. -/
@[expose] public section
namespace Slope

open Finset
variable {r s a b n m k j i t l u v z p q Q h A K L M N : ℕ} {x y w d : ℝ}

lemma Ratio.boundsAt (f : Ratio K p q) (u : K*q ≤ j) :
    0 < j ∧ K ≤ j ∧ q ≤ j ∧ p ≤ j := by
  have l := (Nat.le_mul_of_pos_right K f.qp).trans u
  exact ⟨f.kp.trans l,l,(Nat.le_mul_of_pos_left q f.kp).trans u,f.hi.trans u⟩

lemma sample (f : Ratio K p q) (e : K*q ≤ j) :
    ∃ m, j ≤ m ∧ q^2*m ≤ level j ∧ level j ≤ 16*K*(p^2*q*m) ∧
      K*(p^2*q*m) ≤ level j := by
  let z := 2*K*(p^2*q)
  have kp := f.kp
  have qp := f.qp
  have pp := f.pp
  have z0 : 0 < z := by unfold z; positivity
  obtain ⟨jp,_,_,ph⟩ := f.boundsAt e
  have z1 : z*j ≤ level j := by
    have b := lower_side j
    have a := Nat.mul_le_mul (e.trans b.le) (Nat.pow_le_pow_left (ph.trans b.le) 2)
    have h := Nat.mul_le_mul_right (2*j) a
    unfold z level
    rw [← big_C]
    linarith [show 0 ≤ j * side j ^ 3 by omega]
  let m := level j/z+1
  have a := Nat.div_add_mod (level j) z
  have b := Nat.mod_lt (level j) z0
  have h : j ≤ m := le_trans ((Nat.le_div_iff_mul_le z0).mpr (by rw [mul_comm]; exact z1))
    (Nat.le_succ _)
  have lo : level j ≤ z*m := by unfold m; rw [Nat.mul_add,mul_one]; omega
  have hi : z*m ≤ 2*level j := by
    have u := Nat.le_mul_of_pos_right z jp
    unfold m
    rw [Nat.mul_add,mul_one]
    omega
  have g : K*(p^2*q*m) ≤ level j := by unfold z at hi; linarith
  have q0 : q^2*m ≤ K*(p^2*q*m) := by
    have s : q ≤ p^2 := by simpa only [sq] using f.lo.trans (Nat.le_mul_of_pos_left p pp)
    have w := Nat.mul_le_mul_right (q*m) s
    linarith [Nat.le_mul_of_pos_left (p^2*q*m) kp]
  exact ⟨m,h,q0.trans g,by unfold z at lo; linarith [show 0 ≤ level j by omega],g⟩

lemma ratio_near (o : 1 ≤ x) (v : x+1 ≤ K) (qp : 0 < q) (h : K*q ≤ j)
    (a : |x-(p:ℝ)/q| * side (40*j) ≤ 1) : Ratio K p q := by
  have kp : 2 ≤ K := by exact_mod_cast (show (2:ℝ) ≤ K by linarith)
  have b := (Nat.le_mul_of_pos_left q (by omega : 0 < K)).trans h
  have qa : (0:ℝ) < q := by exact_mod_cast qp
  have l : (q:ℝ) < side (40*j) := by exact_mod_cast
    (show q < side (40*j) by have := lower_side (40*j); omega)
  have z : |x-(p:ℝ)/q| * q < 1 := by
    by_cases u : x=(p:ℝ)/q
    · simp [u]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left l (abs_pos.mpr (sub_ne_zero.mpr u))) a
  rw [← abs_of_pos qa,← abs_mul,sub_mul,abs_of_pos qa,div_mul_cancel₀ _ qa.ne',abs_lt] at z
  have t := mul_le_mul_of_nonneg_right o qa.le
  have r := mul_le_mul_of_nonneg_right v qa.le
  have lo : q < p+1 := by exact_mod_cast (show (q:ℝ) < p+1 by linarith)
  have hi : p < K*q+1 := by exact_mod_cast (show (p:ℝ) < K*(q:ℝ)+1 by linarith)
  exact ⟨qp,by omega,by omega⟩

lemma power_room (h : 0 < j) (a : K ≤ j) : 4*K*level j ≤ side (40*j) := by
  have e := Nat.mul_le_mul (Nat.mul_le_mul_left 4 (a.trans (lower_side j).le)) (level_upper j)
  have b : 40*j ≥ 2+j+(30+4*j) := by omega
  apply e.trans
  apply le_trans _ (side_mono b)
  rw [side_add,side_add]
  rfl

end Slope
