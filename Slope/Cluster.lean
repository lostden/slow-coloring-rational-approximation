module
public import Slope.Den

/-! Close indices share a rational center. Other exceptional indices are separated. -/
@[expose] public section
namespace Slope
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

variable {M Q q p : ℕ}

lemma Approx.scale (a : Approx M i Q q p) (h : p*v = t*q) (u : 0 < v) (w : v ≤ q) :
    Approx M i Q v t := by
  obtain ⟨d,e,f,g⟩ := a
  have h' := congrArg (fun z => Q*M*z) h
  have l := Nat.mul_le_mul_left M w
  refine ⟨u,by omega,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ d
    linarith [Nat.mul_le_mul_right v f]
  · apply Nat.le_of_mul_le_mul_left _ d
    linarith [Nat.mul_le_mul_right v g]

lemma separation_aux (m : 0 < M) (w : 0 < Q) (a : q*Q ≤ M) (b : v*Q ≤ M)
    (l : 4*M ≤ Q^2) (d : Q*M ≤ Q*q*v*z + M*(q+v)) : Q ≤ 2*z*q := by
  have x := Nat.mul_le_mul_left Q d
  have y := Nat.mul_le_mul_left M (Nat.add_le_add a b)
  have e := Nat.mul_le_mul_left (Q*q*z) b
  have h := Nat.mul_le_mul_right M l
  apply Nat.le_of_mul_le_mul_left _ m
  apply Nat.le_of_mul_le_mul_left _ w
  linarith

lemma separate (m : 0 < M) (w : 0 < Q) (l : 4*M ≤ Q^2)
    (hi : Approx M i Q q p) (hj : Approx M j Q v t)
    (a : q*Q ≤ M) (b : v*Q ≤ M) (u : i ≤ j) (ne : p*v ≠ t*q) :
    Q ≤ 2*(j-i)*q := by
  obtain ⟨_,_,f,g⟩ := hi
  obtain ⟨_,_,r,s⟩ := hj
  apply separation_aux m w a b l
  have h : j = (j-i)+i := (Nat.sub_add_cancel u).symm
  have k := congrArg (fun x => Q*q*v*x) h
  rcases lt_or_gt_of_ne ne with e|e
  · have d := Nat.mul_le_mul_left (Q*M) (show p*v+1 ≤ t*q by omega)
    linarith [Nat.mul_le_mul_left v f,Nat.mul_le_mul_left q s]
  · have d := Nat.mul_le_mul_left (Q*M) (show t*q+1 ≤ p*v by omega)
    linarith [Nat.mul_le_mul_left q r,Nat.mul_le_mul_left v g,
      show 0 ≤ Q*q*v*(j-i) by omega]

lemma closest (m : 0 < M) (w : 0 < Q) (i : ℕ) :
    ∃ q p, Approx M i Q q p ∧ ∀ u v, Approx M i Q u v → q ≤ u := by
  classical
  let h := approx_exists m w i
  obtain ⟨p,a⟩ := Nat.find_spec h
  exact ⟨Nat.find h,p,a,fun u v b => Nat.find_min' h ⟨v,b⟩⟩

lemma cluster (w : 2*l ≤ Q) (e : 8 ≤ l) (t : Q < den l i) :
    ∃ q, 0 < q ∧ q*Q ≤ l^2 ∧ l^2 ≤ 2*i*q ∧
      ∀ j ≥ i, Q < den l j → Q*q*(j-i) ≤ 2*l^2 ∨ Q ≤ 2*(j-i)*q := by
  have m : 0 < l^2 := pow_pos (by omega) _
  have d : 0 < Q := by omega
  have h := den_active d t
  obtain ⟨q,p,a,s⟩ := closest m d (i-3)
  have r := hard_small t a
  have pos : 0 < p := by
    by_contra b
    have n : p = 0 := by omega
    have z := a.2.2.1
    rw [n,mul_zero,mul_zero,zero_add] at z
    have g := Nat.mul_le_mul_left Q (show i-3 ≤ q*(i-3) from Nat.le_mul_of_pos_left _ a.1)
    have j := Nat.mul_le_mul w (show l-3 ≤ i-3 by omega)
    have k := congrArg (fun x => 2*l*x) (show l-3+3=l by omega)
    nlinarith
  refine ⟨q,a.1,r.le,?_,?_⟩
  · have b := Nat.mul_le_mul_left Q (Nat.le_mul_of_pos_right (l^2) pos)
    have c := a.2.2.2
    have g := Nat.mul_le_mul_left (Q*q) (show i-3 ≤ i by omega)
    have y := Nat.mul_le_mul_left (l^2) (show 2 ≤ Q by omega)
    apply Nat.le_of_mul_le_mul_left _ d
    linarith
  intro j u b
  obtain ⟨v,z,g⟩ := approx_exists m d (j-3)
  have x := hard_small b g
  have y : j-3-(i-3) = j-i := by omega
  by_cases c : p*v = z*q
  · left
    have l : q ≤ v := by
      by_contra no
      have := s v z (a.scale c g.1 (by omega))
      omega
    have ss := g.scale c.symm a.1 l
    have k := congrArg (fun x => Q*q*x) (show j-3 = j-i+(i-3) by omega)
    linarith [ss.2.2.1,a.2.2.2]
  · right
    rw [← y]
    exact separate m d (by nlinarith) a g r.le x.le (by omega) c

end Slope
