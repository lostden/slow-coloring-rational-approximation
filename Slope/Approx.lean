module
public import Slope.Tier

/-! Approximating each target slope using two residues in the same interval. -/
@[expose] public section
namespace Slope
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

variable {M Q p q : ℕ}

def Approx (M z Q q p : ℕ) : Prop :=
  0 < q ∧ q ≤ Q ∧ Q*(q*z) ≤ Q*(M*p)+M ∧ Q*(M*p) ≤ Q*(q*z)+M

lemma pieces (t M z Q : ℕ) :
    Q*(t*z) = M*(Q*(t*z/M)) + Q*(t*z % M) := by
  have e := congrArg (fun x : ℕ => Q*x) (Nat.div_add_mod (t*z) M)
  linarith

lemma bins {i j : ℕ} (a : 0 < M) (h : i < j) (hj : j ≤ Q)
    (w : Q*(i*z%M)/M = Q*(j*z%M)/M) :
    ∃ q p, Approx M z Q q p ∧ q = j-i := by
  have u : i*z/M ≤ j*z/M := Nat.div_le_div_right (Nat.mul_le_mul_right z h.le)
  let q := j-i
  let p := j*z/M - i*z/M
  have x : Q*(i*z%M) ≤ Q*(j*z%M)+M := by
    have g := Nat.div_add_mod (Q*(i*z%M)) M
    rw [w] at g
    have t := Nat.mod_lt (Q*(i*z%M)) a
    have := Nat.div_add_mod (Q*(j*z%M)) M
    omega
  have y : Q*(j*z%M) ≤ Q*(i*z%M)+M := by
    have g := Nat.div_add_mod (Q*(i*z%M)) M
    rw [w] at g
    have t := Nat.mod_lt (Q*(j*z%M)) a
    have := Nat.div_add_mod (Q*(j*z%M)) M
    omega
  have a1 : q + i = j := Nat.sub_add_cancel h.le
  have a2 : p + i*z/M = j*z/M := Nat.sub_add_cancel u
  have b1 : Q*((q+i)*z) = Q*(j*z) := by rw [a1]
  have b2 : M*(Q*(p+i*z/M)) = M*(Q*(j*z/M)) := by rw [a2]
  have a3 := pieces i M z Q
  have a4 := pieces j M z Q
  refine ⟨q,p,⟨by omega,by omega,?_,?_⟩,rfl⟩ <;> linarith

lemma approx_exists (a : 0 < M) (d : 0 < Q) (z : ℕ) : ∃ q p, Approx M z Q q p := by
  let f := fun t : ℕ => Q*(t*z%M)/M
  have e : ∀ t ∈ range (Q+1), f t ∈ range Q := by
    intro t _
    rw [mem_range]
    unfold f
    exact (Nat.div_lt_iff_lt_mul a).mpr (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ a) d)
  obtain ⟨i,u,j,v,h,w⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by rw [card_range,card_range]; omega : (range Q).card < (range (Q+1)).card) e
  rw [mem_range] at u v
  rcases lt_or_gt_of_ne h with l|l
  · obtain ⟨q,p,r,_⟩ := bins (z := z) a l (by omega) w
    exact ⟨q,p,r⟩
  · obtain ⟨q,p,r,_⟩ := bins (z := z) a l (by omega) w.symm
    exact ⟨q,p,r⟩

end Slope
