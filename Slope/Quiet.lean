module
public import Slope.Upper

/-! A fixed irrational cannot be near a small fraction on every sufficiently large scale. -/
@[expose] public section
namespace Slope

open Finset
variable {r s a b n m k j i t l u v z p q Q h A K L M N : ℕ} {x y w d : ℝ}

lemma dominates_cube (u : 10 ≤ b) : b^3 ≤ side b := by
  induction b,u using Nat.le_induction with
  | base => decide
  | succ b u ih =>
    rw [next_side]
    have g := Nat.mul_le_mul_right (b^2) u
    nlinarith [Nat.mul_le_mul_left b u]

lemma distance_integer {p q p' q' : ℕ} (a : 0 < q) (b : 0 < q')
    (d : |(p:ℝ)/q-(p':ℝ)/q'| * (q*q':ℝ) < 1) :
    (p:ℝ)/q = (p':ℝ)/q' := by
  rw [← abs_of_nonneg (show (0:ℝ) ≤ q*q' by positivity),← abs_mul,
    show ((p:ℝ)/q-(p':ℝ)/q')*(q*q':ℝ) = p*(q':ℝ)-p'*(q:ℝ) by field_simp] at d
  obtain ⟨l,u⟩ := abs_lt.mp d
  have f : p*q' < p'*q+1 := by exact_mod_cast (show (p:ℝ)*q' < p'*(q:ℝ)+1 by linarith)
  have g : p'*q < p*q'+1 := by exact_mod_cast (show (p':ℝ)*q < p*(q':ℝ)+1 by linarith)
  field_simp
  rw [mul_comm (q:ℝ)]
  exact_mod_cast (show p*q'=p'*q by omega)

def NearFrac (x : ℝ) (K b p q : ℕ) : Prop :=
  0 < q ∧ q ≤ 6*b ∧ |x-(p:ℝ)/q| * side b ≤ 32*K

lemma stable_fraction {p' q' : ℕ} (v : 8192*K+10 ≤ b)
    (f : NearFrac x K b p q) (g : NearFrac x K (b+1) p' q') :
    (p:ℝ)/q = (p':ℝ)/q' := by
  obtain ⟨qp,h,w⟩ := f
  obtain ⟨qp',h',w'⟩ := g
  apply distance_integer qp qp'
  have hl : 64*K*(q*q') < side b := by
    have h1 := Nat.mul_le_mul h (show q' ≤ 12*b by omega)
    have h2 := Nat.mul_le_mul_left (64*K) h1
    have h3 := Nat.mul_lt_mul_of_pos_right (show 4608*K < b by omega)
      (show 0 < b^2 from pow_pos (by omega) _)
    linarith [dominates_cube (by omega : 10 ≤ b)]
  have t := abs_sub_le ((p:ℝ)/q) x ((p':ℝ)/q')
  rw [abs_sub_comm ((p:ℝ)/q) x] at t
  rw [next_side,Nat.cast_mul,Nat.cast_ofNat] at w'
  have z : |(p:ℝ)/q-(p':ℝ)/q'| * side b ≤ 64*K := by
    linarith [mul_le_mul_of_nonneg_right t (Nat.cast_nonneg (side b)),Nat.cast_nonneg (α := ℝ) K]
  have u : 64*(K:ℝ)*(q*q':ℝ) < side b := by exact_mod_cast hl
  apply (mul_lt_mul_iff_right₀ (show (0:ℝ) < side b by exact_mod_cast side_pos b)).mp
  linarith [mul_le_mul_of_nonneg_right z (show (0:ℝ) ≤ q*q' by positivity)]

lemma infinitely_far (o : 1 ≤ x) (w : Nonrat x) (K n : ℕ) :
    ∃ b ≥ n, ∀ p q, ¬NearFrac x K b p q := by
  by_contra! h
  let B := n+8192*K+10
  have nb : n ≤ B := by unfold B; omega
  have k : 8192*K+10 ≤ B := by unfold B; omega
  obtain ⟨p,q,f⟩ := h B nb
  have u (b) (l : B ≤ b) :
      ∃ a d, NearFrac x K b a d ∧ (a:ℝ)/d = (p:ℝ)/q := by
    induction b,l using Nat.le_induction with
    | base => exact ⟨p,q,f,rfl⟩
    | succ b e ih =>
      obtain ⟨a,d,g,r⟩ := ih
      obtain ⟨a',d',g'⟩ := h (b+1) (by omega)
      exact ⟨a',d',g',(stable_fraction (k.trans e) g g').symm.trans r⟩
  obtain ⟨b,v⟩ := fixed_denominator o w f.1 K
  obtain ⟨a,d,⟨_,_,m⟩,r⟩ := u (b+B) (by omega)
  rw [r] at m
  exact (v (b+B) (by omega) p).not_ge m


theorem troughs (o : 1 ≤ x) (f : x ≤ K) (w : Nonrat x) (m : ℕ) :
    ∃ n ≥ m, 0 < n ∧ rayGap x n ^ 3 ≤ ((upperC K * n:ℕ):ℝ) := by
  obtain ⟨b,h,g⟩ := infinitely_far o w K (m+8)
  let n := 4294967296*K*(side (3*b))^6
  have kp : 1 ≤ K := by exact_mod_cast o.trans f
  have e : side (3*b) ≤ n := by
    have t := side_pos (3*b)
    have a := Nat.mul_le_mul_left (side (3*b)) (show 0 < 4294967296*K*side (3*b)^5 by positivity)
    unfold n
    linarith
  have l := lower_side (3*b)
  have eq : sizeAt K 1 (3*b) = K^2*n := by unfold sizeAt multiplier n; ring
  refine ⟨n,by omega,by omega,?_⟩
  have u : secondPart x n ≤ sizeAt K 1 (3*b) := by rw [eq]; exact max_size o f n
  have z : sizeAt K 1 (3*b) ≤ 192*K^2*n := by rw [eq]; linarith [show 0 ≤ K^2*n by omega]
  have sp : ∀ i, b < i → i ≤ 3*b → Spaced x K 1 (side i) (2*i) := by
    intro i a c p q v y
    by_contra! t
    have u : (side b:ℝ) ≤ side i := by exact_mod_cast side_mono a.le
    exact g p q ⟨v,by omega,(mul_le_mul_of_nonneg_left u (abs_nonneg _)).trans y⟩
  simpa using local_upper o f (by omega : 0 < n) (by decide : 0 < 1)
    (by omega : 8 ≤ b) le_rfl u z sp

end Slope
