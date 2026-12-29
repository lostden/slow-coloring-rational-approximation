module
public import Slope.Axes

/-! The weighted sum of the two inequalities cancels the transfers. -/
@[expose] public section
namespace Slope

open Finset
variable {r s a b n m k j i t l u v z p q Q h A K L M N : ℕ} {x y w d : ℝ}

lemma horiz_sub (p q : ℕ) (ha : a ≤ r) :
    horiz p q r - slope p q * ((p*a:ℕ):ℝ) = horiz p q (r-a) := by
  unfold horiz
  rw [Nat.cast_sub ha,Nat.cast_mul]
  ring

lemma vert_sub (q : ℕ) (hb : b ≤ s) :
    vert q s - ((q*b:ℕ):ℝ) = vert q (s-b) := by
  unfold vert
  rw [Nat.cast_sub hb,Nat.cast_mul]
  ring

lemma tilt_left (ha : a ≤ r)
    (e : excess r s ≤ excess (r-a) s + b) (p : ℕ) (qp : 0 < q) :
    tilt p q (r-a) s + slope p q * (((p*a:ℕ):ℝ)-((q*b:ℕ):ℝ)) ≤ tilt p q r s := by
  have h : (excess r s:ℝ) ≤ (excess (r-a) s:ℝ)+b := by exact_mod_cast e
  have g := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) p)
  unfold tilt
  rw [← horiz_sub _ _ ha,mul_sub,show slope p q*((q*b:ℕ):ℝ)=(p:ℝ)*b by
    unfold slope; rw [Nat.cast_mul]; field_simp]
  linarith

lemma tilt_right (hb : b ≤ s)
    (e : excess r s ≤ excess r (s-b) + a) (p q : ℕ) :
    tilt p q r (s-b) - (((p*a:ℕ):ℝ)-((q*b:ℕ):ℝ)) ≤ tilt p q r s := by
  have h : (excess r s:ℝ) ≤ (excess r (s-b):ℝ)+a := by exact_mod_cast e
  have g := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) p)
  unfold tilt
  rw [← vert_sub _ hb,Nat.cast_mul p a]
  linarith

theorem tilt_wall (jp : 0 < j) (f : Ratio K p q)
    (u : K*horiz p q r ≤ level j) (v : K*vert q s ≤ level j)
    (t : |horiz p q r-vert q s| ≤ tube j) :
    wall j (horiz p q r) (vert q s) ≤ tilt p q r s := by
  generalize eq : r+s = n
  induction n using Nat.strong_induction_on generalizing r s with
  | h n ih =>
    by_cases z : excess r s = 0
    · simpa [tilt,z] using wall_base (horiz_nn _ _ _) (vert_nn _ _) t
    obtain ⟨a,pa,ha,b,pb,hb,l,w⟩ := best (r := r) (s := s) (by omega)
    have ca : K*horiz p q (r-a) ≤ level j := by
      rw [← horiz_sub _ _ ha]
      have := slope_nn p q
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)).trans u
    have cb : K*vert q (s-b) ≤ level j := by
      rw [← vert_sub _ hb]
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)).trans v
    have a' := tilt_left ha l p f.qp
    have b' := tilt_right hb w p q
    have outside := f.exit (Nat.cast_nonneg (α := ℝ) (spread j))
      (tilt_nn f.qp _ _ _) (tilt_nn f.qp _ _ _) a' b'
    have kp : (1:ℝ) ≤ K := by exact_mod_cast f.kp
    have low := wall_low jp ((le_mul_of_one_le_left (horiz_nn ..) kp).trans u)
      ((le_mul_of_one_le_left (vert_nn ..) kp).trans v) t
    by_cases c : |horiz p q (r-a)-vert q s| ≤ tube j
    · by_cases d : |horiz p q r-vert q (s-b)| ≤ tube j
      · have e := ih (r-a+s) (by omega) ca v c rfl
        have g := ih (r+(s-b)) (by omega) u cb d rfl
        have h := wall_reply f.bounds.1 (le_refl (1:ℝ)) t (p*a) (q*b)
        rw [horiz_sub p q ha,one_mul,vert_sub q hb,one_mul] at h
        rcases h with h|h <;> linarith
      exact low.trans (outside (.inr (tilt_outside f.qp jp u cb (le_of_not_ge d))))
    exact low.trans (outside (.inl (tilt_outside f.qp jp ca v (le_of_not_ge c))))

end Slope
