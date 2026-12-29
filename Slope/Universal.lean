module
public import Slope.Frame

/-! A cube-root lower bound on the deficit, uniform in both positive part sizes. -/
@[expose] public section
namespace Slope
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

variable {d e w f g : ℝ}

lemma Frame.bound (f : Frame n m d w) (u : r ≤ n) (xp : 0 < x) (h : Safe d x) :
    (excess r s:ℝ) ≤ ceiling d w x n r s := by
  generalize eq : r+s = k
  induction k using Nat.strong_induction_on generalizing r s x with
  | h k ih =>
    by_cases out : clipped w r s ≤ (n:ℝ)/4
    · exact f.outer out xp
    obtain ⟨pr,ps,L,lp,t,l,z⟩ := f.inner u (lt_of_not_ge out)
    obtain ⟨y,yp,hy,low,high,c⟩ := nearby_safe f.dp l xp h
    have cmp : ceiling d w y n r s ≤ ceiling d w x n r s := by
      unfold ceiling
      linarith [closer_support lp t xp yp c]
    refine le_trans ?_ cmp
    by_cases e : excess r s = 0
    · have a := min_le_left (r:ℝ) (w*s)
      have b := mul_le_mul_of_nonneg_left a f.dp.le
      have j := mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α := ℝ) r)
      rw [e,Nat.cast_zero]
      unfold ceiling clipped
      linarith [support_upper yp r s,exact_tangent lp t,
        mul_nonneg f.dp.le (Nat.cast_nonneg (α := ℝ) n),
        mul_nonneg f.dp.le (Nat.cast_nonneg (α := ℝ) r)]
    obtain ⟨a,pa,ha,b,pb,hb,ll,rr⟩ := best (r := r) (s := s) (by omega)
    rcases ceiling_reply pr ps lp t f.dp l z yp hy low high pa ha hb w n with v|v
    · have i := ih (r-a+s) (by omega) (by omega : r-a ≤ n) yp hy rfl
      have g : (excess r s:ℝ) ≤ (excess (r-a) s:ℝ)+b := by exact_mod_cast ll
      linarith
    have i := ih (r+(s-b)) (by omega) u yp hy (rfl : r+(s-b)=r+(s-b))
    have g : (excess r s:ℝ) ≤ (excess r (s-b):ℝ)+a := by exact_mod_cast rr
    linarith

lemma Frame.root_bound (f : Frame n m d w) :
    d*n/2 ≤ target n m - excess n m := by
  have np : (0:ℝ) < n := by exact_mod_cast f.np
  have dp := f.dp
  have a : (n:ℝ)/4 < clipped w n m := by rw [f.start]; linarith
  obtain ⟨_,_,L,lp,t,l,_⟩ := f.inner le_rfl a
  have e : ∃ x : ℝ, L ≤ x ∧ x ≤ L+16*d ∧ Safe d x := by
    rcases either_safe dp L with h|h
    · exact ⟨L,le_rfl,by linarith,h⟩
    exact ⟨L+16*d,by linarith,le_rfl,h⟩
  obtain ⟨x,xl,xh,hx⟩ := e
  have xp := lp.trans_le xl
  have b := f.bound (s := m) le_rfl xp hx
  have est : (x-L)^2 ≤ d*x/4 := by nlinarith
  have q : support x n m ≤ target n m+d*n/4 := by
    rw [support,exact_tangent lp t,← t]
    field_simp
    linarith [mul_le_mul_of_nonneg_right est np.le]
  rw [ceiling,f.start] at b
  linarith [mul_pos dp np]

theorem universal_size (np : 0 < n) (a : n ≤ m) :
    (m:ℝ) ≤ (8192*(target n m - excess n m))^3 := by
  obtain ⟨d,w,f⟩ := Frame.exists np a
  have dp := f.dp
  have h := f.root_bound
  have t : 4096*d*n ≤ 8192*(target n m - excess n m) := by linarith
  exact f.cube.ge.trans (pow_le_pow_left₀ (by positivity) t _)

variable {V : Type*} [DecidableEq V] {G : Graph V} {A B : Finset V}

theorem universal (g : Bip G A B) (x : Exact G (A ∪ B) k)
    (a : A.card = n) (b : B.card = m) (np : 0 < n) (u : n ≤ m) :
    (m:ℝ) ≤ (8192*((n:ℝ)+m+2*Real.sqrt ((n:ℝ)*m)-k))^3 := by
  have e := (exists_score G (A ∪ B)).unique x (exact_game g)
  rw [a,b] at e
  have t : target n m = 2*Real.sqrt ((n:ℝ)*m) := by
    have r := Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)*m)
    nlinarith [target_sq n m,target_nn n m,Real.sqrt_nonneg ((n:ℝ)*m)]
  rw [e,Nat.cast_add,Nat.cast_add,← t]
  convert universal_size np u using 1
  ring

end Slope
