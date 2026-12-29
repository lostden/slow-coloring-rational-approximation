module
public import Slope.Example
public import Slope.Rational

/-! Statements in terms of the actual optimal scores of finite complete bipartite graphs. -/
@[expose] public section
namespace Slope

open Finset
variable {r s a b n m k j i t l u v z p q Q h A K L M N : ℕ} {x y w d : ℝ}

def Ray (x : ℝ) (D : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ∀ (G : Graph ℕ) (U V : Finset ℕ) (t : ℕ),
    Bip G U V → U.card=n → V.card=⌊x^2*n⌋₊ → Exact G (U ∪ V) t →
      D n = n + (V.card:ℝ) + 2*Real.sqrt ((n:ℝ)*V.card) - t

def AtMostCubeRoot (D : ℕ → ℝ) : Prop :=
  ∃ c N : ℕ, ∀ n : ℕ, N ≤ n → D n ^ 3 ≤ (c:ℝ)*n

def BelowLogScale (D : ℕ → ℝ) : Prop :=
  ∀ c : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (c:ℝ)*D n ^ 3 ≤ n*(bits n:ℝ)^2

variable {D : ℕ → ℝ}

lemma on_ray (x : ℝ) : Ray x (rayGap x) := by
  intro r G U V t g u v h
  change V.card = secondPart x r at v
  have e := (exists_score G (U ∪ V)).unique h (exact_game g)
  rw [u,v] at e
  have a : target r (secondPart x r) = 2*Real.sqrt ((r:ℝ)*secondPart x r) := by
    have k := Real.sq_sqrt (by positivity : 0 ≤ (r:ℝ)*secondPart x r)
    nlinarith [target_sq r (secondPart x r),target_nn r (secondPart x r),
      Real.sqrt_nonneg ((r:ℝ)*secondPart x r)]
  rw [e,v,rayGap,a]
  push_cast
  ring

lemma Ray.identify (h : Ray x D) : D = rayGap x := by
  funext n
  obtain ⟨G,X,Y,g,u,v⟩ := example_parts n (secondPart x n)
  exact (h n G X Y _ g u v (exact_game g)).trans (on_ray x n G X Y _ g u v (exact_game g)).symm

theorem ray_value (x : ℝ) : ∃! D, Ray x D :=
  ⟨rayGap x,on_ray x,fun _ h => h.identify⟩

theorem floor_bound (h : Ray x D) (o : 1 ≤ x) (np : 0 < n) :
    (n:ℝ) ≤ (8192*D n)^3 := by rw [h.identify]; exact cube_floor o np

theorem criterion (h : Ray x D) (o : 1 ≤ x) :
    AtMostCubeRoot D ↔ ∃ A : ℕ, 0 < A ∧ Exponential x A := by
  rw [h.identify]
  exact growth_iff o

theorem strict_order (h : Ray x D) (o : 1 ≤ x) : BelowLogScale D ↔ Irrational x := by
  rw [h.identify]
  exact irrational_iff o

theorem recurring (h : Ray x D) (o : 1 ≤ x) (f : x ≤ K) (w : Irrational x) (m : ℕ) :
    ∃ n ≥ m, 0 < n ∧ D n ^ 3 ≤ ((upperC K * n:ℕ):ℝ) := by
  rw [h.identify]
  exact infinite_troughs o f w m

theorem bounded_upper (h : Ray x D) (o : 1 ≤ x) (f : x ≤ K) (ap : 0 < A)
    (g : Exponential x A) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → D n ^ 3 ≤ ((upperC K*(4*A)^2*n:ℕ):ℝ) := by
  rw [h.identify]
  exact finite_upper o f ap g

theorem unbounded_lower (h : Ray x D) (o : 1 ≤ x) (v : x+1 ≤ K) (ak : K ≤ A)
    (g : ¬Exponential x (40*A)) (m : ℕ) :
    ∃ n ≥ m, 0 < n ∧ (n:ℝ)*A^2 ≤ lowerC K*D n^3 := by
  rw [h.identify]
  exact large_peaks o v ak g m

theorem lower_sample (h : Ray x D) (o : 1 ≤ x) (v : x+1 ≤ K) (qp : 0 < q) (e : K*q ≤ j)
    (l : 2^42 ≤ j) (a : |x-(p:ℝ)/q| * side (40*j) ≤ 1) :
    ∃ n, j ≤ n ∧ bits n ≤ 35*j ∧ (n:ℝ)*j^2 ≤ lowerC K*(q:ℝ)^2*D n^3 := by
  rw [h.identify]
  exact near_rational o v qp e l a

theorem rational_bounds (w : Ray ((p:ℝ)/q) D) (qp : 0 < q)
    (lo : q ≤ p) (hi : p ≤ K*q) (h : Nat.Coprime p q) :
    ∃ N : ℕ, ∀ n ≥ N, (n:ℝ)*(bits n:ℝ)^2 ≤ 2^83*(K:ℝ)^3*q^2*D n^3 ∧
      (q:ℝ)^2*D n ^ 3 ≤ 9*upperC K*n*(bits n:ℝ)^2 := by
  rw [w.identify]
  exact rational_order ⟨qp,lo,hi⟩ h

theorem rational_ratio (g : Ray x D) (o : 1 ≤ x) (t : Irrational x) (h : 0 < v)
    (e : x^2*v = u) : AtMostCubeRoot D := by
  rw [g.identify]
  exact irrational_square o t h e

theorem twice (g : Ray (Real.sqrt 2) D) :
    (∀ n : ℕ, ⌊(Real.sqrt 2)^2*n⌋₊ = 2*n) ∧ AtMostCubeRoot D := by
  rw [g.identify]
  refine ⟨fun n => ?_,sqrt_two⟩
  rw [Real.sq_sqrt (by norm_num)]
  exact_mod_cast Nat.floor_natCast (R := ℝ) (2*n)

theorem exceptional_example (h : Ray exceptional D) :
    1 < exceptional ∧ exceptional ≤ 2 ∧ Irrational exceptional ∧
    BelowLogScale D ∧ ¬AtMostCubeRoot D := by
  rw [h.identify]
  exact ⟨special_bounds.1,special_bounds.2,oscillation⟩

end Slope
