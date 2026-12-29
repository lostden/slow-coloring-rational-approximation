module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Image
public import Mathlib.Tactic.Tauto
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.Real.Irrational

/-! Independent statements for the bipartite deficit estimates. Win is excess over
one charge per vertex. Exact uses the total score. -/
@[expose] public section
namespace Slope
open Finset

structure Graph (V : Type*) where
  Adj : V → V → Prop
  symm : ∀ {x y}, Adj x y → Adj y x
  loop : ∀ x, ¬Adj x x

section
variable {V : Type*} [DecidableEq V] {G : Graph V} {A B S M I : Finset V} {n m : ℕ}

def Free (G : Graph V) (I : Finset V) : Prop := ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → ¬G.Adj x y

inductive Win (G : Graph V) : Finset V → ℕ → Prop
  | zero (S : Finset V) : Win G S 0
  | play {S M : Finset V} {n : ℕ} (sub : M ⊆ S) (ne : M.Nonempty)
      (next : ∀ I ⊆ M, I.Nonempty → Free G I →
        Win G (S \ I) (n + I.card - M.card)) :
      Win G S n

def Price (G : Graph V) (S : Finset V) (b : ℕ) : Prop :=
  ∀ k, Win G S k → S.card + k ≤ b

def tri : ℕ → ℕ
  | 0 => 0
  | i+1 => tri i + (i+1)

end

section
variable {V : Type*} [DecidableEq V] {G : Graph V} {S M I Q A B : Finset V}
  {x y z : V} {c : V → V} {a b h k n t : ℕ}

def Exact (G : Graph V) (S : Finset V) (b : ℕ) : Prop :=
  Price G S b ∧ ∃ z, S.card + z = b ∧ Win G S z

end

section
variable {V : Type*} [DecidableEq V] {G : Graph V} {A B S M I X Y : Finset V}
  {n m j k r t a b : ℕ}

structure Join (G : Graph V) (A B : Finset V) : Prop where
  apart : Disjoint A B
  right : Free G B
  edges : ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ B → G.Adj x y

structure Bip (G : Graph V) (A B : Finset V) : Prop extends Join G A B where
  left : Free G A

end

section
variable {V : Type*} [DecidableEq V] {G : Graph V} {S M I Q A B : Finset V}
  {x y z : V} {c : V → V} {a b h k n t : ℕ}

theorem exists_score (G : Graph V) (S : Finset V) : ∃! b, Exact G S b := by
  sorry

theorem recurrence (r : S.Nonempty) :
    Exact G S b ↔
    (∀ M ⊆ S, M.Nonempty → ∃ I ⊆ M, I.Nonempty ∧ Free G I ∧
      ∃ v, Exact G (S \ I) v ∧ M.card + v ≤ b) ∧
    (∃ M ⊆ S, M.Nonempty ∧ ∀ I ⊆ M, I.Nonempty → Free G I →
      ∃ v, Exact G (S \ I) v ∧ b ≤ M.card + v) := by
  sorry

end

def side (j : ℕ) := 2^j

noncomputable def slope (p q : ℕ) : ℝ := (p:ℝ)/q

def bits (n : ℕ) := Nat.log 2 n + 1

def upperC (K : ℕ) := 2^87 * K^8

def lowerC (K : ℕ) := 2^72 * K^3

def Exponential (x : ℝ) (A : ℕ) : Prop :=
  ∃ h : ℕ, ∀ p q : ℕ, 0 < q → 1 ≤ |x-(p:ℝ)/q| * side (A*q+h)

noncomputable def denSeq : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 2 (fun _ d => d * side (d^2))

noncomputable def numSeq : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 2 (fun n a => a * side ((denSeq n)^2) + 1)

noncomputable def approxSeq (n : ℕ) := slope (numSeq n) (denSeq n)

noncomputable def exceptional := sSup (Set.range approxSeq)

def Ray (x : ℝ) (D : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ∀ (G : Graph ℕ) (U V : Finset ℕ) (t : ℕ),
    Bip G U V → U.card=n → V.card=⌊x^2*n⌋₊ → Exact G (U ∪ V) t →
      D n = n + (V.card:ℝ) + 2*Real.sqrt ((n:ℝ)*V.card) - t

def AtMostCubeRoot (D : ℕ → ℝ) : Prop :=
  ∃ c N : ℕ, ∀ n : ℕ, N ≤ n → D n ^ 3 ≤ (c:ℝ)*n

def BelowLogScale (D : ℕ → ℝ) : Prop :=
  ∀ c : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (c:ℝ)*D n ^ 3 ≤ n*(bits n:ℝ)^2

variable {r s a b n m k j i t l u v z p q Q h A K L M N : ℕ} {x y w d : ℝ}
variable {D : ℕ → ℝ}

theorem ray_value (x : ℝ) : ∃! D, Ray x D := by
  sorry

theorem floor_bound (h : Ray x D) (o : 1 ≤ x) (np : 0 < n) :
    (n:ℝ) ≤ (8192*D n)^3 := by
  sorry

theorem criterion (h : Ray x D) (o : 1 ≤ x) :
    AtMostCubeRoot D ↔ ∃ A : ℕ, 0 < A ∧ Exponential x A := by
  sorry

theorem strict_order (h : Ray x D) (o : 1 ≤ x) : BelowLogScale D ↔ Irrational x := by
  sorry

theorem recurring (h : Ray x D) (o : 1 ≤ x) (f : x ≤ K) (w : Irrational x) (m : ℕ) :
    ∃ n ≥ m, 0 < n ∧ D n ^ 3 ≤ ((upperC K * n:ℕ):ℝ) := by
  sorry

theorem bounded_upper (h : Ray x D) (o : 1 ≤ x) (f : x ≤ K) (ap : 0 < A)
    (g : Exponential x A) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → D n ^ 3 ≤ ((upperC K*(4*A)^2*n:ℕ):ℝ) := by
  sorry

theorem unbounded_lower (h : Ray x D) (o : 1 ≤ x) (v : x+1 ≤ K) (ak : K ≤ A)
    (g : ¬Exponential x (40*A)) (m : ℕ) :
    ∃ n ≥ m, 0 < n ∧ (n:ℝ)*A^2 ≤ lowerC K*D n^3 := by
  sorry

theorem rational_bounds (w : Ray ((p:ℝ)/q) D) (qp : 0 < q)
    (lo : q ≤ p) (hi : p ≤ K*q) (h : Nat.Coprime p q) :
    ∃ N : ℕ, ∀ n ≥ N, (n:ℝ)*(bits n:ℝ)^2 ≤ 2^83*(K:ℝ)^3*q^2*D n^3 ∧
      (q:ℝ)^2*D n ^ 3 ≤ 9*upperC K*n*(bits n:ℝ)^2 := by
  sorry

theorem rational_ratio (g : Ray x D) (o : 1 ≤ x) (t : Irrational x) (h : 0 < v)
    (e : x^2*v = u) : AtMostCubeRoot D := by
  sorry

theorem twice (g : Ray (Real.sqrt 2) D) :
    (∀ n : ℕ, ⌊(Real.sqrt 2)^2*n⌋₊ = 2*n) ∧ AtMostCubeRoot D := by
  sorry

theorem lower_sample (h : Ray x D) (o : 1 ≤ x) (v : x+1 ≤ K) (qp : 0 < q) (e : K*q ≤ j)
    (l : 2^42 ≤ j) (a : |x-(p:ℝ)/q| * side (40*j) ≤ 1) :
    ∃ n, j ≤ n ∧ bits n ≤ 35*j ∧ (n:ℝ)*j^2 ≤ lowerC K*(q:ℝ)^2*D n^3 := by
  sorry

theorem exceptional_example (h : Ray exceptional D) :
    1 < exceptional ∧ exceptional ≤ 2 ∧ Irrational exceptional ∧
    BelowLogScale D ∧ ¬AtMostCubeRoot D := by
  sorry

end Slope
