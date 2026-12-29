module
public import Slope.Cluster
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The last exceptional cluster can be charged to its own denominator. -/
@[expose] public section
namespace Slope

open Finset
variable {r s a b n m k j i t l u v z p q Q h A K L M N : ℕ} {x y w d : ℝ}

def Clear (l h A i : ℕ) : Prop :=
  ∀ Q q p, 2*l ≤ Q → Approx (l^2) (i-3) Q q p → h ≤ q*A

lemma witness_cluster (w : 2*l ≤ Q) (e : 8 ≤ l) (t : Q < den l i) :
    ∃ q p, 0 < q ∧ q*Q ≤ l^2 ∧ Approx (l^2) (i-3) Q q p ∧
      ∀ j ≥ i, Q < den l j → Q*q*(j-i) ≤ 2*l^2 ∨ Q ≤ 2*(j-i)*q := by
  have m : 0 < l^2 := pow_pos (by omega) _
  have d : 0 < Q := by omega
  have h := den_active d t
  obtain ⟨q,p,a,s⟩ := closest m d (i-3)
  have r := hard_small t a
  refine ⟨q,p,a.1,r.le,a,?_⟩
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

variable {S : Finset ℕ}

lemma block_count (h : S.Nonempty) (w : q*Q ≤ l^2) (u : ∀ z ∈ S, i ≤ z)
    (d : ∀ z ∈ S, Q*q*(z-i) ≤ 2*l^2) : S.card*Q*q ≤ 3*l^2 := by
  let z := S.max' h
  have e : z ∈ S := S.max'_mem h
  have t : S ⊆ Icc i z := fun y v => mem_Icc.mpr ⟨u y v,S.le_max' y v⟩
  have a := card_le_card t
  rw [Nat.card_Icc] at a
  have v := u z e
  have m := Nat.mul_le_mul_left (Q*q) (show S.card ≤ z-i+1 by omega)
  linarith [d z e]

lemma local_count {height : ℕ} (w : 2*l ≤ Q) (e : 8 ≤ l)
    (r : ∀ i ∈ S, a ≤ i ∧ i < b) (p : ∀ i ∈ S, Q < den l i) (c0 : ∀ i ∈ S, Clear l height A i) :
    S.card * Q^2 * height ≤ 6*l^2*(b-a)*height + 3*l^2*A*Q := by
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with emp|ne
    · simp [emp]
    let i := S.min' ne
    have x : i ∈ S := S.min'_mem ne
    obtain ⟨al,hi⟩ := r i x
    obtain ⟨q,p1,y,f,z,t⟩ := witness_cluster w e (p _ x)
    let U := S.filter (fun j => Q*q*(j-i) ≤ 2*l^2)
    have xu : i ∈ U := mem_filter.mpr ⟨x,by simp⟩
    have su : U ⊆ S := filter_subset _ _
    have m : ∀ j ∈ S, i ≤ j := fun j h => S.min'_le j h
    have c := block_count (show U.Nonempty from ⟨i,xu⟩) f
      (fun j h => m j (su h)) (fun _ h => (mem_filter.mp h).2)
    have sz := card_split su
    rcases (S \ U).eq_empty_or_nonempty with b0|d
    · have eq : U.card = S.card := by rw [b0,card_empty] at sz; omega
      rw [eq] at c
      have gt := c0 i x Q q p1 w z
      have x1 := Nat.mul_le_mul_left (S.card * Q^2) gt
      have x2 := Nat.mul_le_mul_right (A*Q) c
      linarith [show 0 ≤ 6*l^2*(b-a)*height by omega]
    let j := (S \ U).min' d
    have h : j ∈ S \ U := (S \ U).min'_mem d
    obtain ⟨k,l'⟩ := mem_sdiff.mp h
    have low := m j k
    have up := (r j k).2
    have big := (t j low (p j k)).resolve_left (fun t => l' (mem_filter.mpr ⟨k,t⟩))
    have charge : U.card*Q^2 ≤ 6*l^2*(j-i) := by
      have c1 := Nat.mul_le_mul_left (U.card*Q) big
      have c2 := Nat.mul_le_mul_right (2*(j-i)) c
      linarith
    have dep : S \ U ⊂ S := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h x)).2 xu⟩
    have recu := ih _ dep (a := j)
      (fun v b => ⟨(S \ U).min'_le _ b,(r v (sdiff_subset b)).2⟩)
      (fun v b => p v (sdiff_subset b)) (fun v b => c0 v (sdiff_subset b))
    have pay := Nat.mul_le_mul_left (6*l^2*height) (show j-i+(b-j) ≤ b-a by omega)
    have ss := congrArg (fun z => z*Q^2*height) sz
    linarith [Nat.mul_le_mul_right height charge]

end Slope
