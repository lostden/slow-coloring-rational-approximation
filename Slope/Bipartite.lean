module
public import Slope.Weights
public import Slope.Opening

/-! Evaluation on an independent set and the sharper product bound for two parts. -/
@[expose] public section
namespace Slope
open Finset
variable {V : Type*} [DecidableEq V] {G : Graph V} {A B S M I X Y : Finset V}
  {n m j k r t a b : ℕ}

lemma Free.rate (f : Free G A) : Rate G A (weight A.card) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | ne
    · rw [card_empty,weight_zero]
      exact .empty
    refine .play (fun I => weight (A \ I).card) ?_ ?_ ?_
    · intro I u h
      exact ih _ (smaller u h) (f.sub sdiff_subset)
    · obtain ⟨x,h⟩ := ne
      refine ⟨{x},singleton_subset_iff.mpr h,singleton_nonempty _,?_⟩
      intro I u q _
      have := card_split (u.trans (singleton_subset_iff.mpr h))
      have := card_le_card u
      have := card_pos.mpr q
      have c := card_singleton x
      have k : A.card = (A \ I).card + 1 := by omega
      rw [k,weight_next,c]
    · intro M m e
      have t := card_pos.mpr e
      refine ⟨M,by rfl,e,f.sub m,?_⟩
      exact (rise_le t (weight_pos (card_pos.mpr (e.mono m)))).mpr (weight_card (card_split m))

lemma Bip.product (g : Bip G A B) (w : Win G (A ∪ B) k) :
    (k:ℝ) ≤ weight A.card * weight B.card := by
  generalize sz : A.card+B.card = n
  induction n using Nat.strong_induction_on generalizing A B k with
  | h n ih =>
    by_cases p : k = 0
    · rw [p,Nat.cast_zero]
      exact mul_nonneg (weight_nn _) (weight_nn _)
    obtain ⟨X,u,Y,v,x,y,l,r⟩ := g.opening (by omega) w
    have c := card_split u
    have d := card_split v
    have := card_pos.mpr x
    have := card_pos.mpr y
    have a := ih _ (by show (A \ X).card+B.card < n; omega)
      (g.sub sdiff_subset (by rfl)) r rfl
    have b := ih _ (by show A.card+(B \ Y).card < n; omega)
      (g.sub (by rfl) sdiff_subset) l rfl
    have aa : (k:ℝ) ≤ ((k-Y.card : ℕ):ℝ) + Y.card := by
      exact_mod_cast (show k ≤ k-Y.card+Y.card by omega)
    have bb : (k:ℝ) ≤ ((k-X.card : ℕ):ℝ) + X.card := by
      exact_mod_cast (show k ≤ k-X.card+X.card by omega)
    by_cases t : (Y.card:ℝ) ≤ (weight A.card - weight (A \ X).card) * weight B.card
    · linarith
    · have d1 : weight A.card - weight (A \ X).card <
          weight B.card - weight (B \ Y).card := by
        apply lt_of_mul_lt_mul_right _ (weight_nn B.card)
        linarith [weight_card d]
      have := mul_le_mul_of_nonneg_left d1.le (weight_nn A.card)
      linarith [weight_card c]

theorem bipartite (g : Bip G A B) (s : Exact G (A ∪ B) n) :
    (B.card:ℝ) + weight A.card * scale B.card ≤ n + allowance A.card ∧
    (n:ℝ) ≤ A.card + (B.card:ℝ) + weight A.card * weight B.card := by
  refine ⟨lower_bound g.toJoin g.left.rate s,?_⟩
  obtain ⟨_,k,rfl,w⟩ := s
  rw [card_union_of_disjoint g.apart]
  push_cast
  linarith [g.product w]

end Slope
