module
public import Slope.Round

/-! Lower bound for any finite fixed side and any size of the independent side. -/
@[expose] public section
namespace Slope
open Finset
variable {V : Type*} [DecidableEq V] {G : Graph V} {A B S M I X Y : Finset V}
  {n m j k r t a b : ℕ}

variable {x : ℝ}

omit [DecidableEq V] in
lemma Join.one_side (g : Join G A B) (u : X ⊆ A) (v : Y ⊆ B) (f : Free G I)
    (j : ∀ z ∈ I, z ∈ X ∨ z ∈ Y) : I ⊆ X ∨ I ⊆ Y := by
  by_cases h : I ⊆ X
  · exact .inl h
  obtain ⟨z,a,b⟩ := not_subset.mp h
  have c := (j z a).resolve_left b
  exact .inr (fun t m => (j t m).resolve_left (fun l => f m a (g.edges (u l) (v c))))

theorem lower_bound (g : Join G A B) (v : Rate G A x) (s : Exact G (A ∪ B) n) :
    (B.card:ℝ) + x * scale B.card ≤ n + allowance A.card := by
  generalize sz : A.card+B.card = m
  induction m using Nat.strong_induction_on generalizing A B x n with
  | h m ih =>
    rcases A.eq_empty_or_nonempty with rfl|ne
    · have q := s.1.size
      rw [empty_union] at q
      rw [v.zero,card_empty,allowance,zero_mul,add_zero,add_zero]
      exact_mod_cast q
    obtain ⟨X,u,l,z⟩ := v.mark ne
    have p := v.pos ne
    obtain ⟨t,h,a,b⟩ := round_move (card_pos.mpr l) (card_le_card u) v.size p B.card
    obtain ⟨Y,d,w⟩ := exists_subset_card_eq h
    have mark : (X ∪ Y).Nonempty := union_nonempty.mpr (.inl l)
    have sub := union_subset_union u d
    obtain ⟨I,i,e,f,r,c,k⟩ := ((recurrence (mark.mono sub)).mp s).1 _ sub mark
    rw [card_union_of_disjoint (g.apart.mono u d),w] at k
    have k' : (X.card:ℝ) + t + r ≤ n := by exact_mod_cast k
    have qi := card_pos.mpr e
    rcases g.one_side u d f (fun _ j => mem_union.mp (i j)) with j|j
    · obtain ⟨y,o,T⟩ := z I j e f
      have left := (le_rise (card_pos.mpr l) p).mp T
      have left' : x-y ≤ X.card / x := by
        apply (le_div_iff₀ p).mpr
        linarith
      have dt := mul_le_mul_of_nonneg_right left' (scale_nn B.card)
      have q := card_split (j.trans u)
      rw [g.inside (j.trans u)] at c
      have last := ih _ (by show (A \ I).card + B.card < m; omega)
        (g.sub sdiff_subset (by rfl)) o c rfl
      have pay := allowance_step (show (A \ I).card < A.card by omega)
      linarith
    · have q := card_split (j.trans d)
      have e := card_le_card j
      rw [g.outside (j.trans d)] at c
      have last := ih _ (by show A.card + (B \ I).card < m; omega)
        (g.sub (by rfl) sdiff_subset) v c rfl
      have larger := mul_le_mul_of_nonneg_left
        (scale_mono (show B.card - t ≤ (B \ I).card by omega)) p.le
      have cost : (B.card:ℝ) ≤ (B \ I).card + (t:ℝ) := by
        exact_mod_cast (show B.card ≤ (B \ I).card + t by omega)
      linarith [a (by omega)]

end Slope
