module
public import Slope.Deficit

/-! Compressing the bipartite game to its two part sizes. -/
@[expose] public section
namespace Slope
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

inductive Reach : ℕ → ℕ → ℕ → Prop where
  | zero (r s : ℕ) : Reach r s 0
  | mark {r s k a b : ℕ} (pa : 0 < a) (ha : a ≤ r) (pb : 0 < b) (hb : b ≤ s)
      (left : Reach (r-a) s (k-b)) (right : Reach r (s-b) (k-a)) : Reach r s k

lemma Reach.flip (h : Reach r s k) : Reach s r k := by
  induction h with
  | zero => exact .zero _ _
  | mark p q u w _ _ left right => exact .mark u w p q right left

variable {V : Type*} [DecidableEq V] {G : Graph V} {A B : Finset V}

theorem bip_iff (g : Bip G A B) : Win G (A ∪ B) k ↔ Reach A.card B.card k := by
  generalize sz : A.card+B.card = n
  induction n using Nat.strong_induction_on generalizing A B k with
  | h n ih =>
    constructor
    · intro w
      by_cases k0 : k = 0
      · subst k
        exact .zero _ _
      obtain ⟨X,u,Y,v,x,y,l,r⟩ := g.opening (by omega) w
      have a := card_pos.mpr x
      have b := card_pos.mpr y
      have := card_split u
      have := card_split v
      refine .mark a (card_le_card u) b (card_le_card v) ?_ ?_
      · rw [← card_sdiff_of_subset u]
        exact (ih _ (by show (A \ X).card+B.card < n; omega)
          (g.sub sdiff_subset (by rfl)) rfl).mp r
      · rw [← card_sdiff_of_subset v]
        exact (ih _ (by show A.card+(B \ Y).card < n; omega)
          (g.sub (by rfl) sdiff_subset) rfl).mp l
    · intro w
      cases w with
      | zero => exact .zero _
      | @mark _ _ _ a b pa ha pb hb l r =>
        obtain ⟨X,u,c⟩ := exists_subset_card_eq ha
        obtain ⟨Y,v,d⟩ := exists_subset_card_eq hb
        subst a b
        have := card_split u
        have := card_split v
        rw [← card_sdiff_of_subset u] at l
        rw [← card_sdiff_of_subset v] at r
        refine g.mark u v (card_pos.mp pa) ?_ ?_
        · exact (ih _ (by show A.card+(B \ Y).card < n; omega)
            (g.sub (by rfl) sdiff_subset) rfl).mpr r
        · exact (ih _ (by show (A \ X).card+B.card < n; omega)
            (g.sub sdiff_subset (by rfl)) rfl).mpr l

lemma example_parts (m r : ℕ) : ∃ (G : Graph ℕ) (A B : Finset ℕ),
    Bip G A B ∧ A.card = m ∧ B.card = r := by
  let A := range m
  let B := range (m+r) \ A
  have z : A ⊆ range (m+r) := range_mono (by omega)
  have d : Disjoint A B := disjoint_sdiff_self_right
  let G : Graph ℕ := {
    Adj := fun x y => (x ∈ A ∧ y ∈ B) ∨ (y ∈ A ∧ x ∈ B)
    symm := fun h => h.symm
    loop := fun _ e => Or.elim e (fun t => disjoint_left.mp d t.1 t.2)
      (fun t => disjoint_left.mp d t.1 t.2)
  }
  refine ⟨G,A,B,⟨⟨d,?_,fun _ i _ j => Or.inl ⟨i,j⟩⟩,?_⟩,card_range m,?_⟩
  · intro x i y j h
    rcases h with a|a
    · exact disjoint_left.mp d a.1 i
    · exact disjoint_left.mp d a.1 j
  · intro x i y j h
    rcases h with a|a
    · exact disjoint_left.mp d j a.2
    · exact disjoint_left.mp d i a.2
  · have t := card_split z
    change B.card + (range m).card = (range (m+r)).card at t
    rw [card_range,card_range] at t
    omega

lemma attained (r s : ℕ) : ∃ e, ∀ k, Reach r s k ↔ k ≤ e := by
  obtain ⟨G,A,B,g,h,j⟩ := example_parts r s
  obtain ⟨_,⟨u,e,rfl,w⟩,_⟩ := exists_score G (A ∪ B)
  refine ⟨e,?_⟩
  intro k
  rw [← h,← j,← bip_iff g]
  exact ⟨fun z => Nat.le_of_add_le_add_left (u _ z), fun z => w.down z⟩

noncomputable def excess (r s : ℕ) := (attained r s).choose

lemma reach : Reach r s k ↔ k ≤ excess r s := (attained r s).choose_spec k

lemma top (r s : ℕ) : Reach r s (excess r s) := reach.mpr le_rfl

lemma symmetric (r s : ℕ) : excess r s = excess s r :=
  le_antisymm (reach.mp (top r s).flip) (reach.mp (top s r).flip)

theorem exact_game (g : Bip G A B) :
    Exact G (A ∪ B) (A.card+B.card+excess A.card B.card) := by
  have eq := card_union_of_disjoint g.apart
  refine ⟨?_,_,by rw [eq],(bip_iff g).mpr (top _ _)⟩
  intro k w
  rw [eq]
  exact Nat.add_le_add_left (reach.mp ((bip_iff g).mp w)) _

lemma best (p : 0 < excess r s) :
    ∃ a, 0 < a ∧ a ≤ r ∧ ∃ b, 0 < b ∧ b ≤ s ∧
      excess r s ≤ excess (r-a) s + b ∧ excess r s ≤ excess r (s-b) + a := by
  generalize h : excess r s = k at *
  have t := top r s
  rw [h] at t
  cases t with
  | zero => omega
  | @mark _ _ _ a b pa ha pb hb l r =>
    have := reach.mp l
    have := reach.mp r
    exact ⟨a,pa,ha,b,pb,hb,by omega,by omega⟩

lemma move (pa : 0 < a) (ha : a ≤ r) (pb : 0 < b) (hb : b ≤ s)
    (l : x ≤ (excess (r-a) s:ℝ) + b) (w : x ≤ (excess r (s-b):ℝ) + a) :
    x ≤ excess r s := by
  let z := min (excess (r-a) s + b) (excess r (s-b) + a)
  have e : z ≤ excess r s := by
    apply reach.mp
    exact .mark pa ha pb hb (reach.mpr (by unfold z; omega)) (reach.mpr (by unfold z; omega))
  have i : x ≤ (z:ℝ) := by simpa [z] using le_min l w
  exact i.trans (by exact_mod_cast e)

end Slope
