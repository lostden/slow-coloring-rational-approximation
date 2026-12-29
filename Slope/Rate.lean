module
public import Slope.Rise

/-! A finite max-min problem on the fixed side of the join. -/
@[expose] public section
namespace Slope
open Finset

/-- The leading coefficient. A mark of size m against a reply leaving rate x
contributes the positive root of z(z-x) = m. -/
inductive Rate {V : Type*} [DecidableEq V] (G : Graph V) :
    Finset V → ℝ → Prop
  | empty : Rate G ∅ 0
  | play {S : Finset V} {b : ℝ} (val : Finset V → ℝ)
      (rest : ∀ I ⊆ S, I.Nonempty → Rate G (S \ I) (val I))
      (mark : ∃ M ⊆ S, M.Nonempty ∧ ∀ I ⊆ M, I.Nonempty → Free G I →
        b ≤ rise M.card (val I))
      (answer : ∀ M ⊆ S, M.Nonempty →
        ∃ I ⊆ M, I.Nonempty ∧ Free G I ∧ rise M.card (val I) ≤ b) : Rate G S b

variable {V : Type*} [DecidableEq V] {G : Graph V} {S M I : Finset V}
  {b e : ℝ}

lemma smaller (s : I ⊆ S) (p : I.Nonempty) : S \ I ⊂ S := by
  obtain ⟨i,l⟩ := p
  exact ⟨sdiff_subset,fun t => (mem_sdiff.mp (t (s l))).2 l⟩

theorem has_rate (G : Graph V) (S : Finset V) :
    ∃ b, Rate G S b := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · exact ⟨0,.empty⟩
    have choices : ∀ I : Finset V, ∃ z, I ⊆ S → I.Nonempty → Rate G (S \ I) z := by
      intro I
      by_cases ok : I ⊆ S ∧ I.Nonempty
      · obtain ⟨z,t⟩ := ih _ (smaller ok.1 ok.2)
        exact ⟨z,fun _ _ => t⟩
      · exact ⟨0,fun a b => (ok ⟨a,b⟩).elim⟩
    choose val hv using choices
    let answers := fun M : Finset V => M.powerset.filter (fun I => I.Nonempty ∧ Free G I)
    let price := fun (M I : Finset V) => rise M.card (val I)
    have minans : ∀ M : Finset V, ∃ r, M.Nonempty →
        (∀ I ⊆ M, I.Nonempty → Free G I → r ≤ price M I) ∧
        ∃ I ⊆ M, I.Nonempty ∧ Free G I ∧ price M I ≤ r := by
      intro M
      rcases M.eq_empty_or_nonempty with rfl|p
      · exact ⟨0,fun u => (not_nonempty_empty u).elim⟩
      obtain ⟨x,m⟩ := p
      have a : (answers M).Nonempty :=
        ⟨{x},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr m),
          singleton_nonempty _,Free.single G _⟩⟩
      obtain ⟨I,k,f⟩ := exists_min_image (answers M) (price M) a
      obtain ⟨u,l,g⟩ := mem_filter.mp k
      refine ⟨price M I,fun _ => ⟨?_,I,mem_powerset.mp u,l,g,le_rfl⟩⟩
      intro J s t y
      exact f _ (mem_filter.mpr ⟨mem_powerset.mpr s,t,y⟩)
    choose R hR using minans
    let marks := S.powerset.filter (fun A => A.Nonempty)
    have nm : marks.Nonempty := ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (by rfl),ne⟩⟩
    obtain ⟨M,u,l⟩ := exists_max_image marks R nm
    obtain ⟨q,t⟩ := mem_filter.mp u
    have k := mem_powerset.mp q
    refine ⟨R M, .play val hv ⟨M,k,t,?_⟩ ?_⟩
    · intro I j r f
      exact (hR M t).1 _ j r f
    · intro A a z
      obtain ⟨I,s,r,f,j⟩ := (hR A z).2
      exact ⟨I,s,r,f,
        j.trans (l _ (mem_filter.mpr ⟨mem_powerset.mpr a,z⟩))⟩

lemma Rate.answer (v : Rate G S b) (m : M ⊆ S) (n : M.Nonempty) :
    ∃ I ⊆ M, I.Nonempty ∧ Free G I ∧ ∃ z, Rate G (S \ I) z ∧ rise M.card z ≤ b := by
  cases v with
  | empty => exact (not_nonempty_empty (n.mono m)).elim
  | play val rest _ ans =>
    obtain ⟨I,i,l,f,g⟩ := ans M m n
    exact ⟨I,i,l,f,val I,rest _ (i.trans m) l,g⟩

lemma Rate.mark (v : Rate G S b) (n : S.Nonempty) :
    ∃ M ⊆ S, M.Nonempty ∧ ∀ I ⊆ M, I.Nonempty → Free G I →
      ∃ z, Rate G (S \ I) z ∧ b ≤ rise M.card z := by
  cases v with
  | empty => exact (not_nonempty_empty n).elim
  | play val rest m _ =>
    obtain ⟨M,s,l,r⟩ := m
    refine ⟨M,s,l,?_⟩
    intro I i p f
    exact ⟨val I,rest _ (i.trans s) p,r _ i p f⟩

lemma Rate.zero (v : Rate G ∅ b) : b = 0 := by
  cases v with
  | empty => rfl
  | play _ _ m _ =>
    obtain ⟨M,l,k,_⟩ := m
    exact (not_nonempty_empty (k.mono l)).elim

lemma Rate.le (v : Rate G S b) (u : Rate G S e) : b ≤ e := by
  induction S using Finset.strongInductionOn generalizing b e with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · exact le_of_eq (v.zero.trans u.zero.symm)
    obtain ⟨M,m,t,p⟩ := v.mark ne
    obtain ⟨I,i,n,f,z,r,h⟩ := u.answer m t
    obtain ⟨y,q,l⟩ := p I i n f
    exact l.trans ((rise_mono (card_pos.mpr t) (ih _ (smaller (i.trans m) n) q r)).trans h)

theorem unique_rate (v : Rate G S b) (u : Rate G S e) : b = e :=
  le_antisymm (v.le u) (u.le v)

lemma Rate.pos (v : Rate G S b) (h : S.Nonempty) : 0 < b := by
  obtain ⟨_,_,_,_,_,_,y⟩ := v.answer (by rfl) h
  exact lt_of_lt_of_le (rise_pos (card_pos.mpr h) _) y

lemma Rate.nonneg (v : Rate G S b) : 0 ≤ b := by
  rcases S.eq_empty_or_nonempty with rfl|n
  · exact v.zero.ge
  · exact (v.pos n).le

lemma Rate.size (v : Rate G S b) : (S.card : ℝ) ≤ b*b := by
  rcases S.eq_empty_or_nonempty with rfl|n
  · rw [v.zero,card_empty]
    simp
  obtain ⟨_,_,_,_,x,u,y⟩ := v.answer (by rfl) n
  have a := (rise_le (card_pos.mpr n) (v.pos n)).mp y
  nlinarith [v.nonneg,u.nonneg]

end Slope
