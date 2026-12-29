module
public import Slope.Tier

/-! Selecting a supporting slope away from every ratio of small marks. -/
@[expose] public section
namespace Slope
open Finset
variable {r s a b n m k j i t l u v z : ℕ} {L x y : ℝ}

variable {d e w f g : ℝ}

def Safe (d x : ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → 256*d*(a:ℝ)^2 ≤ 1 → (b:ℝ)/a+8*d ≤ x ∨ x+8*d ≤ (b:ℝ)/a

lemma fraction_spacing (p : 0 < a) (q : 0 < u)
    (l : 256*d*(a:ℝ)^2 ≤ 1) (h : 256*d*(u:ℝ)^2 ≤ 1)
    (e : (b:ℝ)/a < (v:ℝ)/u) (dp : 0 < d) :
    (b:ℝ)/a+256*d ≤ (v:ℝ)/u := by
  have ap : (0:ℝ) < a := by exact_mod_cast p
  have up : (0:ℝ) < u := by exact_mod_cast q
  have t := (div_lt_div_iff₀ ap up).mp e
  have w : b*u < v*a := by exact_mod_cast t
  have j : (b:ℝ)*u+1 ≤ (v:ℝ)*a := by exact_mod_cast (show b*u+1 ≤ v*a by omega)
  have r := mul_nonneg dp.le (sq_nonneg ((a:ℝ)-u))
  field_simp
  linarith

lemma either_safe (dp : 0 < d) (x : ℝ) : Safe d x ∨ Safe d (x+16*d) := by
  by_contra! z
  unfold Safe at z
  obtain ⟨l,h⟩ := z
  push Not at l h
  obtain ⟨a,b,ap,at',c,e⟩ := l
  obtain ⟨u,v,up,ut,f,g⟩ := h
  have t : (b:ℝ)/a < (v:ℝ)/u := by linarith
  linarith [fraction_spacing ap up at' ut t dp]

lemma nearby_safe (dp : 0 < d) (l : 1024*d ≤ L) (p : 0 < x) (h : Safe d x) :
    ∃ y, 0 < y ∧ Safe d y ∧ L ≤ y+16*d ∧ y ≤ L+16*d ∧
      ((L ≤ y ∧ y ≤ x) ∨ (x ≤ y ∧ y ≤ L)) := by
  rcases le_total L x with a|a
  · by_cases b : x ≤ L+16*d
    · exact ⟨x,p,h,by linarith,b,.inl ⟨a,le_rfl⟩⟩
    rcases either_safe dp L with e|e
    · exact ⟨L,by linarith,e,by linarith,by linarith,.inl ⟨le_rfl,a⟩⟩
    exact ⟨_,by linarith,e,by linarith,le_rfl,.inl ⟨by linarith,by linarith⟩⟩
  · by_cases b : L ≤ x+16*d
    · exact ⟨x,p,h,b,by linarith,.inr ⟨le_rfl,a⟩⟩
    rcases either_safe dp (L-16*d) with e|e
    · exact ⟨_,by linarith,e,by linarith,by linarith,.inr ⟨by linarith,by linarith⟩⟩
    rw [sub_add_cancel] at e
    exact ⟨L,by linarith,e,by linarith,by linarith,.inr ⟨a,le_rfl⟩⟩

end Slope
