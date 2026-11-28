import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Tactic

/-! # Changes of the origin in a prime-log block

For a recorded ordinary positive upper interval, changing the origin can
break its length only at a cut inside the interval. An arbitrary cyclic
rotation of a pairwise-disjoint family loses at most one record.
-/

namespace Erdos1191BlockRotations
open Finset

/-- Upper offset measured from c, with representatives in [0,T). -/
def rotate (T c x : ℕ) := if x<c then x+T-c else x-c

theorem realize_after_cut {T c v u : ℕ} (ct : c<T) (ut : u<T) (ord : v<u) :
    rotate T c u=rotate T c v+(u-v) ↔ ¬ (v<c ∧ c≤u) := by
  unfold rotate
  split <;> split <;> omega

/-- Any one cut can spoil at most one interval in a disjoint family. -/
theorem at_most_one_lost {ι : Type*} [DecidableEq ι] (A : Finset ι)
    (lo hi : ι → ℕ) {T c : ℕ} (ct : c<T)
    (bounds : ∀ x∈A, lo x<hi x ∧ hi x<T)
    (disjoint : ∀ x∈A, ∀ y∈A, x≠y → hi x≤lo y ∨ hi y≤lo x) :
    (A.filter (fun x => rotate T c (hi x)≠rotate T c (lo x)+(hi x-lo x))).card≤1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,lx⟩ := mem_filter.mp hx
  obtain ⟨hy,ly⟩ := mem_filter.mp hy
  obtain ⟨hox,hix⟩ := bounds x hx
  obtain ⟨hoy,hiy⟩ := bounds y hy
  have xx : lo x<c ∧ c≤hi x := by
    by_contra h
    exact lx ((realize_after_cut ct hix hox).mpr h)
  have yy : lo y<c ∧ c≤hi y := by
    by_contra h
    exact ly ((realize_after_cut ct hiy hoy).mpr h)
  by_contra ne
  rcases disjoint x hx y hy ne with h|h <;> omega

/-- The pairs destroyed by omitting one record lie in its own label. -/
theorem one_record_pair_budget {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (A : Finset ι) (color : ι → κ) (r : ι) (P : Finset (ι × ι)) {K : ℕ}
    (hr : r∈A) (fiber : (A.filter (fun a => color a=color r)).card≤K+1)
    (isPair : ∀ x y, (x,y)∈P → x∈A ∧ y∈A ∧ x≠y ∧ color x=color y)
    (once : ∀ x y, (x,y)∈P → (y,x)∉P) :
    (P.filter (fun z => z.1=r ∨ z.2=r)).card≤K := by
  let S := A.filter (fun a => color a=color r)
  have rr : r∈S := mem_filter.mpr ⟨hr,rfl⟩
  have bound : (P.filter (fun z => z.1=r ∨ z.2=r)).card≤(S.erase r).card := by
    apply card_le_card_of_injOn (fun z => if z.1=r then z.2 else z.1)
    · rintro ⟨x,y⟩ rec
      obtain ⟨inside,incident⟩ := mem_filter.mp rec
      obtain ⟨hx,hy,ne,eq⟩ := isPair x y inside
      rcases incident with h|h
      · change x=r at h
        subst x
        simp only [if_true]
        exact mem_erase.mpr ⟨ne.symm,mem_filter.mpr ⟨hy,eq.symm⟩⟩
      · change y=r at h
        subst y
        simp only [if_neg ne]
        exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hx,eq⟩⟩
    · rintro ⟨x,y⟩ rec ⟨a,b⟩ rec' same
      obtain ⟨h,hxy⟩ := mem_filter.mp rec
      obtain ⟨h',hab⟩ := mem_filter.mp rec'
      have xy := (isPair x y h).2.2.1
      have ab := (isPair a b h').2.2.1
      change (if x=r then y else x)=(if a=r then b else a) at same
      change x=r ∨ y=r at hxy
      change a=r ∨ b=r at hab
      rcases hxy with rfl|rfl <;> rcases hab with h₁|h₂
      · subst a
        simp only [if_true] at same
        exact Prod.ext rfl same
      · subst b
        simp only [if_true,if_neg ab] at same
        subst a
        exact ((once _ _ h) h').elim
      · subst a
        simp only [if_neg xy,if_true] at same
        subst b
        exact ((once _ _ h) h').elim
      · subst b
        simp only [if_neg xy,if_neg ab] at same
        exact Prod.ext same rfl
  have erased := card_erase_add_one rr
  change S.card≤K+1 at fiber
  omega

end Erdos1191BlockRotations
