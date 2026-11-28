import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Squarefree
import OMAReductions.R_Erdos1191_erdos_1191_parts_ii_R2
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.ReduceModChar

/-! # The positions of genuine same-label upper intervals

The canonical prime windows below use ordinary representatives of base-five logarithms.
The endpoint estimates apply to every admissible lower and upper stage.
-/

namespace Erdos1191ThinnedWindows
open Finset

abbrev modulus (j : ℕ) := 2^(j+2)
def cap (j : ℕ) := (2^j).sqrt / 4

private lemma scale_lt (j : ℕ) : 2^j < modulus j := by
  unfold modulus
  rw [pow_add]
  have hp : 0 < (2:ℕ)^j := by positivity
  norm_num

private lemma cap_le (j : ℕ) : cap j ≤ 2^j :=
  (Nat.div_le_self _ _).trans (Nat.sqrt_le_self _)

private lemma cap_mono : Monotone cap := by
  intro i j hij
  exact Nat.div_le_div_right (Nat.sqrt_le_sqrt (Nat.pow_le_pow_right (by decide) hij))

private lemma injective_power {j a b : ℕ} (ha : a < 2^j) (hb : b < 2^j)
    (he : 5^a % modulus j = 5^b % modulus j) : a = b := by
  have hc := (ZMod.natCast_eq_natCast_iff' (5^a) (5^b) (modulus j)).mpr he
  have hz : (5 : ZMod (modulus j))^a = 5^b := by simpa using hc
  apply pow_injOn_Iio_orderOf (x := (5 : ZMod (modulus j))) _ _ hz
  · simpa only [Set.mem_Iio, modulus, ZMod.orderOf_five] using ha
  · simpa only [Set.mem_Iio, modulus, ZMod.orderOf_five] using hb

/-- Every residue that is one modulo four has a base-five logarithm in the stated range. -/
lemma log_exists {j p : ℕ} (hp : p < modulus j) (hp4 : p % 4 = 1) :
    ∃ e < 2^j, 5^e % modulus j = p := by
  let nums := (range (2^j)).image (fun k => 1+4*k)
  let pows := (range (2^j)).image (fun e => 5^e % modulus j)
  have hform : modulus j = 4*2^j := by unfold modulus; rw [pow_add]; ring
  have in_nums {x : ℕ} (hx : x < modulus j) (h4 : x%4=1) : x ∈ nums := by
    rw [hform] at hx
    have hh := Nat.mod_add_div x 4
    exact mem_image.mpr ⟨x/4, mem_range.mpr (by omega), by omega⟩
  have hsub : pows ⊆ nums := by
    intro x hx
    obtain ⟨e, _, rfl⟩ := mem_image.mp hx
    apply in_nums (Nat.mod_lt _ (by unfold modulus; positivity))
    have hd : 4 ∣ modulus j := by rw [hform]; exact dvd_mul_right _ _
    rw [Nat.mod_mod_of_dvd _ hd]
    have h := (show (5:ℕ) ≡ 1 [MOD 4] by decide).pow e
    simpa [Nat.ModEq] using h
  have hn : nums.card = 2^j := by
    dsimp only [nums]
    rw [card_image_of_injective _ (fun _ _ h => by omega), card_range]
  have he : pows.card = 2^j := by
    dsimp only [pows]
    rw [card_image_of_injOn, card_range]
    intro a ha b hb h
    exact injective_power (mem_range.mp ha) (mem_range.mp hb) h
  have same : pows = nums := eq_of_subset_of_card_le hsub (by omega)
  have hmem : p ∈ pows := same ▸ in_nums hp hp4
  simpa only [pows, mem_image, mem_range] using hmem

private noncomputable def logarithm (j p : ℕ) : ℕ :=
  if h : p < modulus j ∧ p % 4 = 1 then (log_exists h.1 h.2).choose else 0

/-- The prime labels at scale `j`. -/
def pool (j : ℕ) : Finset ℕ := (Ioc (cap (j-1)) (cap j)).filter
  (fun p => p.Prime ∧ p%12=1)

private lemma pool_spec {j p : ℕ} (hp : p ∈ pool j) :
    (cap (j-1) < p ∧ p ≤ cap j) ∧ p.Prime ∧ p%12=1 := by
  simpa only [pool, mem_filter, mem_Ioc] using hp

private lemma log_spec {j p : ℕ} (hin : p ∈ pool j) :
    logarithm j p < 2^j ∧ 5^(logarithm j p) ≡ p [MOD modulus j] := by
  obtain ⟨⟨_, hb⟩, _, h12⟩ := pool_spec hin
  have hp : p < modulus j := hb.trans_lt ((cap_le j).trans_lt (scale_lt j))
  have h4 : p%4=1 := by rw [← Nat.mod_mod_of_dvd p (by decide : 4 ∣ 12), h12]
  have h := (log_exists hp h4).choose_spec
  rw [logarithm, dif_pos ⟨hp,h4⟩]
  exact ⟨h.1, by simpa only [Nat.ModEq, Nat.mod_eq_of_lt hp] using h.2⟩

noncomputable def block (j : ℕ) : Finset ℕ := (pool j).image (fun p => 2^j + logarithm j p)

/-- Each label gives a different mark. -/
theorem block_card (j : ℕ) : (block j).card = (pool j).card := by
  unfold block
  apply card_image_of_injOn
  intro a ha b hb hab
  have hlog : logarithm j a = logarithm j b := Nat.add_left_cancel hab
  have ham := (log_spec ha).2
  rw [hlog] at ham
  exact (ham.symm.trans (log_spec hb).2).eq_of_lt_of_lt
    ((pool_spec ha).1.2.trans_lt ((cap_le j).trans_lt (scale_lt j)))
    ((pool_spec hb).1.2.trans_lt ((cap_le j).trans_lt (scale_lt j)))

theorem block_location (j : ℕ) : block j ⊆ Ico (2^j) (2^(j+1)) := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  have he := (log_spec hp).1
  rw [mem_Ico, pow_succ]
  omega

private lemma prime_divides_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : p ∣ q) : p=q :=
  ((Nat.dvd_prime hq).mp hd).resolve_left hp.ne_one

private lemma product_congruent {a b u v p q r s M : ℕ}
    (hp : 5^a ≡ p [MOD M]) (hq : 5^b ≡ q [MOD M])
    (hr : 5^u ≡ r [MOD M]) (hs : 5^v ≡ s [MOD M]) (he : a+v=b+u) : p*s ≡ q*r [MOD M] := by
  have hm := (hp.mul hs).symm
  rw [← pow_add, he, pow_add] at hm
  exact hm.trans (hq.mul hr)

private lemma self_product_bound {j p s : ℕ} (hp : p ∈ pool j) (hs : s ∈ pool j) : p*s < modulus j := by
  have hc : cap j ≤ (2^j).sqrt := Nat.div_le_self _ _
  exact (Nat.mul_le_mul ((pool_spec hp).1.2.trans hc) ((pool_spec hs).1.2.trans hc)).trans_lt
    ((Nat.sqrt_le _).trans_lt (scale_lt j))

theorem block_sidon (j : ℕ) : IsSidon (block j : Set ℕ) := by
  intro x hx y hy z hz w hw he
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hz
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hw
  have hm := product_congruent (log_spec hp).2 (log_spec hq).2
    (log_spec hr).2 (log_spec hs).2 (by omega)
  have heq := hm.eq_of_lt_of_lt (self_product_bound hp hs) (self_product_bound hq hr)
  have hd : p ∣ q*r := heq ▸ dvd_mul_right _ _
  rcases (pool_spec hp).2.1.dvd_mul.mp hd with hd | hd
  · have h := prime_divides_prime (pool_spec hp).2.1 (pool_spec hq).2.1 hd
    subst q
    have hsr := Nat.eq_of_mul_eq_mul_left (pool_spec hp).2.1.pos heq
    subst r
    exact Or.inl ⟨rfl,rfl⟩
  · have h := prime_divides_prime (pool_spec hp).2.1 (pool_spec hr).2.1 hd
    subst r
    rw [Nat.mul_comm q p] at heq
    have hsq := Nat.eq_of_mul_eq_mul_left (pool_spec hp).2.1.pos heq
    subst q
    exact Or.inr ⟨rfl,rfl⟩

private lemma cap_square_bounds (i : ℕ) :
    (4*cap i)^2 ≤ 2^i ∧ 2^i < (4*(cap i+1))^2 := by
  have lo : 4*cap i ≤ (2^i).sqrt := by unfold cap; omega
  have hi : (2^i).sqrt < 4*(cap i+1) := by unfold cap; omega
  exact ⟨Nat.le_sqrt'.mp lo,Nat.sqrt_lt'.mp hi⟩

private lemma cap_growth {i : ℕ} (hi : 1 ≤ i) :
    (cap i)^2 < 2*(cap (i-1)+1)^2 := by
  have he : (2:ℕ)^i = 2^(i-1)*2 := by
    nth_rw 1 [← Nat.sub_add_cancel hi]
    rw [pow_succ]
  have a := (cap_square_bounds i).1
  have b := (cap_square_bounds (i-1)).2
  rw [he] at a
  nlinarith only [a,b]


/-- Every possible lower partner has to pick a different upper denominator
when the prime bins are disjoint. -/
theorem lower_partner_of_equal_denominator {p q₁ q₂ r₁ r₂ s : ℕ} {K m : ℤ}
    (h1 : (p:ℤ)*s-(q₁:ℤ)*r₁=K*m) (h2 : (p:ℤ)*s-(q₂:ℤ)*r₂=K*m)
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hr2 : r₂.Prime) (sep : q₁ ≠ r₂) : q₁=q₂ := by
  have eqz : (q₁:ℤ)*r₁=(q₂:ℤ)*r₂ := by linarith only [h1,h2]
  have eq : q₁*r₁=q₂*r₂ := by exact_mod_cast eqz
  have div : q₁ ∣ q₂*r₂ := eq ▸ dvd_mul_right _ _
  rcases hq1.dvd_mul.mp div with hd | hd
  · exact ((Nat.dvd_prime hq2).mp hd).resolve_left hq1.ne_one
  · exact (sep (((Nat.dvd_prime hr2).mp hd).resolve_left hq1.ne_one)).elim

/-- A fixed numerator prime of the upper bin identifies at most one lower
partner for a fixed label. The mixed bins are narrower than the prime p. -/
theorem lower_partner_of_equal_numerator {p q₁ q₂ r s₁ s₂ : ℕ} {C : ℤ}
    (h1 : (p:ℤ)*s₁-(q₁:ℤ)*r=C) (h2 : (p:ℤ)*s₂-(q₂:ℤ)*r=C)
    (cop : p.Coprime r) (width₁ : q₁<q₂+p) (width₂ : q₂<q₁+p) : q₁=q₂ := by
  have hd : (p:ℤ) ∣ (q₂:ℤ)*r-(q₁:ℤ)*r := ⟨(s₂:ℤ)-s₁, by linarith only [h1,h2,mul_sub (p:ℤ) s₂ s₁]⟩
  have eqr : q₁*r ≡ q₂*r [MOD p] := by
    rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
    simpa only [Nat.cast_mul] using hd
  have h := eqr.cancel_right_of_coprime cop
  exact le_antisymm (h.le_of_lt_add width₁) (h.symm.le_of_lt_add width₂)


end Erdos1191ThinnedWindows

namespace Erdos1191EndpointGaps
open Finset

private theorem same_directed_endpoints (Y : Finset ℕ) (sidon : IsSidon (Y : Set ℕ))
    {a b c d : ℕ} (ha : a∈Y) (hb : b∈Y) (hc : c∈Y) (hd : d∈Y) (ne : a≠b)
    (gap : (a : ℤ)-b=(c : ℤ)-d) : a=c ∧ b=d := by
  have eq : a+d=c+b := by omega
  rcases sidon a ha c hc d hd b hb eq with yes|no
  · exact ⟨yes.1,yes.2.symm⟩
  · exact (ne no.1).elim

/-- If the two distinct left endpoints and two distinct right endpoints
belong to one Sidon ruler, their two signed gaps determine them. In
particular the gap in lengths and the signed gap between starts identify
the unordered pair of lengths. One may subtract any predicted separation
depending only on the gap in lengths. -/
theorem count_interval_positions (Y : Finset ℕ) (sidon : IsSidon (Y : Set ℕ))
    (R : Finset (ℕ×ℕ)) (start finish : ℕ → ℕ) (center : ℕ → ℤ) (E : Finset (ℕ×ℤ))
    (hit : ∀ r∈R, r.1<r.2 ∧ start r.1∈Y ∧ start r.2∈Y ∧ finish r.1∈Y ∧ finish r.2∈Y ∧
      start r.1+r.1=finish r.1 ∧ start r.2+r.2=finish r.2 ∧
      start r.1≠start r.2 ∧ finish r.1≠finish r.2)
    (window : ∀ r∈R, (r.2-r.1,(start r.2 : ℤ)-start r.1-center (r.2-r.1))∈E) :
    R.card≤E.card := by
  apply card_le_card_of_injOn (fun r => (r.2-r.1,(start r.2 : ℤ)-start r.1-center (r.2-r.1)))
  · exact window
  · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd eq
    obtain ⟨ab,sa,sb,fa,fb,ea,eb,ns,nf⟩ := hit _ hab
    obtain ⟨cd,sc,sd,fc,fd,ec,ed,_,_⟩ := hit _ hcd
    obtain ⟨len,place⟩ := Prod.mk.inj eq
    dsimp only at *
    rw [len] at place
    have left := same_directed_endpoints Y sidon sa sb sc sd ns (by omega)
    have right := same_directed_endpoints Y sidon fa fb fc fd nf (by omega)
    apply Prod.ext <;> dsimp only <;> omega

private theorem dyadic_index {k j : ℕ} (positive : 0<k) (bound : k<2^j) :
    ∃ h<j, 2^h≤k ∧ k<2^(h+1) := by
  induction j with
  | zero => simp at bound; omega
  | succ j ih =>
    by_cases small : k<2^j
    · obtain ⟨h,hj,bx,by'⟩ := ih small
      exact ⟨h,by omega,bx,by'⟩
    · exact ⟨j,Nat.lt_succ_self _,by omega,bound⟩

/-- The integer pairs (w,t) with 0<w<2^j and w*(1+|t|)≤B fit in
a set of size at most 2*j*B. Each dyadic range for w costs at most 2B. -/
theorem divisor_window (j B : ℕ) : ∃ E : Finset (ℕ×ℤ), E.card≤2*j*B ∧
    ∀ (w : ℕ) (t : ℤ), 0<w → w<2^j → w*(1+t.natAbs)≤B → (w,t)∈E := by
  let cell := fun h : ℕ => (Ico (2^h) (2^(h+1)) : Finset ℕ) ×ˢ
    (Ico (-(B/2^h : ℕ) : ℤ) ((B/2^h : ℕ) : ℤ))
  refine ⟨(range j).biUnion cell,?_,?_⟩
  · have size (h : ℕ) : (cell h).card≤2*B := by
      let D := B/2^h
      have l : (Ico (2^h) (2^(h+1)) : Finset ℕ).card=2^h := by
        rw [Nat.card_Ico,pow_succ]; omega
      have r : (Ico (-(D : ℤ)) (D : ℤ)).card=2*D := by rw [Int.card_Ico]; omega
      have cost : D*2^h≤B := Nat.div_mul_le_self .. 
      change ((Ico (2^h) (2^(h+1)) : Finset ℕ) ×ˢ Ico (-(D : ℤ)) (D : ℤ)).card≤2*B
      rw [card_product,l,r]; nlinarith only [cost]
    calc
      _ ≤ ∑ h∈range j,(cell h).card := card_biUnion_le
      _ ≤ ∑ _h∈range j,2*B := sum_le_sum (fun h _ => size h)
      _ = _ := by simp; ring
  · intro w t pos hi paid
    obtain ⟨h,hj,low,high⟩ := dyadic_index pos hi
    have small : (1+t.natAbs)*2^h≤B := (Nat.mul_le_mul_left (1+t.natAbs) low).trans
      ((Nat.mul_comm ..).le.trans paid)
    have abs := (Nat.le_div_iff_mul_le (show 0<(2 : ℕ)^h by positivity)).mpr small
    have both : -(t.natAbs : ℤ)≤t ∧ t≤(t.natAbs : ℤ) := by
      rw [Int.natCast_natAbs]; exact ⟨neg_abs_le _,le_abs_self _⟩
    exact mem_biUnion.mpr ⟨h,mem_range.mpr hj,mem_product.mpr ⟨mem_Ico.mpr ⟨low,high⟩,
      mem_Ico.mpr ⟨by omega,by omega⟩⟩⟩

/-- At every horizon, the same-label pairs in this range satisfy a
square-root-size bound on taking B equal to the upper cap times any
fixed polynomial. The predicted separation may vary with the length gap. -/
theorem product_position_bound (j B : ℕ) (Y : Finset ℕ) (sidon : IsSidon (Y : Set ℕ))
    (R : Finset (ℕ×ℕ)) (start finish : ℕ → ℕ) (center : ℕ → ℤ)
    (hit : ∀ r∈R, r.1<r.2 ∧ start r.1∈Y ∧ start r.2∈Y ∧ finish r.1∈Y ∧ finish r.2∈Y ∧
      start r.1+r.1=finish r.1 ∧ start r.2+r.2=finish r.2 ∧
      start r.1≠start r.2 ∧ finish r.1≠finish r.2)
    (paid : ∀ r∈R, r.2-r.1<2^j ∧ (r.2-r.1)*(1+((start r.2 : ℤ)-start r.1-center (r.2-r.1)).natAbs)≤B) :
    R.card≤2*j*B := by
  obtain ⟨E,size,contains⟩ := divisor_window j B
  apply (count_interval_positions Y sidon R start finish center E hit ?_).trans size
  exact fun r hr => contains _ _ (Nat.sub_pos_of_lt (hit r hr).1) (paid r hr).1 (paid r hr).2

end Erdos1191EndpointGaps

namespace Erdos1191ThinnedWindows
open Finset

/-- A witness uses the ordinary representatives of both base-five
logarithms and the exact signed determinant label. -/
def endpointHit (i j d p q r s : ℕ) (m : ℤ) : Prop :=
  p∈pool i ∧ q∈pool i ∧ r∈pool j ∧ s∈pool j ∧
    logarithm i q+d=logarithm i p ∧ logarithm j s+d=logarithm j r ∧
    (p : ℤ)*s-(q : ℤ)*r=12*(2 : ℤ)^i*m

private theorem cap_lt_twice {i p : ℕ} (hi : 1 ≤ i) (hp : p∈pool i) : cap i<2*p := by
  have bound := (cap_growth hi).trans_le (Nat.mul_le_mul_left 2
    (Nat.pow_le_pow_left (pool_spec hp).1.1 2))
  by_contra! h
  have square := Nat.pow_le_pow_left h 2
  nlinarith only [bound,square]

private theorem separated_primes {i j p r : ℕ} (stage : i<j) (hp : p∈pool i) (hr : r∈pool j) :
    p<r := ((pool_spec hp).1.2.trans (cap_mono (show i≤j-1 by omega))).trans_lt (pool_spec hr).1.1

private theorem log_inj {j p q : ℕ} (hp : p∈pool j) (hq : q∈pool j)
    (same : logarithm j p=logarithm j q) : p=q := by
  have h := (log_spec hp).2
  rw [same] at h
  exact (h.symm.trans (log_spec hq).2).eq_of_lt_of_lt
    ((pool_spec hp).1.2.trans_lt ((cap_le j).trans_lt (scale_lt j)))
    ((pool_spec hq).1.2.trans_lt ((cap_le j).trans_lt (scale_lt j)))

/-- Distinct lengths sharing an actual signed lower-prime label have
different upper numerators and different upper denominators. -/
theorem true_twins_separate {i j d e p q v r s a b : ℕ} {m : ℤ}
    (hi : 1 ≤ i) (stage : i<j) (apart : d<e)
    (first : endpointHit i j d p q r s m) (second : endpointHit i j e p v a b m) :
    s≠b ∧ r≠a := by
  obtain ⟨hp,hq,hr,_,lower,_,det⟩ := first
  obtain ⟨_,hv,ha,_,lower',_,det'⟩ := second
  have distinct : q≠v := by rintro rfl; omega
  constructor
  · rintro rfl
    apply distinct
    exact lower_partner_of_equal_denominator det det' (pool_spec hq).2.1 (pool_spec hv).2.1
      (pool_spec ha).2.1 (separated_primes stage hq ha).ne
  · rintro rfl
    apply distinct
    have cop := (Nat.coprime_primes (pool_spec hp).2.1 (pool_spec hr).2.1).mpr
      (separated_primes stage hp hr).ne
    have w₁ := cap_lt_twice hi hp
    have w₂ := cap_lt_twice hi hv
    have w₃ := cap_lt_twice hi hq
    have c₁ := (pool_spec hq).1.2
    have c₂ := (pool_spec hv).1.2
    exact lower_partner_of_equal_numerator det det' cop (by omega) (by omega)

/-- A uniform bound for genuine same-label pairs whose length gap times
one plus the error in the predicted separation of their upper starts is
at most B. The centers are arbitrary, even separately for each gap. -/
theorem true_position_count {i j : ℕ} (hi : 1 ≤ i) (stage : i<j) (B : ℕ)
    (R : Finset (ℕ×ℕ)) (p q r s : ℕ → ℕ) (m : ℕ → ℤ) (center : ℕ → ℤ)
    (witness : ∀ x∈R, x.1<x.2 ∧ p x.1=p x.2 ∧ m x.1=m x.2 ∧
      endpointHit i j x.1 (p x.1) (q x.1) (r x.1) (s x.1) (m x.1) ∧
      endpointHit i j x.2 (p x.2) (q x.2) (r x.2) (s x.2) (m x.2))
    (product : ∀ x∈R, (x.2-x.1)*(1+((logarithm j (s x.2) : ℤ)-logarithm j (s x.1)-
      center (x.2-x.1)).natAbs)≤B) : R.card≤2*j*B := by
  let start := fun d => 2^j+logarithm j (s d)
  let finish := fun d => 2^j+logarithm j (r d)
  have inside {a : ℕ} (ha : a∈pool j) : 2^j+logarithm j a∈block j := mem_image.mpr ⟨a,ha,rfl⟩
  apply Erdos1191EndpointGaps.product_position_bound j B (block j) (block_sidon j) R start finish center
  · intro x hx
    obtain ⟨lt,pair,carry,one,two⟩ := witness x hx
    have second := two
    rw [←pair,←carry] at second
    obtain ⟨ns,nr⟩ := true_twins_separate hi stage lt one second
    obtain ⟨_,_,hr,hs,_,eq,_⟩ := one
    obtain ⟨_,_,hr',hs',_,eq',_⟩ := two
    refine ⟨lt,inside hs,inside hs',inside hr,inside hr',?_,?_,?_,?_⟩
    · dsimp only [start,finish]; omega
    · dsimp only [start,finish]; omega
    · exact fun h => ns (log_inj hs hs' (Nat.add_left_cancel h))
    · exact fun h => nr (log_inj hr hr' (Nat.add_left_cancel h))
  · intro x hx
    have right := (witness x hx).2.2.2.2
    obtain ⟨_,_,hr,_,_,eq,_⟩ := right
    have height := (log_spec hr).1
    refine ⟨by omega,?_⟩
    simpa only [start,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,add_sub_add_left_eq_sub] using product x hx

/-- On the three-quarter diagonal the original U_j times a polynomial
bound holds on this range of genuine same-label pairs, at all j≥2. -/
theorem fixed_diagonal_position_bound (j A : ℕ) (hj : 2≤j)
    (R : Finset (ℕ×ℕ)) (p q r s : ℕ → ℕ) (m : ℕ → ℤ) (center : ℕ → ℤ)
    (witness : ∀ x∈R, 2^(j/2)*(j+1)^2≤x.1 ∧ x.1<x.2 ∧ p x.1=p x.2 ∧ m x.1=m x.2 ∧
      endpointHit (3*j/4) j x.1 (p x.1) (q x.1) (r x.1) (s x.1) (m x.1) ∧
      endpointHit (3*j/4) j x.2 (p x.2) (q x.2) (r x.2) (s x.2) (m x.2))
    (product : ∀ x∈R, (x.2-x.1)*(1+((logarithm j (s x.2) : ℤ)-logarithm j (s x.1)-
      center (x.2-x.1)).natAbs)≤cap j*(j+1)^A) :
    R.card≤2*cap j*(j+1)^(A+1) := by
  have estimate := true_position_count (i:=3*j/4) (j:=j) (by omega) (by omega)
    _ R p q r s m center (fun x hx => (witness x hx).2) product
  calc
    _ ≤ _ := estimate
    _ ≤ 2*(j+1)*(cap j*(j+1)^A) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.le_succ j))
    _ = _ := by rw [pow_succ]; ring

/-- After counting the pairs inside the product range, the only
remaining charge is the number of genuine pairs outside it. -/
theorem remaining_position_pairs (j A : ℕ) (hj : 2≤j)
    (R E : Finset (ℕ×ℕ)) (p q r s : ℕ → ℕ) (m : ℕ → ℤ) (center : ℕ → ℤ)
    (witness : ∀ x∈R, 2^(j/2)*(j+1)^2≤x.1 ∧ x.1<x.2 ∧ p x.1=p x.2 ∧ m x.1=m x.2 ∧
      endpointHit (3*j/4) j x.1 (p x.1) (q x.1) (r x.1) (s x.1) (m x.1) ∧
      endpointHit (3*j/4) j x.2 (p x.2) (q x.2) (r x.2) (s x.2) (m x.2))
    (cover : ∀ x∈R, x∉E → (x.2-x.1)*(1+((logarithm j (s x.2) : ℤ)-logarithm j (s x.1)-
      center (x.2-x.1)).natAbs)≤cap j*(j+1)^A) :
    R.card≤E.card+2*cap j*(j+1)^(A+1) := by
  have bound := fixed_diagonal_position_bound j A hj (R\E) p q r s m center
    (fun x hx => witness x (mem_sdiff.mp hx).1)
    (fun x hx => cover x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)
  calc
    _ ≤ (E∪(R\E)).card := card_le_card (fun x hx => by
      by_cases he : x∈E
      · exact mem_union_left _ he
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,he⟩))
    _ ≤ E.card+(R\E).card := card_union_le .. 
    _ ≤ _ := Nat.add_le_add_left bound _

end Erdos1191ThinnedWindows

namespace Erdos1191ReciprocalChords
open Finset

/-- Two directed differences on the graph of field inversion determine
their endpoints up to reversing and negating the ordered pair. -/
theorem inverse_chord_fiber {K : Type*} [Field K] {x y u v : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (apart : x ≠ y)
    (first : y-x=v-u) (second : y⁻¹-x⁻¹=v⁻¹-u⁻¹) :
    (x=u ∧ y=v) ∨ (x= -v ∧ y= -u) := by
  have diff : y⁻¹-x⁻¹ ≠ 0 := sub_ne_zero.mpr (fun h => apart (inv_injective h.symm))
  have id₁ : (y⁻¹-x⁻¹)*(x*y)=x-y := by field_simp
  have id₂ : (v⁻¹-u⁻¹)*(u*v)=u-v := by field_simp
  have prod : x*y=u*v := by
    apply mul_left_cancel₀ diff
    calc
      _ = x-y := id₁
      _ = u-v := by linear_combination -first
      _ = (y⁻¹-x⁻¹)*(u*v) := second ▸ id₂.symm
  have factor : (x-u)*(x+v)=0 := by linear_combination prod-x*first
  rcases mul_eq_zero.mp factor with h|h
  · left; constructor
    · linear_combination h
    · linear_combination h+first
  · right; constructor
    · linear_combination h
    · linear_combination h+first

/-- This bound counts across all choices of the signed carry of a record. -/
theorem inverse_chord_count {K α : Type*} [Field K] [DecidableEq K] [DecidableEq α]
    (R : Finset α) (x y : α → K) (E : Finset (K×K))
    (valid : ∀ z∈R, x z≠0 ∧ y z≠0 ∧ x z≠y z)
    (unique : Set.InjOn (fun z => (x z,y z)) R)
    (inCode : ∀ z∈R, (y z-x z,(y z)⁻¹-(x z)⁻¹)∈E) : R.card≤2*E.card := by
  classical
  let code := fun z => (y z-x z,(y z)⁻¹-(x z)⁻¹)
  have small (t : K×K) : (R.filter (fun z => code z=t)).card≤2 := by
    let S := R.filter (fun z => code z=t)
    by_cases empty : S.Nonempty
    · obtain ⟨a,ha⟩ := empty
      have para := valid a (mem_filter.mp ha).1
      let P : Finset (K×K) := {(x a,y a),(-y a,-x a)}
      have inj : S.card≤P.card := by
        apply card_le_card_of_injOn (fun z => (x z,y z))
        · intro z hz
          have info := valid z (mem_filter.mp hz).1
          have cs : code z=code a := (mem_filter.mp hz).2.trans (mem_filter.mp ha).2.symm
          rcases inverse_chord_fiber info.1 info.2.1 para.1 para.2.1 info.2.2
            (congrArg Prod.fst cs) (congrArg Prod.snd cs) with h|h <;> simp [P,h.1,h.2]
        · exact fun z hz w hw eq => unique (mem_filter.mp hz).1 (mem_filter.mp hw).1 eq
      exact inj.trans ((card_insert_le ..).trans (by simp))
    · exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp empty)).le.trans (by decide)
  calc
    R.card = ∑ t∈E,(R.filter (fun z => code z=t)).card := card_eq_sum_card_fiberwise inCode
    _ ≤ ∑ _t∈E,2 := sum_le_sum (fun t _ => small t)
    _ = _ := by simp [mul_comm]
end Erdos1191ReciprocalChords

namespace Erdos1191ThinnedWindows
open Finset

private theorem partner_mod_inj {i p q v : ℕ} (hi : 1 ≤ i)
    (hp : p∈pool i) (hq : q∈pool i) (hv : v∈pool i)
    (eq : (q : ZMod p)=(v : ZMod p)) : q=v := by
  have a := cap_lt_twice hi hp
  have b := cap_lt_twice hi hq
  have c := cap_lt_twice hi hv
  have d := (pool_spec hq).1.2
  have e := (pool_spec hv).1.2
  have congr := (ZMod.natCast_eq_natCast_iff ..).mp eq
  have dvd := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr congr.symm)
  have zero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (by
    rw [Int.natAbs_natCast]
    omega)
  omega

private theorem nonzero_prime_residue {q p : ℕ}
    (hp : p.Prime) (hq : q.Prime) (diff : p≠q) : (q : ZMod p)≠0 := by
  intro h
  exact diff (prime_divides_prime hp hq ((ZMod.natCast_eq_zero_iff ..).mp h))

/-- At shift zero, divide the actual upper numerator residue by the signed
determinant factor to recover the inverse of the lower partner modulo p. -/
theorem zero_numerator_residue {i j d p q r s : ℕ} [Fact p.Prime] {m : ℤ}
    (stage : i<j) (long : 0<d) (hit : endpointHit i j d p q r s m) :
    (q : ZMod p)≠0 ∧ (r : ZMod p)/(-(12*(2 : ZMod p)^i*(m : ZMod p)))=(q : ZMod p)⁻¹ := by
  obtain ⟨hp,hq,hr,_,low,_,det⟩ := hit
  have qne : p≠q := by rintro rfl; omega
  have qu := nonzero_prime_residue (pool_spec hp).2.1 (pool_spec hq).2.1 qne
  have ru := nonzero_prime_residue (pool_spec hp).2.1 (pool_spec hr).2.1 (separated_primes stage hp hr).ne
  have z := congrArg (fun n : ℤ => (n : ZMod p)) det
  push_cast at z
  simp only [ZMod.natCast_self,zero_mul,zero_sub] at z
  have prod : (q : ZMod p)*r = -(12*(2 : ZMod p)^i*(m : ZMod p)) := by linear_combination -z
  refine ⟨qu,?_⟩
  rw [←prod]
  field_simp

/-- Each allowed directed difference of normalized upper prime residues,
together with the lower-partner difference, pays for at most two genuine
pairs at an anchor, even when the common carry varies between pairs. -/
theorem zero_prime_chord_bound {i j p : ℕ} [Fact p.Prime] (hi : 1 ≤ i) (stage : i<j)
    (R : Finset (ℕ×ℕ)) (q r s : ℕ→ℕ) (m : ℕ→ℤ) (E : Finset (ZMod p×ZMod p))
    (hit : ∀ z∈R, 0<z.1 ∧ z.1<z.2 ∧ m z.1=m z.2 ∧
      endpointHit i j z.1 p (q z.1) (r z.1) (s z.1) (m z.1) ∧
      endpointHit i j z.2 p (q z.2) (r z.2) (s z.2) (m z.2))
    (codes : ∀ z∈R, ((q z.2 : ZMod p)-q z.1,
      ((r z.2 : ZMod p)-r z.1)/(-(12*(2 : ZMod p)^i*(m z.1 : ZMod p))))∈E) :
    R.card≤2*E.card := by
  classical
  by_cases hn : R.Nonempty
  · obtain ⟨z,hz⟩ := hn
    have hp := (hit z hz).2.2.2.1.1
    apply Erdos1191ReciprocalChords.inverse_chord_count R
      (fun z => (q z.1 : ZMod p)) (fun z => (q z.2 : ZMod p)) E
    · intro u hu
      obtain ⟨pos,lt,_,one,two⟩ := hit u hu
      refine ⟨(zero_numerator_residue stage pos one).1,(zero_numerator_residue stage (pos.trans lt) two).1,?_⟩
      intro same
      have eq := partner_mod_inj hi hp one.2.1 two.2.1 same
      have l₁ := one.2.2.2.2.1
      have l₂ := two.2.2.2.2.1
      rw [eq] at l₁
      omega
    · intro u hu v hv eq
      obtain ⟨_,_,_,one,two⟩ := hit u hu
      obtain ⟨_,_,_,three,four⟩ := hit v hv
      have a := partner_mod_inj hi hp one.2.1 three.2.1 (congrArg Prod.fst eq)
      have b := partner_mod_inj hi hp two.2.1 four.2.1 (congrArg Prod.snd eq)
      have ha := one.2.2.2.2.1
      have hb := two.2.2.2.2.1
      have hc := three.2.2.2.2.1
      have hd := four.2.2.2.2.1
      rw [a] at ha
      rw [b] at hb
      exact Prod.ext (by omega) (by omega)
    · intro u hu
      obtain ⟨pos,lt,eq,one,two⟩ := hit u hu
      have h₁ := (zero_numerator_residue stage pos one).2
      have h₂ := (zero_numerator_residue stage (pos.trans lt) two).2
      have entry := codes u hu
      rw [←eq] at h₂
      simpa only [sub_div,h₁,h₂] using entry
  · rw [not_nonempty_iff_eq_empty.mp hn]
    simp

/-- The first displacement may have either sign. The center for the
second displacement can depend on the first and on the anchor prime. -/
theorem centered_chord_set (j B p : ℕ) (center : ZMod p → ZMod p) :
    ∃ E : Finset (ZMod p×ZMod p), E.card≤4*j*B ∧
      ∀ (h k : ZMod p) (w t : ℤ), (w : ZMod p)=h → center h+t=k →
        0<w.natAbs → w.natAbs<2^j → w.natAbs*(1+t.natAbs)≤B → (h,k)∈E := by
  classical
  obtain ⟨W,bound,contains⟩ := Erdos1191EndpointGaps.divisor_window j B
  let plus := fun z : ℕ×ℤ => ((z.1 : ZMod p),center (z.1 : ZMod p)+(z.2 : ZMod p))
  let minus := fun z : ℕ×ℤ => (-(z.1 : ZMod p),center (-(z.1 : ZMod p))+(z.2 : ZMod p))
  refine ⟨W.image plus ∪ W.image minus,?_,?_⟩
  · calc
      _ ≤ (W.image plus).card+(W.image minus).card := card_union_le ..
      _ ≤ W.card+W.card := Nat.add_le_add card_image_le card_image_le
      _ ≤ 4*j*B := by nlinarith only [bound]
  · intro h k w t wh tk pos hi size
    have mem := contains w.natAbs t pos hi size
    by_cases sign : 0≤w
    · have e : (w.natAbs : ℤ)=w := (Int.natCast_natAbs w).trans (abs_of_nonneg sign)
      have eql : (w.natAbs : ZMod p)=h := by rw [←wh,←e]; simp
      exact mem_union_left _ (mem_image.mpr ⟨_,mem,Prod.ext eql (by simpa only [plus,eql] using tk)⟩)
    · have e : -(w.natAbs : ℤ)=w := by rw [Int.natCast_natAbs,abs_of_neg (lt_of_not_ge sign),neg_neg]
      have eql : -(w.natAbs : ZMod p)=h := by rw [←wh,←e]; simp
      exact mem_union_right _ (mem_image.mpr ⟨_,mem,Prod.ext eql (by simpa only [minus,eql] using tk)⟩)

/-- Summing the two-preimage estimate over the actual lower prime pool
allows the upper cap divided by the lower cap many residue differences
per anchor, times any fixed polynomial. -/
theorem diagonal_chord_budget (j A : ℕ)
    (R : ℕ→Finset (ℕ×ℕ)) (cost : ℕ→ℕ)
    (bounded : ∀ p∈pool (3*j/4), (R p).card≤2*cost p)
    (sparse : ∀ p∈pool (3*j/4), cost p≤(cap j/cap (3*j/4))*(j+1)^A) :
    (∑ p∈pool (3*j/4),(R p).card)≤2*cap j*(j+1)^A := by
  let i := 3*j/4
  have pool_size : (pool i).card≤cap i := by
    have incl : pool i⊆Icc 1 (cap i) := fun p hp =>
      mem_Icc.mpr ⟨(pool_spec hp).2.1.pos,(pool_spec hp).1.2⟩
    simpa using card_le_card incl
  change (∑ p∈pool i,(R p).card)≤_
  calc
    _ ≤ ∑ _p∈pool i,2*((cap j/cap i)*(j+1)^A) := sum_le_sum
      (fun p hp => (bounded p hp).trans (Nat.mul_le_mul_left 2 (sparse p hp)))
    _ = 2*((pool i).card*(cap j/cap i))*(j+1)^A := by simp; ring
    _ ≤ 2*(cap i*(cap j/cap i))*(j+1)^A := by gcongr
    _ ≤ 2*cap j*(j+1)^A := by
      have pay : cap i*(cap j/cap i)≤cap j := by simpa [mul_comm] using Nat.div_mul_le_self (cap j) (cap i)
      gcongr
end Erdos1191ThinnedWindows

/- # Collision counts at a common additive displacement of upper logarithms -/

namespace Erdos1191CommonOffset
open Finset

abbrev Record := (ℕ×ℕ)×(ℕ×ℕ)

def code (L : ℕ) (z : ℕ×ℕ) : ZMod L := (z.1 : ZMod L)+z.2

def forward (X Y : Finset ℕ) (L : ℕ) : Finset Record :=
  (((X×ˢY)×ˢ(X×ˢY))).filter (fun z => code L z.1=code L z.2 ∧ z.2.1<z.1.1)

def length (z : Record) : ℕ := z.1.1-z.2.1

def offset (z : Record) : ℤ := (z.2.2 : ℤ)-z.1.2-((z.1.1 : ℤ)-z.2.1)

def batch (X Y : Finset ℕ) (L : ℕ) (h : ℤ) :=
  (forward X Y L).filter (fun z => offset z=h)

def longCount (X Y : Finset ℕ) (L t : ℕ) (h : ℤ) :=
  ((batch X Y L h).filter (fun z => t≤length z)).card

def SidonDifferences (S : Finset ℕ) : Prop :=
  ∀ a∈S, ∀ b∈S, ∀ c∈S, ∀ d∈S, a≠b → a+d=c+b → a=c ∧ b=d

private theorem details {X Y : Finset ℕ} {L : ℕ} {z : Record} (hz : z∈forward X Y L) :
    (((z.1.1∈X ∧ z.1.2∈Y) ∧ z.2.1∈X ∧ z.2.2∈Y) ∧
      code L z.1=code L z.2 ∧ z.2.1<z.1.1) := by
  simpa only [forward,mem_filter,mem_product] using hz

/-- An upper residue modulo L identifies the numerical prime when the prime
is smaller than 4L. Only injectivity of upper residues is used here. -/
theorem modular_energy (X Y : Finset ℕ) (L : ℕ) [NeZero L]
    (upper : Set.InjOn (fun n : ℕ => (n : ZMod L)) Y) :
    (X.card*Y.card)^2 ≤ L*(X.card*Y.card+2*(forward X Y L).card) := by
  classical
  let S := X×ˢY
  let E := (S×ˢS).filter (fun z => code L z.1=code L z.2)
  let n := fun k : ZMod L => (S.filter (fun z => code L z=k)).card
  have first : S.card=∑ k,n k := card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  have squares : E.card=∑ k,(n k)^2 := by
    have fiber (k : ZMod L) : E.filter (fun z => code L z.1=k)=
        (S.filter (fun z => code L z=k))×ˢ(S.filter (fun z => code L z=k)) := by
      ext ⟨x,y⟩
      simp only [E,mem_filter,mem_product]
      grind
    calc
      _ = ∑ k : ZMod L,(E.filter (fun z => code L z.1=k)).card :=
        card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
      _ = _ := by simp only [fiber,card_product,n,pow_two]
  have cs : S.card^2≤L*E.card := by
    rw [first,squares]
    simpa using (sq_sum_le_card_mul_sum_sq (s:=univ) (f:=n))
  let D := E.filter (fun z => z.1.1=z.2.1)
  let O := E.filter (fun z => z.1.1≠z.2.1)
  have decomp : D.card+O.card=E.card := card_filter_add_card_filter_not ..
  have diag : D.card=S.card := by
    refine card_bij' (fun z _ => z.1) (fun z _ => (z,z)) ?_ ?_ ?_ ?_
    · intro z hz
      exact (mem_product.mp (mem_filter.mp (mem_filter.mp hz).1).1).1
    · intro z hz
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hz,hz⟩,rfl⟩,rfl⟩
    · rintro ⟨⟨x,s⟩,⟨y,u⟩⟩ hz
      obtain ⟨hz,xy⟩ := mem_filter.mp hz
      obtain ⟨hs,same⟩ := mem_filter.mp hz
      change x=y at xy
      subst y
      change (x : ZMod L)+s=x+u at same
      have eq := upper (mem_product.mp (mem_product.mp hs).1).2
        (mem_product.mp (mem_product.mp hs).2).2 (add_left_cancel same)
      change s=u at eq
      subst u
      rfl
    · intro _ _; rfl
  have pos : O.filter (fun z => z.2.1<z.1.1)=forward X Y L := by
    ext z
    simp only [O,E,S,forward,mem_filter]
    grind
  have neg : (O.filter (fun z => ¬z.2.1<z.1.1)).card=(forward X Y L).card := by
    refine card_bij' (fun z _ => (z.2,z.1)) (fun z _ => (z.2,z.1)) ?_ ?_ ?_ ?_
    · intro z hz
      simp only [O,E,S,forward,mem_filter,mem_product] at hz ⊢
      grind
    · intro z hz
      simp only [O,E,S,forward,mem_filter,mem_product] at hz ⊢
      grind
    · intro _ _; rfl
    · intro _ _; rfl
  have partition := card_filter_add_card_filter_not (s:=O) (p:=fun z => z.2.1<z.1.1)
  rw [pos,neg] at partition
  have size : S.card=X.card*Y.card := card_product ..
  rw [diag,size] at decomp
  rw [size] at cs
  have id : E.card=X.card*Y.card+2*(forward X Y L).card := by omega
  rwa [id] at cs

/-- Every collision retains the exact common integer determinant condition
whenever L is a multiple of the lower period. -/
theorem offset_multiple {X Y : Finset ℕ} {L : ℕ} {z : Record} (hz : z∈forward X Y L) :
    (L : ℤ)∣offset z := by
  have eq := (details hz).2.1
  change (z.1.1 : ZMod L)+z.1.2=z.2.1+z.2.2 at eq
  have cast : (offset z : ZMod L)=0 := by
    unfold offset
    push_cast
    linear_combination -eq
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp cast

/-- When both upper residues come from one half of the residue interval,
their positive lower gap is realized as an ordinary truncated difference. -/
theorem unwrap_one_half {L W b x y d : ℕ} (period : L=2*W) (lt : d<W)
    (lo : b≤x) (hi : x<b+W) (lo' : b≤y) (hi' : y<b+W)
    (congr : (x : ZMod L)-y=d) : x=y+d := by
  have cast : (((x : ℤ)-y-d : ℤ) : ZMod L)=0 := by push_cast; rw [congr,sub_self]
  have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp cast
  have zero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (by rw [Int.natAbs_natCast]; omega)
  omega

/-- At any fixed logarithmic displacement, an ordinary lower length
determines all four endpoints including the two upper primes. -/
theorem fixed_offset_injective {X Y : Finset ℕ} {L : ℕ}
    (lower : Set.InjOn (fun n : ℕ => (n : ZMod L)) X)
    (sidX : SidonDifferences X) (sidY : SidonDifferences Y) (h : ℤ) :
    Set.InjOn length (batch X Y L h) := by
  intro z hz w hw same
  obtain ⟨hz,ohz⟩ := mem_filter.mp hz
  obtain ⟨hw,ohw⟩ := mem_filter.mp hw
  obtain ⟨⟨⟨zx,zs⟩,zy,zu⟩,eq,lt⟩ := details hz
  obtain ⟨⟨⟨wx,ws⟩,wy,wu⟩,_,lt'⟩ := details hw
  have low := sidX _ zx _ zy _ wx _ wy (ne_of_gt lt) (by unfold length at same; omega)
  have upper_ne : z.2.2≠z.1.2 := by
    intro identical
    change (z.1.1 : ZMod L)+z.1.2=z.2.1+z.2.2 at eq
    rw [identical] at eq
    exact (ne_of_gt lt) (lower zx zy (add_right_cancel eq))
  unfold offset at ohz ohw
  obtain ⟨a,b⟩ := low
  have up := sidY _ zu _ zs _ wu _ ws upper_ne (by omega)
  exact Prod.ext (Prod.ext a up.2) (Prod.ext b up.1)

private theorem batch_bound {X Y : Finset ℕ} {L t : ℕ} {h : ℤ}
    (inj : Set.InjOn length (batch X Y L h)) :
    (batch X Y L h).card≤t+longCount X Y L t h ∧ (batch X Y L h).card≤X.card^2 := by
  let A := batch X Y L h
  have split := card_filter_add_card_filter_not (s:=A) (p:=fun z => t≤length z)
  have short : (A.filter (fun z => ¬t≤length z)).card≤(range t).card := by
    apply card_le_card_of_injOn length
    · exact fun z hz => mem_range.mpr (lt_of_not_ge (mem_filter.mp hz).2)
    · exact fun z hz w hw eq => inj (mem_filter.mp hz).1 (mem_filter.mp hw).1 eq
  rw [card_range] at short
  constructor
  · change A.card≤t+(A.filter (fun z => t≤length z)).card
    omega
  · rw [sq,←card_product]
    apply card_le_card_of_injOn (fun z : Record => (z.1.1,z.2.1))
    · intro z hz
      have f := (details (mem_filter.mp hz).1).1
      exact mem_product.mpr ⟨f.1.1,f.2.1⟩
    · intro z hz w hw same
      apply inj hz hw
      exact congrArg (fun x : ℕ×ℕ => x.1-x.2) same

/-- If few offsets exceed n long lengths, their exceptional contribution
is bounded by the number of pairs in the lower block. -/
theorem common_offset_count (X Y : Finset ℕ) (L t n : ℕ) [NeZero L] (H : Finset ℤ)
    (lower : Set.InjOn (fun a : ℕ => (a : ZMod L)) X)
    (upper : Set.InjOn (fun a : ℕ => (a : ZMod L)) Y)
    (sidX : SidonDifferences X) (sidY : SidonDifferences Y)
    (span : ∀ z∈forward X Y L, offset z∈H) :
    (X.card*Y.card)^2 ≤ L*(X.card*Y.card+2*(H.card*(t+n)+
      (H.filter (fun h => n<longCount X Y L t h)).card*X.card^2)) := by
  classical
  let f := fun h => (batch X Y L h).card
  let good := H.filter (fun h => n<longCount X Y L t h)
  have part : (forward X Y L).card=∑ h∈H,f h := card_eq_sum_card_fiberwise span
  have pay : ∀ h∈H,f h≤(t+n)+(if h∈good then X.card^2 else 0) := by
    intro h hh
    have b := batch_bound (t:=t) (fixed_offset_injective lower sidX sidY h)
    by_cases hg : h∈good
    · rw [if_pos hg]
      exact b.2.trans (Nat.le_add_left ..)
    · rw [if_neg hg,add_zero]
      have lim : longCount X Y L t h≤n := by
        by_contra! bad
        exact hg (mem_filter.mpr ⟨hh,bad⟩)
      exact b.1.trans (Nat.add_le_add_left lim _)
  have total : (forward X Y L).card≤H.card*(t+n)+good.card*X.card^2 := by
    rw [part]
    have sub : good⊆H := filter_subset _ _
    have meet : H∩good=good := inter_eq_right.mpr sub
    exact (sum_le_sum pay).trans_eq (by simp [sum_add_distrib,meet])
  exact (modular_energy X Y L upper).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 total) _))

theorem many_good_offsets {a b L n t E G : ℕ} (positive : 0<a) (size : 4*L≤a*b)
    (loss : 4*L*E*(t+n)≤(a*b)^2)
    (energy : (a*b)^2≤L*(a*b+2*(E*(t+n)+G*a^2))) :
    b^2≤8*L*G := by
  apply Nat.le_of_mul_le_mul_left (c:=a^2)
  · nlinarith only [energy,loss,Nat.mul_le_mul_right (a*b) size]
  · positivity

/-- Many distinct lengths at one displacement force repeated exact
signed labels at that same displacement. -/
theorem pairs_at_one_offset {α β : Type*} [DecidableEq α] [DecidableEq β]
    (D : Finset α) (K : Finset β) (label : α→β)
    (valid : ∀ d∈D, label d∈K) (dense : 2*K.card≤D.card) :
    D.card^2≤4*K.card*(∑ k∈K,((D.filter (fun d => label d=k)).card).choose 2) := by
  let f := fun k => (D.filter (fun d => label d=k)).card
  have id (n : ℕ) : n^2=n+2*n.choose 2 := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.choose_succ_succ n 1,Nat.choose_one_right]
      nlinarith only [ih]
  have count : D.card=∑ k∈K,f k := card_eq_sum_card_fiberwise valid
  have cs : D.card^2≤K.card*(D.card+2*∑ k∈K,(f k).choose 2) := by
    have c : (∑ k∈K,f k)^2≤K.card*∑ k∈K,(f k)^2 := sq_sum_le_card_mul_sum_sq
    calc
      _ ≤ K.card*∑ k∈K,(f k)^2 := count ▸ c
      _ = _ := by simp only [id,sum_add_distrib,←mul_sum,←count]
  change D.card^2≤4*K.card*(∑ k∈K,(f k).choose 2)
  nlinarith only [cs,Nat.mul_le_mul_right D.card dense]

end Erdos1191CommonOffset

namespace Erdos1191ThinnedWindows
open Finset
/-- The possible labels for any nonzero integer carry allowed by the
numerical size bounds, including carries with a rational upper numerator. -/
def candidateLabels (i j : ℕ) : Finset (ℕ×ℤ) :=
  let C : ℕ := cap i*cap j/(12*2^i)
  (Icc 1 (cap i)) ×ˢ ((Icc (-(C : ℤ)) (C : ℤ)).erase 0)

theorem candidate_label_budget (i j : ℕ) : 96*(candidateLabels i j).card≤cap j := by
  let U := cap i
  let V := cap j
  let M := (2 : ℕ)^i
  let C := U*V/(12*M)
  have zero : (0 : ℤ)∈Icc (-(C : ℤ)) (C : ℤ) :=
    mem_Icc.mpr ⟨neg_nonpos.mpr (Int.natCast_nonneg C),Int.natCast_nonneg C⟩
  have signed : ((Icc (-(C : ℤ)) (C : ℤ)).erase 0).card=2*C := by
    rw [card_erase_of_mem zero,Int.card_Icc]
    omega
  have total : (candidateLabels i j).card=U*(2*C) := by
    change ((Icc 1 U) ×ˢ ((Icc (-(C : ℤ)) (C : ℤ)).erase 0)).card=_
    rw [card_product,signed,Nat.card_Icc]
    simp
  rw [total]
  by_cases zeroU : U=0
  · simp [zeroU]
  have bound : 12*M*C≤U*V := Nat.mul_div_le .. 
  have square : (4*U)^2≤M := (cap_square_bounds i).1
  have lifted := Nat.mul_le_mul_right (12*C) square
  have paid : U*(96*(U*(2*C)))≤U*V := by nlinarith only [bound,lifted]
  exact Nat.le_of_mul_le_mul_left paid (Nat.pos_of_ne_zero zeroU)

/-- An integer denominator in the upper numerical window, with the
corresponding rational numerator in the same window, guarantees that
the signed label is in the original universal label budget. -/
theorem numerical_label_mem {i j p q : ℕ} {m s : ℤ} (hp : p∈pool i) (hq : q∈pool i)
    (nonzero : m≠0) (s0 : 0≤ s) (smax : s≤cap j)
    (num0 : 0≤(p : ℤ)*s-12*(2 : ℤ)^i*m)
    (numMax : (p : ℤ)*s-12*(2 : ℤ)^i*m≤(q : ℤ)*cap j) :
    (p,m)∈candidateLabels i j := by
  let B := (12 : ℤ)*(2 : ℤ)^i
  let V := (cap i : ℤ)*cap j
  let C := cap i*cap j/(12*2^i)
  have pp : (p : ℤ)≤cap i := by exact_mod_cast (pool_spec hp).1.2
  have qq : (q : ℤ)≤cap i := by exact_mod_cast (pool_spec hq).1.2
  have ps : (p : ℤ)*s≤V := mul_le_mul pp smax s0 (Int.natCast_nonneg _)
  have qu : (q : ℤ)*cap j≤V := mul_le_mul_of_nonneg_right qq (Int.natCast_nonneg _)
  have ps0 : 0≤(p : ℤ)*s := mul_nonneg (Int.natCast_nonneg _) s0
  change 0≤(p : ℤ)*s-B*m at num0
  change (p : ℤ)*s-B*m≤(q : ℤ)*cap j at numMax
  have metric : |B*m|≤V := abs_le.mpr ⟨by omega,by omega⟩
  rw [abs_mul,abs_of_pos (show 0<B by dsimp [B]; positivity),←Int.natCast_natAbs,mul_comm] at metric
  have upper : m.natAbs*(12*2^i)≤cap i*cap j := by dsimp [B,V] at metric; exact_mod_cast metric
  have quota : m.natAbs≤C := (Nat.le_div_iff_mul_le (by positivity)).mpr upper
  have signed : |m|≤(C : ℤ) := by rw [←Int.natCast_natAbs]; exact_mod_cast quota
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨(pool_spec hp).2.1.pos,(pool_spec hp).1.2⟩,
    mem_erase.mpr ⟨nonzero,mem_Icc.mpr (abs_le.mp signed)⟩⟩

end Erdos1191ThinnedWindows

namespace Erdos1191ThinnedWindows
open Finset
open Erdos1191CommonOffset

private theorem equal_five_powers {k a b : ℕ} (h : a≡b [MOD 2^k]) :
    5^a≡5^b [MOD modulus k] := by
  have period : (5 : ZMod (modulus k))^(2^k)=1 := by
    simpa only [modulus,ZMod.orderOf_five] using (pow_orderOf_eq_one (5 : ZMod (modulus k)))
  exact (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using pow_eq_pow_of_modEq h period)

/-- Reducing upper exponents modulo 2^k preserves distinct primes
when the original numerical prime pool lies below the new modulus. -/
theorem fixed_upper_log_injection {k j : ℕ} (le : k≤j) (small : cap j < modulus k) :
    Set.InjOn (fun x : ℕ => (x : ZMod (2^k))) (block j) := by
  intro x hx y hy equal
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
  push_cast at equal
  have e := (ZMod.natCast_eq_natCast_iff ..).mp (add_left_cancel equal)
  have dv : modulus k∣modulus j := pow_dvd_pow _ (by omega)
  have same := (((log_spec hr).2.of_dvd dv).symm.trans (equal_five_powers e)).trans
    ((log_spec hs).2.of_dvd dv)
  obtain rfl := same.eq_of_lt_of_lt ((pool_spec hr).1.2.trans_lt small) ((pool_spec hs).1.2.trans_lt small)
  rfl

private theorem lower_log_injection {i k : ℕ} (le : i≤k) :
    Set.InjOn (fun x : ℕ => (x : ZMod (2^k))) (block i) := by
  intro x hx y hy equal
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  push_cast at equal
  have e := (ZMod.natCast_eq_natCast_iff ..).mp (add_left_cancel equal)
  have upper : (2 : ℕ)^i≤2^k := Nat.pow_le_pow_right (by decide) le
  exact congrArg (2^i+·) (e.eq_of_lt_of_lt ((log_spec hp).1.trans_le upper) ((log_spec hq).1.trans_le upper))

private theorem ruler_differences {S : Finset ℕ} (sid : IsSidon (S : Set ℕ)) :
    SidonDifferences S := by
  intro a ha b hb c hc d hd diff eq
  rcases sid a ha c hc d hd b hb eq with h|h
  · exact ⟨h.1,h.2.symm⟩
  · exact (diff h.1).elim

/-- The finite common-offset inequality applies to any upper subset of
the actual fixed-generator prime ruler, in particular a short interval. -/
theorem fixed_prime_offset_count {i j k : ℕ} (ik : i≤k) (kj : k≤j) (small : cap j < modulus k)
    (Y : Finset ℕ) (sub : Y⊆block j) (t n : ℕ) (H : Finset ℤ)
    (span : ∀ z∈forward (block i) Y (2^k), offset z∈H) :
    ((block i).card*Y.card)^2 ≤ 2^k*((block i).card*Y.card+2*(H.card*(t+n)+
      (H.filter (fun h => n<longCount (block i) Y (2^k) t h)).card*(block i).card^2)) := by
  apply common_offset_count _ _ _ _ _ _ (lower_log_injection ik) ((fixed_upper_log_injection kj small).mono sub)
    (ruler_differences (block_sidon i)) _ span
  intro a ha b hb c hc d hd
  exact ruler_differences (block_sidon j) a (sub ha) b (sub hb) c (sub hc) d (sub hd)

/-- At every allowed common logarithmic displacement the signed
integer determinant is unchanged and belongs to the original small
label set. Numerator and denominator are the actual upper primes. -/
theorem offset_prime_carry {i j k p q r s : ℕ} (stage : i<j) (ik : i≤k)
    (hp : p∈pool i) (hq : q∈pool i) (hr : r∈pool j) (hs : s∈pool j)
    (different : p≠q)
    (equal : logarithm i p+logarithm j s≡logarithm i q+logarithm j r [MOD 2^k]) :
    ∃ m : ℤ, (p,m)∈candidateLabels i j ∧
      (p : ℤ)*s-q*r=12*(2 : ℤ)^i*m := by
  have dv : modulus i∣modulus j := pow_dvd_pow _ (by omega)
  have key := equal_five_powers (equal.of_dvd (pow_dvd_pow 2 ik))
  rw [pow_add,pow_add] at key
  have mixed := (((log_spec hp).2.mul ((log_spec hs).2.of_dvd dv)).symm.trans key).trans
    ((log_spec hq).2.mul ((log_spec hr).2.of_dvd dv))
  have one {v a : ℕ} (ha : a∈pool v) : a≡1 [MOD 3] :=
    ((show a≡1 [MOD 12] from (pool_spec ha).2.2).of_dvd (by decide))
  have mod3 := ((one hp).mul (one hs)).trans ((one hq).mul (one hr)).symm
  have cop : (modulus i).Coprime 3 := (show Nat.Coprime 2 3 by decide).pow_left _
  have both := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨mixed,mod3⟩
  have factor : modulus i*3=12*2^i := by unfold modulus; rw [pow_add]; ring
  rw [factor] at both
  obtain ⟨m,det⟩ := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr both.symm)
  push_cast at det
  have nz : m≠0 := by
    intro z
    rw [z,mul_zero,sub_eq_zero] at det
    have eq : p*s=q*r := by exact_mod_cast det
    have d : p∣q*r := eq ▸ dvd_mul_right p s
    rcases (pool_spec hp).2.1.dvd_mul.mp d with h|h
    · exact different (prime_divides_prime (pool_spec hp).2.1 (pool_spec hq).2.1 h)
    · exact (separated_primes stage hp hr).ne (prime_divides_prime (pool_spec hp).2.1 (pool_spec hr).2.1 h)
  refine ⟨m,numerical_label_mem hp hq nz (Int.natCast_nonneg _) (by exact_mod_cast (pool_spec hs).1.2) ?_ ?_,det⟩
  · have pos : 0≤(q : ℤ)*r := by positivity
    linarith only [pos,det]
  · have height : (q : ℤ)*r≤q*cap j := by exact_mod_cast Nat.mul_le_mul_left q (pool_spec hr).1.2
    linarith only [height,det]
end Erdos1191ThinnedWindows

namespace Erdos1191ColumnConvergent

private theorem local_residual {p q r s C m u : ℤ} (unit : IsCoprime q C)
    (det : p*s-q*r=C*m) (congr : q∣C*u-s) : q∣p*u-m := by
  obtain ⟨v,dv⟩ := congr
  apply unit.dvd_of_dvd_mul_left
  refine ⟨p*v+r,?_⟩
  linear_combination det+p*dv

/-- The two original upper-denominator columns give the small signed
remainder of p times their single normalized Chinese remainder. -/
theorem crt_residual {p q v r a s b C m u : ℤ}
    (cop : IsCoprime q v) (qu : IsCoprime q C) (vu : IsCoprime v C)
    (first : p*s-q*r=C*m) (second : p*b-v*a=C*m)
    (one : q∣C*u-s) (two : v∣C*u-b) :
    ∃ k : ℤ, p*u-q*v*k=m := by
  obtain ⟨k,eq⟩ := cop.mul_dvd (local_residual qu first one) (local_residual vu second two)
  exact ⟨k,by linear_combination eq⟩

/-- The available height is much stronger than uniqueness of the label.
On the diagonal the accuracy factor 3M/V grows exponentially. -/
theorem column_precision {M U V p q v m : ℕ} (hp : p≤U)
    (lq : U<2*q) (lv : U<2*v) (carry : 12*M*m≤U*V) (pos : 0<V) :
    3*M*p*m<q*v*V := by
  have h := Nat.mul_le_mul_left p carry
  have l := Nat.mul_lt_mul_of_lt_of_lt lq lv
  nlinarith only [h,Nat.mul_lt_mul_of_pos_right l pos,Nat.mul_le_mul_right (U*V) hp]

/-- The lower prime is a convergent denominator of the observed rational.
Its signed remainder recovers the common carry. -/
theorem reconstruct_convergent {p Q u : ℕ} {b m : ℤ}
    (prime : p.Prime) (pos : 0<Q) (nz : m≠0) (small : m.natAbs<p)
    (precision : 2*p*m.natAbs<Q) (det : (p : ℤ)*u-Q*b=m) :
    ∃ n : ℕ, (((u : ℝ)/Q).convergent n).num=b ∧ (((u : ℝ)/Q).convergent n).den=p := by
  have nd : ¬p∣b.natAbs := by
    intro bd
    have db : (p : ℤ)∣b := (Int.natCast_dvd.mpr bd)
    have dm : (p : ℤ)∣m := det ▸ dvd_sub (dvd_mul_right ..) (dvd_mul_of_dvd_right db _)
    exact small.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) (Int.natCast_dvd.mp dm))
  let z : ℚ := ⟨b,p,prime.ne_zero,(prime.coprime_iff_not_dvd.mpr nd).symm⟩
  have cp : 0<(p : ℝ) := by exact_mod_cast prime.pos
  have cQ : 0<(Q : ℝ) := by exact_mod_cast pos
  have vals : (z : ℝ)=(b : ℝ)/p := by rw [Rat.cast_def]
  have realdet : (p : ℝ)*u-Q*(b : ℝ)=m := by exact_mod_cast det
  have delta : (u : ℝ)/Q-(b : ℝ)/p=(m : ℝ)/(Q*p) := by
    field_simp
    nlinarith only [realdet]
  have ma : (m.natAbs : ℝ)=|(m : ℝ)|  := by
    calc
      (m.natAbs : ℝ) = ((m.natAbs : ℤ) : ℝ) := by simp
      _ = ((|m| : ℤ) : ℝ) := congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs m)
      _ = _ := by simp
  have height : 2*(p : ℝ)*|(m : ℝ)|<Q := by rw [←ma]; exact_mod_cast precision
  have close : |(u : ℝ)/Q-z|<1/(2*(z.den : ℝ)^2) := by
    rw [vals,delta,abs_div,abs_of_pos (mul_pos cQ cp)]
    change |(m : ℝ)|/(Q*p)<1/(2*(p : ℝ)^2)
    apply (div_lt_div_iff₀ (mul_pos cQ cp) (by positivity)).mpr
    nlinarith only [mul_lt_mul_of_pos_right height cp]
  obtain ⟨n,eq⟩ := Real.exists_rat_eq_convergent close
  exact ⟨n,eq ▸ rfl,eq ▸ rfl⟩

open Finset

/-- The numerator of the recovered convergent exchanges the lower
partners in the two upper-numerator residues modulo the anchor. -/
theorem crossed_upper_residues {F : Type*} [Field F] {q v r a C m k : F}
    (qu : q≠0) (vu : v≠0) (one : q*r= -(C*m)) (two : v*a= -(C*m))
    (crt : q*v*k= -m) : r=C*k*v ∧ a=C*k*q := by
  constructor
  · apply mul_left_cancel₀ qu
    linear_combination one-C*crt
  · apply mul_left_cancel₀ vu
    linear_combination two-C*crt

/-- For a fixed anchor and signed carry, each continued-fraction
numerator can pair a record with at most one other lower partner. -/
theorem numerator_matching {F : Type*} [Field F] {q v w m k : F}
    (nz : m≠0) (left : q*v*k= -m) (right : q*w*k= -m) : v=w := by
  have n : q*k≠0 := by
    intro z
    have h : q*v*k=0 := by linear_combination v*z
    exact nz (by linear_combination left-h)
  apply mul_left_cancel₀ n
  linear_combination left-right

theorem allowed_directed_pairs {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (K : Finset β) (label : α×α→β)
    (matching : ∀ x∈S, ∀ y∈S, ∀ z∈S, x≠y → x≠z → label (x,y)=label (x,z) → y=z) :
    ((S×ˢS).filter (fun a => a.1≠a.2 ∧ label a∈K)).card≤S.card*K.card := by
  rw [←card_product]
  apply card_le_card_of_injOn (fun z : α×α => (z.1,label z))
  · intro z hz
    exact mem_product.mpr ⟨(mem_product.mp (mem_filter.mp hz).1).1,(mem_filter.mp hz).2.2⟩
  · rintro ⟨x,y⟩ h ⟨w,z⟩ h' eq
    obtain ⟨rfl,colors⟩ := Prod.mk.inj eq
    obtain ⟨mem,hne,_⟩ := mem_filter.mp h
    obtain ⟨mem',hne',_⟩ := mem_filter.mp h'
    exact Prod.ext rfl (matching x (mem_product.mp mem).1 y (mem_product.mp mem).2 z
      (mem_product.mp mem').2 hne hne' colors)

/-- Polynomially many prescribed convergent numerators per signed label
can be discarded when bounding the total, even if the number of
individual accepted lengths has no independent upper bound. -/
theorem discard_numerator_matchings {α : Type*} (L : Finset α) (f e : α→ℕ) (s : ℕ)
    (charge : ∀ k∈L, 2*(f k).choose 2≤2*e k+f k*s) :
    (∑ k∈L,(f k).choose 2)≤2*(∑ k∈L,e k)+L.card*(2*s+1)^2 := by
  have id (n : ℕ) : n^2=n+2*n.choose 2 := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.choose_succ_succ n 1,Nat.choose_one_right]
      nlinarith only [ih]
  have point (k : α) (hk : k∈L) : (f k).choose 2≤2*e k+(2*s+1)^2 := by
    by_cases small : f k≤2*s+1
    · nlinarith only [id (f k),Nat.pow_le_pow_left small 2,Nat.zero_le (e k)]
    · have large : 2*s+1≤f k := by omega
      have pay : f k*s≤(f k).choose 2 := by
        nlinarith only [id (f k),Nat.mul_le_mul_left (f k) large]
      exact (show (f k).choose 2≤2*e k by have h:=charge k hk; omega).trans (Nat.le_add_right ..)
  exact (sum_le_sum point).trans_eq (by simp [sum_add_distrib,←mul_sum])

/-- For fixed distinct lower partners with product Q, all small signed
labels give different normalized residue pairs. The count before the
upper-prime and absolute logarithm tests is exact. -/
theorem exact_small_label_count (Q U B : ℕ) (S : Finset ℕ)
    (height : 2*U*B<Q)
    (anchors : ∀ p∈S, p.Prime ∧ p.Coprime Q ∧ B<p ∧ p≤U) :
    ((S×ˢ((Icc (-(B : ℤ)) (B : ℤ)).erase 0)).image
      (fun z : ℕ×ℤ => (z.2 : ZMod Q)*(z.1 : ZMod Q)⁻¹)).card=S.card*(2*B) := by
  classical
  let T := (Icc (-(B : ℤ)) (B : ℤ)).erase 0
  have bounds {m : ℤ} (h : m∈T) : m≠0 ∧ m.natAbs≤B := by
    obtain ⟨nz,hm⟩ := mem_erase.mp h
    obtain ⟨a,b⟩ := mem_Icc.mp hm
    exact ⟨nz,by omega⟩
  have size : T.card=2*B := by
    have zero : (0 : ℤ)∈Icc (-(B : ℤ)) (B : ℤ) := mem_Icc.mpr (by omega)
    rw [card_erase_of_mem zero,Int.card_Icc]
    omega
  change ((S×ˢT).image _).card=_
  rw [card_image_of_injOn,card_product,size]
  rintro ⟨p,m⟩ hp ⟨v,n⟩ hv eq
  obtain ⟨pp,pu,ps,pU⟩ := anchors p (mem_product.mp hp).1
  obtain ⟨vp,vu,_,vU⟩ := anchors v (mem_product.mp hv).1
  obtain ⟨nz,mb⟩ := bounds (mem_product.mp hp).2
  have nb := (bounds (mem_product.mp hv).2).2
  change (m : ZMod Q)*(p : ZMod Q)⁻¹=(n : ZMod Q)*(v : ZMod Q)⁻¹ at eq
  have scaled := congrArg (fun x : ZMod Q => x*((p : ZMod Q)*v)) eq
  have cancel {a : ℤ} {x y : ℕ} (cop : x.Coprime Q) :
      (a : ZMod Q)*(x : ZMod Q)⁻¹*((x : ZMod Q)*y)=a*y := by
    rw [show (a : ZMod Q)*(x : ZMod Q)⁻¹*((x : ZMod Q)*y)=
      (a : ZMod Q)*y*((x : ZMod Q)*(x : ZMod Q)⁻¹) by ring,ZMod.coe_mul_inv_eq_one _ cop,mul_one]
  change (m : ZMod Q)*(p : ZMod Q)⁻¹*((p : ZMod Q)*v)=
    (n : ZMod Q)*(v : ZMod Q)⁻¹*((p : ZMod Q)*v) at scaled
  rw [cancel pu,mul_comm (p : ZMod Q) (v : ZMod Q),cancel vu] at scaled
  let D := m*(v : ℤ)-n*p
  have modular : (D : ZMod Q)=0 := by push_cast [D]; exact sub_eq_zero.mpr scaled
  have div := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp modular
  have tri : D.natAbs ≤ m.natAbs*v+n.natAbs*p := by
    simpa only [D,sub_eq_add_neg,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast] using
      Int.natAbs_add_le (m*v) (-(n*p))
  have cut : D.natAbs<Q := by nlinarith only [tri,Nat.mul_le_mul mb vU,Nat.mul_le_mul nb pU,height]
  have e := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs div (by simpa using cut)
  have prod : m*v=n*p := sub_eq_zero.mp e
  have nat := congrArg Int.natAbs prod
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at nat
  have dv : p∣m.natAbs*v := nat ▸ dvd_mul_left p n.natAbs
  have no : ¬p∣m.natAbs := by
    intro h
    exact (mb.trans_lt ps).not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) h)
  obtain rfl := ((Nat.dvd_prime vp).mp ((pp.dvd_mul.mp dv).resolve_left no)).resolve_left pp.ne_one
  exact Prod.ext rfl (mul_right_cancel₀ (Int.ofNat_ne_zero.mpr pp.ne_zero) prod)
end Erdos1191ColumnConvergent

namespace Erdos1191ThinnedWindows
private theorem prime_unit_stage {q i : ℕ} (hq : q∈pool i) :
    IsCoprime (q : ℤ) (12*(2 : ℤ)^i) := by
  have hp := (pool_spec hq).2.1
  have modq := (pool_spec hq).2.2
  have gt := hp.two_le
  have cop₁ : q.Coprime 12 := hp.coprime_iff_not_dvd.mpr (fun hd =>
    (by have b := Nat.le_of_dvd (by decide : 0<12) hd; omega))
  have cop₂ : q.Coprime 2 := cop₁.coprime_dvd_right (by decide)
  have h := (cop₁.mul_right (cop₂.pow_right i)).isCoprime
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using h

private theorem diagonal_cap_le (j : ℕ) (hj : 2≤j) : cap j≤2^(3*j/4) := by
  have bound : (cap j)^2≤2^j := (Nat.pow_le_pow_left (show cap j≤4*cap j by omega) 2).trans
    (cap_square_bounds j).1
  have h := bound.trans (Nat.pow_le_pow_right (by decide) (show j≤(3*j/4)*2 by omega))
  rw [pow_mul] at h
  exact (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp h


/-- For two genuine records with one signed label, the original two
upper-denominator residues recover the anchor as a convergent denominator
and the signed carry as its remainder. The precision uses the real sizes
of both prime bins. -/
theorem fixed_original_column_convergent {j p q v r s a b d e u : ℕ} {m : ℤ}
    (hj : 2≤j) (apart : d<e) (nz : m≠0)
    (one : endpointHit (3*j/4) j d p q r s m)
    (two : endpointHit (3*j/4) j e p v a b m)
    (col : (q : ℤ)∣12*(2 : ℤ)^(3*j/4)*u-s)
    (col' : (v : ℤ)∣12*(2 : ℤ)^(3*j/4)*u-b) :
    3*2^(3*j/4)*p*m.natAbs<q*v*cap j ∧
    ∃ n : ℕ, (((u : ℝ)/(q*v : ℕ)).convergent n).den=p ∧
      (p : ℤ)*u-(q : ℤ)*v*(((u : ℝ)/(q*v : ℕ)).convergent n).num=m := by
  let i := 3*j/4
  have hi : 1 ≤ i := by dsimp [i]; omega
  obtain ⟨hp,hq,hr,hs,ld,_,det⟩ := one
  obtain ⟨_,hv,_,_,le',_,det'⟩ := two
  have diff : q≠v := by rintro rfl; omega
  have cop := (Nat.coprime_primes (pool_spec hq).2.1 (pool_spec hv).2.1).mpr diff
  obtain ⟨k,res⟩ := Erdos1191ColumnConvergent.crt_residual cop.isCoprime (prime_unit_stage hq)
    (prime_unit_stage hv) det det' col col'
  have ps := Nat.mul_le_mul (pool_spec hp).1.2 (pool_spec hs).1.2
  have qr := Nat.mul_le_mul (pool_spec hq).1.2 (pool_spec hr).1.2
  have ps' : (p : ℤ)*s≤(cap i : ℤ)*cap j := by exact_mod_cast ps
  have qr' : (q : ℤ)*r≤(cap i : ℤ)*cap j := by exact_mod_cast qr
  have hdet : |12*(2 : ℤ)^i*m|≤(cap i : ℤ)*cap j := by
    rw [←det,abs_le]
    constructor <;> nlinarith only [ps',qr',mul_nonneg (Int.natCast_nonneg p) (Int.natCast_nonneg s),
      mul_nonneg (Int.natCast_nonneg q) (Int.natCast_nonneg r)]
  rw [abs_mul,abs_of_pos (show 0<12*(2 : ℤ)^i by positivity),←Int.natCast_natAbs] at hdet
  have height : 12*2^i*m.natAbs≤cap i*cap j := by exact_mod_cast hdet
  have acc := Erdos1191ColumnConvergent.column_precision (pool_spec hp).1.2 (cap_lt_twice hi hq)
    (cap_lt_twice hi hv) height ((pool_spec hr).2.1.pos.trans_le (pool_spec hr).1.2)
  have scale : cap j≤2^i := diagonal_cap_le j hj
  have half : 2*p*m.natAbs<q*v := by
    by_contra! fail
    have contra := Nat.mul_le_mul fail scale
    nlinarith only [acc,contra,Nat.zero_le (2^i*p*m.natAbs)]
  have pay : 12*m.natAbs≤cap i := by
    apply Nat.le_of_mul_le_mul_right (c:=2^i) _ (by positivity)
    calc
      _ = 12*2^i*m.natAbs := by ring
      _ ≤ cap i*2^i := height.trans (Nat.mul_le_mul_left _ scale)
  have lp := cap_lt_twice hi hp
  have qvpos := Nat.mul_pos (pool_spec hq).2.1.pos (pool_spec hv).2.1.pos
  have signed : (p : ℤ)*u-((q*v : ℕ) : ℤ)*k=m := by exact_mod_cast res
  obtain ⟨n,num,den⟩ := Erdos1191ColumnConvergent.reconstruct_convergent
    (pool_spec hp).2.1 qvpos nz (by omega) half signed
  exact ⟨acc,n,den,num ▸ res⟩
end Erdos1191ThinnedWindows

/-
Prime residue pairs at shift zero and at a common logarithmic displacement

Put i=floor(3j/4), M=2^i, T=2^j, U=cap(i), V=cap(j), and C=12M. A true record consists of lower primes p,q and upper primes r,s, all from their original numerical windows. Its positive ordinary lower and upper length is d and its signed label is (p,m), with ps−qr=Cm. The threshold for long lengths is t=2^floor(j/2)(j+1)^2.

The residue calculation at zero

At an anchor p, the upper numerator residue obeys qr=−Cm in the field F_p. Both q and r are units because q differs from p and r is a prime in the upper window. Thus r/(−Cm)=1/q. For two true records of lengths d<e, write x,y for their lower partners modulo p and r,a for their upper numerators. Record the two differences
    h=y−x,   k=(a−r)/(−Cm)=1/y−1/x    in F_p.
These two residues determine xy=−h/k and (x+y)^2=h^2−4h/k. There are at most two ordered solutions. They are (x,y) and (−y,−x), including the possibility that they coincide. Each residue lifts to at most one numerical lower prime in the window, whose width is less than p. The ordinary lower exponents then give both lengths. The same multiplicity bound covers all common carries at once.

Consequently, if D_p is the set of distinct such residue differences occurring at p, then
    sum_p |D_p| ≤ P_j ≤ 2 sum_p |D_p|.
The original uniform bound follows if each anchor uses at most floor(V/U)(j+1)^A differences. An aggregate bound on the sum suffices as well. This replaces two full lower-prime/upper-residue columns with two residues modulo just the anchor. It requires a bound on the number of occupied differences.

There is an unconditional range for this count. Choose any center c_p(h) in F_p. Count pairs admitting signed integer representatives w of h and z of k−c_p(h) with 0<|w|<2^j and |w|(1+|z|)≤floor(V/U)(j+1)^A. The dyadic count of positive |w| and signed z costs at most 2j times the product budget, and allowing either sign for w doubles that. Multiplicity is at most two. Summing over at most U anchors gives at most 8V(j+1)^(A+1) pairs over all signed carries. For large j the permitted number of residue differences per anchor is exponential in j even before the polynomial factor.

Decoding the original upper-denominator residues

For the original pair of columns (q,s mod q) and (v,b mod v), let Q=qv. Form the unique u in [0,Q) such that C u=s modulo q and C u=b modulo v. The same integer determinant gives pu−Qk=m for an integer k. The fraction k/p is reduced because any common divisor of k and the prime p divides m and 0<|m|<p. Moreover 12M|m|≤UV and q,v>U/2 give
    3Mp|m| < QV.
On the three-quarter diagonal V≤M. Consequently 2p|m|<Q and |u/Q−k/p|=|m|/(Qp)<1/(2p²). Legendre's theorem makes k/p a continued-fraction convergent of the observed u/Q. Its denominator recovers the actual anchor and its signed remainder recovers m. The next partial quotient is at least Q/(p|m|)−2, which exceeds 3M/V−2. In the standard consecutive-convergent identity, writing the next complete quotient as a_next+theta with 0≤theta<1 gives Q/(p|m|)=a_next+theta+p_previous/p. The rational u/Q has a next convergent because the remainder m is nonzero. The original two columns supply all inputs to this recovery.

The arithmetic filter has an exact size before the upper-prime and logarithm tests. For fixed distinct q,v let S be the lower pool with q,v removed, and let B be the largest carry allowed by the mixed-product window. Across all normalized residues u modulo qv, exactly 2B|S| have the form m/p with p in S and 0<|m|≤B. Indeed p is a unit modulo qv. Two agreeing fractions give qv dividing p'm−pm', whose absolute value is bounded by 2UB<qv. Their reduced signed labels coincide. Thus for each fixed lower partner pair the fraction of residues passing this test is O(V/(U^2 j)) on the diagonal, by the fixed-modulus prime number theorem. There are on the order of U^2/j^2 possible lower partner pairs, and the actual prime-denominator columns are highly selected, so this per-pair density does not give the desired total.

The numerator k of that convergent also crosses the two upper residues. For records (p,q,r,s) and (p,v,a,b) with a common m, reduction of pu−qvk=m modulo p gives qvk=−m. The two exact determinants then give r=Ckv and a=Ckq modulo p. In particular, if one partner and k are specified at a fixed signed label, the other partner is unique. Every fixed convergent numerator therefore gives a matching on the records at that label.

This gives a way to discard an arbitrary prescribed set of at most s convergent numerators separately at each label when trying to prove the full bound. Let E count the pairs outside those allowances, and let K be the number of possible signed labels. Then P_j≤2E+K(2s+1)^2. Indeed a label containing f records has at most fs directed pairs using the listed numerators. If f−1≥2s, at least half of all its unordered pairs are outside. Otherwise its entire contribution is at most (2s+1)^2. Thus a polynomial allowance costs at most U_j times a fixed power of j, without a separate global estimate on the number of single records. Controlling the other numerators remains open.

For a large list, a faster exact test enumerates candidate labels one column at a time. For each nonzero feasible carry m, p must satisfy p=Cm/s modulo q. The lower window has width less than q, so there is at most one possible p per m. Keep prime candidates and join the resulting lists on (p,m), requiring different lower partners. For the resulting pairs, use the full denominator primes to reconstruct both upper numerators by exact integer division and test their primality and ordinary full logarithms. Any genuine pair in the supplied columns must be found by this procedure. Starting from columns already observed in actual records tests whether stripping their labels loses information. A global proof would also need control of which columns occur.

Why one absolute upper length still matters

For an integer H, let N_H count distinct ordinary lower lengths d≥t for which e_j(r)−e_j(s)=d+H with the original four primes. Let P_H count unordered pairs of these distinct lengths that have the same signed (p,m). We use H divisible by M. At H=0 these are the exact original tests. With H of either sign the upper differences are signed ordinary integers. For d,e counted at one H the difference of the upper differences is exactly e−d, with every bit of the fixed base-five logarithm retained.

For all large j there are at least a constant times 2^(j/8) distinct displacements H divisible by a single 2^k with k=7j/8−2 log2(j)+O(1), each with P_H at least a constant times 2^j/j^8. At most one of those displacements is zero. Moreover the upper exponents reduced to their canonical representatives modulo 2^k realize both positive ordinary lower lengths without wrap.

One can also localize the error in the absolute logarithmic length. At all large j there are at least a constant times j^2 displacements |H|≪2^(7j/8)j^2, each a multiple of 2M, for which P_H≫2^(3j/4)/j^4. Again the reduced upper representatives realize both positive ordinary lower lengths. Both results retain the two genuine upper primes and the exact integer numerator condition at every record. They concern a common displacement in the logarithms only.

To prove these assertions, put a=|pool(i)| and b=|pool(j)|. The prime number theorem for the fixed progression 1 modulo 12 gives a asymptotic to a positive constant times sqrt(M)/j up to the bounded effect of i/j, and b comparable to sqrt(T)/j. In particular ab is comparable to T^(7/8)/j^2. The only analytic input here is the fixed-modulus prime number theorem, for example Exercise 50(iii) of Terence Tao's 254A Notes 2.
https://terrytao.wordpress.com/2014/12/09/254a-notes-2-complex-analytic-multiplicative-number-theory/

Take powers of two 2M≤L≤S≤T. In an interval of width S of upper exponents, select all primes whose log residue modulo L lies in one fixed half of [0,L). Let b' denote their number. Both lower and upper logarithms are injective modulo L. Lower exponents belong to [0,M). Upper residue agreement gives equal upper primes modulo 4L by exponentiation, and each is smaller than 4L. For equal mixed sums modulo L,
    e_i(p)+e_j(s) = e_i(q)+e_j(r) modulo L,
two distinct representations have different lower primes and different upper primes. Orient the lower exponents so that d=e_i(p)−e_i(q)>0. Each collision then determines an H divisible by L with e_j(r)−e_j(s)=d+H and |H|<S+M. Because d<M≤L/2 and the two upper residues lie in one half interval, their difference in ordinary truncated representatives is d. This restriction costs at most half the upper pool in the chosen interval.

Cauchy–Schwarz on the L possible sums gives at least ((ab')^2/L−ab')/2 such unordered collisions. There are at most 5S/L possible H. For a fixed H and a fixed positive d<M there is at most one collision. The original lower and upper rulers are Sidon and d+H is nonzero since H is divisible by L. The number of short d is at most t. There are at most a^2 collisions per H. Thus if G counts the possible H with N_H>n,
    G a^2 ≥ ((ab')^2/L−ab')/2 − (5S/L)(t+n).
Under ab'≥4L and t≤(ab')^2/(64S), take n=floor((ab')^2/(64S)). It follows that G≥(b')^2/(8L).

The congruence modulo M implies ps=qr modulo 4M. All primes are 1 modulo 3, so ps−qr=12Mm with integral m. The disjoint prime windows and p≠q force m≠0 by unique factorization. Every numerical label belongs to the same set of at most K≤V/96 possibilities as at H=0. Assign its label to each of the N_H lengths. Cauchy–Schwarz inside the labels gives N_H^2≤K(N_H+2P_H). If N_H≥2K and K>0, then P_H≥N_H^2/(4K). The single H serves both lengths in every one of these pairs.

For the first assertion take S=T and the largest power of two L≤ab/8, then keep the denser half of upper residues, giving b'≥b/2. The displayed hypotheses hold eventually, G≫b/a≫T^(1/8), and N_H≫(ab)^2/T≫T^(3/4)/j^4. For localization let L=2M and S be the least power of two ≥32MT/(ab). It is at most T eventually. Some interval of width S contains at least bS/T upper primes. Its denser residue half gives b'≥bS/(2T). Now S is comparable to T^(7/8)j^2, G≫j^2 and N_H≫T^(5/8)/j^2. The asserted P_H estimates follow.

At any one of these displacements the same reciprocal-chord calculation still applies, since all arithmetic determinants are unchanged and the lower lengths are ordinary. Thus there are at least P_H/2 distinct (anchor, residue-difference pair) entries even when the relative full logarithmic identity and the stated individual low digits are enforced. The target requires controlling the particular absolute displacement H=0. The estimates for the other displacements leave its size open.

The Lean source checks the inverse-graph multiplicities, the residue formula for true records, the finite counting inequalities, the absence of wrap in a half interval, their application to the actual prime rulers and the signed label budget. The asymptotic deductions and the use of the fixed-progression prime number theorem are the mathematical argument given above.

-/
