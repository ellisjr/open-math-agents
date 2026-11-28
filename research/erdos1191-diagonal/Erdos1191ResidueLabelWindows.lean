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

namespace Erdos1191ThinnedWindows
open Finset

private theorem denominator_column_divides {q C p p' m m' s s' r r' : ℤ}
    (unit : IsCoprime q C) (det : p*s-q*r=C*m) (det' : p'*s'-q*r'=C*m')
    (column : q∣s-s') : q∣p'*m-p*m' := by
  obtain ⟨v,hv⟩ := column
  apply unit.dvd_of_dvd_mul_left
  refine ⟨p*p'*v-p'*r+p*r',?_⟩
  linear_combination -p'*det+p*det'+p*p'*hv

private theorem small_prime_carry {i j p q r s : ℕ} {m : ℤ}
    (scale : cap j≤2^i) (hit : endpointHit i j (logarithm i p-logarithm i q) p q r s m) :
    12*m.natAbs≤cap i := by
  obtain ⟨hp,hq,hr,hs,_,_,det⟩ := hit
  have ps := Nat.mul_le_mul (pool_spec hp).1.2 (pool_spec hs).1.2
  have qr := Nat.mul_le_mul (pool_spec hq).1.2 (pool_spec hr).1.2
  have ps' : (p : ℤ)*s≤(cap i : ℤ)*cap j := by exact_mod_cast ps
  have qr' : (q : ℤ)*r≤(cap i : ℤ)*cap j := by exact_mod_cast qr
  have bound : |12*(2 : ℤ)^i*m|≤(cap i : ℤ)*cap j := by
    rw [←det,abs_le]
    constructor <;> nlinarith only [ps',qr',mul_nonneg (Int.natCast_nonneg p) (Int.natCast_nonneg s),
      mul_nonneg (Int.natCast_nonneg q) (Int.natCast_nonneg r)]
  rw [abs_mul,abs_of_pos (show 0<12*(2 : ℤ)^i by positivity),←Int.natCast_natAbs] at bound
  have pay : (12*2^i)*m.natAbs≤cap i*cap j := by exact_mod_cast bound
  have small := pay.trans (Nat.mul_le_mul_left (cap i) scale)
  apply Nat.le_of_mul_le_mul_right (c:=2^i) _ (by positivity)
  calc
    _ = (12*2^i)*m.natAbs := by ring
    _ ≤ _ := small

private theorem column_height {U p p' q v : ℕ} {m m' : ℤ}
    (hp : p≤U) (hp' : p'≤U) (mq : 12*m.natAbs≤U) (mq' : 12*m'.natAbs≤U)
    (low : U<2*q) (low' : U<2*v) :
    ((p' : ℤ)*m-p*m').natAbs<q*v := by
  let T := (p' : ℤ)*m-(p : ℤ)*m'
  have tri : T.natAbs≤p'*m.natAbs+p*m'.natAbs := by
    have h := Int.natAbs_add_le ((p' : ℤ)*m) (-((p : ℤ)*m'))
    simpa only [T,sub_eq_add_neg,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast] using h
  have one := Nat.mul_le_mul hp' mq
  have two := Nat.mul_le_mul hp mq'
  have power := Nat.mul_lt_mul_of_lt_of_lt low low'
  change T.natAbs<q*v
  nlinarith only [Nat.mul_le_mul_left 12 tri,one,two,power]

/-- Two local residues of the upper denominators at distinct lower
prime partners uniquely reconstruct the signed label. -/
theorem two_column_label {q v p p' U : ℕ} {m m' C : ℤ}
    {s s' b b' r r' a a' : ℤ}
    (prime : p.Prime) (prime' : p'.Prime) (cop : q.Coprime v)
    (qC : IsCoprime (q : ℤ) C) (vC : IsCoprime (v : ℤ) C)
    (hp : p≤U) (hp' : p'≤U) (low : U<2*q) (low' : U<2*v) (lp : U<2*p)
    (small : 12*m.natAbs≤U) (small' : 12*m'.natAbs≤U) (nz : m≠0)
    (h1 : (p : ℤ)*s-q*r=C*m) (h2 : (p' : ℤ)*s'-q*r'=C*m')
    (h3 : (p : ℤ)*b-v*a=C*m) (h4 : (p' : ℤ)*b'-v*a'=C*m')
    (same : (q : ℤ)∣s-s') (same' : (v : ℤ)∣b-b') : p=p' ∧ m=m' := by
  let T := (p' : ℤ)*m-p*m'
  have qd : (q : ℤ)∣T := denominator_column_divides qC h1 h2 same
  have vd : (v : ℤ)∣T := denominator_column_divides vC h3 h4 same'
  have both := cop.isCoprime.mul_dvd qd vd
  have height := column_height hp hp' small small' low low'
  have z : T=0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs both (by
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using height)
  have equal : (p' : ℤ)*m=p*m' := sub_eq_zero.mp z
  have eqNat := congrArg Int.natAbs equal
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at eqNat
  have divides : p∣p'*m.natAbs := eqNat ▸ dvd_mul_right p _
  have mp : ¬p∣m.natAbs := by
    intro hd
    have pos := Int.natAbs_pos.mpr nz
    have bad := Nat.le_of_dvd pos hd
    omega
  obtain rfl := prime_divides_prime prime prime' ((prime.dvd_mul.mp divides).resolve_right mp)
  exact ⟨rfl,mul_left_cancel₀ (Int.ofNat_ne_zero.mpr prime.ne_zero) equal⟩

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

/-- At the actual three-quarter stages, two different signed labels
can agree on at most one partner together with its upper denominator
residue. The original ordinary records give every arithmetic input. -/
theorem fixed_diagonal_two_columns {j p p' q v r r' a a' s s' b b' d e d' e' : ℕ} {m m' : ℤ}
    (hj : 2≤j) (diff : q≠v) (nz : m≠0)
    (one : endpointHit (3*j/4) j d p q r s m) (two : endpointHit (3*j/4) j e p v a b m)
    (three : endpointHit (3*j/4) j d' p' q r' s' m') (four : endpointHit (3*j/4) j e' p' v a' b' m')
    (same : s%q=s'%q) (same' : b%v=b'%v) : p=p' ∧ m=m' := by
  let i := 3*j/4
  have can {x y A B d : ℕ} {z : ℤ} (h : endpointHit i j d x y A B z) :
      endpointHit i j (logarithm i x-logarithm i y) x y A B z := by
    have span := h.2.2.2.2.1
    have eq : logarithm i x-logarithm i y=d := by omega
    rwa [eq]
  have capJ := diagonal_cap_le j hj
  have cp := (Nat.coprime_primes (pool_spec one.2.1).2.1 (pool_spec two.2.1).2.1).mpr diff
  have dv {s s' q : ℕ} (h : s%q=s'%q) : (q : ℤ)∣(s : ℤ)-s' :=
    Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (show s'≡s [MOD q] from h.symm))
  exact two_column_label (pool_spec one.1).2.1 (pool_spec three.1).2.1 cp
    (prime_unit_stage one.2.1) (prime_unit_stage two.2.1)
    (pool_spec one.1).1.2 (pool_spec three.1).1.2 (cap_lt_twice (by omega) one.2.1)
    (cap_lt_twice (by omega) two.2.1) (cap_lt_twice (by omega) one.1)
    (small_prime_carry capJ (can one)) (small_prime_carry capJ (can three)) nz
    one.2.2.2.2.2.2 three.2.2.2.2.2.2 two.2.2.2.2.2.2 four.2.2.2.2.2.2 (dv same) (dv same')

/-- Any prescribed set of pairs of lower-prime and upper-residue
columns can pay for at most one genuine same-label pair per entry. -/
theorem fixed_column_set_bound (j : ℕ) (hj : 2≤j) (R : Finset (ℕ×ℕ))
    (p q r s : ℕ → ℕ) (m : ℕ → ℤ) (E : Finset ((ℕ×ℕ)×(ℕ×ℕ)))
    (record : ∀ x∈R, x.1<x.2 ∧ p x.1=p x.2 ∧ m x.1=m x.2 ∧ m x.1≠0 ∧
      endpointHit (3*j/4) j x.1 (p x.1) (q x.1) (r x.1) (s x.1) (m x.1) ∧
      endpointHit (3*j/4) j x.2 (p x.2) (q x.2) (r x.2) (s x.2) (m x.2))
    (columns : ∀ x∈R, ((q x.1,s x.1%q x.1),(q x.2,s x.2%q x.2))∈E) :
    R.card≤E.card := by
  apply card_le_card_of_injOn (fun x : ℕ×ℕ => ((q x.1,s x.1%q x.1),(q x.2,s x.2%q x.2)))
  · exact fun x hx => columns x hx
  intro x hx y hy eq
  obtain ⟨_,px,mx,nz,one,two⟩ := record x hx
  obtain ⟨_,py,my,_,three,four⟩ := record y hy
  obtain ⟨first,second⟩ := Prod.mk.inj eq
  obtain ⟨q₁,c₁⟩ := Prod.mk.inj first
  obtain ⟨q₂,c₂⟩ := Prod.mk.inj second
  have ordered := (record x hx).1
  rw [←px,←mx] at two
  rw [←py,←my,←q₂] at four
  rw [←q₁] at three c₁
  rw [←q₂] at c₂
  have l₁ := one.2.2.2.2.1
  have l₂ := two.2.2.2.2.1
  have different : q x.1≠q x.2 := by
    intro equal
    rw [equal] at l₁
    omega
  have anchors := (fixed_diagonal_two_columns hj different nz one two three four c₁ c₂).1
  have l₃ := three.2.2.2.2.1
  have l₄ := four.2.2.2.2.1
  rw [←anchors] at l₃ l₄
  exact Prod.ext (by omega) (by omega)

/-- At any stage, a set of at most square-root-cap many columns,
up to the permitted polynomial loss after squaring, suffices for the
requested bound on every genuine pair supported there. -/
theorem restricted_column_count (j A : ℕ) (hj : 2≤j) (R : Finset (ℕ×ℕ))
    (p q r s : ℕ → ℕ) (m : ℕ → ℤ) (C : Finset (ℕ×ℕ))
    (record : ∀ x∈R, x.1<x.2 ∧ p x.1=p x.2 ∧ m x.1=m x.2 ∧ m x.1≠0 ∧
      endpointHit (3*j/4) j x.1 (p x.1) (q x.1) (r x.1) (s x.1) (m x.1) ∧
      endpointHit (3*j/4) j x.2 (p x.2) (q x.2) (r x.2) (s x.2) (m x.2))
    (columns : ∀ x∈R, (q x.1,s x.1%q x.1)∈C ∧ (q x.2,s x.2%q x.2)∈C)
    (budget : C.card^2≤cap j*(j+1)^A) : R.card≤cap j*(j+1)^A := by
  have h := fixed_column_set_bound j hj R p q r s m (C×ˢC) record
    (fun x hx => mem_product.mpr (columns x hx))
  rw [card_product,←sq] at h
  exact h.trans budget

end Erdos1191ThinnedWindows

namespace Erdos1191LowerCovers
open Finset

/-- A matching and an equally large vertex cover certify a maximum
subblock avoiding the listed differences. The graph may combine the
long differences from several prescribed upper stages. -/
theorem maximum_avoiding_edges (S C : Finset ℕ) (edges matching : Finset (ℕ×ℕ))
    (sub : C⊆S) (inside : ∀ e∈matching, e.1∈S ∧ e.2∈S)
    (hits : ∀ e∈edges, e.1∈C ∨ e.2∈C) (isEdge : matching⊆edges)
    (apart : ∀ e∈matching, ∀ f∈matching, ∀ n : ℕ,
      (n=e.1 ∨ n=e.2) → (n=f.1 ∨ n=f.2) → e=f)
    (dual : matching.card=C.card) :
    (∀ e∈edges, e.1∈S\C → e.2∉S\C) ∧
    ∀ T⊆S, (∀ e∈edges, e.1∈T → e.2∉T) → T.card≤(S\C).card := by
  constructor
  · intro e he h₁ h₂
    rcases hits e he with h|h
    · exact (mem_sdiff.mp h₁).2 h
    · exact (mem_sdiff.mp h₂).2 h
  intro T ts avoids
  let rep := fun e : ℕ×ℕ => if e.1∈T then e.2 else e.1
  have choice (e : ℕ×ℕ) : rep e=e.1 ∨ rep e=e.2 := by
    by_cases ht : e.1∈T <;> simp [rep,ht]
  have lower : matching.card≤(S\T).card := by
    apply card_le_card_of_injOn rep
    · intro e he
      obtain ⟨a,b⟩ := inside e he
      by_cases ht : e.1∈T
      · exact mem_sdiff.mpr (by simpa only [rep,if_pos ht] using And.intro b (avoids e (isEdge he) ht))
      · exact mem_sdiff.mpr (by simpa only [rep,if_neg ht] using And.intro a ht)
    · intro e he f hf same
      exact apart e he f hf (rep e) (choice e) (same ▸ choice f)
  rw [card_sdiff_of_subset ts,dual] at lower
  rw [card_sdiff_of_subset sub]
  have bound := card_le_card ts
  omega

end Erdos1191LowerCovers
