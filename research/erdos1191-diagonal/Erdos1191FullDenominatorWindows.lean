import Mathlib.Data.Nat.Squarefree
import OMAReductions.R_Erdos1191_erdos_1191_parts_ii_R2
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.ReduceModChar

/-! # Simultaneous logarithmic bands of collision-free Sidon blocks

At each scale choose a largest class of the next binary digits of the
canonical base-five logarithms. All lower offsets in that class lift
together, improving the modulus of every mixed prime-product equality.

The basic prime windows and numerical product estimates are reproduced
here so that this file checks on its own under the pinned parent import.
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

/-- Cross-products congruent both modulo `M` and modulo a coprime `C`
are equal if their enclosing interval has length less than `M*C`. -/
theorem product_window {M C L H x y : ℕ} (hc : M.Coprime C)
    (hm : x ≡ y [MOD M]) (hC : x ≡ y [MOD C])
    (hx : L ≤ x ∧ x ≤ H) (hy : L ≤ y ∧ y ≤ H) (hw : H < L+M*C) : x=y := by
  have h := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hm,hC⟩
  exact le_antisymm (h.le_of_lt_add (by omega)) (h.symm.le_of_lt_add (by omega))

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


private theorem log_above {i t p : ℕ} (it : i≤t) (hp : p∈pool i) :
    logarithm t p<2^t ∧ 5^(logarithm t p)≡p [MOD modulus t] := by
  have size := (pool_spec hp).1.2.trans ((cap_mono it).trans (cap_le t))
  have limit := size.trans_lt (scale_lt t)
  have four : p%4=1 := by rw [← Nat.mod_mod_of_dvd p (by decide : 4∣12),(pool_spec hp).2.2]
  have h := (log_exists limit four).choose_spec
  rw [logarithm,dif_pos ⟨limit,four⟩]
  exact ⟨h.1,by simpa only [Nat.ModEq,Nat.mod_eq_of_lt limit] using h.2⟩

private theorem reduced_log {i t p : ℕ} (it : i≤t) (hp : p∈pool i) :
    logarithm t p % 2^i = logarithm i p := by
  have cut : logarithm t p%2^i ≡ logarithm t p [MOD 2^i] := by simp [Nat.ModEq]
  have period : (5 : ZMod (modulus i))^(2^i)=1 := by
    simpa only [modulus,ZMod.orderOf_five] using (pow_orderOf_eq_one (5 : ZMod (modulus i)))
  have congr : 5^(logarithm t p%2^i) ≡ 5^(logarithm t p) [MOD modulus i] :=
    (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using pow_eq_pow_of_modEq cut period)
  have div : modulus i∣modulus t := pow_dvd_pow _ (by omega)
  exact injective_power (Nat.mod_lt _ (by positivity)) (log_spec hp).1
    ((congr.trans ((log_above it hp).2.of_dvd div)).trans (log_spec hp).2.symm)

noncomputable def inBin (i h b : ℕ) : Finset ℕ :=
  (pool i).filter (fun p => logarithm (i+h) p / 2^i=b)

private theorem largest_bin (i h : ℕ) :
    ∃ b < 2^h, (pool i).card≤(inBin i h b).card*2^h := by
  let f := fun p => logarithm (i+h) p/2^i
  have inside (p) (hp : p∈pool i) : f p∈range (2^h) := by
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0<2^i)).mpr
    have hl := (log_above (t:=i+h) (by omega) hp).1
    simpa only [pow_add,Nat.mul_comm] using hl
  obtain ⟨b,hb,peak⟩ := exists_max_image (range (2^h)) (fun b => (inBin i h b).card)
    ⟨0,mem_range.mpr (by positivity)⟩
  refine ⟨b,mem_range.mp hb,?_⟩
  calc
    _ = ∑ t∈range (2^h), (inBin i h t).card := card_eq_sum_card_fiberwise (f:=f) inside
    _ ≤ ∑ _∈range (2^h), (inBin i h b).card := sum_le_sum peak
    _ = _ := by simp [Nat.mul_comm]

noncomputable def kept (i h : ℕ) := inBin i h (largest_bin i h).choose
noncomputable def classMarks (i h c : ℕ) := (inBin i h c).image (fun p => 2^i+logarithm i p)
noncomputable def marks (i h : ℕ) := classMarks i h (largest_bin i h).choose

private theorem bin_spec {i h p c : ℕ} (hp : p∈inBin i h c) : p∈pool i ∧
    logarithm (i+h) p=logarithm i p+2^i*c := by
  obtain ⟨hin,digit⟩ := mem_filter.mp hp
  exact ⟨hin,by
    have decomposition := Nat.mod_add_div (logarithm (i+h) p) (2^i)
    rw [reduced_log (by omega) hin,digit] at decomposition
    exact decomposition.symm⟩

private theorem kept_spec {i h p : ℕ} (hp : p∈kept i h) : p∈pool i ∧
    logarithm (i+h) p=logarithm i p+2^i*(largest_bin i h).choose := bin_spec hp

theorem classMarks_card (i h c : ℕ) : (classMarks i h c).card=(inBin i h c).card := by
  have inj : Set.InjOn (fun p => 2^i+logarithm i p) (pool i : Set ℕ) :=
    card_image_iff.mp (block_card i)
  exact card_image_of_injOn (fun _ hx _ hy eq => inj (bin_spec hx).1 (bin_spec hy).1 eq)

theorem marks_subset (i h : ℕ) : marks i h⊆block i := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨p,(kept_spec hp).1,rfl⟩

theorem marks_size (i h : ℕ) : (pool i).card≤(marks i h).card*2^h := by
  have inj : Set.InjOn (fun p => 2^i+logarithm i p) (pool i : Set ℕ) :=
    card_image_iff.mp (block_card i)
  have size : (marks i h).card=(kept i h).card :=
    card_image_of_injOn (fun _ hx _ hy eq => inj (kept_spec hx).1 (kept_spec hy).1 eq)
  rw [size]
  exact (largest_bin i h).choose_spec.2

/-- The width of the actual numerical product window is below the combined
modulus as soon as i+j is at most 2t+17. -/
private theorem wide_modulus {i j t : ℕ} (hij : i<j) (band : i+j≤2*t+17) :
    cap i*cap j<(cap (i-1)+1)*(cap (j-1)+1)+modulus t*3 := by
  by_cases hi : i=0
  · subst i
    have h0 : cap 0=0 := by decide
    simp [h0,modulus]
  have limit : (16*(cap i*cap j))^2≤(384*2^t)^2 := by
    calc
      _ = (4*cap i)^2*(4*cap j)^2 := by ring
      _ ≤ 2^i*2^j := Nat.mul_le_mul (cap_square_bounds i).1 (cap_square_bounds j).1
      _ = 2^(i+j) := (pow_add ..).symm
      _ ≤ 2^(2*t+17) := Nat.pow_le_pow_right (by decide) band
      _ = 131072*(2^t)^2 := by rw [pow_add, Nat.mul_comm 2 t,pow_mul]; ring
      _ ≤ 384^2*(2^t)^2 := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  have size := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp limit
  have half : (cap i*cap j)^2 < (2*((cap (i-1)+1)*(cap (j-1)+1)))^2 := by
    calc
      _ = (cap i)^2*(cap j)^2 := by ring
      _ < (2*(cap (i-1)+1)^2)*(2*(cap (j-1)+1)^2) :=
        Nat.mul_lt_mul_of_lt_of_lt (cap_growth (i:=i) (by omega)) (cap_growth (i:=j) (by omega))
      _ = _ := by ring
  have hh := (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp half
  have scale : modulus t*3=12*2^t := by unfold modulus; rw [pow_add]; ring
  rw [scale]
  omega

/-- Every equal difference at arbitrary separation forces the numerical
prime products to agree at the enlarged modulus. -/
theorem raised_for_bin {i j h p q r s c : ℕ}
    (hp : p∈inBin i h c) (hq : q∈inBin i h c) (hr : r∈pool j) (hs : s∈pool j)
    (eq : logarithm i p+logarithm j s=logarithm i q+logarithm j r) :
    p*s≡q*r [MOD modulus (min j (i+h))*3] := by
  obtain ⟨px,pdigit⟩ := bin_spec hp
  obtain ⟨qx,qdigit⟩ := bin_spec hq
  let t := min j (i+h)
  have dt : modulus t∣modulus (i+h) := pow_dvd_pow _ (by dsimp [t]; omega)
  have dj : modulus t∣modulus j := pow_dvd_pow _ (by dsimp [t]; omega)
  have mixed := product_congruent ((log_above (t:=i+h) (by omega) px).2.of_dvd dt)
    ((log_above (t:=i+h) (by omega) qx).2.of_dvd dt)
    ((log_spec hr).2.of_dvd dj) ((log_spec hs).2.of_dvd dj) (by omega)
  have one {l p : ℕ} (hh : p∈pool l) : p≡1 [MOD 3] :=
    (show p≡1 [MOD 12] from (pool_spec hh).2.2).of_dvd (by decide)
  have third : p*s≡q*r [MOD 3] := ((one px).mul (one hs)).trans ((one qx).mul (one hr)).symm
  exact (Nat.modEq_and_modEq_iff_modEq_mul
    (show (modulus t).Coprime 3 from (show Nat.Coprime 2 3 by decide).pow_left _)).mp ⟨mixed,third⟩

theorem raised_product_modulus {i j h p q r s : ℕ}
    (hp : p∈kept i h) (hq : q∈kept i h) (hr : r∈pool j) (hs : s∈pool j)
    (eq : logarithm i p+logarithm j s=logarithm i q+logarithm j r) :
    p*s≡q*r [MOD modulus (min j (i+h))*3] := raised_for_bin hp hq hr hs eq

/-- Thinning the lower block alone excludes every positive common difference
in the whole band, even when the upper prime block is kept in full. -/
theorem separated_bin {i j h c a b u v : ℕ} (hij : i<j) (band : j ≤ i + 2*h + 17)
    (ha : a∈classMarks i h c) (hb : b∈classMarks i h c) (hu : u∈block j) (hv : v∈block j)
    (ba : b<a) (vu : v<u) : a-b≠u-v := by
  intro same
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hu
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hv
  have px := (bin_spec hp).1
  have qx := (bin_spec hq).1
  let t := min j (i+h)
  have together := raised_for_bin hp hq hr hs (by omega)
  have limits {x y : ℕ} (hx : x∈pool i) (hy : y∈pool j) :
      (cap (i-1)+1)*(cap (j-1)+1)≤x*y ∧ x*y≤cap i*cap j :=
    ⟨Nat.mul_le_mul (pool_spec hx).1.1 (pool_spec hy).1.1,
      Nat.mul_le_mul (pool_spec hx).1.2 (pool_spec hy).1.2⟩
  have cop : (modulus t).Coprime 3 := (show Nat.Coprime 2 3 by decide).pow_left _
  obtain ⟨mixed,third⟩ := (Nat.modEq_and_modEq_iff_modEq_mul cop).mpr together
  have eq := product_window cop mixed third (limits px hs) (limits qx hr)
    (wide_modulus hij (by dsimp [t]; omega))
  have divides : p∣q*r := eq ▸ dvd_mul_right _ _
  rcases (pool_spec px).2.1.dvd_mul.mp divides with h|h
  · have samePrime := prime_divides_prime (pool_spec px).2.1 (pool_spec qx).2.1 h
    subst q
    omega
  · have eqPrime := prime_divides_prime (pool_spec px).2.1 (pool_spec hr).2.1 h
    have pmax := (pool_spec px).1.2
    have rmin := (pool_spec hr).1.1
    have mono := cap_mono (show i≤j-1 by omega)
    omega

theorem separated {i j h a b u v : ℕ} (hij : i<j) (band : j ≤ i + 2*h + 17)
    (ha : a∈marks i h) (hb : b∈marks i h) (hu : u∈block j) (hv : v∈block j)
    (ba : b<a) (vu : v<u) : a-b≠u-v := separated_bin hij band ha hb hu hv ba vu

/-- One family works simultaneously at every finite horizon. Choosing A
prescribes the logarithmic band and costs at most (i+1)^A in cardinality. -/
theorem logarithmic_band (A : ℕ) : ∃ B : ℕ → Finset ℕ,
    (∀ i, B i⊆Ico (2^i) (2^(i+1)) ∧ IsSidon (B i : Set ℕ) ∧
      (pool i).card≤(B i).card*(i+1)^A) ∧
    ∀ i j, i<j → j ≤ i + 2*(A*Nat.log 2 (i+1))+17 →
      ∀ a∈B i, ∀ b∈B i, ∀ u∈B j, ∀ v∈B j, b<a → v<u → a-b≠u-v := by
  let h := fun i => A*Nat.log 2 (i+1)
  refine ⟨fun i => marks i (h i),?_,?_⟩
  · intro i
    have sub := marks_subset i (h i)
    refine ⟨sub.trans (block_location i),?_,?_⟩
    · intro x hx y hy z hz w hw eq
      exact block_sidon i x (sub hx) y (sub hy) z (sub hz) w (sub hw) eq
    · apply (marks_size i (h i)).trans
      apply Nat.mul_le_mul_left
      change 2^(A*Nat.log 2 (i+1))≤(i+1)^A
      rw [Nat.mul_comm A,pow_mul]
      exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) A
  · intro i j hij band a ha b hb u hu v hv ba vu
    exact separated hij band ha hb (marks_subset j (h j) hu) (marks_subset j (h j) hv) ba vu

/-- At the numerically studied diagonal, retaining a largest one of 32
lower classes already removes every positive match with the full upper block. -/
theorem stage_104 {a b u v : ℕ} (ha : a∈marks 78 5) (hb : b∈marks 78 5)
    (hu : u∈block 104) (hv : v∈block 104) (ba : b<a) (vu : v<u) :
    a-b≠u-v := separated (by decide) (by decide) ha hb hu hv ba vu

theorem stage_104_bin_eight {a b u v : ℕ}
    (ha : a∈classMarks 78 5 8) (hb : b∈classMarks 78 5 8)
    (hu : u∈block 104) (hv : v∈block 104) (ba : b<a) (vu : v<u) :
    a-b≠u-v := separated_bin (by decide) (by decide) ha hb hu hv ba vu

theorem diagonal_band_through_116 :
    ∀ j : Fin 117, j.val ≤ 3*j.val/4 + 2*Nat.log 2 (3*j.val/4+1)+17 := by decide

private theorem product_log (S : Finset ℕ) (e : ℕ → ℕ) {g Q : ℕ}
    (logs : ∀ p∈S, g^(e p) ≡ p [MOD Q]) :
    g^(∑ p∈S, e p) ≡ ∏ p∈S, p [MOD Q] := by
  induction S using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert p S hp ih =>
    rw [sum_insert hp,prod_insert hp,pow_add]
    exact (logs p (mem_insert_self ..)).mul (ih (fun q hq => logs q (mem_insert_of_mem hq)))

/-- This holds at any horizon and for an ordinary interval of complete
exponents at any location. The exponents and primes need no distribution
assumption. -/
private theorem prime_log_interval (B : Finset ℕ) (e : ℕ → ℕ) {g Q U L W d : ℕ}
    (dw : 0<d) (ww : 0<W)
    (marks : ∀ p∈B, p.Prime ∧ p≤U ∧ L≤e p ∧ e p<L+W ∧ g^(e p)≡p [MOD Q]) :
    B.card.choose d ≤ (d*W)*(U^d/Q+1) := by
  let C := B.powersetCard d
  let small := fun S : Finset ℕ => ∑ p∈S, (e p-L)
  let value := fun S : Finset ℕ => ∏ p∈S, p
  have spec {S : Finset ℕ} (h : S∈C) : S⊆B ∧ S.card=d := mem_powersetCard.mp h
  have sum_eq {S : Finset ℕ} (h : S∈C) : (∑ p∈S, e p)=small S+d*L := by
    calc
      _ = ∑ p∈S, ((e p-L)+L) := by
        apply sum_congr rfl
        intro p hp
        exact (Nat.sub_add_cancel (marks p ((spec h).1 hp)).2.2.1).symm
      _ = _ := by simp [small,sum_add_distrib,(spec h).2]
  have code : C.card≤((range (d*W)) ×ˢ (range (U^d/Q+1))).card := by
    apply card_le_card_of_injOn (fun S => (small S,value S/Q))
    · intro S h
      obtain ⟨sub,card⟩ := spec h
      have s : small S≤d*(W-1) := by
        calc
          _ ≤ ∑ _∈S, (W-1) := by
            apply sum_le_sum
            intro p hp
            have b := (marks p (sub hp)).2.2.2.1
            omega
          _ = _ := by simp [card]
      have v : value S ≤ U^d := by
        calc
          _ ≤ ∏ _∈S, U := prod_le_prod' (fun p hp => (marks p (sub hp)).2.1)
          _ = _ := by simp [card]
      exact mem_product.mpr ⟨mem_range.mpr (s.trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) dw)),
        mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right v))⟩
    · intro S hs R hr eq
      have hsmall : small S=small R := congrArg Prod.fst eq
      have hdiv : value S/Q=value R/Q := congrArg Prod.snd eq
      have same := congrArg (fun x : ℕ => x+d*L) hsmall
      rw [← sum_eq hs,← sum_eq hr] at same
      have power {V : Finset ℕ} (hv : V∈C) :
          g^(∑ p∈V, e p) ≡ value V [MOD Q] :=
        product_log V e (fun p hp => (marks p ((spec hv).1 hp)).2.2.2.2)
      have pp := power hs
      rw [same] at pp
      have ident := Nat.ext_div_modEq hdiv (pp.symm.trans (power hr))
      have recover {V : Finset ℕ} (hv : V∈C) : (value V).primeFactors=V :=
        Nat.primeFactors_prod (fun p hp => (marks p ((spec hv).1 hp)).1)
      exact (recover hs).symm.trans ((congrArg Nat.primeFactors ident).trans (recover hr))
  simpa [C,card_product] using code

/-- An explicit form at the higher-digit period 4MD; the class is the
interval [bM,(b+1)M) of representatives at the intermediate precision. -/
private theorem cubic_digit_bound (B : Finset ℕ) (e : ℕ → ℕ) {M D U b : ℕ}
    (pos : 0<M)
    (marks : ∀ p∈B, p.Prime ∧ p≤U ∧ b*M≤e p ∧ e p<b*M+M ∧
      5^(e p)≡p [MOD 4*M*D]) :
    (B.card-2)^3*D≤18*(M*D+U^3) := by
  have h := prime_log_interval B e (d:=3) (by decide) pos marks
  have choose : (B.card-2)^3≤6*B.card.choose 3 := by
    have hc := Nat.descFactorial_eq_factorial_mul_choose B.card 3
    norm_num [Nat.descFactorial_succ,Nat.factorial] at hc
    calc
      _ ≤ (B.card-2)*(B.card-1)*B.card := by
        rw [pow_succ,pow_two]
        gcongr <;> omega
      _ = _ := by nlinarith [hc]
  have division : (M*D)*(U^3/(4*M*D))≤U^3 := by
    calc
      _ ≤ (4*M*D)*(U^3/(4*M*D)) := Nat.mul_le_mul_right _ (by nlinarith)
      _ ≤ _ := Nat.mul_div_le ..
  have amplified := Nat.mul_le_mul_right D (choose.trans (Nat.mul_le_mul_left 6 h))
  nlinarith [amplified,division]

private theorem mass_of_bin {n M D U : ℕ} (pos : 0<M)
    (bound : (n-2)^3*D≤18*(M*D+U^3)) : n^3*D≤486*(M*D+U^3) := by
  by_cases small : n≤2
  · have left := Nat.mul_le_mul_right D (Nat.pow_le_pow_left small 3)
    have right := Nat.mul_le_mul_right D (show 1≤M from pos)
    norm_num at left right
    omega
  · have amp := Nat.mul_le_mul_right D
        (Nat.pow_le_pow_left (show n≤3*(n-2) by omega) 3)
    nlinarith

/-- Every possible choice of the high-digit class obeys a size bound.
If the number of retained primes is within a polynomial of U_i, the
number of fixed high bits can therefore only be logarithmic in i. -/
theorem every_bin_bound (i h b : ℕ) :
    (inBin i h b).card^3*2^h≤486*(2^i*2^h+(cap i)^3) := by
  apply mass_of_bin (by positivity)
  apply cubic_digit_bound _ (logarithm (i+h)) (b:=b) (by positivity)
  intro p hp
  obtain ⟨hin,which⟩ := mem_filter.mp hp
  have decomposition := Nat.mod_add_div (logarithm (i+h) p) (2^i)
  have remainder := Nat.mod_lt (logarithm (i+h) p) (by positivity : 0<(2:ℕ)^i)
  rw [which,Nat.mul_comm _ b] at decomposition
  refine ⟨(pool_spec hin).2.1,(pool_spec hin).1.2,by omega,by omega,?_⟩
  have form : modulus (i+h)=4*2^i*2^h := by unfold modulus; rw [pow_add,pow_add]; ring
  rw [← form]
  exact (log_above (by omega) hin).2

theorem single_bin_density_price {i h b J : ℕ}
    (enough : 972*2^i≤(inBin i h b).card^3)
    (density : cap i≤(inBin i h b).card*J) : 2^h≤972*J^3 := by
  let n := (inBin i h b).card
  have bound := every_bin_bound i h b
  change n^3*2^h≤486*(2^i*2^h+(cap i)^3) at bound
  change 972*2^i≤n^3 at enough
  change cap i≤n*J at density
  have a := Nat.mul_le_mul_right (2^h) enough
  have raw : n^3*2^h≤972*(cap i)^3 := by nlinarith only [a,bound]
  have total : n^3*2^h≤n^3*(972*J^3) := by
    calc
      _ ≤ 972*(cap i)^3 := raw
      _ ≤ 972*(n*J)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left density 3)
      _ = _ := by ring
  have pos : 0<n^3 := (by positivity : 0<972*2^i).trans_le enough
  exact Nat.le_of_mul_le_mul_left total pos

private theorem fiber_by_product_width {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (v : ι → ℕ) {lo hi L : ℕ}
    (inj : Set.InjOn v S) (window : ∀ x∈S, lo≤v x ∧ v x≤hi)
    (res : ∀ x∈S, ∀ y∈S, v x≡v y [MOD L]) :
    S.card≤(hi-lo)/L+1 := by
  have bound : S.card≤(range ((hi-lo)/L+1)).card := by
    apply card_le_card_of_injOn (fun x => (v x-lo)/L)
    · intro x hx
      have h := (window x hx).2
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right h lo)))
    · intro x hx y hy h
      have lx := (window x hx).1
      have ly := (window y hy).1
      have eq : v x-lo ≡ v y-lo [MOD L] := by
        apply Nat.ModEq.add_left_cancel' lo
        simpa only [Nat.add_sub_of_le lx, Nat.add_sub_of_le ly] using res x hx y hy
      have same := Nat.ext_div_modEq h eq
      exact inj hx hy (by omega)
  simpa using bound

/-- Even narrowing the numerical prime intervals after fixing a bin cannot
make the product-window argument cover a linearly separated diagonal at
polynomial density. One upper prime suffices for the width lower bound. -/
theorem narrowed_product_limit (P : Finset ℕ) {i h b J s lo hi : ℕ}
    (sub : P⊆inBin i h b) (enough : 972*2^i≤P.card^3) (density : cap i≤P.card*J)
    (positive : 0<s) (window : ∀ p∈P, lo≤p*s ∧ p*s≤hi)
    (narrow : hi-lo<12*2^i*2^h) : cap i*s≤1944*2^i*J^4 := by
  have bigger := card_le_card sub
  have price := single_bin_density_price (enough.trans (Nat.pow_le_pow_left bigger 3))
    (density.trans (Nat.mul_le_mul_right _ bigger))
  have res (x) (hx : x∈P) : x≡1 [MOD 12] := (pool_spec (bin_spec (sub hx)).1).2.2
  have spacing := fiber_by_product_width P (fun p => p*s) (L:=12*s)
    (fun x hx y hy eq => Nat.eq_of_mul_eq_mul_right positive eq) window
    (fun x hx y hy => ((res x hx).trans (res y hy).symm).mul_right' s)
  have low : P.card-1≤(hi-lo)/(12*s) := Nat.sub_le_iff_le_add.mpr (by
    simpa only [Nat.add_comm] using spacing)
  have width := (Nat.mul_le_mul_right (12*s) low).trans (Nat.div_mul_le_self (hi-lo) (12*s))
  have span : (P.card-1)*s≤2^i*2^h := by nlinarith only [width,narrow]
  have nlarge : 2≤P.card := by
    by_contra! small
    have v : 972*2^i≤1^3 := enough.trans (Nat.pow_le_pow_left (show P.card≤1 by omega) 3)
    have pos : 0<(2:ℕ)^i := by positivity
    simp only [one_pow] at v
    omega
  have size : P.card≤2*(P.card-1) := by omega
  calc
    _ ≤ (P.card*J)*s := Nat.mul_le_mul_right _ density
    _ ≤ (2*(P.card-1)*J)*s := by gcongr
    _ = (2*J)*((P.card-1)*s) := by ring
    _ ≤ (2*J)*(2^i*2^h) := Nat.mul_le_mul_left _ span
    _ ≤ (2*J)*(2^i*(972*J^3)) := by gcongr
    _ = _ := by ring


/-- The normalized base-five coefficient is three modulo four at every
positive binary level. -/
theorem five_step_mod_four (i : ℕ) :
    ∃ c : ℤ, (5 : ℤ)^((2 : ℕ)^(i+1)) = 1+4*(2 : ℤ)^(i+1)*c ∧ 4∣c-3 := by
  induction i with
  | zero => exact ⟨3, by decide, by decide⟩
  | succ i ih =>
    obtain ⟨c, step, t, ht⟩ := ih
    refine ⟨c+2*(2 : ℤ)^(i+1)*c^2, ?_, t+(2 : ℤ)^i*c^2, ?_⟩
    · rw [pow_succ (2 : ℕ) (i+1),pow_mul,step,pow_succ (2 : ℤ) (i+1)]
      ring
    · rw [pow_succ (2 : ℤ) i]
      linear_combination ht

/-- A mixed match with signed upper-digit difference z obeys this
orientation even when its actual upper denominator has been forgotten. -/
theorem signed_carry_class {H m u z : ℤ} {h : ℕ}
    (level : 4*(2 : ℤ)^h∣H) (coefficient : 4∣u-3) (divisor : (2 : ℤ)^h∣z)
    (matchEq : H∣3*m-u*z) : 4*(2 : ℤ)^h∣m-z := by
  have lift := level.trans matchEq
  have other := mul_dvd_mul coefficient divisor
  have product : 4*(2 : ℤ)^h∣3*(m-z) := by
    rw [show 3*(m-z)=(3*m-u*z)+(u-3)*z by ring]
    exact dvd_add lift other
  have cop : IsCoprime ((2 : ℤ)^(h+2)) 3 := (show IsCoprime (2 : ℤ) 3 from ⟨-1,1,by decide⟩).pow_left
  rw [pow_add] at cop
  apply IsCoprime.dvd_of_dvd_mul_left (show IsCoprime (4*(2 : ℤ)^h) 3 by
    convert cop using 1
    ring)
  exact product

/-- A closed product interval of width one period contains a signed carry
from every residue class, including intervals reaching below zero. -/
theorem product_interval_meets {C L lo hi : ℤ} (hC : 0<C) (hL : 0<L)
    (width : C*L≤hi-lo) (z : ℤ) :
    ∃ m : ℤ, L∣m-z ∧ lo≤C*m ∧ C*m≤hi := by
  let b := (C*z-lo)/(C*L)
  let a := (C*z-lo)%(C*L)
  have pos := mul_pos hC hL
  have a0 : 0≤a := Int.emod_nonneg _ pos.ne'
  have a1 : a<C*L := Int.emod_lt_of_pos _ pos
  have reconstruction : a+(C*L)*b=C*z-lo := Int.emod_add_mul_ediv ..
  have value : C*(z-L*b)=lo+a := by linear_combination -reconstruction
  refine ⟨z-L*b, ⟨-b,by ring⟩, ?_, ?_⟩ <;> rw [value] <;> omega

private theorem first_digit_disagreement (k : ℕ) (z : ℤ) (bad : ¬ (2 : ℤ)^k∣z) :
    ∃ h<k, (2 : ℤ)^h∣z ∧ ¬ (2 : ℤ)^(h+1)∣z := by
  induction k with
  | zero => simp at bad
  | succ k ih =>
    by_cases earlier : (2 : ℤ)^k∣z
    · exact ⟨k,Nat.lt_succ_self _,earlier,bad⟩
    · obtain ⟨h,hh,ha,hb⟩ := ih earlier
      exact ⟨h,Nat.lt_succ_of_lt hh,ha,hb⟩

/-- If some bit below k differs, the interval and the forced sign residue
admit a nonzero carry once the interval is wide enough. This conclusion
is about possible scalar carries and places no primality condition on
the two upper variables. -/
theorem candidate_from_distinct_bins {M p q l u z : ℤ} {k : ℕ} (mpos : 0<M)
    (wide : 24*M*(2 : ℤ)^k≤(p+q)*(u-l)) (different : ¬ (2 : ℤ)^k∣z) :
    ∃ h<k, (2 : ℤ)^h∣z ∧ ¬ (2 : ℤ)^(h+1)∣z ∧
      ∃ m : ℤ, m≠0 ∧ 4*(2 : ℤ)^h∣m-z ∧ p*l-q*u≤12*M*m ∧ 12*M*m≤p*u-q*l := by
  obtain ⟨h,hk,hz,hz'⟩ := first_digit_disagreement k z different
  have small : (2 : ℤ)^(h+1)≤(2 : ℤ)^k := pow_le_pow_right₀ (by decide) hk
  rw [pow_succ] at small
  have scaled := mul_le_mul_of_nonneg_left small (show 0≤24*M by positivity)
  have span : (12*M)*(4*(2 : ℤ)^h)≤(p*u-q*l)-(p*l-q*u) := by
    nlinarith only [scaled,wide]
  obtain ⟨m,hm,lo,hi⟩ := product_interval_meets (by positivity) (by positivity) span z
  refine ⟨h,hk,hz,hz',m,?_,hm,lo,hi⟩
  rintro rfl
  have half : (2 : ℤ)^(h+1)∣4*(2 : ℤ)^h := ⟨2,by rw [pow_succ]; ring⟩
  exact hz' (by simpa using half.trans hm)

/-- The complete high digit reduces to the bin of every earlier
precision, including primes belonging to the lower numerical window. -/
theorem full_digit_bin {i k j p : ℕ} (level : i+k≤j) (hp : p∈pool i) :
    p∈inBin i k ((logarithm j p/2^i)%2^k) := by
  have mpos : 0<(2 : ℕ)^i := by positivity
  have tpos : 0<(2 : ℕ)^(i+k) := by positivity
  have cut : logarithm j p%2^(i+k) ≡ logarithm j p [MOD 2^(i+k)] := by simp [Nat.ModEq]
  have period : (5 : ZMod (modulus (i+k)))^(2^(i+k))=1 := by
    simpa only [modulus,ZMod.orderOf_five] using (pow_orderOf_eq_one (5 : ZMod (modulus (i+k))))
  have eq : 5^(logarithm j p%2^(i+k)) ≡ 5^(logarithm j p) [MOD modulus (i+k)] :=
    (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using pow_eq_pow_of_modEq cut period)
  have d : modulus (i+k)∣modulus j := pow_dvd_pow _ (by omega)
  have low := log_above (t:=i+k) (by omega) hp
  have high := log_above (t:=j) (by omega) hp
  have reduce := injective_power (Nat.mod_lt _ tpos) low.1
    ((eq.trans (high.2.of_dvd d)).trans low.2.symm)
  apply mem_filter.mpr
  refine ⟨hp,?_⟩
  rw [←reduce,pow_add,Nat.mod_mul_right_div_self]

/-- If the interval and the signed residue rule exclude every cross-bin
pair, every selected prime has the same k high bits. The size hypotheses
then bound how many bits such an argument can fix at a given density. -/
theorem signed_interval_density_price (P : Finset ℕ) {i j k J l u : ℕ}
    (level : i+k≤j) (sub : P⊆pool i) (enough : 972*2^i≤P.card^3)
    (density : cap i≤P.card*J)
    (width : ∀ p∈P, ∀ q∈P, 24*(2 : ℤ)^i*(2 : ℤ)^k≤((p : ℤ)+q)*((u : ℤ)-l))
    (exclude : ∀ p∈P, ∀ q∈P, let z : ℤ := ((logarithm j p/2^i : ℕ) : ℤ)-((logarithm j q/2^i : ℕ) : ℤ)
      ∀ h<k, (2 : ℤ)^h∣z → ¬ (2 : ℤ)^(h+1)∣z →
        ∀ m : ℤ, m≠0 → 4*(2 : ℤ)^h∣m-z →
          ¬ ((p : ℤ)*l-(q : ℤ)*u≤12*(2 : ℤ)^i*m ∧ 12*(2 : ℤ)^i*m≤(p : ℤ)*u-(q : ℤ)*l)) :
    2^k≤972*J^3 := by
  obtain ⟨a,ha⟩ : P.Nonempty := by
    apply card_pos.mp
    by_contra! bad
    have : P.card=0 := by omega
    rw [this] at enough
    have : 0<972*(2 : ℕ)^i := by positivity
    omega
  let b := (logarithm j a/2^i)%2^k
  have all : P⊆inBin i k b := by
    intro p hp
    let x := logarithm j p/2^i
    let y := logarithm j a/2^i
    have div : (2 : ℤ)^k∣(x : ℤ)-y := by
      by_contra bad
      obtain ⟨h,hk,hz,hz',m,hm,hc,lo,hi⟩ :=
        candidate_from_distinct_bins (by positivity) (width p hp a ha) bad
      exact (exclude p hp a ha h hk hz hz' m hm hc) ⟨lo,hi⟩
    have same : y ≡ x [MOD 2^k] := by
      apply (Int.natCast_modEq_iff).mp
      rw [Int.modEq_iff_dvd]
      exact_mod_cast div
    have mem := full_digit_bin level (sub hp)
    change p∈inBin i k (x%2^k) at mem
    change p∈inBin i k (y%2^k)
    rwa [show y%2^k=x%2^k from same]
  have bigger := card_le_card all
  exact single_bin_density_price (enough.trans (Nat.pow_le_pow_left bigger 3))
    (density.trans (Nat.mul_le_mul_right _ bigger))

/-- Different lower high-digit classes introduce an explicit multiplicative
shift into the product congruence for an ordinary mixed difference. -/
theorem shifted_bin_products {i j h p q r s b g : ℕ} (level : i+h≤j)
    (hp : p∈inBin i h (b+g)) (hq : q∈inBin i h b) (hr : r∈pool j) (hs : s∈pool j)
    (eq : logarithm i p+logarithm j s=logarithm i q+logarithm j r) :
    p*s ≡ (q*r)*5^(2^i*g) [MOD modulus (i+h)] := by
  obtain ⟨px,pdigit⟩ := bin_spec hp
  obtain ⟨qx,qdigit⟩ := bin_spec hq
  have dj : modulus (i+h)∣modulus j := pow_dvd_pow _ (by omega)
  have lp := (log_above (t:=i+h) (by omega) px).2.mul ((log_spec hs).2.of_dvd dj)
  have lq := (log_above (t:=i+h) (by omega) qx).2.mul ((log_spec hr).2.of_dvd dj)
  have sums : logarithm (i+h) p+logarithm j s =
      (logarithm (i+h) q+logarithm j r)+2^i*g := by
    rw [pdigit, qdigit, Nat.mul_add]
    omega
  calc
    p*s ≡ 5^(logarithm (i+h) p+logarithm j s) [MOD modulus (i+h)] := by simpa only [pow_add] using lp.symm
    _ = 5^((logarithm (i+h) q+logarithm j r)+2^i*g) := by rw [sums]
    _ ≡ (q*r)*5^(2^i*g) [MOD modulus (i+h)] := by simpa only [pow_add] using lq.mul_right (5^(2^i*g))

private theorem shifted_residue {E V Q x y : ℕ} {c : ℤ} (scale : Q=16*V)
    (step : (5 : ℤ)^E=1+4*(V : ℤ)*c) (coef : 4∣c-3)
    (initial : x ≡ y*5^E [MOD Q]) (four : y≡1 [MOD 4]) :
    x ≡ y+12*V [MOD Q] := by
  subst Q
  have raw := (Int.natCast_modEq_iff.mpr initial).dvd
  push_cast at raw
  rw [step] at raw
  obtain ⟨a,ha⟩ := raw
  obtain ⟨t,ht⟩ := coef
  have qr4 := (Int.natCast_modEq_iff.mpr four).symm.dvd
  push_cast at qr4
  obtain ⟨b,hb⟩ := qr4
  apply Int.natCast_modEq_iff.mp
  rw [Int.modEq_iff_dvd]
  push_cast
  refine ⟨a-t*y-3*b,?_⟩
  linear_combination ha-4*V*y*ht-12*V*hb

private theorem certified_cap (k U : ℕ) (lo : (4*U)^2≤2^k)
    (hi : 2^k<(4*(U+1))^2) : cap k=U := by
  have a := Nat.le_sqrt'.mpr lo
  have b := Nat.sqrt_lt'.mpr hi
  unfold cap
  omega

private theorem directed_104 {p q r s : ℕ}
    (hp : p∈inBin 78 5 8) (hq : q∈inBin 78 5 0) (hr : r∈pool 104) (hs : s∈pool 104)
    (small : p≤109951162777) (large : 120259084288≤q) :
    logarithm 78 p+logarithm 104 s≠logarithm 78 q+logarithm 104 r := by
  intro eq
  have raw := shifted_bin_products (i:=78) (h:=5) (j:=104) (b:=0) (g:=8) (by decide) hp hq hr hs eq
  obtain ⟨c,step,coef⟩ := five_step_mod_four 80
  have one {n x : ℕ} (hx : x∈pool n) : x≡1 [MOD 12] := (pool_spec hx).2.2
  have qr12 : q*r≡1 [MOD 12] := by simpa using (one (bin_spec hq).1).mul (one hr)
  have ps12 : p*s≡1 [MOD 12] := by simpa using (one (bin_spec hp).1).mul (one hs)
  have critical : p*s ≡ q*r+12*2^81 [MOD modulus 83] := by
    apply shifted_residue (E:=2^78*8) (c:=c) (by decide) _ coef raw (qr12.of_dvd (by decide : 4∣12))
    rw [show (2 : ℕ)^78*8=2^(80+1) by decide, Nat.cast_pow, Nat.cast_ofNat]
    exact step
  clear raw step coef c
  have third : p*s ≡ q*r+12*2^81 [MOD 3] := by
    have same := (ps12.trans qr12.symm).of_dvd (by decide : 3∣12)
    exact same.trans (by simp [Nat.ModEq,Nat.add_mod])
  have full := (Nat.modEq_and_modEq_iff_modEq_mul
    (show (modulus 83).Coprime 3 from (show Nat.Coprime 2 3 by decide).pow_left _)).mp ⟨critical,third⟩
  have psHigh := Nat.mul_le_mul small (pool_spec hs).1.2
  have qrLow := Nat.mul_le_mul large (pool_spec hr).1.1
  have qrHigh := Nat.mul_le_mul (pool_spec (bin_spec hq).1).1.2 (pool_spec hr).1.2
  have psLow := Nat.mul_le_mul (pool_spec (bin_spec hp).1).1.1 (pool_spec hs).1.1
  have c104 := certified_cap 104 1125899906842624 (by decide) (by decide)
  have c103 := certified_cap (104-1) 796131459065721 (by decide) (by decide)
  have c78 := certified_cap 78 137438953472 (by decide) (by decide)
  have c77 := certified_cap (78-1) 97184015999 (by decide) (by decide)
  rw [c104] at psHigh
  rw [c103] at qrLow
  rw [c104,c78] at qrHigh
  rw [c103,c77] at psLow
  change p*s≤123794003927862487545806848 at psHigh
  change 95742040240113083729575936≤q*r at qrLow
  change q*r≤154742504910672534362390528 at qrHigh
  change 77371252455946471899552000≤p*s at psLow
  have left : p*s<q*r+12*2^81 := by
    clear * - psHigh qrLow
    omega
  have right : q*r+12*2^81<p*s+modulus 83*3 := by
    clear * - qrHigh psLow
    unfold modulus
    omega
  exact (not_le_of_gt left) (full.symm.le_of_lt_add right)

/-- A concrete union of two distinct high-digit classes. Each summand
uses its own numerical subinterval of lower primes. -/
noncomputable def split104Primes : Finset ℕ :=
  ((inBin 78 5 8).filter (fun p => p≤109951162777)) ∪
  ((inBin 78 5 0).filter (fun p => 120259084288≤p))

noncomputable def split104Marks : Finset ℕ :=
  split104Primes.image (fun p => 2^78+logarithm 78 p)

theorem split104_sub : split104Marks⊆block 78 := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  refine mem_image.mpr ⟨p,?_,rfl⟩
  rcases mem_union.mp hp with h|h <;> exact (bin_spec (mem_filter.mp h).1).1

theorem split104_card : split104Marks.card=split104Primes.card := by
  have inj : Set.InjOn (fun p => 2^78+logarithm 78 p) (pool 78 : Set ℕ) :=
    card_image_iff.mp (block_card 78)
  have sub : split104Primes⊆pool 78 := by
    intro p hp
    rcases mem_union.mp hp with h|h <;> exact (bin_spec (mem_filter.mp h).1).1
  exact card_image_of_injOn (fun _ ha _ hb eq => inj (sub ha) (sub hb) eq)

theorem split104_sidon : IsSidon (split104Marks : Set ℕ) :=
  Set.IsSidon.subset (block_sidon 78) split104_sub

/-- All within-class and cross-class differences are excluded against
the full upper block at (78,104). -/
theorem stage_104_two_bins {a b u v : ℕ} (ha : a∈split104Marks) (hb : b∈split104Marks)
    (hu : u∈block 104) (hv : v∈block 104) (ba : b<a) (vu : v<u) : a-b≠u-v := by
  intro diff
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hu
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hv
  have upperR : 2^104+logarithm 104 r∈block 104 := mem_image.mpr ⟨r,hr,rfl⟩
  have upperS : 2^104+logarithm 104 s∈block 104 := mem_image.mpr ⟨s,hs,rfl⟩
  have eq : logarithm 78 p+logarithm 104 s=logarithm 78 q+logarithm 104 r := by omega
  rcases mem_union.mp hp with pp|pp <;> rcases mem_union.mp hq with qq|qq
  · exact separated_bin (i:=78) (j:=104) (h:=5) (c:=8) (by decide) (by decide)
      (mem_image.mpr ⟨p,(mem_filter.mp pp).1,rfl⟩) (mem_image.mpr ⟨q,(mem_filter.mp qq).1,rfl⟩)
      upperR upperS ba vu diff
  · exact directed_104 (mem_filter.mp pp).1 (mem_filter.mp qq).1 hr hs (mem_filter.mp pp).2 (mem_filter.mp qq).2 eq
  · exact directed_104 (mem_filter.mp qq).1 (mem_filter.mp pp).1 hs hr (mem_filter.mp qq).2 (mem_filter.mp pp).2 eq.symm
  · exact separated_bin (i:=78) (j:=104) (h:=5) (c:=0) (by decide) (by decide)
      (mem_image.mpr ⟨p,(mem_filter.mp pp).1,rfl⟩) (mem_image.mpr ⟨q,(mem_filter.mp qq).1,rfl⟩)
      upperR upperS ba vu diff

private theorem even_cap (a : ℕ) : cap (2*a+4)=2^a := by
  unfold cap
  rw [show 2*a+4=(a+2)*2 by omega,pow_mul,Nat.sqrt_eq',pow_add]
  simp

private theorem cap_le_twice_prime {i p : ℕ} (pos : 1 ≤ i) (hp : p∈pool i) : cap i ≤ 2*p := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  calc
    (cap i)^2 ≤ 2*(cap (i-1)+1)^2 := (cap_growth pos).le
    _ ≤ 2*p^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (pool_spec hp).1.1 2)
    _ ≤ (2*p)^2 := by nlinarith

set_option maxHeartbeats 700000 in
/-- On every diagonal pair (6t,8t) with t=n+12 the full upper numerical
window is wide enough to admit all low sign residues through n bits. -/
theorem diagonal_signed_width (n : ℕ) {p q : ℕ}
    (hp : p∈pool (6*(n+12))) (hq : q∈pool (6*(n+12))) :
    24*(2 : ℤ)^(6*(n+12))*(2 : ℤ)^n ≤
      ((p : ℤ)+q)*((cap (8*(n+12)) : ℤ)-(cap (8*(n+12)-1)+1 : ℕ)) := by
  let i := 6*(n+12)
  let j := 8*(n+12)
  have lower : cap i≤p+q := by
    have positive : 1 ≤ i := by dsimp [i]; omega
    have a := cap_le_twice_prime positive hp
    have b := cap_le_twice_prime positive hq
    omega
  have ci : cap i=2^(3*n+34) := by
    rw [show i=2*(3*n+34)+4 by dsimp [i]; omega,even_cap]
  have cj : cap j=2^(4*n+46) := by
    rw [show j=2*(4*n+46)+4 by dsimp [j]; omega,even_cap]
  have scale : 2^j=(4*cap j)^2 := by
    rw [cj,show (4 : ℕ)=2^2 by decide,←pow_add,←pow_mul]
    congr 1
    dsimp [j]
    omega
  have side := Nat.mul_le_mul_right 2 (cap_square_bounds (j-1)).1
  have jpos : 1 ≤ j := by dsimp [j]; omega
  rw [←pow_succ, Nat.sub_add_cancel jpos,scale] at side
  have prev : 4*cap (j-1)≤3*cap j := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    nlinarith only [side]
  have big : 8≤cap j := cj ▸ (show 2^3≤2^(4*n+46) from Nat.pow_le_pow_right (by decide) (by omega))
  have order : cap (j-1)+1≤cap j := by omega
  have width : cap j≤8*(cap j-(cap (j-1)+1)) := by omega
  have factor : 8*(24*2^i*2^n)≤cap i*cap j := by
    calc
      _ = 192*2^(i+n) := by rw [pow_add]; ring
      _ ≤ 256*2^(i+n) := Nat.mul_le_mul_right _ (by decide)
      _ = 2^((i+n)+8) := by rw [pow_add]; ring
      _ = cap i*cap j := by
        rw [ci,cj,show (i+n)+8=(3*n+34)+(4*n+46) by dsimp [i]; omega,pow_add]
  have final : 24*2^i*2^n ≤ (p+q)*(cap j-(cap (j-1)+1)) := by
    have scaled : 8*(24*2^i*2^n)≤8*((p+q)*(cap j-(cap (j-1)+1))) := calc
        _ ≤ cap i*cap j := factor
        _ ≤ (p+q)*(8*(cap j-(cap (j-1)+1))) := Nat.mul_le_mul lower width
        _ = _ := by ring
    omega
  have cast := Int.ofNat_le.mpr final
  push_cast [Nat.cast_sub order] at cast
  exact cast

/-- Excluding every candidate by the signed residue and numerical product
interval, at the first differing bit below k. -/
def signWindowExcludes (P : Finset ℕ) (i j k : ℕ) : Prop :=
  ∀ p∈P, ∀ q∈P,
    let z : ℤ := ((logarithm j p/2^i : ℕ) : ℤ)-((logarithm j q/2^i : ℕ) : ℤ)
    ∀ h<k, (2 : ℤ)^h∣z → ¬ (2 : ℤ)^(h+1)∣z →
      ∀ m : ℤ, m≠0 → 4*(2 : ℤ)^h∣m-z →
        ¬ ((p : ℤ)*(cap (j-1)+1 : ℕ)-(q : ℤ)*cap j≤12*(2 : ℤ)^i*m ∧
          12*(2 : ℤ)^i*m≤(p : ℤ)*cap j-(q : ℤ)*(cap (j-1)+1 : ℕ))

/-- A bound on the density of every proposed family using only the
signed residue rule on the three-quarter diagonal. This holds for every
n and arbitrary unions of high-digit classes and numerical subwindows. -/
theorem diagonal_signed_window_price (n J : ℕ) (P : Finset ℕ)
    (sub : P⊆pool (6*(n+12))) (enough : 972*2^(6*(n+12))≤P.card^3)
    (density : cap (6*(n+12))≤P.card*J)
    (exclude : signWindowExcludes P (6*(n+12)) (8*(n+12)) n) :
    2^n≤972*J^3 :=
  signed_interval_density_price (i:=6*(n+12)) (j:=8*(n+12)) (k:=n)
    (l:=cap (8*(n+12)-1)+1) (u:=cap (8*(n+12))) P (by omega) sub enough density
    (fun p hp q hq => diagonal_signed_width n (sub hp) (sub hq)) exclude

/-- Count ordinary long differences with endpoints in different digit
classes. A bound B on each class and a bound t on short lengths are
enough. For a Sidon ruler every positive difference has unique endpoints. -/
theorem many_long_cross_class (S : Finset ℕ) (x z : ℕ → ℕ) (B t : ℕ)
    (inject : Set.InjOn x S)
    (unique : ∀ p∈S, ∀ q∈S, ∀ a∈S, ∀ b∈S, x q<x p → x b<x a →
      x p-x q=x a-x b → p=a ∧ q=b)
    (mass : ∀ p∈S, (S.filter (fun q => z q=z p)).card≤B) :
    let D := (S×ˢS).filter (fun v => z v.1≠z v.2 ∧ x v.2<x v.1 ∧ t≤x v.1-x v.2)
    S.card^2≤S.card*B+2*(t+D.card) := by
  let pairs := S×ˢS
  let same := pairs.filter (fun v => z v.1=z v.2)
  let apart := pairs.filter (fun v => z v.1≠z v.2)
  let up := apart.filter (fun v => x v.2<x v.1)
  let down := apart.filter (fun v => ¬x v.2<x v.1)
  let long := up.filter (fun v => t≤x v.1-x v.2)
  let short := up.filter (fun v => ¬t≤x v.1-x v.2)
  have total : same.card+apart.card=S.card^2 := by
    simpa only [same,apart,pairs,card_product,pow_two] using
      card_filter_add_card_filter_not (s:=pairs) (p:=fun v => z v.1=z v.2)
  have small : same.card≤S.card*B := by
    calc
      same.card = ∑ p∈S, (same.filter (fun v => v.1=p)).card := card_eq_sum_card_fiberwise
        (fun v hv => (mem_product.mp (mem_filter.mp hv).1).1)
      _ ≤ ∑ _p∈S, B := by
        apply sum_le_sum
        intro p hp
        apply le_trans _ (mass p hp)
        apply card_le_card_of_injOn (fun v : ℕ×ℕ => v.2)
        · intro v hv
          obtain ⟨hs,hp'⟩ := mem_filter.mp hv
          obtain ⟨hmem,hz⟩ := mem_filter.mp hs
          exact mem_filter.mpr ⟨(mem_product.mp hmem).2,by simpa only [←hp'] using hz.symm⟩
        · intro a ha b hb he
          exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he
      _ = _ := by simp
  have split : up.card+down.card=apart.card := card_filter_add_card_filter_not ..
  have orient : down.card≤up.card := by
    apply card_le_card_of_injOn (fun v : ℕ×ℕ => (v.2,v.1))
    · rintro ⟨p,q⟩ h
      change (p,q)∈down at h
      change (q,p)∈up
      obtain ⟨pair,hz,ord⟩ : (p∈S ∧ q∈S) ∧ z p≠z q ∧ ¬x q<x p := by
        simpa only [down,apart,pairs,mem_filter,mem_product,and_assoc] using h
      have ne : x p≠x q := fun he => hz (congrArg z (inject pair.1 pair.2 he))
      simpa only [up,apart,pairs,mem_filter,mem_product,and_assoc] using
        (show (q∈S ∧ p∈S) ∧ z q≠z p ∧ x p<x q from ⟨⟨pair.2,pair.1⟩,hz.symm,by omega⟩)
    · intro a _ b _ he
      exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
  have splitLong : long.card+short.card=up.card := card_filter_add_card_filter_not ..
  have few : short.card≤t := by
    rw [← card_range t]
    apply card_le_card_of_injOn (fun v : ℕ×ℕ => x v.1-x v.2)
    · intro v hv
      exact mem_range.mpr (Nat.lt_of_not_ge (mem_filter.mp hv).2)
    · rintro ⟨p,q⟩ hpq ⟨a,b⟩ hab he
      have spec {v : ℕ×ℕ} (h : v∈short) : (v.1∈S ∧ v.2∈S) ∧ x v.2<x v.1 := by
        obtain ⟨hh,_⟩ := mem_filter.mp h
        obtain ⟨ha,ho⟩ := mem_filter.mp hh
        exact ⟨mem_product.mp (mem_filter.mp ha).1,ho⟩
      obtain ⟨pq,ord⟩ := spec hpq
      obtain ⟨ab,ord'⟩ := spec hab
      obtain ⟨rfl,rfl⟩ := unique p pq.1 q pq.2 a ab.1 b ab.2 ord ord' he
      rfl
  have eql : (S×ˢS).filter (fun v => z v.1≠z v.2 ∧ x v.2<x v.1 ∧ t≤x v.1-x v.2)=long := by
    ext v
    simp only [long,up,apart,pairs,mem_filter,mem_product,and_assoc]
  dsimp only
  rw [eql]
  omega

/-- If at least a constant fraction of lower pairs survives the coarse
test, assigning one candidate label to each incurs a quadratic cost. -/
theorem coarse_pair_cost {n B t N K P : ℕ}
    (count : n^2≤n*B+2*(t+N)) (spread : 2*B≤n) (fewShort : 8*t≤n^2)
    (labels : N^2≤K*(N+2*P)) (many : 2*K≤N) : n^4≤256*K*P := by
  have one : n^2≤8*N := by nlinarith only [count, Nat.mul_le_mul_left n spread, fewShort]
  have two : N^2≤4*K*P := by nlinarith only [labels, Nat.mul_le_mul_right N many]
  have squared := Nat.pow_le_pow_left one 2
  nlinarith only [squared,two]

/-- The actual lower prime pairs in ordinary increasing-offset orientation
that differ in the first k upper digits and exceed the length threshold. -/
noncomputable def crossDigitPairs (P : Finset ℕ) (i j k t : ℕ) : Finset (ℕ×ℕ) :=
  let z := fun p => (logarithm j p/2^i)%2^k
  (P×ˢP).filter (fun v => z v.1≠z v.2 ∧ logarithm i v.2<logarithm i v.1 ∧
    t≤logarithm i v.1-logarithm i v.2)

/-- A finite lower bound for the number of long candidate lengths on the
actual prime ruler. The largest admissible class has the stated cubic
bound even when the lower primes are chosen selectively. -/
theorem prime_cross_pair_mass (P : Finset ℕ) {i j k : ℕ} (t : ℕ)
    (sub : P⊆pool i) (level : i+k≤j) : ∃ B : ℕ,
    B^3*2^k≤486*(2^i*2^k+(cap i)^3) ∧
    P.card^2≤P.card*B+2*(t+(crossDigitPairs P i j k t).card) := by
  let z := fun p => (logarithm j p/2^i)%2^k
  obtain ⟨b,_,hm⟩ := (range (2^k)).exists_max_image (fun b => (inBin i k b).card)
    ⟨0,mem_range.mpr (by positivity)⟩
  refine ⟨(inBin i k b).card,every_bin_bound i k b,?_⟩
  have mass (p) (hp : p∈P) : (P.filter (fun q => z q=z p)).card≤(inBin i k b).card := by
    apply le_trans _ (hm (z p) (mem_range.mpr (Nat.mod_lt _ (by positivity))))
    apply card_le_card
    intro q hq
    obtain ⟨hh,eq⟩ := mem_filter.mp hq
    rw [←eq]
    exact full_digit_bin level (sub hh)
  have markInj : Set.InjOn (fun p => 2^i+logarithm i p) (pool i : Set ℕ) :=
    card_image_iff.mp (block_card i)
  have inj : Set.InjOn (logarithm i) (P : Set ℕ) := fun p hp q hq eq =>
    markInj (sub hp) (sub hq) (congrArg (2^i+·) eq)
  have image (p) (hp : p∈P) : 2^i+logarithm i p∈block i := mem_image.mpr ⟨p,sub hp,rfl⟩
  apply many_long_cross_class P (logarithm i) z _ t inj _ mass
  intro p hp q hq a ha c hc ho ho' he
  obtain ⟨sameP,sameQ⟩ := OMA.R_Erdos1191_erdos_1191_parts_ii_R2.sidon_positive_difference_unique
    (block i) (block_sidon i) (image p hp) (image q hq) (image a ha) (image c hc)
    (by omega) (by omega) (by omega)
  exact ⟨markInj (sub hp) (sub ha) sameP, markInj (sub hq) (sub hc) sameQ⟩

/-- Each pair in the counting lower bound on this diagonal admits a
nonzero signed carry in its own product interval. -/
theorem every_cross_pair_candidate (n t : ℕ) (P : Finset ℕ) {p q : ℕ}
    (sub : P⊆pool (6*(n+12))) (pair : (p,q)∈crossDigitPairs P (6*(n+12)) (8*(n+12)) n t) :
    let i := 6*(n+12)
    let j := 8*(n+12)
    let z : ℤ := ((logarithm j p/2^i : ℕ) : ℤ)-((logarithm j q/2^i : ℕ) : ℤ)
    ∃ h<n, (2 : ℤ)^h∣z ∧ ¬ (2 : ℤ)^(h+1)∣z ∧
      ∃ m : ℤ, m≠0 ∧ 4*(2 : ℤ)^h∣m-z ∧
        (p : ℤ)*(cap (j-1)+1 : ℕ)-(q : ℤ)*cap j≤12*(2 : ℤ)^i*m ∧
        12*(2 : ℤ)^i*m≤(p : ℤ)*cap j-(q : ℤ)*(cap (j-1)+1 : ℕ) := by
  obtain ⟨mem,which,_,_⟩ := mem_filter.mp pair
  obtain ⟨hp,hq⟩ := mem_product.mp mem
  apply candidate_from_distinct_bins (by positivity) (diagonal_signed_width n (sub hp) (sub hq))
  intro eq
  have same : logarithm (8*(n+12)) q/2^(6*(n+12)) ≡ logarithm (8*(n+12)) p/2^(6*(n+12)) [MOD 2^n] := by
    apply Int.natCast_modEq_iff.mp
    rw [Int.modEq_iff_dvd]
    exact_mod_cast eq
  exact which same.symm

/-- Finite lower bound for the same-label count under any choice of one
candidate per retained cross-class difference. The four hypotheses
involve only the lower population, its class bound, the short-length
threshold, and the label budget. -/
theorem candidate_label_pairs_on_diagonal {κ : Type*} [DecidableEq κ]
    (n t : ℕ) (P : Finset ℕ) (K : Finset κ) (key : ℕ×ℕ → κ)
    (sub : P⊆pool (6*(n+12)))
    (spread : ∀ B : ℕ, B^3*2^n≤486*(2^(6*(n+12))*2^n+(cap (6*(n+12)))^3) → 2*B≤P.card)
    (short : 8*t≤P.card^2) (budget : 16*K.card≤P.card^2)
    (keys : ∀ v∈crossDigitPairs P (6*(n+12)) (8*(n+12)) n t, key v∈K) :
    let S := crossDigitPairs P (6*(n+12)) (8*(n+12)) n t
    P.card^4≤256*K.card*(∑ k∈K, ((S.filter (fun v => key v=k)).card).choose 2) := by
  let S := crossDigitPairs P (6*(n+12)) (8*(n+12)) n t
  obtain ⟨B, capBound, count⟩ := prime_cross_pair_mass (k:=n) (j:=8*(n+12)) P t sub (by omega)
  change P.card^2≤P.card*B+2*(t+S.card) at count
  have half := spread B capBound
  have ample : P.card^2≤8*S.card := by
    nlinarith only [count, Nat.mul_le_mul_left P.card half,short]
  have enough : 2*K.card≤S.card := by omega
  let f := fun k => (S.filter (fun v => key v=k)).card
  have squares (m : ℕ) : m^2=m+2*m.choose 2 := by
    induction m with
    | zero => decide
    | succ m ih => rw [Nat.choose_succ_succ m 1,Nat.choose_one_right]; nlinarith only [ih]
  have sum : S.card=∑ k∈K, f k := card_eq_sum_card_fiberwise (fun v hv => keys v hv)
  have cs : (∑ k∈K, f k)^2 ≤ K.card*∑ k∈K,(f k)^2 := sq_sum_le_card_mul_sum_sq
  have labels : S.card^2≤K.card*(S.card+2*∑ k∈K,(f k).choose 2) := by
    rw [sum]
    calc
      _ ≤ _ := cs
      _ = _ := by simp only [squares,sum_add_distrib,←mul_sum]
  exact coarse_pair_cost count half short labels enough

end Erdos1191ThinnedWindows

/- # Realizing a candidate carry by an integer upper denominator

Keep the complete binary congruence and an integer denominator equal
to one modulo twelve. The upper numerator is allowed to be rational.
When the numerical interval has sufficient margin, every pair whose
digits differ at the given depth has such a candidate.
-/
namespace Erdos1191DenominatorLift

/-- Select one member of a progression, with a scaled error smaller
than one period. -/
theorem round_progression {C L : ℤ} (positive : 0<C) (period : 0<L) (a z : ℤ) :
    ∃ m : ℤ, L∣m-z ∧ a≤C*m ∧ C*m<a+C*L := by
  let t := (C*z-a)/(C*L)
  let r := (C*z-a)%(C*L)
  have pos := mul_pos positive period
  have nonnegative : 0≤r := Int.emod_nonneg _ pos.ne'
  have less : r<C*L := Int.emod_lt_of_pos _ pos
  have rebuild : r+(C*L)*t=C*z-a := Int.emod_add_mul_ediv ..
  have eq : C*(z-L*t)=a+r := by linear_combination -rebuild
  exact ⟨z-L*t,⟨-t,by ring⟩,by omega,by omega⟩

/-- For a digit difference g*v, u=3 modulo four, the carry class
m=g*v modulo 4g already suffices to solve the *full* congruence in an
integer s=1 modulo twelve. A representative exists in any interval of
length 12*L, where the full binary period is 4*g*L. -/
theorem lift_full_denominator {g L u v m : ℤ} (lpos : 0<L)
    (coefficient : 4∣u-3) (cop : IsCoprime (3*u*v) L) (res : 4*g∣m-g*v) (center : ℤ) :
    ∃ s : ℤ, 12∣s-1 ∧ center≤ s ∧ s<center+12*L ∧ 4*g*L∣3*m-u*s*(g*v) := by
  obtain ⟨c,hc⟩ := coefficient
  obtain ⟨b,hb⟩ := res
  obtain ⟨x,y,bez⟩ := cop
  let e := 3*b-c*v
  let s₀ := 1+12*(x*e)
  obtain ⟨s,⟨k,hk⟩,low,high⟩ := round_progression (C:=1) (by decide) (L:=12*L) (by positivity) center s₀
  have sEq : s=1+12*(x*e)+12*L*k := by dsimp [s₀] at hk; omega
  refine ⟨s,⟨x*e+L*k,by rw [sEq]; ring⟩,by simpa using low,by simpa using high,?_⟩
  refine ⟨y*e-3*u*v*k,?_⟩
  rw [sEq]
  dsimp only [e]
  linear_combination 3*hb - g*v*hc - 4*g*(3*b-c*v)*bez

/-- A denominator satisfying the complete congruence and a real
numerator in the upper window. Both are controlled by the same carry.
The quantity ps-12Mm is between q*l and q*u, so division by q gives
an upper numerator in [l,u]. Its integrality is a separate condition. -/
theorem full_window_candidate {M g L u v p q l hi center R : ℤ}
    (mpos : 0<M) (gpos : 0<g) (lpos : 0<L) (ppos : 0<p) (qpos : 0<q)
    (odd : ¬ 2∣v) (coefficient : 4∣u-3) (unit : IsCoprime (3*u*v) L)
    (lower : l≤center-R) (upper : center+R≤hi)
    (sRoom : 12*L≤R) (productRoom : p*(12*L)+(12*M)*(4*g)≤q*R) :
    ∃ m s : ℤ, m≠0 ∧ 4*g∣m-g*v ∧ 12∣s-1 ∧ l≤ s ∧ s≤hi ∧
      4*g*L∣3*m-u*s*(g*v) ∧ q*l≤p*s-12*M*m ∧ p*s-12*M*m≤q*hi := by
  obtain ⟨m,hm,ml,mu⟩ := round_progression (C:=12*M) (by positivity) (L:=4*g)
    (by positivity) ((p-q)*center) (g*v)
  obtain ⟨s,hs,sl,su,cong⟩ := lift_full_denominator lpos coefficient unit hm center
  have nonzero : m≠0 := by
    rintro rfl
    obtain ⟨z,hz⟩ := hm
    apply odd
    refine ⟨-2*z,?_⟩
    apply mul_left_cancel₀ gpos.ne'
    linear_combination -hz
  have rc : 0≤R := by omega
  have a := mul_le_mul_of_nonneg_left sl ppos.le
  have b := mul_le_mul_of_nonneg_left su.le ppos.le
  have c := mul_le_mul_of_nonneg_left lower qpos.le
  have d := mul_le_mul_of_nonneg_left upper qpos.le
  have term : 0≤p*(12*L) := by positivity
  have term' : 0≤12*M*(4*g) := by positivity
  refine ⟨m,s,nonzero,hm,hs,by omega,by omega,cong,?_,?_⟩ <;>
    nlinarith only [ml,mu.le,a,b,c,d,term,term',productRoom]

/-- Once the other conditions are met, the numerator is an integer in
the upper window exactly when the lower partner divides ps-12Mm. -/
theorem integral_numerator {q l hi y : ℤ} (qpos : 0<q) (low : q*l≤y) (high : y≤q*hi) :
    (∃ r : ℤ, l≤r ∧ r≤hi ∧ y=q*r) ↔ q∣y := by
  constructor
  · rintro ⟨r,_,_,eq⟩
    exact ⟨r,eq⟩
  · rintro ⟨r,rfl⟩
    exact ⟨r,(mul_le_mul_iff_right₀ qpos).mp low,(mul_le_mul_iff_right₀ qpos).mp high,rfl⟩

/-- The power-of-two specialization. The full signed digit z and its
first nonzero bit determine a unit after division. -/
theorem binary_window_candidate {w h : ℕ} {M u z p q l hi center R : ℤ}
    (depth : h+2≤w) (mpos : 0<M) (ppos : 0<p) (qpos : 0<q)
    (divisor : (2 : ℤ)^h∣z) (first : ¬ (2 : ℤ)^(h+1)∣z) (coefficient : 4∣u-3)
    (lower : l≤center-R) (upper : center+R≤hi)
    (sRoom : 12*(2 : ℤ)^w≤R)
    (productRoom : p*(12*(2 : ℤ)^w)+(12*M)*(4*(2 : ℤ)^h)≤q*R) :
    ∃ m s : ℤ, m≠0 ∧ 4*(2 : ℤ)^h∣m-z ∧ 12∣s-1 ∧ l≤ s ∧ s≤hi ∧
      (2 : ℤ)^w∣3*m-u*s*z ∧ q*l≤p*s-12*M*m ∧ p*s-12*M*m≤q*hi := by
  obtain ⟨v,hv⟩ := divisor
  have oddv : ¬ (2 : ℤ)∣v := by
    rintro ⟨b,hb⟩
    exact first ⟨b,by rw [hv,hb,pow_succ]; ring⟩
  obtain ⟨c,hc⟩ := coefficient
  have ueq : u=3+4*c := by omega
  have veq : v=2*(v/2)+1 := by omega
  have unit : IsCoprime (3*u*v) (2 : ℤ) := by
    refine ⟨1,-(6*c*v+9*(v/2)+4),?_⟩
    linear_combination 3*v*ueq+9*veq
  let L := (2 : ℤ)^(w-(h+2))
  have smaller : L≤(2 : ℤ)^w := pow_le_pow_right₀ (by decide) (Nat.sub_le ..)
  have id : (2 : ℤ)^w=4*(2 : ℤ)^h*L := by
    rw [show w=h+2+(w-(h+2)) by omega] at ⊢
    dsimp only [L]
    rw [pow_add,pow_add]
    congr 1
    ring
  have room := mul_le_mul_of_nonneg_left smaller (by decide : (0 : ℤ)≤12)
  obtain ⟨m,s,hn,hcarr,hs,sl,su,cong,rl,ru⟩ := full_window_candidate
    mpos (by positivity : 0<(2 : ℤ)^h) (show 0<L by dsimp [L]; positivity)
    ppos qpos oddv ⟨c,hc⟩ (unit.pow_right) lower upper (room.trans sRoom)
    ((add_le_add (mul_le_mul_of_nonneg_left room ppos.le) (le_refl _)).trans productRoom)
  rw [hv,id]
  exact ⟨m,s,hn,hcarr,hs,sl,su,cong,rl,ru⟩

end Erdos1191DenominatorLift

namespace Erdos1191ThinnedWindows
open Finset

private theorem even_upper_neighbor {j : ℕ} (jpos : 1 ≤ j) (scale : 2^j=(4*cap j)^2) :
    4*cap (j-1)≤3*cap j := by
  have side := Nat.mul_le_mul_right 2 (cap_square_bounds (j-1)).1
  rw [←pow_succ,Nat.sub_add_cancel jpos,scale] at side
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  nlinarith only [side]

set_option maxHeartbeats 1400000 in
/-- The numerical windows at i=6(n+16), j=8(n+16) have room to choose
both the carry and the denominator. The upper numerator stays in its
prescribed range after the two integer roundings. -/
theorem diagonal_denominator_margins (n h : ℕ) (depth : h<n) {p q : ℕ}
    (hp : p∈pool (6*(n+16))) (hq : q∈pool (6*(n+16))) :
    let i := 6*(n+16)
    let j := 8*(n+16)
    let H := (2 : ℤ)^(2*(n+16))
    let R := (2 : ℤ)^(4*n+58)
    ((cap (j-1)+1 : ℕ) : ℤ)≤14*R-R ∧ 14*R+R≤cap j ∧
      12*H≤R ∧ (p : ℤ)*(12*H)+(12*(2 : ℤ)^i)*(4*(2 : ℤ)^h)≤q*R := by
  let i := 6*(n+16)
  let j := 8*(n+16)
  let w := 2*(n+16)
  let H := (2 : ℤ)^w
  let R := (2 : ℤ)^(4*n+58)
  have ci : cap i=2^(3*n+46) := by
    rw [show i=2*(3*n+46)+4 by dsimp [i]; omega,even_cap]
  have cj : cap j=2^(4*n+62) := by
    rw [show j=2*(4*n+62)+4 by dsimp [j]; omega,even_cap]
  have scale : 2^j=(4*cap j)^2 := by
    rw [cj,show (4 : ℕ)=2^2 by decide,←pow_add,←pow_mul]
    exact congrArg ((2 : ℕ)^·) (by dsimp [j]; omega)
  have prev := even_upper_neighbor (j:=j) (by dsimp [j]; omega) scale
  have uCap : (cap j : ℤ)=16*R := by
    rw [cj,Nat.cast_pow,Nat.cast_ofNat,show 4*n+62=4+(4*n+58) by omega,pow_add]
    rfl
  have previ : (4 : ℤ)*cap (j-1)≤3*cap j := by exact_mod_cast prev
  have rpos : 0<R := by dsimp [R]; positivity
  have wide : 48*H≤R := by
    calc
      _ ≤ (2 : ℤ)^6*H := mul_le_mul_of_nonneg_right (by decide) (by dsimp [H]; positivity)
      _ = (2 : ℤ)^(6+w) := (pow_add ..).symm
      _ ≤ R := pow_le_pow_right₀ (by decide) (by dsimp [w]; omega)
  have boundq := cap_le_twice_prime (i:=i) (by dsimp [i]; omega) hq
  have boundp : p≤2*q := (pool_spec hp).1.2.trans boundq
  rw [ci,show 3*n+46=(3*n+45)+1 by omega,pow_succ] at boundq
  have qLowNat : 2^(3*n+45)≤q := by omega
  have qLow : (2 : ℤ)^(3*n+45)≤q := by exact_mod_cast qLowNat
  have first : 2*((p : ℤ)*(12*H))≤q*R := by
    calc
      _ = (p : ℤ)*(24*H) := by ring
      _ ≤ (2*q : ℤ)*(24*H) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast boundp) (by dsimp [H]; positivity)
      _ = (q : ℤ)*(48*H) := by ring
      _ ≤ q*R := mul_le_mul_of_nonneg_left wide (Int.natCast_nonneg q)
  have second : 2*((12*(2 : ℤ)^i)*(4*(2 : ℤ)^h))≤q*R := by
    calc
      _ = 96*(2 : ℤ)^i*(2 : ℤ)^h := by ring
      _ ≤ (2 : ℤ)^7*(2 : ℤ)^i*(2 : ℤ)^n := by
        apply mul_le_mul _ (pow_le_pow_right₀ (by decide) depth.le) (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (by decide) (by positivity)
      _ = (2 : ℤ)^((7+i)+n) := by rw [pow_add,pow_add]
      _ = (2 : ℤ)^(3*n+45)*R := by
        rw [show (7+i)+n=(3*n+45)+(4*n+58) by dsimp [i]; omega,pow_add]
      _ ≤ q*R := mul_le_mul_of_nonneg_right qLow rpos.le
  change ((cap (j-1)+1 : ℕ) : ℤ)≤14*R-R ∧ 14*R+R≤cap j ∧
    12*H≤R ∧ (p : ℤ)*(12*H)+(12*(2 : ℤ)^i)*(4*(2 : ℤ)^h)≤q*R
  push_cast
  omega

/-- The full lifted congruence admits an integer denominator in the
actual numerical upper range, in the correct class modulo twelve,
for every retained cross-class long lower difference. Its rational
upper numerator also belongs to that numerical window. -/
theorem every_cross_pair_full_denominator (n t : ℕ) (P : Finset ℕ) {p q : ℕ}
    (sub : P⊆pool (6*(n+16))) (pair : (p,q)∈crossDigitPairs P (6*(n+16)) (8*(n+16)) n t) :
    let i := 6*(n+16)
    let j := 8*(n+16)
    let z : ℤ := ((logarithm j p/2^i : ℕ) : ℤ)-((logarithm j q/2^i : ℕ) : ℤ)
    ∃ c m s : ℤ, (5 : ℤ)^((2 : ℕ)^i)=1+4*(2 : ℤ)^i*c ∧ m≠0 ∧
      12∣s-1 ∧ (cap (j-1)+1 : ℕ)≤ s ∧ s≤cap j ∧
      (2 : ℤ)^(j-i)∣3*m-(p : ℤ)*c*s*z ∧
      (q : ℤ)*(cap (j-1)+1 : ℕ)≤(p : ℤ)*s-12*(2 : ℤ)^i*m ∧
      (p : ℤ)*s-12*(2 : ℤ)^i*m≤(q : ℤ)*cap j := by
  let i := 6*(n+16)
  let j := 8*(n+16)
  let z : ℤ := ((logarithm j p/2^i : ℕ) : ℤ)-((logarithm j q/2^i : ℕ) : ℤ)
  obtain ⟨mem,which,_,_⟩ := mem_filter.mp pair
  obtain ⟨hp,hq⟩ := mem_product.mp mem
  have distinct : ¬ (2 : ℤ)^n∣z := by
    intro hd
    have same : logarithm j q/2^i ≡ logarithm j p/2^i [MOD 2^n] := by
      apply Int.natCast_modEq_iff.mp
      rw [Int.modEq_iff_dvd]
      dsimp only [z] at hd
      exact_mod_cast hd
    exact which same.symm
  obtain ⟨h,hn,hd,hfirst⟩ := first_digit_disagreement n z distinct
  obtain ⟨lb,ub,sRoom,productRoom⟩ := diagonal_denominator_margins n h hn (sub hp) (sub hq)
  have spos : 1 ≤ i := by dsimp [i]; omega
  obtain ⟨c,step,coef⟩ := five_step_mod_four (i-1)
  rw [Nat.sub_add_cancel spos] at step
  have one : p≡1 [MOD 4] := (show p≡1 [MOD 12] from (pool_spec (sub hp)).2.2).of_dvd (by decide)
  have oneI := (Int.natCast_modEq_iff.mpr one).symm.dvd
  push_cast at oneI
  have coeff : 4∣(p : ℤ)*c-3 := by
    obtain ⟨a,ha⟩ := oneI
    obtain ⟨b,hb⟩ := coef
    exact ⟨a*c+b,by linear_combination c*ha+hb⟩
  have pp : 0<(p : ℤ) := by exact_mod_cast (pool_spec (sub hp)).2.1.pos
  have qp : 0<(q : ℤ) := by exact_mod_cast (pool_spec (sub hq)).2.1.pos
  obtain ⟨m,s,nonzero,_,sr,sl,su,full,rl,ru⟩ :=
    Erdos1191DenominatorLift.binary_window_candidate (w:=2*(n+16)) (h:=h) (u:=(p : ℤ)*c)
      (by omega) (by positivity) pp qp hd hfirst coeff lb ub sRoom productRoom
  have T : j-i=2*(n+16) := by dsimp [i,j]; omega
  exact ⟨c,m,s,step,nonzero,sr,sl,su,T ▸ full,rl,ru⟩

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

/-- For any assignment of one eligible denominator and nonzero carry to
each cross-class lower pair, the same-label candidate count P pays the
explicit inequality 3*a^4≤8*U_j*P. The preceding existence theorem
supplies such assignments even if they must satisfy the full binary
congruence and have denominators in class one modulo twelve. -/
theorem full_denominator_pair_lower (n t : ℕ) (S : Finset ℕ) (carry den : ℕ×ℕ → ℤ)
    (sub : S⊆pool (6*(n+16)))
    (spread : ∀ B : ℕ, B^3*2^n≤486*(2^(6*(n+16))*2^n+(cap (6*(n+16)))^3) → 2*B≤S.card)
    (short : 8*t≤S.card^2) (large : cap (8*(n+16))≤6*S.card^2)
    (eligible : ∀ v∈crossDigitPairs S (6*(n+16)) (8*(n+16)) n t,
       carry v≠0 ∧ 0≤den v ∧ den v≤cap (8*(n+16)) ∧
       0≤(v.1 : ℤ)*den v-12*(2 : ℤ)^(6*(n+16))*carry v ∧
       (v.1 : ℤ)*den v-12*(2 : ℤ)^(6*(n+16))*carry v≤(v.2 : ℤ)*cap (8*(n+16))) :
    let i := 6*(n+16)
    let j := 8*(n+16)
    let A := crossDigitPairs S i j n t
    3*S.card^4≤8*cap j*(∑ k∈candidateLabels i j,
      ((A.filter (fun v => (v.1,carry v)=k)).card).choose 2) := by
  let i := 6*(n+16)
  let j := 8*(n+16)
  let A := crossDigitPairs S i j n t
  let K := candidateLabels i j
  let f := fun k => (A.filter (fun v => (v.1,carry v)=k)).card
  let P := ∑ k∈K, (f k).choose 2
  change 3*S.card^4≤8*cap j*P
  have budget : 96*K.card≤cap j := candidate_label_budget i j
  change cap j≤6*S.card^2 at large
  obtain ⟨B,classBound,count⟩ := prime_cross_pair_mass (k:=n) (j:=j) S t sub (by dsimp [i,j]; omega)
  change S.card^2≤S.card*B+2*(t+A.card) at count
  have half := spread B classBound
  have ample : S.card^2≤8*A.card := by
    nlinarith only [count,Nat.mul_le_mul_left S.card half,short]
  have keys (v) (hv : v∈A) : (v.1,carry v)∈K := by
    obtain ⟨vv,_⟩ := mem_filter.mp hv
    obtain ⟨hp,hq⟩ := mem_product.mp vv
    obtain ⟨nonzero,z,smax,num0,numMax⟩ := eligible v hv
    exact numerical_label_mem (sub hp) (sub hq) nonzero z smax num0 numMax
  have sum : A.card=∑ k∈K, f k := card_eq_sum_card_fiberwise (fun v hv => keys v hv)
  have cs : (∑ k∈K, f k)^2≤K.card*∑ k∈K,(f k)^2 := sq_sum_le_card_mul_sum_sq
  have squares (m : ℕ) : m^2=m+2*m.choose 2 := by
    induction m with
    | zero => decide
    | succ m ih => rw [Nat.choose_succ_succ m 1,Nat.choose_one_right]; nlinarith only [ih]
  have labels : A.card^2≤K.card*(A.card+2*P) := by
    dsimp only [P]
    rw [sum]
    calc
      _ ≤ _ := cs
      _ = _ := by simp only [squares,sum_add_distrib,←mul_sum]
  have paid := coarse_pair_cost count half short labels (by omega)
  nlinarith only [paid,Nat.mul_le_mul_right P budget]

end Erdos1191ThinnedWindows
