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

/- # The integral numerator in the lifted Sidon window

Fix the lower primes p,q and the signed carry. The full binary congruence
and the class condition restrict the upper denominator to an arithmetic
progression. Integrality selects one index modulo q. A common shift in
the divisibility test gives an exact two-partner average by the Chinese
remainder theorem. Shift zero is the original numerator test.
-/

namespace Erdos1191NumeratorSieve

open Finset

/-- Once a representative b is known, the exact period of the two
denominator congruences for a digit difference g*v is 12*L, where the
full binary modulus is 4*g*L. -/
theorem full_denominator_period {g L u v m b : ℤ} (gpos : 0<g)
    (unit : IsCoprime L (3*u*v)) (baseClass : 12∣b-1)
    (baseFull : 4*g*L∣3*m-u*b*(g*v)) (s : ℤ) :
    (12∣s-1 ∧ 4*g*L∣3*m-u*s*(g*v)) ↔ 12*L∣s-b := by
  constructor
  · rintro ⟨hs,hf⟩
    obtain ⟨a,ha⟩ := (show (12 : ℤ)∣s-b by
      rw [show s-b=(s-1)-(b-1) by ring]
      exact dvd_sub hs baseClass)
    obtain ⟨x,hx⟩ := (show 4*g*L∣u*(g*v)*(s-b) by
      rw [show u*(g*v)*(s-b)=(3*m-u*b*(g*v))-(3*m-u*s*(g*v)) by ring]
      exact dvd_sub baseFull hf)
    have div : L∣(3*u*v)*a := by
      refine ⟨x,?_⟩
      apply mul_left_cancel₀ (show (4 : ℤ)*g≠0 by positivity)
      linear_combination hx - u*(g*v)*ha
    obtain ⟨y,hy⟩ := unit.dvd_of_dvd_mul_left div
    exact ⟨y,by linear_combination ha + 12*hy⟩
  · rintro ⟨k,hk⟩
    obtain ⟨a,ha⟩ := baseClass
    obtain ⟨x,hx⟩ := baseFull
    exact ⟨⟨a+L*k,by linear_combination hk+ha⟩,
        ⟨x-3*u*v*k,by linear_combination hx-u*(g*v)*hk⟩⟩

/-- If index B-1 fits in the numerical upper window then it has at most
one part in 576 of the lower window cap. The hypotheses are respectively
the upper cap squared, the numerical carry bound, and the span of B
denominators spaced 3*H/g apart. -/
theorem progression_width {M H U V g B : ℕ} (mp : 0<M) (hp : 0<H)
    (square : 16*V^2≤M*H) (carry : 12*M*g≤U*V)
    (span : 3*H*(B-1)≤V*g) : 576*(B-1)≤U := by
  refine Nat.le_of_mul_le_mul_left (c:=M*H) ?_ (Nat.mul_pos mp hp)
  calc
    M*H*(576*(B-1)) = (16*(12*M))*(3*H*(B-1)) := by ring
    _ ≤ (16*(12*M))*(V*g) := Nat.mul_le_mul_left _ span
    _ = (16*V)*(12*M*g) := by ring
    _ ≤ (16*V)*(U*V) := Nat.mul_le_mul_left _ carry
    _ = (16*V^2)*U := by ring
    _ ≤ _ := Nat.mul_le_mul_right U square

/-- When the lower cap is at most twice the lower prime, all possible
indices lie in a single period of the integrality test. -/
theorem indices_fit {M H U V g B q : ℕ} (mp : 0<M) (hp : 0<H)
    (qp : 0<q) (lower : U≤2*q) (square : 16*V^2≤M*H)
    (carry : 12*M*g≤U*V) (span : 3*H*(B-1)≤V*g) : B≤q := by
  have := progression_width mp hp square carry span
  omega

/-- The least index selecting an integral numerator is the residue of
x*(C-p*b) modulo q, with x an inverse of p*D. This includes negative
carries and any integer starting denominator. -/
theorem quotient_index {q p D b C x y : ℤ} (inverse : x*(p*D)+y*q=1) (k : ℤ) :
    q∣p*(b+D*k)-C ↔ k ≡ x*(C-p*b) % q [ZMOD q] := by
  rw [show (k ≡ x*(C-p*b)%q [ZMOD q]) ↔ k ≡ x*(C-p*b) [ZMOD q] from
    ⟨fun h => h.trans (Int.mod_modEq _ _),fun h => h.trans (Int.mod_modEq _ _).symm⟩,
    Int.modEq_iff_dvd]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨-x*a-y*k,by linear_combination -x*ha + k*inverse⟩
  · rintro ⟨a,ha⟩
    exact ⟨-(p*D)*a-y*(C-p*b),by linear_combination -(p*D)*ha + (C-p*b)*inverse⟩

/-- Existence, the unique index, and the exact end test in the short
admissible progression. All operations use ordinary integer residues. -/
theorem short_quotient_test {q p D b C x y B : ℤ} (qp : 0<q) (bound : B≤q)
    (inverse : x*(p*D)+y*q=1) :
    let r := x*(C-p*b)%q
    ((∃ k : ℤ, 0≤k ∧ k<B ∧ q∣p*(b+D*k)-C) ↔ r<B) ∧
      (∀ k : ℤ, 0≤k → k<B → (q∣p*(b+D*k)-C ↔ k=r)) := by
  let r := x*(C-p*b)%q
  have r0 : 0≤r := Int.emod_nonneg _ qp.ne'
  have rq : r<q := Int.emod_lt_of_pos _ qp
  have test (k : ℤ) (low : 0≤k) (high : k<B) : q∣p*(b+D*k)-C ↔ k=r := by
    rw [quotient_index inverse]
    change k%q=r%q ↔ k=r
    rw [Int.emod_eq_of_lt low (high.trans_le bound),Int.emod_eq_of_lt r0 rq]
  constructor
  · constructor
    · rintro ⟨k,lo,hi,yes⟩
      change r<B
      rwa [← (test k lo hi).mp yes]
    · intro hi
      exact ⟨r,r0,hi,(test r r0 hi).mpr rfl⟩
  · exact test

/-- Distinct indices in a short progression demand distinct additive
shifts of the divisibility test. Here the shift is represented by a
residue p*(b+D*k)-C modulo q. -/
theorem residue_injective {q p D b C : ℤ} (unit : IsCoprime q (p*D))
    {j k : ℤ} (j0 : 0≤j) (jq : j<q) (k0 : 0≤k) (kq : k<q)
    (same : p*(b+D*j)-C ≡ p*(b+D*k)-C [ZMOD q]) : j=k := by
  have div : q∣(p*D)*(k-j) := by
    rw [show (p*D)*(k-j)=(p*(b+D*k)-C)-(p*(b+D*j)-C) by ring]
    exact same.dvd
  have eq : j ≡ k [ZMOD q] := Int.modEq_iff_dvd.mpr (unit.dvd_of_dvd_mul_left div)
  simpa only [Int.ModEq,Int.emod_eq_of_lt j0 jq,Int.emod_eq_of_lt k0 kq] using eq

/-- Exactly |A|*|B| of the q*t shifts modulo q*t hit both partners,
where the residue sets may also impose any fixed condition on s.
Their normalized product is the exact mean contribution of this pair
over an auxiliary common shift. -/
theorem two_partner_shift_count {q t : ℕ} [NeZero q] [NeZero t] (cop : q.Coprime t)
    (A : Finset (ZMod q)) (B : Finset (ZMod t)) :
    ((univ : Finset (ZMod (q*t))).filter (fun z =>
       (ZMod.chineseRemainder cop z).1∈A ∧ (ZMod.chineseRemainder cop z).2∈B)).card =
      A.card*B.card := by
  classical
  let e := (ZMod.chineseRemainder cop).toEquiv
  have equal : (univ.filter (fun z => (ZMod.chineseRemainder cop z).1∈A ∧
      (ZMod.chineseRemainder cop z).2∈B)) = (A ×ˢ B).map e.symm.toEmbedding := by
    ext z
    simp [e]
  rw [equal,card_map,card_product]

/-- The residue set may keep all admissible indices or only those with a
prime denominator. Distinct short indices contribute separately. -/
def shiftSet (q : ℕ) (p D b C : ℤ) (K : Finset ℕ) : Finset (ZMod q) :=
  K.image (fun k : ℕ => ((p*(b+D*(k : ℤ))-C : ℤ) : ZMod q))

theorem shiftSet_card {q : ℕ} {p D b C : ℤ} (unit : IsCoprime (q : ℤ) (p*D))
    (K : Finset ℕ) (short : ∀ k∈K, k<q) : (shiftSet q p D b C K).card=K.card := by
  apply card_image_of_injOn
  intro j hj k hk eq
  have same := (ZMod.intCast_eq_intCast_iff ..).mp eq
  exact_mod_cast residue_injective unit (Int.natCast_nonneg j) (by exact_mod_cast short j hj)
    (Int.natCast_nonneg k) (by exact_mod_cast short k hk) same

/-- For two lower partners of one label, their fixed admissible index
sets K and J give exactly |K|*|J| successful simultaneous shifts. -/
theorem simultaneous_index_count {q t : ℕ} [NeZero q] [NeZero t] {p D E a b C : ℤ}
    (cop : q.Coprime t) (uq : IsCoprime (q : ℤ) (p*D)) (ut : IsCoprime (t : ℤ) (p*E))
    (K J : Finset ℕ) (kq : ∀ k∈K, k<q) (kt : ∀ k∈J, k<t) :
    ((univ : Finset (ZMod (q*t))).filter (fun z =>
      (ZMod.chineseRemainder cop z).1∈shiftSet q p D a C K ∧
      (ZMod.chineseRemainder cop z).2∈shiftSet t p E b C J)).card=K.card*J.card := by
  rw [two_partner_shift_count,shiftSet_card uq K kq,shiftSet_card ut J kt]

/-- Membership of the actual shift is precisely the original integer
numerator condition with the prescribed denominator indices. -/
theorem zero_shift {q : ℕ} (p D b C : ℤ) (K : Finset ℕ) :
    0∈shiftSet q p D b C K ↔ ∃ k∈K, (q : ℤ)∣p*(b+D*k)-C := by
  simp only [shiftSet,mem_image,ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Counting over a multiple of a period repeats every selected residue
equally often. This allows every pair of partners to use the same shift. -/
theorem common_period_count {N Q : ℕ} [NeZero N] (period : N∣Q)
    (A : Finset (ZMod N)) :
    ((range Q).filter (fun z : ℕ => (z : ZMod N)∈A)).card*N=Q*A.card := by
  classical
  obtain ⟨k,rfl⟩ := period
  let e := Nat.residueClassesEquiv N
  have equivalent : ((range (N*k)).filter (fun z : ℕ => (z : ZMod N)∈A)) =
      (A ×ˢ range k).map e.symm.toEmbedding := by
    ext z
    simp only [mem_filter,mem_range,mem_map_equiv,mem_product,Equiv.symm_symm]
    change (z<N*k ∧ (z : ZMod N)∈A) ↔ (z : ZMod N)∈A ∧ z/N<k
    rw [Nat.div_lt_iff_lt_mul (NeZero.pos N),Nat.mul_comm k N,and_comm]
  rw [equivalent,card_map,card_product,card_range]
  ring

/-- Sum the two-partner tests over all unordered pairs of work records.
If each pair occupies at least W² residues modulo a period at most U²,
the total number of pairs seen over Q common shifts pays this bound.
The relation also works for any specified subset of the pairs. -/
theorem total_shift_lower {α : Type*} (S : Finset α) {Q U W : ℕ}
    (N : α → ℕ) [∀ a, NeZero (N a)] (T : (a : α) → Finset (ZMod (N a)))
    (periods : ∀ a∈S, N a∣Q) (scales : ∀ a∈S, N a≤U^2)
    (masses : ∀ a∈S, W^2≤(T a).card) :
    Q*(S.card*W^2) ≤ U^2 * ∑ z∈range Q, (S.filter (fun a => (z : ZMod (N a))∈T a)).card := by
  classical
  let f := fun a => ((range Q).filter (fun z : ℕ => (z : ZMod (N a))∈T a)).card
  have each a (ha : a∈S) : Q*W^2≤U^2*f a := by
    have paid := common_period_count (periods a ha) (T a)
    change f a*N a=Q*(T a).card at paid
    calc
      _ ≤ Q*(T a).card := Nat.mul_le_mul_left _ (masses a ha)
      _ = f a*N a := paid.symm
      _ ≤ _ := (Nat.mul_le_mul_left (f a) (scales a ha)).trans_eq (Nat.mul_comm ..)
  have switched : (∑ a∈S, f a) = ∑ z∈range Q, (S.filter (fun a => (z : ZMod (N a))∈T a)).card := by
    simp only [f,card_filter]
    exact sum_comm
  calc
    _ = ∑ _a∈S, Q*W^2 := by simp; ring
    _ ≤ ∑ a∈S, U^2*f a := sum_le_sum each
    _ = _ := by rw [←mul_sum,switched]

/-- Lower partners q<t are distinct primes in each label. Each has at
least W residue classes of the common numerator shift. The mean count
of same-label pairs is at least the raw count times W²/U². -/
theorem labeled_shift_mean {κ : Type*} (K : Finset κ) (P : κ → Finset ℕ)
    (Z : κ → (q : ℕ) → Finset (ZMod q)) {Q U W : ℕ}
    (good : ∀ k∈K, ∀ q∈P k, q.Prime ∧ q∣Q ∧ q≤U ∧ W≤(Z k q).card) :
    let F := fun k => ((P k) ×ˢ (P k)).filter (fun x => x.1<x.2)
    Q*((∑ k∈K,(P k).card.choose 2)*W^2) ≤ U^2 * ∑ h∈range Q, ∑ k∈K,
      ((F k).filter (fun x => (h : ZMod x.1)∈Z k x.1 ∧ (h : ZMod x.2)∈Z k x.2)).card := by
  classical
  let F := fun k => ((P k) ×ˢ (P k)).filter (fun x => x.1<x.2)
  let I := K.sigma (fun k => F k)
  let pair := fun e : I => e.val.2
  let M := fun e : I => (pair e).1*(pair e).2
  have facts (e : I) :=
    (show (pair e).1∈P e.val.1 ∧ (pair e).2∈P e.val.1 ∧ (pair e).1<(pair e).2 from by
      obtain ⟨_,he⟩ := mem_sigma.mp e.property
      obtain ⟨both,lt⟩ := mem_filter.mp he
      exact ⟨(mem_product.mp both).1,(mem_product.mp both).2,lt⟩)
  have props (e : I) := good e.val.1 (mem_sigma.mp e.property).1
  have cop (e : I) := (Nat.coprime_primes (props e _ (facts e).1).1
    (props e _ (facts e).2.1).1).mpr (facts e).2.2.ne
  let (e : I) : NeZero (pair e).1 := ⟨(props e _ (facts e).1).1.ne_zero⟩
  let (e : I) : NeZero (pair e).2 := ⟨(props e _ (facts e).2.1).1.ne_zero⟩
  let (e : I) : NeZero (M e) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  let T := fun e : I => (univ : Finset (ZMod (M e))).filter (fun z =>
    (ZMod.chineseRemainder (cop e) z).1∈Z e.val.1 (pair e).1 ∧
    (ZMod.chineseRemainder (cop e) z).2∈Z e.val.1 (pair e).2)
  have periods (e : I) : M e∣Q := (cop e).mul_dvd_of_dvd_of_dvd
    (props e _ (facts e).1).2.1 (props e _ (facts e).2.1).2.1
  have scopes (e : I) : M e≤U^2 := (Nat.mul_le_mul
    (props e _ (facts e).1).2.2.1 (props e _ (facts e).2.1).2.2.1).trans_eq (sq U).symm
  have weights (e : I) : W^2≤(T e).card := by
    dsimp only [T]
    rw [two_partner_shift_count,pow_two]
    exact Nat.mul_le_mul (props e _ (facts e).1).2.2.2 (props e _ (facts e).2.1).2.2.2
  have raw := total_shift_lower (univ : Finset I) M T (fun e _ => periods e)
    (fun e _ => scopes e) (fun e _ => weights e)
  have size : (univ : Finset I).card=∑ k∈K,(P k).card.choose 2 := by
    simp [I,F,card_sigma,card_product_filter_lt]
  have shift (h : ℕ) : (univ.filter (fun e : I => (h : ZMod (M e))∈T e)).card =
      ∑ k∈K, ((F k).filter (fun x => (h : ZMod x.1)∈Z k x.1 ∧ (h : ZMod x.2)∈Z k x.2)).card := by
    have view (e : I) : ((h : ZMod (M e))∈T e) ↔
       ((h : ZMod (pair e).1)∈Z e.val.1 (pair e).1 ∧
        (h : ZMod (pair e).2)∈Z e.val.1 (pair e).2) := by simp [T]
    simp only [card_filter,view,Finset.sum_sigma',I,pair]
    exact Finset.sum_coe_sort I (fun x : Sigma (fun _ : κ => ℕ×ℕ) => if (h : ZMod x.2.1)∈Z x.1 x.2.1 ∧
      (h : ZMod x.2.2)∈Z x.1 x.2.2 then (1 : ℕ) else 0)
  simpa only [size,shift] using raw

end Erdos1191NumeratorSieve

/- # Primitive integral numerator and denominator pairs

A common divisor of two upper endpoints divides the signed carry.
Removing their common divisor rescales both endpoints and the carry.
A prime endpoint exceeding the carry bound forces the scale to be one.
-/

namespace Erdos1191NumeratorRays

theorem endpoint_divisors {p q r s C m d : ℤ} (det : p*s-q*r=C*m)
    (rC : IsCoprime r C) (mp : IsCoprime m p) (dr : d∣r) :
    d∣s ↔ d∣m := by
  have qr : d∣q*r := dvd_mul_of_dvd_right dr q
  constructor
  · intro ds
    have cm : d∣C*m := det ▸ dvd_sub (dvd_mul_of_dvd_right ds p) qr
    exact (rC.of_isCoprime_of_dvd_left dr).dvd_of_dvd_mul_left cm
  · intro dm
    have ps : d∣p*s := by
      rw [show p*s=C*m+q*r by linarith only [det]]
      exact dvd_add (dvd_mul_of_dvd_right dm C) qr
    exact (mp.of_isCoprime_of_dvd_left dm).dvd_of_dvd_mul_left ps

/-- Every common divisor of one upper endpoint and the carry also
divides the other endpoint. Thus enforcing primitive upper endpoints
is equivalent to coprimality of the numerator and signed carry. -/
theorem primitive_iff {p q r s C m : ℤ} (det : p*s-q*r=C*m)
    (rC : IsCoprime r C) (mp : IsCoprime m p) :
    IsCoprime r s ↔ IsCoprime r m := by
  rw [Int.isCoprime_iff_gcd_eq_one,Int.isCoprime_iff_gcd_eq_one]
  suffices Int.gcd r s=Int.gcd r m by rw [this]
  apply Nat.dvd_antisymm
  · apply Int.natCast_dvd_natCast.mp
    exact Int.dvd_coe_gcd (Int.gcd_dvd_left ..)
      ((endpoint_divisors det rC mp (Int.gcd_dvd_left ..)).mp (Int.gcd_dvd_right ..))
  · apply Int.natCast_dvd_natCast.mp
    exact Int.dvd_coe_gcd (Int.gcd_dvd_left ..)
      ((endpoint_divisors det rC mp (Int.gcd_dvd_left ..)).mpr (Int.gcd_dvd_right ..))

/-- When both endpoints are divided by their positive common scale,
the signed carry is divided by the same factor. Conversely multiplying
any solution restores the exact determinant. -/
theorem divide_endpoints {p q r s C m d a b : ℤ} (det : p*s-q*r=C*m)
    (rC : IsCoprime r C) (pos : 0<d) (ra : r=d*a) (sb : s=d*b) :
    ∃ h : ℤ, m=d*h ∧ p*b-q*a=C*h := by
  have dcm : d∣C*m := det ▸ dvd_sub (dvd_mul_of_dvd_right ⟨b,sb⟩ p)
    (dvd_mul_of_dvd_right ⟨a,ra⟩ q)
  obtain ⟨h,hm⟩ := (rC.of_isCoprime_of_dvd_left (show d∣r from ⟨a,ra⟩)).dvd_of_dvd_mul_left dcm
  refine ⟨h,hm,mul_left_cancel₀ pos.ne' (b:=p*b-q*a) (c:=C*h) ?_⟩
  linear_combination det - p*sb + q*ra + C*hm

theorem prime_endpoint_scale {d r s C : ℕ} {m : ℤ}
    (dm : (d : ℤ)∣m) (nz : m≠0) (size : m.natAbs≤C) (rc : C<r) (sc : C<s)
    (dr : d∣r) (ds : d∣s) (prime : r.Prime ∨ s.Prime) : d=1 := by
  have paid := Int.natAbs_le_of_dvd_ne_zero dm nz
  simp only [Int.natAbs_natCast] at paid
  rcases prime with h|h
  · exact ((Nat.dvd_prime h).mp dr).resolve_right (by omega)
  · exact ((Nat.dvd_prime h).mp ds).resolve_right (by omega)

/-- Once two possible residuals have the same reduced slope and positive
numerators coprime to their signed denominators, both residuals coincide. -/
theorem primitive_residual_unique {r s h k : ℤ} (rp : 0<r) (sp : 0<s)
    (rh : IsCoprime r h) (sk : IsCoprime s k) (same : h*s=k*r) : r=s ∧ h=k := by
  have rs : r∣s := rh.dvd_of_dvd_mul_left (same ▸ dvd_mul_left r k)
  have sr : s∣r := sk.dvd_of_dvd_mul_left (same.symm ▸ dvd_mul_left s h)
  have eq : r=s := le_antisymm (Int.le_of_dvd sp rs) (Int.le_of_dvd rp sr)
  subst s
  exact ⟨rfl,mul_right_cancel₀ rp.ne' same⟩

end Erdos1191NumeratorRays

namespace Erdos1191ThinnedWindows
open Finset

private theorem inner_cross_pair (n t : ℕ) (P : Finset ℕ) {p q : ℕ}
    (sub : P⊆pool (6*(n+16))) (pair : (p,q)∈crossDigitPairs P (6*(n+16)) (8*(n+16)) n t) :
    let i := 6*(n+16)
    let j := 8*(n+16)
    let z : ℤ := ((logarithm j p/2^i : ℕ) : ℤ)-((logarithm j q/2^i : ℕ) : ℤ)
    ∃ c m s : ℤ, (5 : ℤ)^((2 : ℕ)^i)=1+4*(2 : ℤ)^i*c ∧ m≠0 ∧
      12∣s-1 ∧ (cap (j-1)+1 : ℕ)≤ s ∧ s≤15*(2 : ℤ)^(4*n+58) ∧
      (2 : ℤ)^(j-i)∣3*m-(p : ℤ)*c*s*z ∧
      (q : ℤ)*(cap (j-1)+1 : ℕ)≤(p : ℤ)*s-12*(2 : ℤ)^i*m ∧
      (p : ℤ)*s-12*(2 : ℤ)^i*m≤(q : ℤ)*(15*(2 : ℤ)^(4*n+58)) := by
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
    Erdos1191DenominatorLift.binary_window_candidate (hi:=15*(2 : ℤ)^(4*n+58)) (w:=2*(n+16)) (h:=h) (u:=(p : ℤ)*c)
      (by omega) (by positivity) pp qp hd hfirst coeff lb (le_of_eq (by ring)) sRoom productRoom
  have T : j-i=2*(n+16) := by dsimp [i,j]; omega
  exact ⟨c,m,s,step,nonzero,sr,sl,su,T ▸ full,rl,ru⟩

private theorem translate_denominator {p q z c m b M l hi H R W k : ℤ}
    (hpos : 0<H) (q0 : 0≤q) (p0 : 0≤p) (k0 : 0≤k) (kw : k≤W)
    (budget : 24*H*W≤R) (ratio : p≤2*q) (scale : hi=16*R)
    (res : 12∣b-1) (lb : l≤b) (ub : b≤15*R)
    (full : H∣3*m-p*c*b*z) (rl : q*l≤p*b-12*M*m) (ru : p*b-12*M*m≤q*(15*R)) :
    let s := b+12*H*k
    12∣s-1 ∧ l≤ s ∧ s≤hi ∧ H∣3*m-p*c*s*z ∧ q*l≤p*s-12*M*m ∧ p*s-12*M*m≤q*hi := by
  let a := 12*H*k
  have a0 : 0≤a := mul_nonneg (mul_nonneg (by decide) hpos.le) k0
  have width : 2*a≤R := by
    have h := mul_le_mul_of_nonneg_left kw (mul_nonneg (by decide : (0 : ℤ)≤24) hpos.le)
    dsimp only [a]
    nlinarith only [h,budget]
  have pay : p*a≤q*R := by
    calc
      _ ≤ (2*q)*a := mul_le_mul_of_nonneg_right ratio a0
      _ = q*(2*a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left width q0
  obtain ⟨r,hr⟩ := res
  obtain ⟨f,hf⟩ := full
  change 12∣b+a-1 ∧ l≤b+a ∧ b+a≤hi ∧
    H∣3*m-p*c*(b+a)*z ∧ q*l≤p*(b+a)-12*M*m ∧ p*(b+a)-12*M*m≤q*hi
  refine ⟨⟨r+H*k,by dsimp only [a]; linear_combination hr⟩,by omega,by omega,
    ⟨f-12*p*c*k*z,by dsimp only [a]; linear_combination hf⟩,?_,?_⟩
  · nlinarith only [rl,mul_nonneg p0 a0]
  · rw [scale]; nlinarith only [ru,pay]

set_option maxHeartbeats 1400000 in
/-- A fixed carry works throughout a progression of at least W upper
denominators for every selected cross-class pair. The denominator and
its rational upper numerator remain in their original numerical windows.
The residues tested for numerator integrality at these W indices are
pairwise distinct modulo the genuine lower prime q. -/
theorem diagonal_denominator_progression (n t : ℕ) (S : Finset ℕ) {p q : ℕ}
    (sub : S⊆pool (6*(n+16))) (pair : (p,q)∈crossDigitPairs S (6*(n+16)) (8*(n+16)) n t) :
    let i := 6*(n+16)
    let j := 8*(n+16)
    let H := (2 : ℤ)^(j-i)
    let W := (2 : ℕ)^(2*n+20)
    let z : ℤ := ((logarithm j p/2^i : ℕ) : ℤ)-((logarithm j q/2^i : ℕ) : ℤ)
    ∃ c m b : ℤ, (5 : ℤ)^((2 : ℕ)^i)=1+4*(2 : ℤ)^i*c ∧ m≠0 ∧
      (Erdos1191NumeratorSieve.shiftSet q p (12*H) b (12*(2 : ℤ)^i*m) (range W)).card=W ∧
      ∀ k : ℕ, k<W →
        let s := b+12*H*k
        12∣s-1 ∧ (cap (j-1)+1 : ℕ)≤ s ∧ s≤cap j ∧ H∣3*m-(p : ℤ)*c*s*z ∧
          (q : ℤ)*(cap (j-1)+1 : ℕ)≤(p : ℤ)*s-12*(2 : ℤ)^i*m ∧
          (p : ℤ)*s-12*(2 : ℤ)^i*m≤(q : ℤ)*cap j := by
  let i := 6*(n+16)
  let j := 8*(n+16)
  let w := j-i
  let H := (2 : ℤ)^w
  let W := (2 : ℕ)^(2*n+20)
  let R := (2 : ℤ)^(4*n+58)
  let z : ℤ := ((logarithm j p/2^i : ℕ) : ℤ)-((logarithm j q/2^i : ℕ) : ℤ)
  obtain ⟨inside,different,_,_⟩ := mem_filter.mp pair
  obtain ⟨hp',hq'⟩ := mem_product.mp inside
  have hp := sub hp'
  have hq := sub hq'
  have ne : q≠p := by rintro rfl; exact different rfl
  have ci : cap i=2^(3*n+46) := by
    rw [show i=2*(3*n+46)+4 by dsimp [i]; omega,even_cap]
  have cj : cap j=2^(4*n+62) := by
    rw [show j=2*(4*n+62)+4 by dsimp [j]; omega,even_cap]
  have scale : (cap j : ℤ)=16*R := by
    rw [cj,Nat.cast_pow,Nat.cast_ofNat,show 4*n+62=4+(4*n+58) by omega,pow_add]
    rfl
  have hpos : 0<H := by dsimp [H]; positivity
  have qbound : cap i≤2*q := cap_le_twice_prime (i:=i) (by dsimp [i]; omega) hq
  have pq : (p : ℤ)≤2*q := by exact_mod_cast ((pool_spec hp).1.2.trans qbound)
  have qw : W≤q := by
    have low : W≤(2 : ℕ)^(3*n+45) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [ci,show 3*n+46=(3*n+45)+1 by omega,pow_succ] at qbound
    omega
  have plenty : 12<q := by
    have atLeast : 2^4≤W := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have qprime := (pool_spec hq).2.1
  have cf (k : ℕ) (kp : 0<k) (small : k<q) : q.Coprime k :=
    qprime.coprime_iff_not_dvd.mpr (fun h => small.not_ge (Nat.le_of_dvd kp h))
  have qcop : q.Coprime (p*(12*2^w)) := (Nat.coprime_primes qprime (pool_spec hp).2.1).mpr ne |>.mul_right
    ((cf 12 (by decide) plenty).mul_right ((cf 2 (by decide) (by omega)).pow_right w))
  have unit : IsCoprime (q : ℤ) ((p : ℤ)*(12*H)) := by
    simpa only [H,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using qcop.isCoprime
  have budget : 24*H*(W : ℤ)≤R := by
    dsimp only [H,W,R]
    push_cast
    calc
      _ = ((2 : ℤ)^w*2^(2*n+20))*24 := by ring
      _ ≤ ((2 : ℤ)^w*2^(2*n+20))*2^6 := mul_le_mul_of_nonneg_left (by decide) (by positivity)
      _ = _ := by rw [←pow_add,←pow_add]; congr 1; dsimp [w,j,i]; omega
  obtain ⟨c,m,b,step,nonzero,res,lb,ub,full,rl,ru⟩ := inner_cross_pair n t S sub pair
  refine ⟨c,m,b,step,nonzero,?_,?_⟩
  · rw [Erdos1191NumeratorSieve.shiftSet_card unit (range W) (fun k hk => (mem_range.mp hk).trans_le qw),card_range]
  · intro k hk
    exact translate_denominator hpos (Int.natCast_nonneg q) (Int.natCast_nonneg p)
      (Int.natCast_nonneg k) (Int.ofNat_le.mpr hk.le) budget pq scale res lb ub full rl ru

/-- The lower partners in one determinant label. A lower Sidon ruler
assigns different numerical lengths to these different partners. -/
def sievePartners (A : Finset (ℕ×ℕ)) (carry : ℕ×ℕ → ℤ) (k : ℕ×ℤ) : Finset ℕ :=
  (A.filter (fun x => (x.1,carry x)=k)).image Prod.snd

private theorem sievePartners_card (A : Finset (ℕ×ℕ)) (carry : ℕ×ℕ → ℤ) (k : ℕ×ℤ) :
    (sievePartners A carry k).card=(A.filter (fun x => (x.1,carry x)=k)).card := by
  apply card_image_of_injOn
  intro x hx y hy same
  exact Prod.ext ((congrArg Prod.fst (mem_filter.mp hx).2).trans
    (congrArg Prod.fst (mem_filter.mp hy).2).symm) same

private theorem sievePartners_mem {A : Finset (ℕ×ℕ)} {carry : ℕ×ℕ → ℤ} {k : ℕ×ℤ} {q : ℕ}
    (member : q∈sievePartners A carry k) : (k.1,q)∈A ∧ carry (k.1,q)=k.2 := by
  obtain ⟨⟨p,r⟩,hf,rfl⟩ := mem_image.mp member
  obtain ⟨ha,eq⟩ := mem_filter.mp hf
  obtain ⟨a,b⟩ := k
  obtain ⟨rfl,matchCarry⟩ := Prod.mk.inj eq
  exact ⟨ha,matchCarry⟩

/-- The complete period of a common shift is a multiple of every lower
prime. This bound concerns shifts of the numerator divisibility test.
All denominator candidates retain the original windows, full binary
congruence, lower primes, nonzero carry, and lower long-difference test.
At zero shift a successful candidate has an integer upper numerator. -/
theorem diagonal_shift_average (n t : ℕ) (S : Finset ℕ)
    (sub : S⊆pool (6*(n+16)))
    (spread : ∀ B : ℕ, B^3*2^n≤486*(2^(6*(n+16))*2^n+(cap (6*(n+16)))^3) → 2*B≤S.card)
    (short : 8*t≤S.card^2) (large : cap (8*(n+16))≤6*S.card^2) :
    let i := 6*(n+16)
    let j := 8*(n+16)
    let A := crossDigitPairs S i j n t
    let K := candidateLabels i j
    let W := (2 : ℕ)^(2*n+20)
    let D := 12*(2 : ℤ)^(j-i)
    let Q := ∏ q∈S,q
    ∃ (carry den : ℕ×ℕ → ℤ),
      (∀ v∈A, ∃ c : ℤ, (5 : ℤ)^((2 : ℕ)^i)=1+4*(2 : ℤ)^i*c ∧ carry v≠0 ∧
        ∀ k : ℕ, k<W →
          let s := den v+D*k
          let z := ((logarithm j v.1/2^i : ℕ) : ℤ)-((logarithm j v.2/2^i : ℕ) : ℤ)
          12∣s-1 ∧ (cap (j-1)+1 : ℕ)≤ s ∧ s≤cap j ∧
            (2 : ℤ)^(j-i)∣3*carry v-(v.1 : ℤ)*c*s*z ∧
            (v.2 : ℤ)*(cap (j-1)+1 : ℕ)≤(v.1 : ℤ)*s-12*(2 : ℤ)^i*carry v ∧
            (v.1 : ℤ)*s-12*(2 : ℤ)^i*carry v≤(v.2 : ℤ)*cap j) ∧
      let P := sievePartners A carry
      let Z := fun (k : ℕ×ℤ) (q : ℕ) =>
        Erdos1191NumeratorSieve.shiftSet q k.1 D (den (k.1,q)) (12*(2 : ℤ)^i*k.2) (range W)
      let F := fun k => ((P k) ×ˢ (P k)).filter (fun x => x.1<x.2)
      3*Q*S.card^4*W^2 ≤ 8*cap j*(cap i)^2 * ∑ h∈range Q, ∑ k∈K,
        ((F k).filter (fun x => (h : ZMod x.1)∈Z k x.1 ∧ (h : ZMod x.2)∈Z k x.2)).card := by
  classical
  let i := 6*(n+16)
  let j := 8*(n+16)
  let A := crossDigitPairs S i j n t
  let K := candidateLabels i j
  let W := (2 : ℕ)^(2*n+20)
  let D := 12*(2 : ℤ)^(j-i)
  let Q := ∏ q∈S,q
  let z := fun (v : ℕ×ℕ) => ((logarithm j v.1/2^i : ℕ) : ℤ)-((logarithm j v.2/2^i : ℕ) : ℤ)
  let valid := fun (v : ℕ×ℕ) (c m b : ℤ) => (5 : ℤ)^((2 : ℕ)^i)=1+4*(2 : ℤ)^i*c ∧ m≠0 ∧
    (Erdos1191NumeratorSieve.shiftSet v.2 v.1 D b (12*(2 : ℤ)^i*m) (range W)).card=W ∧
    ∀ k : ℕ, k<W → let s := b+D*k
      12∣s-1 ∧ (cap (j-1)+1 : ℕ)≤ s ∧ s≤cap j ∧
      (2 : ℤ)^(j-i)∣3*m-(v.1 : ℤ)*c*s*z v ∧
      (v.2 : ℤ)*(cap (j-1)+1 : ℕ)≤(v.1 : ℤ)*s-12*(2 : ℤ)^i*m ∧
      (v.1 : ℤ)*s-12*(2 : ℤ)^i*m≤(v.2 : ℤ)*cap j
  have pick (v : ℕ×ℕ) : ∃ c m b, v∈A → valid v c m b := by
    by_cases h : v∈A
    · obtain ⟨c,m,b,proof⟩ := diagonal_denominator_progression n t S sub h
      exact ⟨c,m,b,fun _ => proof⟩
    · exact ⟨0,0,0,fun hv => (h hv).elim⟩
  choose c carry den h using pick
  refine ⟨carry,den,fun v hv => ⟨c v,(h v hv).1,(h v hv).2.1,(h v hv).2.2.2⟩,?_⟩
  let P := sievePartners A carry
  let Z := fun (k : ℕ×ℤ) (q : ℕ) =>
    Erdos1191NumeratorSieve.shiftSet q k.1 D (den (k.1,q)) (12*(2 : ℤ)^i*k.2) (range W)
  have good k (_ : k∈K) q (hq : q∈P k) :
      q.Prime ∧ q∣Q ∧ q≤cap i ∧ W≤(Z k q).card := by
    obtain ⟨member,key⟩ := sievePartners_mem hq
    have qS := (mem_product.mp (mem_filter.mp member).1).2
    have qPool := pool_spec (sub qS)
    have card := (h (k.1,q) member).2.2.1
    change (Erdos1191NumeratorSieve.shiftSet q k.1 D (den (k.1,q))
      (12*(2 : ℤ)^i*carry (k.1,q)) (range W)).card=W at card
    rw [key] at card
    exact ⟨qPool.2.1,Finset.dvd_prod_of_mem (fun q => q) qS,qPool.1.2,card.ge⟩
  have shift := Erdos1191NumeratorSieve.labeled_shift_mean K P Z good
  have raw := full_denominator_pair_lower n t S carry den sub spread short large (by
    intro v hv
    have atZero := (h v hv).2.2.2 0 (show 0<W by dsimp [W]; positivity)
    simp only [Nat.cast_zero,mul_zero,add_zero] at atZero
    have lo : (0 : ℤ)≤(cap (j-1)+1 : ℕ) := Int.natCast_nonneg _
    exact ⟨(h v hv).2.1,lo.trans atZero.2.1,atZero.2.2.1,
      (mul_nonneg (Int.natCast_nonneg v.2) lo).trans atZero.2.2.2.2.1,atZero.2.2.2.2.2⟩)
  let rawP := ∑ k∈K,(P k).card.choose 2
  have paid : 3*S.card^4≤8*cap j*rawP := by
    simpa only [rawP,P,sievePartners_card,K,A,i,j] using raw
  let hits := ∑ h'∈range Q, ∑ k∈K, ((((P k) ×ˢ (P k)).filter (fun x => x.1<x.2)).filter
    (fun x => (h' : ZMod x.1)∈Z k x.1 ∧ (h' : ZMod x.2)∈Z k x.2)).card
  change Q*(rawP*W^2)≤(cap i)^2*hits at shift
  change 3*Q*S.card^4*W^2 ≤ 8*cap j*(cap i)^2*hits
  calc
    _ = (3*S.card^4)*(Q*W^2) := by ring
    _ ≤ (8*cap j*rawP)*(Q*W^2) := Nat.mul_le_mul_right _ paid
    _ = (8*cap j)*(Q*(rawP*W^2)) := by ring
    _ ≤ (8*cap j)*((cap i)^2*hits) := Nat.mul_le_mul_left _ shift
    _ = _ := by ring

/-- If the lower pool loses a factor J in size, the common-shift mean
from the preceding theorem is at least 3*2^(6*n+70)/(8*J^4).
Since the upper index is 8*(n+16), this is exponential of order 2^(3j/4)
for any fixed polynomial choice of J. -/
theorem diagonal_mean_growth (n a J Q total : ℕ)
    (dense : cap (6*(n+16))≤a*J)
    (mean : 3*Q*a^4*((2 : ℕ)^(2*n+20))^2 ≤
      8*cap (8*(n+16))*(cap (6*(n+16)))^2*total) :
    3*Q*2^(6*n+70)≤8*J^4*total := by
  let U := cap (6*(n+16))
  let V := cap (8*(n+16))
  let W := (2 : ℕ)^(2*n+20)
  have cu : U=2^(3*n+46) := by
    dsimp only [U]; rw [show 6*(n+16)=2*(3*n+46)+4 by omega,even_cap]
  have cv : V=2^(4*n+62) := by
    dsimp only [V]; rw [show 8*(n+16)=2*(4*n+62)+4 by omega,even_cap]
  have balance : U^2*W^2=V*2^(6*n+70) := by
    rw [cu,cv]; dsimp only [W]
    rw [←pow_mul,←pow_mul,←pow_add,←pow_add]
    congr 1; omega
  have pos : 0<V*U^2 := by rw [cu,cv]; positivity
  change U≤a*J at dense
  change 3*Q*a^4*W^2≤8*V*U^2*total at mean
  refine Nat.le_of_mul_le_mul_left (c:=V*U^2) ?_ pos
  calc
    _ = 3*Q*U^2*(V*2^(6*n+70)) := by ring
    _ = (3*Q*W^2)*U^4 := by rw [←balance]; ring
    _ ≤ (3*Q*W^2)*(a*J)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dense 4)
    _ = (3*Q*a^4*W^2)*J^4 := by ring
    _ ≤ (8*V*U^2*total)*J^4 := Nat.mul_le_mul_right _ mean
    _ = _ := by ring

end Erdos1191ThinnedWindows

namespace Erdos1191ThinnedWindows
open Finset

private theorem sum_partner_columns (A : Finset (ℕ×ℕ)) (digit : ℕ → ℕ) (g : ℕ)
    (inside : ∀ p, digit p<g) :
    A.card=∑ c∈range g,(A.filter (fun v => digit v.1=c)).card := by
  apply card_eq_sum_card_fiberwise (f:=fun v : ℕ×ℕ => digit v.1)
  intro v _
  exact mem_range.mpr (inside v.1)

set_option maxHeartbeats 1600000 in
/-- Count in coarse high-digit classes before discarding equal fine
classes and short lower differences. All coarse classes are used. -/
theorem coarse_digit_mass (S : Finset ℕ) {i j n g : ℕ} (t : ℕ)
    (sub : S⊆pool i) (level : i+n≤j) (gpos : 0<g) (B : ℕ)
    (bound : ∀ b, b^3*2^n≤486*(2^i*2^n+(cap i)^3) → b≤B) :
    let digit := fun p => logarithm j p/2^i%g
    let A := (crossDigitPairs S i j n t).filter (fun v => digit v.1=digit v.2)
    S.card^2≤g*(S.card*B+2*(g*t+A.card)) := by
  classical
  let digit := fun p => logarithm j p/2^i%g
  let cell := fun c => S.filter (fun p => digit p=c)
  let A := (crossDigitPairs S i j n t).filter (fun v => digit v.1=digit v.2)
  let part := fun c => A.filter (fun v => digit v.1=c)
  have subcell (c : ℕ) : cell c⊆S := filter_subset (fun p => digit p=c) S
  have total : S.card=∑ c∈range g,(cell c).card := card_eq_sum_card_fiberwise
    (f:=digit) (s:=S) (t:=range g) (fun _ _ => mem_range.mpr (Nat.mod_lt _ gpos))
  have totA : A.card=∑ c∈range g,(part c).card := sum_partner_columns A digit g
    (fun p => Nat.mod_lt (logarithm j p/2^i) gpos)
  have toPart c : crossDigitPairs (cell c) i j n t⊆part c := by
    intro v hv
    obtain ⟨pair,hits⟩ := mem_filter.mp hv
    obtain ⟨one,two⟩ := mem_product.mp pair
    obtain ⟨p,eq⟩ := mem_filter.mp one
    obtain ⟨q,eq'⟩ := mem_filter.mp two
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨p,q⟩,hits⟩,
      eq.trans eq'.symm⟩,eq⟩
  have each c (_ : c∈range g) : (cell c).card^2≤(cell c).card*B+2*(t+(part c).card) := by
    obtain ⟨b,bb,count⟩ := prime_cross_pair_mass (i:=i) (j:=j) (k:=n) (cell c) t ((subcell c).trans sub) level
    exact count.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (bound b bb))
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left (card_le_card (toPart c)) _)))
  have cs : (∑ c∈range g,(cell c).card)^2≤(range g).card*∑ c∈range g,(cell c).card^2 :=
    sq_sum_le_card_mul_sum_sq
  rw [←total,card_range] at cs
  change S.card^2≤g*(S.card*B+2*(g*t+A.card))
  have aggregate : (∑ c∈range g,(cell c).card^2)≤
      ∑ c∈range g,((cell c).card*B+2*(t+(part c).card)) := sum_le_sum each
  rw [sum_add_distrib,←sum_mul,←mul_sum,sum_add_distrib,←total,←totA] at aggregate
  simp only [sum_const,card_range,nsmul_eq_mul] at aggregate
  exact cs.trans (Nat.mul_le_mul_left g aggregate)

/-- Inside the unused top one-sixteenth of both numerical windows, a
coarse digit agreement gives a shorter period for a prime denominator. -/
theorem shortened_denominator_window {G L p q c z b lo R M m : ℤ}
    (factor : G∣z) (res : 12∣b-1) (lower : lo≤b) (upper : b≤15*R)
    (full : G*L∣3*m-p*c*b*z) (rlo : q*lo≤p*b-12*M*m) (rhi : p*b-12*M*m≤q*(15*R))
    (p0 : 0≤p) (q0 : 0≤q) (ratio : p≤2*q) {k s : ℤ} (progression : s=b+12*L*k)
    (move : b≤ s) (margin : 2*(s-b)≤R) :
    12∣s-1 ∧ lo≤ s ∧ s≤16*R ∧ G*L∣3*m-p*c*s*z ∧
      q*lo≤p*s-12*M*m ∧ p*s-12*M*m≤q*(16*R) := by
  obtain ⟨a,ha⟩ := res
  obtain ⟨v,rfl⟩ := factor
  obtain ⟨w,hw⟩ := full
  have cost : p*(s-b)≤q*R := by
    calc
      _ ≤ (2*q)*(s-b) := mul_le_mul_of_nonneg_right ratio (sub_nonneg.mpr move)
      _ = q*(2*(s-b)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left margin q0
  refine ⟨⟨a+L*k,by linear_combination ha+progression⟩,lower.trans move,by omega,
    ⟨w-12*p*c*k*v,by rw [progression]; linear_combination hw⟩,?_,?_⟩
  · nlinarith only [rlo,mul_nonneg p0 (sub_nonneg.mpr move)]
  · nlinarith only [rhi,cost]

/-- The coarse-class and label mass estimates, with a prime-denominator
sieve of at least W residues at each lower prime. The prime counts
assumed in this finite implication are supplied analytically. -/
theorem prime_shift_mass {a B t g N K P U V W Q hits : ℕ}
    (count : a^2≤g*(a*B+2*(g*t+N))) (spread : 2*g*B≤a)
    (short : 8*g^2*t≤a^2) (large : 2*K≤N)
    (labels : N^2≤K*(N+2*P)) (budget : 96*K≤V)
    (mean : Q*(P*W^2)≤U^2*hits) :
    3*Q*a^4*W^2≤8*g^2*V*U^2*hits := by
  have one : a^2≤8*g*N := by nlinarith only [count,Nat.mul_le_mul_left a spread,short]
  have two : N^2≤4*K*P := by nlinarith only [labels,Nat.mul_le_mul_right N large]
  have raw : 3*a^4≤8*g^2*V*P := by
    have s := Nat.pow_le_pow_left one 2
    have e := Nat.mul_le_mul_left (64*g^2) two
    have f := Nat.mul_le_mul_right (8*g^2*P) budget
    nlinarith only [s,e,f]
  calc
    _ = (3*a^4)*(Q*W^2) := by ring
    _ ≤ (8*g^2*V*P)*(Q*W^2) := Nat.mul_le_mul_right _ raw
    _ = (8*g^2*V)*(Q*(P*W^2)) := by ring
    _ ≤ (8*g^2*V)*(U^2*hits) := Nat.mul_le_mul_left _ mean
    _ = _ := by ring

/-- Indices in an actual prime progression, before the shift test. -/
def primeSlots (b L J : ℕ) : Finset ℕ :=
  (range J).filter (fun k => (b+12*L*k).Prime)

set_option maxHeartbeats 1600000 in
/-- A long lower pair agreeing in 3k coarse digits and disagreeing
within 10k digits admits a whole interval of candidate denominators in
one residue class modulo 12 times 2^(17k+32). Only prime slots are
passed to the numerator test. -/
theorem prime_denominator_progression (k t : ℕ) (S : Finset ℕ) {p q : ℕ}
    (sub : S⊆pool (6*(10*k+16)))
    (member : (p,q)∈crossDigitPairs S (6*(10*k+16)) (8*(10*k+16)) (10*k) t)
    (coarse : logarithm (8*(10*k+16)) p/2^(6*(10*k+16)) % 2^(3*k)=
      logarithm (8*(10*k+16)) q/2^(6*(10*k+16)) % 2^(3*k)) :
    let i := 6*(10*k+16)
    let j := 8*(10*k+16)
    let L := (2 : ℕ)^(17*k+32)
    let J := (2 : ℕ)^(23*k+20)
    let z : ℤ := ((logarithm j p/2^i : ℕ) : ℤ)-((logarithm j q/2^i : ℕ) : ℤ)
    ∃ (c m : ℤ) (b : ℕ), (5 : ℤ)^((2 : ℕ)^i)=1+4*(2 : ℤ)^i*c ∧ m≠0 ∧
      (p,m)∈candidateLabels i j ∧ 12∣(b : ℤ)-1 ∧ cap (j-1)<b ∧ b≤15*2^(40*k+58) ∧
      (Erdos1191NumeratorSieve.shiftSet q p (12*(L : ℤ)) b (12*(2 : ℤ)^i*m)
        (primeSlots b L J)).card=(primeSlots b L J).card ∧
      ∀ a∈primeSlots b L J, let s := b+12*L*a
        s∈pool j ∧ (2 : ℤ)^(j-i)∣3*m-(p : ℤ)*c*s*z ∧
          (q : ℤ)*(cap (j-1)+1 : ℕ)≤(p : ℤ)*s-12*(2 : ℤ)^i*m ∧
          (p : ℤ)*s-12*(2 : ℤ)^i*m≤(q : ℤ)*cap j := by
  let i := 6*(10*k+16)
  let j := 8*(10*k+16)
  let G := (2 : ℕ)^(3*k)
  let L := (2 : ℕ)^(17*k+32)
  let J := (2 : ℕ)^(23*k+20)
  let R := (2 : ℤ)^(40*k+58)
  let z : ℤ := ((logarithm j p/2^i : ℕ) : ℤ)-((logarithm j q/2^i : ℕ) : ℤ)
  have hGL : (2 : ℤ)^(j-i)=G*(L : ℤ) := by
    dsimp [G,L]; rw [←pow_add]; congr 1; dsimp [j,i]; omega
  have factor : (G : ℤ)∣z := by
    apply Int.modEq_iff_dvd.mp
    exact Int.natCast_modEq_iff.mpr (show logarithm j q/2^i ≡ logarithm j p/2^i [MOD G] from coarse.symm)
  obtain ⟨inside,neq,_⟩ := mem_filter.mp member
  obtain ⟨hp',hq'⟩ := mem_product.mp inside
  have hp := sub hp'
  have hq := sub hq'
  have ne : q≠p := by rintro rfl; exact neq rfl
  have ci : cap i=2^(30*k+46) := by
    rw [show i=2*(30*k+46)+4 by dsimp [i]; omega,even_cap]
  have cj : cap j=2^(40*k+62) := by
    rw [show j=2*(40*k+62)+4 by dsimp [j]; omega,even_cap]
  have scale : (cap j : ℤ)=16*R := by
    rw [cj,Nat.cast_pow,Nat.cast_ofNat,show 40*k+62=4+(40*k+58) by omega,pow_add]; rfl
  have qbound : cap i≤2*q := cap_le_twice_prime (i:=i) (by dsimp [i]; omega) hq
  have ratio : (p : ℤ)≤2*q := by exact_mod_cast ((pool_spec hp).1.2.trans qbound)
  have qw : J≤q := by
    have low : J≤(2 : ℕ)^(30*k+45) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [ci,show 30*k+46=(30*k+45)+1 by omega,pow_succ] at qbound
    omega
  have plenty : 12<q := by
    have atLeast : 2^4≤J := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have cf (d : ℕ) (dp : 0<d) (small : d<q) : q.Coprime d :=
    (pool_spec hq).2.1.coprime_iff_not_dvd.mpr (fun h => small.not_ge (Nat.le_of_dvd dp h))
  have cop : q.Coprime (p*(12*L)) := ((Nat.coprime_primes (pool_spec hq).2.1
    (pool_spec hp).2.1).mpr ne).mul_right ((cf 12 (by decide) plenty).mul_right
    ((cf 2 (by decide) (by omega)).pow_right _))
  have unit : IsCoprime (q : ℤ) ((p : ℤ)*(12*(L : ℤ))) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using cop.isCoprime
  obtain ⟨c,m,b,step,nz,res,lo,hi,full,rlo,rhi⟩ := inner_cross_pair (10*k) t S sub member
  rw [show 4*(10*k)+58=40*k+58 by omega] at hi rhi
  have h0 : (0 : ℤ)≤b := (Int.natCast_nonneg _).trans lo
  let b' := b.toNat
  have bEq : (b' : ℤ)=b := Int.toNat_of_nonneg h0
  have endBound : 15*R≤(cap j : ℤ) := by
    rw [scale]; exact mul_le_mul_of_nonneg_right (by decide) (show 0≤R by dsimp only [R]; positivity)
  have dm : (p,m)∈candidateLabels i j := numerical_label_mem hp hq nz h0 (hi.trans endBound)
    ((mul_nonneg (Int.natCast_nonneg q) (Int.natCast_nonneg _)).trans rlo)
    (rhi.trans (mul_le_mul_of_nonneg_left endBound (Int.natCast_nonneg q)))
  refine ⟨c,m,b',step,nz,dm,by simpa only [bEq] using res,?_,?_,?_,?_⟩
  · change cap (j-1)+1≤b'
    apply Int.ofNat_le.mp
    rw [bEq]
    exact lo
  · apply Int.ofNat_le.mp
    rw [bEq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat]
    exact hi
  · exact Erdos1191NumeratorSieve.shiftSet_card unit _ (fun a ha => (mem_range.mp (mem_filter.mp ha).1).trans_le qw)
  · intro a ha
    obtain ⟨small,prime⟩ := mem_filter.mp ha
    have aJ : a≤J := (mem_range.mp small).le
    let s := b'+12*L*a
    have eqS : (s : ℤ)=b+12*(L : ℤ)*a := by dsimp [s]; rw [bEq]
    have hmove : b≤(s : ℤ) := by
      rw [eqS]
      exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by decide) (Int.natCast_nonneg L)) (Int.natCast_nonneg a))
    have size : 24*(L : ℤ)*(J : ℤ)≤R := by
      dsimp [L,J,R]
      calc
        _ = (24 : ℤ)*(2^(17*k+32)*2^(23*k+20)) := by ring
        _ ≤ 2^6*(2^(17*k+32)*2^(23*k+20)) := mul_le_mul_of_nonneg_right (by decide) (by positivity)
        _ = _ := by rw [←pow_add,←pow_add]; congr 1; omega
    have margin : 2*((s : ℤ)-b)≤R := by
      rw [eqS]; have h := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr aJ) (show 0≤24*(L : ℤ) by positivity)
      nlinarith only [h,size]
    change (2 : ℤ)^(j-i)∣3*m-(p : ℤ)*c*b*z at full
    rw [hGL] at full
    obtain ⟨cls,lb,ub,matchD,rl,ru⟩ := shortened_denominator_window factor res lo hi full rlo rhi
      (Int.natCast_nonneg p) (Int.natCast_nonneg q) ratio eqS hmove margin
    have residue : s%12=1 := by
      have h := Int.modEq_iff_dvd.mpr cls
      change (1 : ℤ) % 12=(s : ℤ) % 12 at h
      omega
    have sl : cap (j-1)+1≤ s := Int.ofNat_le.mp lb
    rw [←scale] at ub
    have su : s≤cap j := Int.ofNat_le.mp ub
    refine ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨sl,su⟩,prime,residue⟩,?_,rl,?_⟩
    · rwa [←hGL] at matchD
    · rwa [←scale] at ru

set_option maxHeartbeats 1800000 in
/-- The lower high-digit restriction and a lower bound for prime
counts in the explicit progressions imply a large complete-period
average. Primality is imposed on the actual upper denominator in every
one of these records. Only numerator divisibility is shifted. -/
theorem diagonal_prime_shift_average (k t W : ℕ) (S : Finset ℕ)
    (sub : S⊆pool (6*(10*k+16)))
    (spread : ∀ B : ℕ, B^3*2^(10*k)≤486*(2^(6*(10*k+16))*2^(10*k)+(cap (6*(10*k+16)))^3) →
      2*2^(3*k)*B≤S.card)
    (short : 8*(2^(3*k))^2*t≤S.card^2)
    (large : 2^(3*k)*cap (8*(10*k+16))≤6*S.card^2)
    (primeCount : ∀ b : ℕ, 12∣(b : ℤ)-1 → cap (8*(10*k+16)-1)<b → b≤15*2^(40*k+58) →
      W≤(primeSlots b (2^(17*k+32)) (2^(23*k+20))).card) :
    let i := 6*(10*k+16)
    let j := 8*(10*k+16)
    let G := (2 : ℕ)^(3*k)
    let L := (2 : ℕ)^(17*k+32)
    let J := (2 : ℕ)^(23*k+20)
    let Q := ∏ q∈S,q
    let digit := fun p => logarithm j p/2^i%G
    let A := (crossDigitPairs S i j (10*k) t).filter (fun v => digit v.1=digit v.2)
    ∃ (carry : ℕ×ℕ → ℤ) (base : ℕ×ℕ → ℕ),
      (∀ v∈A, ∃ c : ℤ, (5 : ℤ)^((2 : ℕ)^i)=1+4*(2 : ℤ)^i*c ∧ carry v≠0 ∧
        ∀ a∈primeSlots (base v) L J, let s := base v+12*L*a
          let z : ℤ := ((logarithm j v.1/2^i : ℕ) : ℤ)-((logarithm j v.2/2^i : ℕ) : ℤ)
          s∈pool j ∧ (2 : ℤ)^(j-i)∣3*carry v-(v.1 : ℤ)*c*s*z ∧
            (v.2 : ℤ)*(cap (j-1)+1 : ℕ)≤(v.1 : ℤ)*s-12*(2 : ℤ)^i*carry v ∧
            (v.1 : ℤ)*s-12*(2 : ℤ)^i*carry v≤(v.2 : ℤ)*cap j) ∧
      let K := candidateLabels i j
      let P := sievePartners A carry
      let Z := fun (key : ℕ×ℤ) (q : ℕ) => Erdos1191NumeratorSieve.shiftSet q key.1
        (12*(L : ℤ)) (base (key.1,q)) (12*(2 : ℤ)^i*key.2) (primeSlots (base (key.1,q)) L J)
      let F := fun key => ((P key)×ˢ(P key)).filter (fun v => v.1<v.2)
      3*Q*S.card^4*W^2≤8*G^2*cap j*(cap i)^2 * ∑ h∈range Q, ∑ key∈K,
        ((F key).filter (fun v => (h : ZMod v.1)∈Z key v.1 ∧ (h : ZMod v.2)∈Z key v.2)).card := by
  classical
  let i := 6*(10*k+16)
  let j := 8*(10*k+16)
  let G := (2 : ℕ)^(3*k)
  let L := (2 : ℕ)^(17*k+32)
  let J := (2 : ℕ)^(23*k+20)
  let Q := ∏ q∈S,q
  let digit := fun p => logarithm j p/2^i%G
  let A := (crossDigitPairs S i j (10*k) t).filter (fun v => digit v.1=digit v.2)
  let K := candidateLabels i j
  let z := fun (v : ℕ×ℕ) => ((logarithm j v.1/2^i : ℕ) : ℤ)-((logarithm j v.2/2^i : ℕ) : ℤ)
  let valid := fun (v : ℕ×ℕ) (c m : ℤ) (b : ℕ) =>
    (5 : ℤ)^((2 : ℕ)^i)=1+4*(2 : ℤ)^i*c ∧ m≠0 ∧ (v.1,m)∈K ∧
    W≤(Erdos1191NumeratorSieve.shiftSet v.2 v.1 (12*(L : ℤ)) b
      (12*(2 : ℤ)^i*m) (primeSlots b L J)).card ∧
    ∀ a∈primeSlots b L J, let s := b+12*L*a
      s∈pool j ∧ (2 : ℤ)^(j-i)∣3*m-(v.1 : ℤ)*c*s*z v ∧
        (v.2 : ℤ)*(cap (j-1)+1 : ℕ)≤(v.1 : ℤ)*s-12*(2 : ℤ)^i*m ∧
        (v.1 : ℤ)*s-12*(2 : ℤ)^i*m≤(v.2 : ℤ)*cap j
  have chooseData (v : ℕ×ℕ) : ∃ c m b, v∈A → valid v c m b := by
    by_cases hv : v∈A
    · obtain ⟨strong,same⟩ := mem_filter.mp hv
      obtain ⟨c,m,b,step,nz,mem,cls,lo,hi,size,holds⟩ := prime_denominator_progression k t S sub strong same
      exact ⟨c,m,b,fun _ => ⟨step,nz,mem,(primeCount b cls lo hi).trans_eq size.symm,holds⟩⟩
    · exact ⟨0,0,0,fun h => (hv h).elim⟩
  choose coef carry base h using chooseData
  refine ⟨carry,base,fun v hv => ⟨coef v,(h v hv).1,(h v hv).2.1,(h v hv).2.2.2.2⟩,?_⟩
  let P := sievePartners A carry
  let Z := fun (key : ℕ×ℤ) (q : ℕ) => Erdos1191NumeratorSieve.shiftSet q key.1 (12*(L : ℤ))
    (base (key.1,q)) (12*(2 : ℤ)^i*key.2) (primeSlots (base (key.1,q)) L J)
  have good key (_ : key∈K) q (hq : q∈P key) : q.Prime ∧ q∣Q ∧ q≤cap i ∧ W≤(Z key q).card := by
    obtain ⟨member,equal⟩ := sievePartners_mem hq
    have pair := (mem_filter.mp (mem_filter.mp member).1).1
    have qS := (mem_product.mp pair).2
    have spec := pool_spec (sub qS)
    have weight := (h (key.1,q) member).2.2.2.1
    change W≤(Erdos1191NumeratorSieve.shiftSet q key.1 (12*(L : ℤ)) (base (key.1,q))
      (12*(2 : ℤ)^i*carry (key.1,q)) (primeSlots (base (key.1,q)) L J)).card at weight
    rw [equal] at weight
    exact ⟨spec.2.1,Finset.dvd_prod_of_mem (fun q => q) qS,spec.1.2,weight⟩
  have mean := Erdos1191NumeratorSieve.labeled_shift_mean K P Z good
  let B := S.card/(2*G)
  have gp : 0<G := by dsimp [G]; positivity
  have bg : ∀ b : ℕ, b^3*2^(10*k)≤486*(2^i*2^(10*k)+(cap i)^3) → b≤B := by
    intro b hb
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr ((Nat.mul_comm b (2*G)).le.trans (spread b hb))
  have coarse := coarse_digit_mass S (i:=i) (j:=j) (n:=10*k) t sub (by dsimp [i,j]; omega) gp B bg
  change S.card^2≤G*(S.card*B+2*(G*t+A.card)) at coarse
  have sb : 2*G*B≤S.card := (Nat.mul_comm _ _).le.trans (Nat.div_mul_le_self ..)
  have enough : S.card^2≤8*G*A.card := by
    change 8*G^2*t≤S.card^2 at short
    nlinarith only [coarse,Nat.mul_le_mul_left S.card sb,short]
  have budget : 96*K.card≤cap j := candidate_label_budget i j
  have big : 2*K.card≤A.card := by
    apply Nat.le_of_mul_le_mul_left (c:=G) _ gp
    change G*cap j≤6*S.card^2 at large
    nlinarith only [Nat.mul_le_mul_left G budget,large,enough]
  let f := fun key => (P key).card
  have sum : A.card=∑ key∈K,f key := by
    simp only [f,P,sievePartners_card]
    exact card_eq_sum_card_fiberwise (fun v hv => (h v hv).2.2.1)
  have cs : (∑ key∈K,f key)^2≤K.card*∑ key∈K,(f key)^2 := sq_sum_le_card_mul_sum_sq
  have sqr (a : ℕ) : a^2=a+2*a.choose 2 := by
    induction a with
    | zero => decide
    | succ a ih => rw [Nat.choose_succ_succ a 1,Nat.choose_one_right]; nlinarith only [ih]
  have labels : A.card^2≤K.card*(A.card+2*∑ key∈K,(f key).choose 2) := by
    rw [sum]
    exact cs.trans_eq (by simp only [sqr,sum_add_distrib,←mul_sum])
  exact prime_shift_mass coarse sb short big labels budget mean

/-- At these stages the gain in the number of prime slots cancels
the loss from restricting the lower pair to one coarse class. F is
the loss in prime density and J the loss in lower marks. -/
theorem prime_mean_growth (k a J F W Q total : ℕ)
    (dense : cap (6*(10*k+16))≤a*J)
    (slots : 2^(3*k)*2^(20*k+20)≤F*W)
    (mean : 3*Q*a^4*W^2≤8*(2^(3*k))^2*cap (8*(10*k+16))*(cap (6*(10*k+16)))^2*total) :
    3*Q*2^(60*k+70)≤8*J^4*F^2*total := by
  let G := (2 : ℕ)^(3*k)
  let U := cap (6*(10*k+16))
  let V := cap (8*(10*k+16))
  let W0 := (2 : ℕ)^(20*k+20)
  have gp : 0<G^2 := by dsimp [G]; positivity
  change G*W0≤F*W at slots
  change 3*Q*a^4*W^2≤8*G^2*V*U^2*total at mean
  have old : 3*Q*a^4*W0^2≤8*V*U^2*(F^2*total) := by
    apply Nat.le_of_mul_le_mul_left (c:=G^2) _ gp
    calc
      _ = (3*Q*a^4)*(G*W0)^2 := by ring
      _ ≤ (3*Q*a^4)*(F*W)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left slots 2)
      _ = (3*Q*a^4*W^2)*F^2 := by ring
      _ ≤ (8*G^2*V*U^2*total)*F^2 := Nat.mul_le_mul_right _ mean
      _ = _ := by ring
  have answer := diagonal_mean_growth (10*k) a J Q (F^2*total) dense (by
    simpa only [show 2*(10*k)+20=20*k+20 by omega] using old)
  rw [show 6*(10*k)+70=60*k+70 by omega] at answer
  simpa only [mul_assoc] using answer

end Erdos1191ThinnedWindows

/-
Prime denominators on the three-quarter diagonal

The complete-period average for the shifted numerator test still exceeds the proposed scale when every upper denominator is a prime in the original upper block. More precisely, set n=10k, i=6(n+16), j=8(n+16), M=2^i, H=2^(j-i), U=U_i and V=U_j. Let S be any lower prime subset of size a with U≤aJ, where J grows at most polynomially in j. At all sufficiently large k the mean number of pairs in the construction below is at least a constant times 2^(3j/4)/(J^4 j^2). The average is over shifts in the numerator divisibility test. Its zero shift still has a separate prime-numerator and ordinary-orientation requirement to give a genuine match.

Write z(p)=floor(e_j(p)/M), G=2^(3k) and D=2^(10k). Select long, ordinarily oriented lower pairs (p,q) with z(p)=z(q) modulo G and z(p) different from z(q) modulo D. An individual fine class contains at most B primes, with B^3 D≤486(MD+U^3). This follows by multiplying triples of distinct primes in the same high-digit class. In a coarse class of size a_c the count N_c of selected pairs satisfies a_c^2≤a_c B+2(t+N_c), where t=2^floor(j/2)(j+1)^2. The count allows at most t short positive lengths by lower Sidon uniqueness. Summing and using Cauchy–Schwarz gives
    a^2 ≤ G[aB+2(Gt+N)],   N=sum N_c.
Here GB/a tends to zero because U=2^(30k+46) and G/D^(1/3)=2^(-k/3). Also G^2 t/a^2 tends to zero. Thus N≥a^2/(8G) eventually.

Let R=V/16, L=H/G=2^(17k+32) and K0=2^(23k+20). The earlier full-denominator construction gives one nonzero carry m and one integer b=1 modulo 12 for each selected pair. Writing l=U_(j-1)+1 and 5^M=1+4M c, it gives l≤b≤15R, ql≤pb−12Mm≤15qR and H divides 3m−pcb(z(p)−z(q)). Fix this choice before testing the shift. For every integer index 0≤a'<K0, put s=b+12L a'. Because G divides the digit difference, s satisfies the full congruence at the same carry. Since 24LK0≤R and p≤2q, both s and the rational number (ps−12Mm)/q stay in [l,V].

Keep only the prime s in this progression. Its interval has length 12LK0=(3/256)V, and its modulus lcm(12,L) divides the chosen period 12L. We use the progression with period 12L itself. Its residue b is coprime to 12L. For x=b and h=12LK0, both x and h are comparable to V, while 12L is a constant times V^(17/40). The radical of this modulus is 6.

The smooth-modulus case of Corollary 1.4 in Chen, Gupta and Li gives the prime number theorem in these intervals. The gap between 13/30 and 17/40 is 1/120. For example take epsilon=1/500 in the corollary. The modulus has largest prime factor 3 and (12L) is eventually less than x^(13/30-epsilon). Also h/phi(12L) is of order x^(23/40), above x^(17/30+epsilon). For the required zero-free region, Iwaniec's Theorem 2 gives width of order (log x log log x)^(-3/4) at all relevant heights for these moduli. The possible real exceptional character has primitive conductor dividing 24. There are finitely many such real characters, each nontrivial primitive L-function is nonzero at 1, and the real zero allowed by Iwaniec is therefore eventually outside this shrinking region. For the principal character the classical zero-free region for zeta suffices. Hence the width times log x tends to infinity. This applies Corollary 1.4 directly to 12L.
https://arxiv.org/html/2507.08296v2#S1
https://doi.org/10.1007/BF01405163

The total von Mangoldt weight of prime powers of exponent at least two up to 2V is O(sqrt(V) log^2 V), smaller than h/phi(12L). Removing them and allowing either interval endpoint to be included gives at least c K0/log V actual prime denominators, uniformly over the selected lower pairs. Denote this integer lower bound by W.

At a lower prime q the shift residue corresponding to a retained index is ps−12Mm modulo q. Distinct indices have distinct residues because p and 12L are units modulo q and K0≤q. Thus two different lower partners q_1,q_2 with the same label (p,m) survive simultaneously for at least W^2/(q_1q_2) of all shifts in the common period Q=product of the primes in S. Primality refers to the selected s before taking the shift. The upper numerator used for the numerical window is the original rational number.

There are at most V/96 available labels. If K denotes this label count and P the unshifted count before numerator divisibility, then N^2≤K(N+2P). Eventually N≥2K. Summing the Chinese-remainder probabilities gives, with P_h the resulting pair count,
    3 Q a^4 W^2 ≤ 8 G^2 V U^2 sum_(0≤h<Q) P_h.
Since K0=G·2^(20k+20), the factor G^2 cancels with the gain in prime slots. With U≤aJ and W≫K0/j this yields the asserted bound. Explicitly U^2 (2^(20k+20))^2/V=2^(60k+70)=2^(3j/4−26). Each count uses the original lower primes, lower long differences, one fixed nonzero carry per lower pair, the full high-digit congruence, the genuine upper denominator primes, and both numerical windows. No fixed shift is selected by the mean.
-/
