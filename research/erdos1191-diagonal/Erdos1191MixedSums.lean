import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Tactic

/-! # Ordinary mixed sums of two Sidon rulers

The excess of the mixed additive energy counts common ordinary lengths
exactly. A large deficiency of the ordinary sumset already forces a large
same-label count, irrespective of the arithmetic definition of the labels.
-/

namespace Erdos1191MixedSums
open Finset
open scoped Pointwise

def UniquePositive (X : Finset ℕ) : Prop :=
  ∀ a∈X, ∀ b∈X, ∀ c∈X, ∀ d∈X, b<a → d<c → a-b=c-d → a=c ∧ b=d

def collisions (X Y : Finset ℕ) :=
  ((X ×ˢ Y) ×ˢ (X ×ˢ Y)).filter (fun z =>
    z.1.1+z.1.2=z.2.1+z.2.2 ∧ z.2.1<z.1.1)

def lengths (X Y : Finset ℕ) :=
  (collisions X Y).image (fun z => z.1.1-z.2.1)

theorem length_count {X Y : Finset ℕ} (hx : UniquePositive X) (hy : UniquePositive Y) :
    (lengths X Y).card=(collisions X Y).card := by
  apply card_image_of_injOn
  rintro ⟨⟨a,v⟩,⟨b,u⟩⟩ h ⟨⟨a',v'⟩,⟨b',u'⟩⟩ h' eq
  change ((a,v),(b,u))∈collisions X Y at h
  change ((a',v'),(b',u'))∈collisions X Y at h'
  obtain ⟨⟨⟨ha,hv⟩,hb,hu⟩,hs,ho⟩ := (show
    (((a∈X ∧ v∈Y) ∧ b∈X ∧ u∈Y) ∧ a+v=b+u ∧ b<a) by
      simpa only [collisions,mem_filter,mem_product] using h)
  obtain ⟨⟨⟨ha',hv'⟩,hb',hu'⟩,hs',ho'⟩ := (show
    (((a'∈X ∧ v'∈Y) ∧ b'∈X ∧ u'∈Y) ∧ a'+v'=b'+u' ∧ b'<a') by
      simpa only [collisions,mem_filter,mem_product] using h')
  change a-b=a'-b' at eq
  obtain ⟨rfl,rfl⟩ := hx _ ha _ hb _ ha' _ hb' ho ho' eq
  obtain ⟨rfl,rfl⟩ := hy _ hu _ hv _ hu' _ hv' (by omega) (by omega) (by omega)
  rfl

theorem ordinary_energy {X Y : Finset ℕ} (hx : UniquePositive X) (hy : UniquePositive Y) :
    addEnergy X Y=X.card*Y.card+2*(lengths X Y).card := by
  let S := X ×ˢ Y
  let E := (S ×ˢ S).filter (fun z => z.1.1+z.1.2=z.2.1+z.2.2)
  let D := E.filter (fun z => z.1.1=z.2.1)
  let O := E.filter (fun z => z.1.1≠z.2.1)
  let C := collisions X Y
  have decomp : D.card+O.card=E.card := card_filter_add_card_filter_not ..
  have diag : D.card=S.card := by
    refine card_bij' (fun z _ => z.1) (fun z _ => (z,z)) ?_ ?_ ?_ ?_
    · intro z hz
      exact (mem_product.mp (mem_filter.mp (mem_filter.mp hz).1).1).1
    · intro z hz
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hz,hz⟩,rfl⟩,rfl⟩
    · rintro ⟨⟨a,v⟩,⟨b,u⟩⟩ hz
      have ord := (mem_filter.mp hz).2
      have sum := (mem_filter.mp (mem_filter.mp hz).1).2
      change a=b at ord
      change a+v=b+u at sum
      obtain rfl := ord
      obtain rfl := Nat.add_left_cancel sum
      rfl
    · intro z _
      rfl
  have partition := card_filter_add_card_filter_not (s:=O) (p:=fun z => z.2.1<z.1.1)
  have forward : O.filter (fun z => z.2.1<z.1.1)=C := by
    ext ⟨⟨a,v⟩,⟨b,u⟩⟩
    simp only [O,E,S,C,collisions,mem_filter,mem_product]
    constructor
    · rintro ⟨⟨⟨hm,he⟩,_⟩,ho⟩
      exact ⟨hm,he,ho⟩
    · rintro ⟨hm,he,ho⟩
      exact ⟨⟨⟨hm,he⟩,ne_of_gt ho⟩,ho⟩
  have reverse : (O.filter (fun z => ¬z.2.1<z.1.1)).card=C.card := by
    refine card_bij' (fun z _ => (z.2,z.1)) (fun z _ => (z.2,z.1)) ?_ ?_ ?_ ?_
    · rintro ⟨⟨a,v⟩,⟨b,u⟩⟩ hz
      simp only [O,E,S,C,collisions,mem_filter,mem_product] at hz ⊢
      obtain ⟨⟨⟨⟨hav,hbu⟩,hs⟩,hn⟩,hlo⟩ := hz
      exact ⟨⟨hbu,hav⟩,hs.symm,by omega⟩
    · rintro ⟨⟨a,v⟩,⟨b,u⟩⟩ hz
      simp only [O,E,S,C,collisions,mem_filter,mem_product] at hz ⊢
      obtain ⟨⟨hav,hbu⟩,hs,ho⟩ := hz
      exact ⟨⟨⟨⟨hbu,hav⟩,hs.symm⟩,by omega⟩,by omega⟩
    · intro z _; rfl
    · intro z _; rfl
  rw [forward,reverse] at partition
  rw [addEnergy_eq_card_filter,length_count hx hy]
  change E.card=X.card*Y.card+2*C.card
  rw [diag] at decomp
  have size : S.card=X.card*Y.card := card_product ..
  omega

/-- Losing a distinct mixed sum costs at least one common positive difference. -/
theorem sumset_deficiency {X Y : Finset ℕ} (hx : UniquePositive X) (hy : UniquePositive Y) :
    X.card*Y.card≤(X+Y).card+(lengths X Y).card := by
  let S := X ×ˢ Y
  let W := X+Y
  let n := fun w : ℕ => (S.filter (fun z => z.1+z.2=w)).card
  have count : X.card*Y.card=∑ w∈W, n w := by
    rw [← card_product]
    apply card_eq_sum_card_fiberwise
    intro z hz
    exact add_mem_add (mem_product.mp hz).1 (mem_product.mp hz).2
  have energy : addEnergy X Y=∑ w∈W, (n w)^2 := addEnergy_eq_sum_sq' ..
  have fiber (w : ℕ) (hw : w∈W) : 3*n w≤2+(n w)^2 := by
    let k := n w
    change 3*k≤2+k^2
    cases k with
    | zero => decide
    | succ k =>
      cases k with
      | zero => decide
      | succ k => nlinarith
  have summed := sum_le_sum fiber
  simp only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← energy,← count] at summed
  have e := ordinary_energy hx hy
  change 3*(X.card*Y.card)≤(X+Y).card*2+addEnergy X Y at summed
  omega

/-- A finite first-moment obstruction to a uniform repeated-label bound.
Here K is the number of available labels, and P is the number of unordered
same-label pairs on true differences at least t. -/
theorem deficiency_forces_pairs {X Y : Finset ℕ} (hx : UniquePositive X)
    (hy : UniquePositive Y) {t K P : ℕ}
    (long : ((lengths X Y).filter (fun d => t≤d)).card≤K+P) :
    X.card*Y.card≤(X+Y).card+t+K+P := by
  let D := lengths X Y
  have split := card_filter_add_card_filter_not (s:=D) (p:=fun d => t≤d)
  have short : (D.filter (fun d => ¬t≤d)).card≤t := by
    have h : D.filter (fun d => ¬t≤d) ⊆ range t := fun d hd =>
      mem_range.mpr (Nat.lt_of_not_ge (mem_filter.mp hd).2)
    simpa using card_le_card h
  have total := sumset_deficiency hx hy
  change (D.filter (fun d => t≤d)).card≤K+P at long
  change X.card*Y.card≤(X+Y).card+D.card at total
  omega

/-- At A=4M the complete mixed power has one residue and a linear high
digit. Here n+3Ak is the numerical prime product and z is the upper part
of the lower prime's complete logarithm. -/
theorem mixed_product_digit {A H n k c z w : ℤ} (square : H∣A)
    (power : A*H ∣ w-(n+3*A*k)*(1-A*c*z)) :
    A*H ∣ w-(n+A*(3*k-n*c*z)) := by
  obtain ⟨v,hv⟩ := square
  obtain ⟨b,hb⟩ := power
  use b-3*v*k*c*z
  linear_combination hb + 3*A*k*c*z*(hv.symm)

/-- For one numerical residue, equality of two full mixed powers is
equivalent to equality of the two linear digits modulo H. -/
theorem equal_digit {A H n w₁ w₂ b₁ b₂ : ℤ} (nz : A≠0)
    (first : A*H ∣ w₁-(n+A*b₁)) (second : A*H ∣ w₂-(n+A*b₂)) :
    A*H∣w₁-w₂ ↔ H∣b₁-b₂ := by
  obtain ⟨k,hk⟩ := first
  obtain ⟨l,hl⟩ := second
  have id : w₁-w₂=A*(b₁-b₂)+A*H*(k-l) := by linear_combination hk-hl
  rw [id, dvd_add_left (dvd_mul_right _ _),mul_dvd_mul_iff_left nz]

/-- Two representatives in one interval of width 3A, fixed modulo three,
are identical as soon as they agree modulo A. -/
theorem residue_unique {A n m : ℤ} (unit : IsCoprime A 3)
    (third : 3∣n-m) (same : A∣n-m) (short : |n-m|<A*3) : n=m := by
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd (unit.mul_dvd same third) short)

/-- An ordinary mixed sum is determined by its class modulo T and its
quotient by T. The latter is zero or one when both offsets are below T. -/
theorem ordinary_tag {T x y : ℕ} : x=y ↔ x%T=y%T ∧ x/T=y/T := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · rintro ⟨hr,hq⟩
    have hx := Nat.mod_add_div x T
    have hy := Nat.mod_add_div y T
    rw [hr,hq] at hx
    exact hx.symm.trans hy

/-- In one mixed-sum bin the numerical products are distinct and have one
residue modulo 12M. The width of the product interval bounds every fiber. -/
theorem fiber_by_product_width {ι : Type*} [DecidableEq ι] (S : Finset ι)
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

end Erdos1191MixedSums
