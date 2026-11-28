import OMAReductions.R_Erdos20_erdos_20_R1_H2_R1_H1_R1_H2_R1_H4_R1

/-!
# Compactness of finite spectral mask-price vectors

The tensor comparison arguments are from OpenAI, Euclidean geometry in the asymptotic spectrum of tensors,
openai/math at 3344da59991ed94f9ba711217b29c1d760badfa6. The coordinate to tensor-class adapter and
pinned-version compatibility fixes are adapted from TheWaler, open-math-agents PR 4572.
-/

section
/-! Compatibility lemmas for porting from a newer Lean core. -/

theorem ite_eq_right {c : Prop} {_ : Decidable c} {α : Sort*} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := if_neg h

theorem ite_eq_left {c : Prop} {_ : Decidable c} {α : Sort*} {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h

theorem dite_eq_left {c : Prop} {_ : Decidable c} {α : Sort*} {a : c → α} {b : ¬ c → α}
    (h : c) : dite c a b = a h := dif_pos h

end


-- OAI.LinearAlgebra.SpectralBooks.Crossing
section
/-!
# Expanding a restriction of a power of a direct sum of wires

A wire is given by the sum of the coordinate basis tensors indexed by its possible
bit strings. Direct sum tags those basis tensors at every site, while tensor power
takes tuples of independently chosen basis tensors. We expand arbitrary local linear
images of these tensors into an ordinary sum of networks with the same output legs.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace Crossing

noncomputable section

variable {I : Type*} [Fintype I] {F : Type*} [CommSemiring F]

/-- An ordered description of an unoriented wire between distinct sites. -/
structure Wire (I : Type*) where
  left : I
  right : I
  distinct : left ≠ right
  width : ℕ

/-- A local index has one bit per wire bit at an endpoint and no bits elsewhere. -/
abbrev Wire.Leg (e : Wire I) (i : I) :=
  {_t : Fin e.width // i = e.left ∨ i = e.right} → Bool

/-- The two endpoints see the same string. -/
def Wire.basisTerm (e : Wire I) (s : Fin e.width → Bool) (i : I) : e.Leg i :=
  fun t => s t.val

/-- Coefficients of a tensor presented as a finite sum of coordinate basis tensors. -/
def basisTensor {A : I → Type*} {S : Type*} [Fintype S]
    (term : S → ∀ i, A i) (x : ∀ i, A i) : F :=
  ∑ s, if x = term s then 1 else 0

/-- On basis terms, a tensor direct sum tags every site's input by the same summand. -/
def sumBasis {L : Type*} {S : L → Type*} {A : L → I → Type*}
    (term : ∀ l, S l → ∀ i, A l i) (s : Σ l, S l) (i : I) : Σ l, A l i :=
  ⟨s.1, term s.1 s.2 i⟩

/-- A basis term of a grouped power chooses the terms of the factors independently. -/
def powerBasis {S : Type*} {A : I → Type*}
    (term : S → ∀ i, A i) (j : ℕ) (s : Fin j → S) (i : I) : Fin j → A i :=
  fun t => term (s t) i

/-- Direct sum of identical copies, recording the copy index at every site. -/
def copiesBasis {S : Type*} {A : I → Type*}
    (term : S → ∀ i, A i) (K : ℕ) (s : Fin K × S) (i : I) : Fin K × A i :=
  (s.1, term s.2 i)

/-- On the block tagged by one summand, the direct sum has precisely the coefficients
of that summand. At least one site is needed to distinguish the tags. -/
theorem basisTensor_sum_onBlock {L : Type*} [Fintype L] {S : L → Type*}
    [∀ l, Fintype (S l)] {A : L → I → Type*} [Nonempty I]
    (term : ∀ l, S l → ∀ i, A l i) (l : L) (x : ∀ i, A l i) :
    basisTensor (F := F) (sumBasis term) (fun i => ⟨l, x i⟩) = basisTensor (term l) x := by
  classical
  unfold basisTensor
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single l]
  · refine Finset.sum_congr rfl fun s _ => ?_
    have h : (fun i => (⟨l, x i⟩ : Σ l, A l i)) = sumBasis term ⟨l, s⟩ ↔ x = term l s := by
      constructor
      · intro h
        funext i
        exact Sigma.mk.inj_iff.mp (congrFun h i) |>.2 |>.eq
      · rintro rfl
        rfl
    simp [h]
  · intro l' _ hne
    refine Finset.sum_eq_zero fun s _ => if_neg fun h => hne ?_
    let i := Classical.choice (inferInstance : Nonempty I)
    exact (congrArg Sigma.fst (congrFun h i)).symm
  · simp

/-- Mixed tags have zero coefficient in a tensor direct sum. -/
theorem basisTensor_sum_offBlock {L : Type*} [Fintype L] {S : L → Type*}
    [∀ l, Fintype (S l)] {A : L → I → Type*} (term : ∀ l, S l → ∀ i, A l i)
    (x : ∀ i, Σ l, A l i) (h : ¬ ∃ l, ∀ i, (x i).1 = l) :
    basisTensor (F := F) (sumBasis term) x = 0 := by
  apply Finset.sum_eq_zero
  intro s _
  apply if_neg
  rintro rfl
  exact h ⟨s.1, fun _ => rfl⟩

/-- The grouped tensor power has the product of the original coefficients. -/
theorem basisTensor_power {S : Type*} [Fintype S] {A : I → Type*}
    (term : S → ∀ i, A i) (j : ℕ) (x : ∀ i, Fin j → A i) :
    basisTensor (F := F) (powerBasis term j) x =
      ∏ t, basisTensor (F := F) term (fun i => x i t) := by
  classical
  unfold basisTensor
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Fintype.prod_boole]
  have h : x = powerBasis term j w ↔ ∀ t, (fun i => x i t) = term (w t) := by
    constructor
    · rintro rfl t
      rfl
    · intro ht
      funext i t
      exact congrFun (ht t) i
  simp [h]

/-- The matrix-coefficient definition of restriction by local linear maps. -/
def IsRestriction {A B : I → Type*} [∀ i, Fintype (A i)]
    (X : (∀ i, B i) → F) (Y : (∀ i, A i) → F) : Prop :=
  ∃ M : ∀ i, B i → A i → F, ∀ x,
    X x = ∑ a, Y a * ∏ i, M i (x i) (a i)

/-- Applying matrices to a sum of basis tensors sums the transformed pure tensors. -/
theorem restriction_basisTensor_iff {A B : I → Type*} [∀ i, Fintype (A i)]
    {S : Type*} [Fintype S] (term : S → ∀ i, A i) (X : (∀ i, B i) → F) :
    IsRestriction X (basisTensor term) ↔
      ∃ M : ∀ i, B i → A i → F, ∀ x, X x = ∑ s, ∏ i, M i (x i) (term s i) := by
  unfold IsRestriction basisTensor
  congr! 3 with M x
  simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- The leaf matrices of a network may jointly read all strings on incident wires. -/
abbrev LocalTables {B : I → Type*} {j : ℕ} (wires : Fin j → Wire I) (F : Type*) :=
  ∀ i, B i → ((t : Fin j) → (wires t).Leg i) → F

/-- Coefficients of a network, obtained by contracting one shared index for each wire. -/
def network {B : I → Type*} {j : ℕ} (wires : Fin j → Wire I)
    (T : LocalTables (B := B) wires F) (x : ∀ i, B i) : F :=
  ∑ s : (t : Fin j) → (Fin (wires t).width → Bool),
    ∏ i, T i (x i) (fun t => (wires t).basisTerm (s t) i)

/-- Reindex a word of tagged strings by first choosing the word of tags. -/
private def splitTags {J L : Type*} (S : L → Type*) :
    (J → Σ l, S l) ≃ (Σ w : J → L, (t : J) → S (w t)) where
  toFun s := ⟨fun t => (s t).1, fun t => (s t).2⟩
  invFun s t := ⟨s.1 t, s.2 t⟩
  left_inv := by intro s; rfl
  right_inv := by rintro ⟨w, s⟩; rfl

/-- The tensor in the strict comparison step, in the coordinate bases of its direct
sums and grouped tensor powers. -/
def copiesOfWirePower {E : Type*} [Fintype E] (wires : E → Wire I) (K j : ℕ) :=
  basisTensor (F := F) (copiesBasis (powerBasis (sumBasis fun l => (wires l).basisTerm) j) K)

/-- Ordinary local-matrix restriction from the tensor used in strict comparison. -/
def RestrictsWirePower {B : I → Type*} {E : Type*} [Fintype E]
    (X : (∀ i, B i) → F) (wires : E → Wire I) (K j : ℕ) : Prop :=
  IsRestriction X (copiesOfWirePower wires K j)

/-- Restricting the direct sum of `K` copies of `W^⊗j`, where `W` is a direct sum
of `L` wires, gives an ordinary sum indexed by a copy and a word of `j` wire choices. -/
theorem restriction_copiesOfWirePower {B : I → Type*} {E : Type*} [Fintype E] {K j : ℕ}
    (wires : E → Wire I) (X : (∀ i, B i) → F)
    (h : RestrictsWirePower X wires K j) :
    ∃ T : (k : Fin K) → (w : Fin j → E) → LocalTables (B := B) (wires ∘ w) F,
      ∀ x, X x = ∑ k, ∑ w, network (wires ∘ w) (T k w) x := by
  obtain ⟨M, hM⟩ := (restriction_basisTensor_iff _ X).mp h
  refine ⟨fun k w i y a => M i y (k, fun t => ⟨w t, a t⟩), ?_⟩
  intro x
  rw [hM, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  let e := splitTags (J := Fin j) (fun l => Fin (wires l).width → Bool)
  simp only [network]
  rw [← Fintype.sum_sigma']
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- Number of network summands in the expansion. -/
theorem card_networks (K L j : ℕ) :
    Fintype.card (Fin K × (Fin j → Fin L)) = K * L ^ j := by simp

/-- With sites placed in a metric space, supply its distance for `length`. -/
def wireCost (length : I → I → ℝ) (e : Wire I) : ℝ :=
  e.width * length e.left e.right

omit [Fintype I] in
/-- Absorbing arbitrary local matrices does not increase the cost of a word of wires. -/
theorem network_cost_le {E : Type*} {j : ℕ} {bound : ℝ} (length : I → I → ℝ)
    (wires : E → Wire I) (h : ∀ l, wireCost length (wires l) ≤ bound)
    (w : Fin j → E) :
    ∑ t, wireCost length (wires (w t)) ≤ bound * j := by
  simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun t _ => h (w t))

end
end Crossing

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI.LinearAlgebra.SpectralBooks.SiteTensor.Restriction
section
/-!
# Composition and reindexing of tensor restrictions
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

open Crossing

variable {I : Type*} [Fintype I] {F : Type*} [CommSemiring F]
variable {A B C : I → Type*} [∀ i, Fintype (A i)]

/-- Relabeling the coordinate basis at each site gives a restriction. -/
theorem restrict_of_equiv {X : (∀ i, B i) → F} {Y : (∀ i, A i) → F}
    (e : ∀ i, B i ≃ A i) (h : ∀ x, X x = Y (fun i => e i (x i))) :
    IsRestriction X Y := by
  classical
  refine ⟨fun i b a => if a = e i b then 1 else 0, fun x => ?_⟩
  rw [h x]
  simp_rw [Fintype.prod_boole]
  have heq (a : ∀ i, A i) : (∀ i, a i = e i (x i)) ↔ a = fun i => e i (x i) :=
    funext_iff.symm
  simp [heq, mul_ite]

/-- Identity matrices give the reflexive restriction. -/
theorem restrict_refl (X : (∀ i, A i) → F) : IsRestriction X X :=
  restrict_of_equiv (fun i => Equiv.refl (A i)) fun _ => rfl

/-- Local matrix multiplication composes two restrictions. -/
theorem restrict_trans [∀ i, Fintype (B i)] {X : (∀ i, C i) → F}
    {Y : (∀ i, B i) → F} {Z : (∀ i, A i) → F}
    (hXY : IsRestriction X Y) (hYZ : IsRestriction Y Z) : IsRestriction X Z := by
  classical
  obtain ⟨M, hM⟩ := hXY
  obtain ⟨N, hN⟩ := hYZ
  refine ⟨fun i c a => ∑ b, N i b a * M i c b, fun x => ?_⟩
  rw [hM x]
  simp_rw [hN, Finset.sum_mul, Fintype.prod_sum, Finset.mul_sum, Finset.prod_mul_distrib,
    mul_assoc]
  exact Finset.sum_comm

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw
section
/-! # Finite coefficient tensors and local restriction

The coordinate type at each site is arbitrary and finite. Keeping the local
types in the format lets the tensor product use pairs of basis indices and the
direct sum use disjoint unions. Mutual restriction identifies changes of basis
and redundant local dimensions.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v u w

/-- A finite local format, together with the tensor's coefficients. -/
structure Raw (I : Type u) (K : Type w) where
  Leg : I → Type v
  finiteLeg : ∀ i, Fintype (Leg i)
  coeff : (∀ i, Leg i) → K

instance Raw.instFintypeLeg {I : Type u} {K : Type w} (X : Raw.{v} I K) (i : I) :
    Fintype (X.Leg i) := X.finiteLeg i

namespace Raw

variable {I : Type u} {K : Type w}

noncomputable section
open scoped Classical

/-- Restriction by one matrix at each site, expressed in the chosen bases. -/
abbrev Restricts [Fintype I] [CommSemiring K] (X Y : Raw.{v} I K) :=
  Crossing.IsRestriction X.coeff Y.coeff

/-- The equivalence relation used to form the tensor semiring. -/
def Equivalent [Fintype I] [CommSemiring K] (X Y : Raw.{v} I K) : Prop :=
  X.Restricts Y ∧ Y.Restricts X

/-- Mutual restriction is a setoid by composition of local matrices. -/
def setoid (I : Type u) (K : Type w) [Fintype I] [CommSemiring K] : Setoid (Raw.{v} I K) where
  r := Equivalent
  iseqv := ⟨fun X => ⟨restrict_refl X.coeff, restrict_refl X.coeff⟩,
    fun h => And.symm h, fun h g => ⟨restrict_trans h.1 g.1, restrict_trans g.2 h.2⟩⟩

/-- Relabeling each coordinate basis by a bijection preserves mutual restriction. -/
theorem reindex_equivalent [Fintype I] [CommSemiring K] {X Y : Raw.{v} I K}
    (e : ∀ i, X.Leg i ≃ Y.Leg i) (h : ∀ x, X.coeff x = Y.coeff (fun i => e i (x i))) :
    X.Equivalent Y := by
  refine ⟨restrict_of_equiv e h, restrict_of_equiv (fun i => (e i).symm) ?_⟩
  intro y
  simpa using (h (fun i => (e i).symm (y i))).symm

/-- The empty local format represents the additive identity. -/
def zero (I : Type u) (K : Type w) [Zero K] : Raw.{v} I K :=
  ⟨fun _ => PEmpty, fun _ => inferInstance, fun _ => 0⟩

/-- The scalar unit has one basis vector at each site. -/
def one (I : Type u) (K : Type w) [One K] : Raw.{v} I K :=
  ⟨fun _ => PUnit, fun _ => inferInstance, fun _ => 1⟩

/-- Tensor multiplication groups the two local factors at each site. -/
def mul [Mul K] (X Y : Raw.{v} I K) : Raw.{v} I K :=
  ⟨fun i => X.Leg i × Y.Leg i, fun _ => inferInstance,
    fun x => X.coeff (fun i => (x i).1) * Y.coeff (fun i => (x i).2)⟩

/-- The common-label diagonal, with one summand per label. -/
def diagonal (I : Type u) (K : Type w) (α : Type v) [Fintype α] [CommSemiring K] : Raw.{v} I K :=
  ⟨fun _ => α, fun _ => inferInstance, fun x => ∑ a : α, if x = fun _ => a then 1 else 0⟩

end
end Raw

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI.LinearAlgebra.SpectralBooks.Spectrum
section
/-!
# Compactness of the normalized spectrum

The direct sum and tensor product of restriction classes give a semiring. It suffices here that
each class is a restriction of a natural number, represented by a diagonal tensor. We view a
point as a function into the nonnegative reals with the topology of pointwise convergence.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set NNReal

variable {S : Type*} [Semiring S]

/-- Normalized restriction-monotone semiring homomorphisms, as their pointwise evaluations. -/
def normalizedSpectrum (restricts : S → S → Prop) : Set (S → ℝ≥0) :=
  {f | f 0 = 0 ∧ f 1 = 1 ∧ (∀ x y, f (x + y) = f x + f y) ∧
    (∀ x y, f (x * y) = f x * f y) ∧ ∀ x y, restricts x y → f x ≤ f y}

/-- A spectral point preserves the semiring operations. -/
def normalizedSpectrum.toRingHom {restricts : S → S → Prop}
    (f : normalizedSpectrum restricts) : S →+* ℝ≥0 where
  toFun := f.1
  map_zero' := f.2.1
  map_one' := f.2.2.1
  map_add' := f.2.2.2.1
  map_mul' := f.2.2.2.2.1

/-- Pointwise limits preserve all the spectral axioms, including every restriction comparison. -/
theorem isClosed_normalizedSpectrum (restricts : S → S → Prop) :
    IsClosed (normalizedSpectrum restricts) := by
  have hmono : IsClosed {f : S → ℝ≥0 | ∀ x y, restricts x y → f x ≤ f y} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply x) (continuous_apply y)
  exact (isClosed_setOfPred_map_zero S ℝ≥0).inter <|
    (isClosed_setOfPred_map_one S ℝ≥0).inter <|
    (isClosed_setOfPred_map_add S ℝ≥0).inter ((isClosed_setOfPred_map_mul S ℝ≥0).inter hmono)

/-- Finite tensor rank bounds every coordinate of the normalized spectrum. -/
theorem isCompact_normalizedSpectrum (restricts : S → S → Prop)
    (hfinite : ∀ x : S, ∃ r : ℕ, restricts x r) : IsCompact (normalizedSpectrum restricts) := by
  choose r hr using hfinite
  apply IsCompact.of_isClosed_subset
    (isCompact_univ_pi (fun x ↦ isCompact_Icc (a := (0 : ℝ≥0)) (b := (r x : ℝ≥0))))
    (isClosed_normalizedSpectrum restricts)
  intro f hf x _
  have hle := hf.2.2.2.2 x _ (hr x)
  have hcast : f (r x : S) = (r x : ℝ≥0) := map_natCast (normalizedSpectrum.toRingHom ⟨f, hf⟩) _
  exact ⟨bot_le, hle.trans_eq hcast⟩

/-- On any tensor admitting a restriction to the unit, normalized logarithmic price is
continuous on the entire spectrum. -/
theorem continuous_log_price {restricts : S → S → Prop} {x : S} (hx : restricts 1 x) :
    Continuous (fun f : normalizedSpectrum restricts ↦ Real.logb 2 (f.val x : ℝ)) := by
  apply (continuous_subtype_val.comp ((continuous_apply x).comp continuous_subtype_val)).logb
  intro f
  have hone := f.2.2.2.2.2 1 x hx
  rw [f.2.2.1] at hone
  change (f.val x : ℝ) ≠ 0
  exact_mod_cast (zero_lt_one.trans_le hone).ne'

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI.LinearAlgebra.SpectralBooks.SiteSpectrum
section
/-!
# Finite-party diagonal bounds and simultaneous extension constraints

Each coordinate tensor is a restriction of the full diagonal indexed by its
coordinate positions. Conversely a nonzero coefficient supplies a restriction
to the scalar unit. The resulting bounds give compactness for spectral
evaluations, which lets the old tensor prices in a site extension be prescribed
simultaneously once every finite list can be matched.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical NNReal
noncomputable section

section

namespace Crossing

variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
variable {B : I → Type*} [∀ i, Fintype (B i)]

/-- Expand a tensor in the local coordinate bases. A common diagonal label
selects the entire coordinate tuple. A distinguished site supplies its coefficient. -/
theorem restricts_from_coordinate_diagonal_equiv {L : Type*} [Fintype L]
    (e : L ≃ (∀ i, B i)) (T : (∀ i, B i) → K) :
    IsRestriction T (basisTensor (I := I) (fun (l : L) _ ↦ l)) := by
  classical
  let o : I := Classical.choice inferInstance
  let M (i : I) (b : B i) (a : ∀ i, B i) : K :=
    (if b = a i then 1 else 0) * (if i = o then T a else 1)
  apply (restriction_basisTensor_iff _ _).mpr
  refine ⟨fun i b l ↦ M i b (e l), fun b ↦ ?_⟩
  have hprod (a : ∀ i, B i) :
      (∏ i, M i (b i) a) = if b = a then T a else 0 := by
    simp only [M, Finset.prod_mul_distrib, Fintype.prod_boole, ← funext_iff]
    simp
  rw [e.sum_comp (fun a ↦ ∏ i, M i (b i) a)]
  simp [hprod]

/-- A single nonzero coefficient makes the scalar unit a local linear image. -/
theorem unit_restricts_of_nonzero {T : (∀ i, B i) → K} (h : T ≠ 0) :
    IsRestriction (fun _ : I → PUnit ↦ (1 : K)) T := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, T a ≠ 0 := by
    by_contra! hn
    exact h (funext hn)
  let o : I := Classical.choice inferInstance
  let M (i : I) (_ : PUnit) (b : B i) : K :=
    (if b = a i then 1 else 0) * (if i = o then (T a)⁻¹ else 1)
  refine ⟨M, fun _ ↦ ?_⟩
  have hprod (b : ∀ i, B i) :
      (∏ i, M i PUnit.unit (b i)) = if b = a then (T a)⁻¹ else 0 := by
    simp only [M, Finset.prod_mul_distrib, Fintype.prod_boole, ← funext_iff]
    simp
  simp [hprod, mul_ite, ha]

end Crossing

namespace SiteTensor.Raw

universe v

/-- A concrete diagonal of finite size supplies every coefficient array,
even if the coordinate spaces and the set of sites use different universes. -/
theorem restricts_diagonal (I : Type*) [Fintype I] [Nonempty I]
    {K : Type*} [Field K] (X : Raw.{v} I K) :
    X.Restricts (diagonal I K (ULift.{v} (Fin (Fintype.card (∀ i, X.Leg i))))) := by
  classical
  let e : ULift.{v} (Fin (Fintype.card (∀ i, X.Leg i))) ≃ (∀ i, X.Leg i) :=
    Equiv.ulift.trans (Fintype.equivFin _).symm
  have h := Crossing.restricts_from_coordinate_diagonal_equiv e X.coeff
  unfold Crossing.basisTensor at h
  convert! h using 1
  funext x
  simp only [diagonal]
  congr 1
  funext a
  split_ifs <;> simp_all

/-- Conversely the multiplicative unit is a restriction of every nonzero tensor. -/
theorem one_restricts_of_nonzero {I : Type*} [Fintype I] [Nonempty I]
    {K : Type*} [Field K] (X : Raw.{v} I K) (h : X.coeff ≠ 0) :
    (one I K).Restricts X :=
  Crossing.unit_restricts_of_nonzero h

end SiteTensor.Raw

/-- On the enlarged site set, finite compatibility gives agreement on all
old evaluations and retains any closed wire-distance constraint. This also
allows prescribed values on uncountably many old tensors. -/
theorem exists_matching_spectral_point {S A : Type*} [Semiring S]
    (restricts : S → S → Prop) (hrank : ∀ x, ∃ n : ℕ, restricts x n)
    (tensor : A → S) (target : A → ℝ≥0)
    (wire : Set (normalizedSpectrum restricts)) (hclosed : IsClosed wire)
    (hfinite : ∀ a : Finset A, ∃ f ∈ wire, ∀ i ∈ a, f.val (tensor i) = target i) :
    ∃ f ∈ wire, ∀ i, f.val (tensor i) = target i := by
  classical
  let : CompactSpace (normalizedSpectrum restricts) :=
    isCompact_iff_compactSpace.mp (isCompact_normalizedSpectrum restricts hrank)
  let C (a : A) : Set (normalizedSpectrum restricts) := {f | f.val (tensor a) = target a}
  have hc (a : A) : IsClosed (C a) :=
    isClosed_eq ((continuous_apply (tensor a)).comp continuous_subtype_val) continuous_const
  have hp : (wire ∩ ⋂ a, C a).Nonempty :=
    hclosed.isCompact.inter_iInter_nonempty _ hc (fun a ↦ by
      obtain ⟨f, hf, ha⟩ := hfinite a
      exact ⟨f, hf, Set.mem_iInter₂.mpr ha⟩)
  obtain ⟨f, hf, h⟩ := hp
  exact ⟨f, hf, Set.mem_iInter.mp h⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI.LinearAlgebra.SpectralBooks.SiteTensor.Product
section
/-!
# Products preserve tensor restriction

The site matrices for two restrictions act on paired basis indices by their
Kronecker products.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

variable {I F : Type*} [Fintype I] [CommSemiring F]
  {A B C D : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

/-- The tensor product of two local restrictions is a local restriction. -/
theorem restrict_product
    {X : (∀ i, A i) → F} {Y : (∀ i, B i) → F}
    {X' : (∀ i, C i) → F} {Y' : (∀ i, D i) → F}
    (hX : Crossing.IsRestriction X' X) (hY : Crossing.IsRestriction Y' Y) :
    Crossing.IsRestriction
      (fun a : ∀ i, C i × D i => X' (fun i => (a i).1) * Y' (fun i => (a i).2))
      (fun a : ∀ i, A i × B i => X (fun i => (a i).1) * Y (fun i => (a i).2)) := by
  classical
  obtain ⟨M, hM⟩ := hX
  obtain ⟨N, hN⟩ := hY
  refine ⟨fun i x a => M i x.1 a.1 * N i x.2 a.2, fun x => ?_⟩
  dsimp
  rw [hM, hN, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow I A B).symm _ _ fun a => ?_
  simp only [Finset.prod_mul_distrib]
  ac_rfl

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI.LinearAlgebra.SpectralBooks.SiteTensor.SumDef
section
/-! # Direct sums in coordinates

The direct sum of tensors extends their coefficient functions by zero along the
two summand inclusions at every site and adds the resulting coefficients.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

noncomputable section

variable {X Y Z K : Type*} [Fintype X]

/-- Push coefficients forward by summing on fibers. -/
def pushCoeff [AddCommMonoid K] (f : X → Y) (T : X → K) (y : Y) : K :=
  ∑ x, if f x = y then T x else 0

/-- Successive pushes sum over the fibers of the composite. -/
theorem pushCoeff_comp [AddCommMonoid K] [Fintype Y]
    (g : Y → Z) (f : X → Y) (T : X → K) :
    pushCoeff g (pushCoeff f T) = pushCoeff (g ∘ f) T := by
  funext z
  unfold pushCoeff
  have hs (y : Y) : (if g y = z then ∑ x, if f x = y then T x else 0 else 0) =
      ∑ x, if g y = z then if f x = y then T x else 0 else 0 := by
    by_cases h : g y = z <;> simp [h]
  simp_rw [hs]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

/-- Fiberwise summation preserves addition. -/
theorem pushCoeff_add [AddCommMonoid K] (f : X → Y) (T U : X → K) :
    pushCoeff f (T + U) = pushCoeff f T + pushCoeff f U := by
  funext y
  simp only [pushCoeff, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split <;> simp

/-- A bijection transports each coefficient to its new index. -/
theorem pushCoeff_equiv [AddCommMonoid K] (e : X ≃ Y) (T : X → K) (y : Y) :
    pushCoeff e T y = T (e.symm y) := by
  simp [pushCoeff, ← e.eq_symm_apply]

/-- Contracting a pushed tensor pulls the test coefficients back. -/
theorem sum_pushCoeff_mul [Semiring K] [Fintype Y] (f : X → Y) (T : X → K) (g : Y → K) :
    ∑ y, pushCoeff f T y * g y = ∑ x, T x * g (f x) := by
  simp only [pushCoeff, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

variable {I : Type*} [Fintype I] {A B : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [AddCommMonoid K]

/-- Block direct sum, with a copy of the summand label at every site. -/
def sumCoeff (T : (∀ i, A i) → K) (U : (∀ i, B i) → K) (y : ∀ i, A i ⊕ B i) : K :=
  pushCoeff (fun x i => Sum.inl (x i)) T y + pushCoeff (fun x i => Sum.inr (x i)) U y

/-- The all-left block carries the first tensor. -/
theorem sumCoeff_inl [Nonempty I] (T : (∀ i, A i) → K) (U : (∀ i, B i) → K)
    (x : ∀ i, A i) : sumCoeff T U (fun i => Sum.inl (x i)) = T x := by
  have hl (y : ∀ i, A i) : (fun i => (Sum.inl (y i) : A i ⊕ B i)) =
      (fun i => Sum.inl (x i)) ↔ y = x := by
    simp [funext_iff]
  have hr (y : ∀ i, B i) : (fun i => (Sum.inr (y i) : A i ⊕ B i)) ≠
      (fun i => Sum.inl (x i)) := by
    intro h
    cases congrFun h (Classical.arbitrary I)
  simp [sumCoeff, pushCoeff, hl, hr]

/-- The all-right block carries the second tensor. -/
theorem sumCoeff_inr [Nonempty I] (T : (∀ i, A i) → K) (U : (∀ i, B i) → K)
    (x : ∀ i, B i) : sumCoeff T U (fun i => Sum.inr (x i)) = U x := by
  have hr (y : ∀ i, B i) : (fun i => (Sum.inr (y i) : A i ⊕ B i)) =
      (fun i => Sum.inr (x i)) ↔ y = x := by
    simp [funext_iff]
  have hl (y : ∀ i, A i) : (fun i => (Sum.inl (y i) : A i ⊕ B i)) ≠
      (fun i => Sum.inr (x i)) := by
    intro h
    cases congrFun h (Classical.arbitrary I)
  simp [sumCoeff, pushCoeff, hl, hr]

/-- Every mixed block has zero coefficient. -/
theorem sumCoeff_mixed (T : (∀ i, A i) → K) (U : (∀ i, B i) → K)
    (y : ∀ i, A i ⊕ B i)
    (hl : ∀ x : ∀ i, A i, (fun i => Sum.inl (x i)) ≠ y)
    (hr : ∀ x : ∀ i, B i, (fun i => Sum.inr (x i)) ≠ y) :
    sumCoeff T U y = 0 := by
  simp [sumCoeff, pushCoeff, hl, hr]

end

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI.LinearAlgebra.SpectralBooks.SiteTensor.Ops
section
/-! # Direct sum of finite coefficient tensors -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

universe v u w

variable {I : Type u} {K : Type w} [Fintype I]

/-- The direct sum uses a disjoint union at every site. -/
noncomputable def add [AddCommMonoid K] (X Y : Raw.{v} I K) : Raw.{v} I K :=
  ⟨fun i => X.Leg i ⊕ Y.Leg i, fun _ => inferInstance, sumCoeff X.coeff Y.coeff⟩

/-- Tensoring the local restricting maps restricts a product. -/
theorem mul_restricts [CommSemiring K] {X Y U V : Raw.{v} I K}
    (h : X.Restricts Y) (h' : U.Restricts V) : (X.mul U).Restricts (Y.mul V) :=
  restrict_product h h'

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI.LinearAlgebra.SpectralBooks.SiteTensor.Quotient
section
/-! # Tensor classes ordered by restriction

Mutual restriction identifies precisely those tensors with the same upper and lower
bounds in the local restriction preorder.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v u w

/-- Finite site tensors up to mutual restriction. -/
def TensorClass (I : Type u) (K : Type w) [Fintype I] [CommSemiring K] :=
  Quotient (Raw.setoid.{v} I K)

variable {I : Type u} {K : Type w} [Fintype I] [CommSemiring K]

/-- Pass a coefficient tensor to its class under mutual restriction. -/
def ofRaw (X : Raw.{v} I K) : TensorClass.{v} I K :=
  Quotient.mk _ X

@[simp] theorem ofRaw_eq_iff {X Y : Raw.{v} I K} :
    ofRaw X = ofRaw Y ↔ X.Equivalent Y := Quotient.eq

instance : LE (TensorClass.{v} I K) where
  le := Quotient.lift₂ Raw.Restricts fun _ _ _ _ hX hY => propext
    ⟨fun h => restrict_trans hX.2 (restrict_trans h hY.1),
     fun h => restrict_trans hX.1 (restrict_trans h hY.2)⟩

@[simp] theorem ofRaw_le_iff {X Y : Raw.{v} I K} :
    ofRaw X ≤ ofRaw Y ↔ X.Restricts Y := Iff.rfl

instance : PartialOrder (TensorClass.{v} I K) where
  le_refl X := Quotient.inductionOn X fun x => restrict_refl x.coeff
  le_trans X Y Z := Quotient.inductionOn₃ X Y Z fun _ _ _ => restrict_trans
  le_antisymm X Y := Quotient.inductionOn₂ X Y fun _ _ h g => Quotient.sound ⟨h, g⟩

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI.LinearAlgebra.SpectralBooks.SiteTensor.Sum
section
/-! # Direct sums preserve tensor restrictions -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

open Crossing

variable {I : Type*} [Fintype I] {K : Type*} [CommSemiring K]
variable {A B C D : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, Fintype (C i)] [∀ i, Fintype (D i)]

omit [∀ i, Fintype (C i)] in
/-- Pushing output indices after a restriction sums the rows of each local matrix
over the corresponding fibers. -/
theorem pushCoeff_restriction {X : (∀ i, B i) → K} {T : (∀ i, A i) → K}
    (M : ∀ i, B i → A i → K)
    (hM : ∀ x, X x = ∑ a, T a * ∏ i, M i (x i) (a i))
    (f : ∀ i, B i → C i) (y : ∀ i, C i) :
    pushCoeff (fun x i => f i (x i)) X y =
      ∑ a, T a * ∏ i, ∑ b, if f i b = y i then M i b (a i) else 0 := by
  simp only [Fintype.prod_sum, Finset.mul_sum, Fintype.prod_ite_zero, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  unfold pushCoeff
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hM x, funext_iff]
  split <;> simp [*]

/-- Apply the two given restrictions on their respective diagonal blocks. -/
theorem restrict_sum {X : (∀ i, B i) → K} {Y : (∀ i, D i) → K}
    {T : (∀ i, A i) → K} {U : (∀ i, C i) → K}
    (h : IsRestriction X T) (h' : IsRestriction Y U) :
    IsRestriction (sumCoeff X Y) (sumCoeff T U) := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨N, hN⟩ := h'
  let L (i : I) : B i ⊕ D i → A i ⊕ C i → K
    | .inl b, .inl a => M i b a
    | .inr d, .inr c => N i d c
    | _, _ => 0
  refine ⟨L, fun y => ?_⟩
  simp only [sumCoeff, add_mul, Finset.sum_add_distrib, sum_pushCoeff_mul]
  rw [pushCoeff_restriction M hM, pushCoeff_restriction N hN]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => congrArg (T a * ·) ?_
    refine Finset.prod_congr rfl fun i _ => ?_
    cases y i <;> simp [L]
  · refine Finset.sum_congr rfl fun c _ => congrArg (U c * ·) ?_
    refine Finset.prod_congr rfl fun i _ => ?_
    cases y i <;> simp [L]

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI.LinearAlgebra.SpectralBooks.SiteTensor.AddLaws
section
/-!
# Relabeling laws for direct sums of site tensors
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

variable {I K : Type*} [Fintype I] [AddCommMonoid K]
variable {A B C : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]

private theorem pushCoeff_relabel {X Y Z : Type*} [Fintype X]
    (e : Y ≃ Z) (f : X → Y) (g : X → Z) (h : ∀ x, e (f x) = g x)
    (T : X → K) (y : Y) : pushCoeff f T y = pushCoeff g T (e y) := by
  classical
  unfold pushCoeff
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← h, e.injective.eq_iff]

private theorem pushCoeff_add_apply {X Y : Type*} [Fintype X]
    (f : X → Y) (T U : X → K) (y : Y) :
    pushCoeff f (fun x => T x + U x) y = pushCoeff f T y + pushCoeff f U y :=
  congrFun (pushCoeff_add f T U) y

/-- Interchanging the two summands interchanges their tags at every site. -/
theorem sumCoeff_comm (T : (∀ i, A i) → K) (U : (∀ i, B i) → K)
    (x : ∀ i, A i ⊕ B i) :
    sumCoeff T U x = sumCoeff U T (fun i => Equiv.sumComm _ _ (x i)) := by
  let e := Equiv.piCongrRight fun i => Equiv.sumComm (A i) (B i)
  unfold sumCoeff
  rw [add_comm]
  exact congrArg₂ (· + ·) (pushCoeff_relabel e _ _ (fun _ => rfl) U x)
    (pushCoeff_relabel e _ _ (fun _ => rfl) T x)

/-- Reassociating three direct summands reassociates their tags site by site. -/
theorem sumCoeff_assoc (T : (∀ i, A i) → K) (U : (∀ i, B i) → K) (V : (∀ i, C i) → K)
    (x : ∀ i, (A i ⊕ B i) ⊕ C i) :
    sumCoeff (sumCoeff T U) V x =
      sumCoeff T (sumCoeff U V) (fun i => Equiv.sumAssoc _ _ _ (x i)) := by
  let e := Equiv.piCongrRight fun i => Equiv.sumAssoc (A i) (B i) (C i)
  unfold sumCoeff
  simp_rw [pushCoeff_add_apply, pushCoeff_comp, add_assoc]
  exact congrArg₂ (· + ·) (pushCoeff_relabel e _ _ (fun _ => rfl) T x)
    (congrArg₂ (· + ·) (pushCoeff_relabel e _ _ (fun _ => rfl) U x)
      (pushCoeff_relabel e _ _ (fun _ => rfl) V x))

/-- Adding the tensor with empty local bases on the right preserves coefficients. -/
theorem sumCoeff_zero [∀ i, IsEmpty (B i)] (T : (∀ i, A i) → K) (x : ∀ i, A i ⊕ B i) :
    sumCoeff T (0 : (∀ i, B i) → K) x = T (fun i => Equiv.sumEmpty _ _ (x i)) := by
  let e := Equiv.piCongrRight fun i => Equiv.sumEmpty (A i) (B i)
  unfold sumCoeff
  rw [pushCoeff_relabel e _ (Equiv.refl _) (fun _ => rfl) T, pushCoeff_equiv]
  simp only [pushCoeff, Pi.zero_apply, ite_self, Finset.sum_const_zero, add_zero]
  rfl

/-- Adding the tensor with empty local bases on the left preserves coefficients. -/
theorem zero_sumCoeff [∀ i, IsEmpty (A i)] (U : (∀ i, B i) → K) (x : ∀ i, A i ⊕ B i) :
    sumCoeff (0 : (∀ i, A i) → K) U x = U (fun i => Equiv.emptySum _ _ (x i)) := by
  rw [sumCoeff_comm, sumCoeff_zero]
  rfl

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI.LinearAlgebra.SpectralBooks.SiteTensor.MulLaws
section
/-! # Multiplication laws for finite tensors up to mutual restriction -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

variable {I K : Type*} [Fintype I] [CommSemiring K]

/-- The tensor product is associative after relabeling the paired bases. -/
theorem mul_assoc_equivalent (X Y Z : Raw I K) :
    ((X.mul Y).mul Z).Equivalent (X.mul (Y.mul Z)) := by
  apply reindex_equivalent (fun _ => Equiv.prodAssoc _ _ _)
  intro x
  apply mul_assoc

/-- Swapping the local product factors commutes the tensor product. -/
theorem mul_comm_equivalent (X Y : Raw I K) :
    (X.mul Y).Equivalent (Y.mul X) := by
  apply reindex_equivalent (fun _ => Equiv.prodComm _ _)
  intro x
  apply mul_comm

/-- Dropping the singleton basis index identifies a unit product with its other factor. -/
theorem one_mul_equivalent (X : Raw I K) : ((one I K).mul X).Equivalent X := by
  apply reindex_equivalent (fun _ => Equiv.punitProd _)
  intro x
  apply one_mul

/-- Tensoring with the empty tensor gives an empty basis at each site. -/
theorem zero_mul_equivalent [Nonempty I] (X : Raw I K) :
    ((zero I K).mul X).Equivalent (zero I K) := by
  apply reindex_equivalent (fun _ => Equiv.pemptyProd _)
  intro x
  exact (x (Classical.arbitrary I)).1.elim

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI.LinearAlgebra.SpectralBooks.SiteTensor.Distrib
section
/-! # Tensor product distributes over the direct sum

The relabeling at each site sends a paired index with a left (respectively,
right) tag to a left (respectively, right) tagged pair. All sites must choose
the same tag for a coefficient of the direct sum to contribute.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

variable {I K : Type*} [Fintype I] [Nonempty I] [CommSemiring K]
  {A B C : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]

/-- Left distributivity of the coefficient tensor product over the direct
sum, up to the canonical relabeling at each site. -/
theorem sumCoeff_product_distrib (T : (∀ i, A i) → K) (U : (∀ i, B i) → K)
    (V : (∀ i, C i) → K) (x : ∀ i, A i × (B i ⊕ C i)) :
    T (fun i => (x i).1) * sumCoeff U V (fun i => (x i).2) =
      sumCoeff (fun y : ∀ i, A i × B i => T (fun i => (y i).1) * U (fun i => (y i).2))
        (fun y : ∀ i, A i × C i => T (fun i => (y i).1) * V (fun i => (y i).2))
        (fun i => Equiv.prodSumDistrib _ _ _ (x i)) := by
  classical
  let u (i : I) := (x i).1
  let v (i : I) := (x i).2
  change T u * sumCoeff U V v = sumCoeff _ _ (fun i => Equiv.prodSumDistrib _ _ _ (u i, v i))
  generalize v = w
  by_cases hl : ∃ y : ∀ i, B i, (fun i => Sum.inl (y i)) = w
  · obtain ⟨y, rfl⟩ := hl
    simp only [Equiv.prodSumDistrib_apply_left, sumCoeff_inl]
  by_cases hr : ∃ y : ∀ i, C i, (fun i => Sum.inr (y i)) = w
  · obtain ⟨y, rfl⟩ := hr
    simp only [Equiv.prodSumDistrib_apply_right, sumCoeff_inr]
  have hleft (z : ∀ i, A i × B i) :
      (fun i => Sum.inl (z i)) ≠ (fun i => Equiv.prodSumDistrib _ _ _ (u i, w i)) := by
    intro eq
    refine hl ⟨fun i => (z i).2, funext fun i => ?_⟩
    have h := congrArg (fun t => ((Equiv.prodSumDistrib (A i) (B i) (C i)).symm t).2)
      (congrFun eq i)
    simpa using h
  have hright (z : ∀ i, A i × C i) :
      (fun i => Sum.inr (z i)) ≠ (fun i => Equiv.prodSumDistrib _ _ _ (u i, w i)) := by
    intro eq
    refine hr ⟨fun i => (z i).2, funext fun i => ?_⟩
    have h := congrArg (fun t => ((Equiv.prodSumDistrib (A i) (B i) (C i)).symm t).2)
      (congrFun eq i)
    simpa using h
  rw [sumCoeff_mixed _ _ _ (not_exists.mp hl) (not_exists.mp hr),
    sumCoeff_mixed _ _ _ hleft hright, mul_zero]

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI.LinearAlgebra.SpectralBooks.TensorSemiring
section
/-! # The semiring of tensors up to mutual restriction

The sites, coefficient semiring, and finite coordinate spaces at each site
are arbitrary. Addition is the block direct sum and multiplication is the
tensor product grouped at each site. Both operations preserve local restriction.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v u w

variable {I : Type u} {K : Type w} [Fintype I] [CommSemiring K]

noncomputable section

instance : Add (TensorClass.{v} I K) where
  add := Quotient.map₂ Raw.add fun _ _ h _ _ g =>
    ⟨restrict_sum h.1 g.1, restrict_sum h.2 g.2⟩

instance : Mul (TensorClass.{v} I K) where
  mul := Quotient.map₂ Raw.mul fun _ _ h _ _ g =>
    ⟨Raw.mul_restricts h.1 g.1, Raw.mul_restricts h.2 g.2⟩

instance : Zero (TensorClass.{v} I K) := ⟨ofRaw (Raw.zero I K)⟩
instance : One (TensorClass.{v} I K) := ⟨ofRaw (Raw.one I K)⟩

@[simp] theorem ofRaw_add (X Y : Raw.{v} I K) : ofRaw (X.add Y) = ofRaw X + ofRaw Y := rfl

@[simp] theorem ofRaw_mul (X Y : Raw.{v} I K) : ofRaw (X.mul Y) = ofRaw X * ofRaw Y := rfl

@[simp] theorem ofRaw_zero : ofRaw (Raw.zero.{v} I K) = 0 := rfl

@[simp] theorem ofRaw_one : ofRaw (Raw.one.{v} I K) = 1 := rfl

private theorem class_add_comm (X Y : TensorClass.{v} I K) : X + Y = Y + X :=
  Quotient.inductionOn₂ X Y fun x y => Quotient.sound <|
    Raw.reindex_equivalent (fun _ => Equiv.sumComm _ _) (sumCoeff_comm x.coeff y.coeff)

private theorem class_zero_add (X : TensorClass.{v} I K) : 0 + X = X := by
  let (i : I) : IsEmpty ((Raw.zero.{v} I K).Leg i) := inferInstanceAs (IsEmpty PEmpty)
  exact
  Quotient.inductionOn X fun x => Quotient.sound <|
    Raw.reindex_equivalent (fun _ => Equiv.emptySum _ _) (zero_sumCoeff x.coeff)

private theorem class_mul_comm (X Y : TensorClass.{v} I K) : X * Y = Y * X :=
  Quotient.inductionOn₂ X Y fun x y => Quotient.sound (x.mul_comm_equivalent y)

private theorem class_one_mul (X : TensorClass.{v} I K) : 1 * X = X :=
  Quotient.inductionOn X fun x => Quotient.sound (x.one_mul_equivalent)

variable [Nonempty I]

private theorem class_zero_mul (X : TensorClass.{v} I K) : 0 * X = 0 :=
  Quotient.inductionOn X fun x => Quotient.sound (x.zero_mul_equivalent)

private theorem class_left_distrib (X Y Z : TensorClass.{v} I K) :
    X * (Y + Z) = X * Y + X * Z :=
  Quotient.inductionOn₃ X Y Z fun x y z => Quotient.sound <|
    Raw.reindex_equivalent (fun _ => Equiv.prodSumDistrib _ _ _)
      (sumCoeff_product_distrib x.coeff y.coeff z.coeff)

/-- The restriction classes form the tensor semiring of the manuscript. -/
instance : CommSemiring (TensorClass.{v} I K) where
  add_assoc X Y Z := Quotient.inductionOn₃ X Y Z fun x y z => Quotient.sound <|
    Raw.reindex_equivalent (fun _ => Equiv.sumAssoc _ _ _) (sumCoeff_assoc x.coeff y.coeff z.coeff)
  add_comm := class_add_comm
  zero_add := class_zero_add
  add_zero X := (class_add_comm X 0).trans (class_zero_add X)
  nsmul := nsmulRec
  mul_assoc X Y Z := Quotient.inductionOn₃ X Y Z fun x y z =>
    Quotient.sound (x.mul_assoc_equivalent y z)
  mul_comm := class_mul_comm
  one_mul := class_one_mul
  mul_one X := (class_mul_comm X 1).trans (class_one_mul X)
  zero_mul := class_zero_mul
  mul_zero X := (class_mul_comm X 0).trans (class_zero_mul X)
  left_distrib := class_left_distrib
  right_distrib X Y Z := by rw [class_mul_comm, class_left_distrib, class_mul_comm Z X, class_mul_comm Z Y]

omit [Nonempty I] in
/-- Both arguments of block direct sum are monotone under restriction. -/
theorem add_mono {X Y U V : TensorClass.{v} I K} (h : X ≤ Y) (g : U ≤ V) :
    X + U ≤ Y + V := by
  induction X using Quotient.inductionOn
  induction Y using Quotient.inductionOn
  induction U using Quotient.inductionOn
  induction V using Quotient.inductionOn
  exact restrict_sum h g

omit [Nonempty I] in
/-- Both arguments of tensor product are monotone under restriction. -/
theorem mul_mono {X Y U V : TensorClass.{v} I K} (h : X ≤ Y) (g : U ≤ V) :
    X * U ≤ Y * V := by
  induction X using Quotient.inductionOn
  induction Y using Quotient.inductionOn
  induction U using Quotient.inductionOn
  induction V using Quotient.inductionOn
  exact Raw.mul_restricts h g

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI.LinearAlgebra.SpectralBooks.SiteTensor.Nonzero
section
/-! # Nonzero tensors up to restriction -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v u w

variable {I : Type u} [Fintype I] {K : Type w}

section Semiring

variable [CommSemiring K]

/-- The zero tensor is a restriction of every tensor. -/
theorem zero_le_tensor [Nonempty I] (X : TensorClass.{v} I K) : 0 ≤ X := by
  induction X using Quotient.inductionOn with
  | h x =>
    change (Raw.zero I K).Restricts x
    refine ⟨fun _ _ _ => 0, fun y => ?_⟩
    exact (y (Classical.arbitrary I)).elim

/-- A tensor represents zero precisely when every coefficient vanishes. -/
theorem ofRaw_eq_zero_iff (X : Raw.{v} I K) : ofRaw X = 0 ↔ X.coeff = 0 := by
  change ofRaw X = ofRaw (Raw.zero I K) ↔ _
  rw [ofRaw_eq_iff]
  constructor
  · rintro ⟨⟨M, hM⟩, _⟩
    funext x
    simpa [Raw.zero] using hM x
  · intro h
    constructor
    · refine ⟨fun _ _ _ => 0, fun x => ?_⟩
      simp [Raw.zero, h]
    · refine ⟨fun _ _ _ => 0, fun y => ?_⟩
      simp [Raw.zero, h]

instance [Nonempty I] [Nontrivial K] : Nontrivial (TensorClass.{v} I K) := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have h' := (ofRaw_eq_zero_iff (Raw.one.{v} I K)).mp h
  exact one_ne_zero (congrFun h' (fun _ => PUnit.unit))

instance [Nonempty I] [NoZeroDivisors K] : NoZeroDivisors (TensorClass.{v} I K) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} := by
    induction a using Quotient.inductionOn with | h X =>
    induction b using Quotient.inductionOn with | h Y =>
    change ofRaw (X.mul Y) = 0 → ofRaw X = 0 ∨ ofRaw Y = 0
    simp only [ofRaw_eq_zero_iff]
    intro h
    by_cases hX : X.coeff = 0
    · exact Or.inl hX
    · apply Or.inr
      obtain ⟨x, hx⟩ : ∃ x, X.coeff x ≠ 0 := by
        by_contra! h0
        exact hX (funext h0)
      funext y
      exact (mul_eq_zero.mp (congrFun h (fun i => (x i, y i)))).resolve_left hx

end Semiring

/-- A nonzero class dominates the unit, by contracting onto a nonzero coefficient. -/
theorem one_le_of_ne_zero [Nonempty I] [Field K] {X : TensorClass.{v} I K}
    (h : X ≠ 0) : 1 ≤ X := by
  induction X using Quotient.inductionOn with
  | h x =>
    exact x.one_restricts_of_nonzero (fun h0 => h ((ofRaw_eq_zero_iff x).mpr h0))

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI.LinearAlgebra.SpectralBooks.SiteTensor.DiagonalRaw
section
/-! # Diagonal tensors and their direct sums -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor.Raw

universe v
variable (I K : Type*) [Fintype I] [CommSemiring K]

/-- The common-label diagonal only depends on the label type up to equivalence. -/
theorem diagonal_equiv {α β : Type v} [Fintype α] [Fintype β] (e : α ≃ β) :
    (diagonal I K α).Equivalent (diagonal I K β) := by
  classical
  apply reindex_equivalent (fun _ => e)
  intro (x : I → α)
  simp only [diagonal]
  refine Fintype.sum_equiv e _ _ fun a => ?_
  have h : (fun i => e (x i)) = (fun _ => e a) ↔ x = (fun _ => a) := by
    simp [funext_iff]
  congr! 1
  exact h.symm

/-- The empty diagonal is the zero tensor. -/
theorem diagonal_empty_equivalent :
    (diagonal I K PEmpty.{v + 1}).Equivalent (zero I K) := by
  classical
  apply reindex_equivalent (fun _ => Equiv.refl _)
  intro x
  simp [diagonal]

/-- The one-label diagonal is the scalar unit. -/
theorem diagonal_unit_equivalent :
    (diagonal I K PUnit.{v + 1}).Equivalent (one I K) := by
  classical
  apply reindex_equivalent (X := diagonal I K _) (Y := one I K) (fun _ => Equiv.refl _)
  intro (x : I → PUnit.{v + 1})
  simp [diagonal, one, Subsingleton.elim x (fun _ => PUnit.unit)]

private theorem push_constant_labels (α : Type v) [Fintype α] {Y : Type*}
    (f : (I → α) → Y) (y : Y) :
    pushCoeff f (diagonal I K α).coeff y =
      ∑ a : α, if f (fun _ => a) = y then 1 else 0 := by
  classical
  let c (a : α) : I → α := fun _ => a
  have hc : (diagonal I K α).coeff = pushCoeff c (fun _ => 1) := by
    funext x
    apply Finset.sum_congr rfl
    intro a _
    change (if x = c a then (1 : K) else 0) = (if c a = x then 1 else 0)
    congr! 1
    exact eq_comm
  rw [hc, pushCoeff_comp]
  rfl

/-- A direct sum of diagonals has all the labels of the disjoint union. -/
theorem diagonal_sum_equivalent (α β : Type v) [Fintype α] [Fintype β] :
    ((diagonal I K α).add (diagonal I K β)).Equivalent (diagonal I K (α ⊕ β)) := by
  classical
  apply reindex_equivalent (X := (diagonal I K α).add (diagonal I K β))
    (Y := diagonal I K (α ⊕ β)) (fun _ => Equiv.refl _)
  intro (x : I → α ⊕ β)
  let f (y : I → α) (i : I) : α ⊕ β := Sum.inl (y i)
  let g (y : I → β) (i : I) : α ⊕ β := Sum.inr (y i)
  change pushCoeff f (diagonal I K α).coeff x +
    pushCoeff g (diagonal I K β).coeff x = (diagonal I K (α ⊕ β)).coeff x
  rw [push_constant_labels I K α, push_constant_labels I K β]
  simp only [diagonal, Fintype.sum_sum_type]
  apply congrArg₂ (· + ·) <;> apply Finset.sum_congr rfl <;> intro a _ <;>
    congr! 1 <;> exact eq_comm

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI.LinearAlgebra.SpectralBooks.SiteTensor.Diagonal
section
/-! # Natural numbers in the tensor semiring -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v
variable (I K : Type*) [Fintype I] [Nonempty I] [CommSemiring K]

/-- A natural number in the tensor semiring is the class of the common-label
diagonal of that size. -/
@[simp] theorem ofRaw_diagonal_eq_natCast (α : Type v) [Fintype α] :
    ofRaw (Raw.diagonal I K α) = (Fintype.card α : TensorClass.{v} I K) := by
  classical
  refine Fintype.induction_empty_option (P := fun β _ =>
    ofRaw (Raw.diagonal I K β) = (Fintype.card β : TensorClass.{v} I K)) ?_ ?_ ?_ α
  · intro β γ _ e ih
    let := Fintype.ofEquiv γ e.symm
    rw [← Fintype.card_congr e, ← ih]
    exact ofRaw_eq_iff.mpr (Raw.diagonal_equiv I K e.symm)
  · rw [Fintype.card_pempty, Nat.cast_zero, ← ofRaw_zero]
    exact ofRaw_eq_iff.mpr (Raw.diagonal_empty_equivalent I K)
  · intro β _ ih
    rw [Fintype.card_option, Nat.cast_add, Nat.cast_one, ← ih, ← ofRaw_one]
    have h := Raw.diagonal_equiv I K (Equiv.optionEquivSumPUnit.{v} β)
    rw [ofRaw_eq_iff.mpr h, ← ofRaw_eq_iff.mpr (Raw.diagonal_sum_equivalent I K β PUnit.{v + 1}),
      ofRaw_add, ofRaw_eq_iff.mpr (Raw.diagonal_unit_equivalent I K)]

@[simp] theorem ofRaw_diagonal_fin_eq_natCast (n : ℕ) :
    ofRaw (Raw.diagonal I K (Fin n)) = (n : TensorClass.{0} I K) := by
  simpa only [Fintype.card_fin] using ofRaw_diagonal_eq_natCast I K (Fin n)

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI.LinearAlgebra.SpectralBooks.ConcreteSpectrum
section
/-! # The compact spectrum of actual finite-party tensors -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped NNReal

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

/-- The full diagonal indexed by the coefficient positions bounds the tensor class. -/
theorem exists_le_natCast (X : TensorClass.{v} I K) : ∃ n : ℕ, X ≤ n := by
  classical
  induction X using Quotient.inductionOn with
  | _ T =>
    refine ⟨Fintype.card (∀ i, T.Leg i), ?_⟩
    change ofRaw T ≤ (Fintype.card (∀ i, T.Leg i) : TensorClass.{v} I K)
    simpa only [ofRaw_diagonal_eq_natCast, Fintype.card_ulift, Fintype.card_fin] using
        (ofRaw_le_iff.mpr (T.restricts_diagonal I))

/-- The compactness assertion of the spectral comparison proposition with
the genuine tensor semiring and local restriction order. -/
theorem isCompact_spectrum :
    IsCompact (normalizedSpectrum (S := TensorClass.{v} I K) (· ≤ ·)) :=
  isCompact_normalizedSpectrum _ exists_le_natCast

theorem ofRaw_one_le_of_nonzero (X : Raw.{v} I K) (h : X.coeff ≠ 0) :
    1 ≤ ofRaw X :=
  X.one_restricts_of_nonzero h

/-- Every normalized spectral point evaluates a nonzero tensor positively. -/
theorem spectral_value_pos
    (φ : normalizedSpectrum (S := TensorClass.{v} I K) (· ≤ ·))
    {X : TensorClass.{v} I K} (h : X ≠ 0) : 0 < φ.val X := by
  have hu := φ.property.2.2.2.2 1 X (one_le_of_ne_zero h)
  rw [φ.property.2.1] at hu
  exact zero_lt_one.trans_le hu

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

-- OAI.LinearAlgebra.SpectralBooks.MaskDiagonal
section
/-! # Common-label diagonals in a fixed space of sites

On the support a local basis index is a label. Off the support the local
space has one basis index. The type of functions from the membership
proposition implements both cases in one coordinate format.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

open scoped Classical

variable {I : Type*} [Fintype I]

abbrev MaskLeg (S : Finset I) (α : Type) (i : I) := i ∈ S → α

/-- A partial diagonal in the ambient site set `I`. -/
noncomputable def Raw.maskDiagonal (K : Type*) [Field K] (S : Finset I) (α : Type) [Fintype α] :
    Raw.{0} I K :=
  ⟨MaskLeg S α, fun _ ↦ Fintype.ofFinite _, Crossing.basisTensor (fun (a : α) i (_ : i ∈ S) ↦ a)⟩

/-- Pairing independent terms in two basis presentations is multiplication
in the tensor semiring, up to the indicated local changes of coordinates. -/
theorem basisTensor_paired_eq_mul {K : Type*} [Field K]
    {A B C : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]
    {J L : Type} [Fintype J] [Fintype L] (a : J → ∀ i, A i) (b : L → ∀ i, B i)
    (c : J × L → ∀ i, C i) (e : ∀ i, C i ≃ A i × B i)
    (h : ∀ s t i, e i (c (s,t) i) = (a s i, b t i)) :
    ofRaw (I := I) (K := K) ⟨C, inferInstance, Crossing.basisTensor c⟩ =
      ofRaw (I := I) (K := K) ⟨A, inferInstance, Crossing.basisTensor a⟩ *
        ofRaw (I := I) (K := K) ⟨B, inferInstance, Crossing.basisTensor b⟩ := by
  classical
  rw [← ofRaw_mul]
  apply ofRaw_eq_iff.mpr
  apply Raw.reindex_equivalent e
  intro x
  change Crossing.basisTensor c x = Crossing.basisTensor a (fun i ↦ (e i (x i)).1) *
    Crossing.basisTensor b (fun i ↦ (e i (x i)).2)
  simp only [Crossing.basisTensor, Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  have heq : x = c (s, t) ↔ ((fun i ↦ (e i (x i)).1) = a s ∧
      (fun i ↦ (e i (x i)).2) = b t) := by
    constructor
    · rintro rfl
      exact ⟨funext fun i ↦ congrArg Prod.fst (h s t i), funext fun i ↦ congrArg Prod.snd (h s t i)⟩
    · rintro ⟨ha,hb⟩
      funext i
      exact (e i).injective ((Prod.ext (congrFun ha i) (congrFun hb i)).trans (h s t i).symm)
  by_cases ha : (fun i ↦ (e i (x i)).1) = a s <;> simp [heq, ha]

/-- A basis presentation with two independent labels factors into the partial
diagonals on the supports where the labels are read. -/
theorem basisTensor_eq_maskDiagonal_mul {K : Type*} [Field K]
    {C : I → Type} [∀ i, Fintype (C i)] {J L : Type} [Fintype J] [Fintype L]
    (S T : Finset I) (c : J × L → ∀ i, C i)
    (e : ∀ i, C i ≃ MaskLeg S J i × MaskLeg T L i)
    (h : ∀ s t i, e i (c (s,t) i) = (fun _ ↦ s, fun _ ↦ t)) :
    ofRaw (I := I) (K := K) ⟨C, inferInstance, Crossing.basisTensor c⟩ =
      ofRaw (Raw.maskDiagonal K S J) * ofRaw (Raw.maskDiagonal K T L) := by
  let (i : I) : Fintype (MaskLeg S J i) := (Raw.maskDiagonal K S J).finiteLeg i
  let (i : I) : Fintype (MaskLeg T L i) := (Raw.maskDiagonal K T L).finiteLeg i
  exact basisTensor_paired_eq_mul (K := K) (A := MaskLeg S J) (B := MaskLeg T L)
    (fun a _ _ ↦ a) (fun b _ _ ↦ b) c e h

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI.LinearAlgebra.SpectralBooks.PolynomialOverhead
section
/-! # Removing polynomial overheads from tensor-power inequalities -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter
open scoped Topology NNReal

/-- A fixed polynomial overhead in a comparison of all positive powers
disappears at the level of exponential growth rates. -/
theorem le_of_pow_le_polynomial_mul_pow {x y : ℝ} (hy : 0 ≤ y) (L : ℕ)
    (h : ∀ m : ℕ, 1 ≤ m → x ^ m ≤ ((m : ℝ) + 1) ^ L * y ^ m) : x ≤ y := by
  by_contra! hxy
  have hx := hy.trans_lt hxy
  have hr := tendsto_pow_const_mul_const_pow_of_lt_one L (div_nonneg hy hx.le)
    ((div_lt_one hx).2 hxy)
  have hlim : Tendsto (fun m : ℕ => (2 : ℝ) ^ L * ((m : ℝ) ^ L * (y / x) ^ m))
      atTop (𝓝 0) := by simpa using hr.const_mul ((2 : ℝ) ^ L)
  have hone : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim (by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hp : ((m : ℝ) + 1) ^ L ≤ (2 * (m : ℝ)) ^ L :=
      pow_le_pow_left₀ (by positivity) (by linarith) L
    rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ (pow_pos hx _), one_mul,
      ← mul_assoc, ← mul_pow]
    exact (h m hm).trans (mul_le_mul_of_nonneg_right hp (pow_nonneg hy _)))
  norm_num at hone

/-- The growth-rate comparison in nonnegative reals. -/
theorem nnreal_le_of_pow_le_polynomial_mul_pow {x y : ℝ≥0} (L : ℕ)
    (h : ∀ m : ℕ, 1 ≤ m → x ^ m ≤ ((m : ℝ≥0) + 1) ^ L * y ^ m) : x ≤ y := by
  apply NNReal.coe_le_coe.mp
  apply le_of_pow_le_polynomial_mul_pow y.2 L
  intro m hm
  exact_mod_cast h m hm

/-- A uniformly bounded error between all natural multiples forces equality. -/
theorem eq_of_nat_mul_close {a b C : ℝ}
    (h : ∀ m : ℕ, |(m : ℝ) * (a - b)| ≤ C) : a = b := by
  by_contra hab
  obtain ⟨m, hm⟩ := exists_lt_nsmul (abs_pos.mpr (sub_ne_zero.mpr hab)) C
  rw [nsmul_eq_mul] at hm
  have hbound := h m
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)] at hbound
  exact hm.not_ge hbound

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI.LinearAlgebra.SpectralBooks.DimensionLaw
section
/-! # Logarithmic dependence on wire dimension

Restricting a wire to fewer labels is monotone, and tensoring wires multiplies
the number of labels. Comparing powers with consecutive powers of two then
determines every positive-dimensional value from the binary wire.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Every nondecreasing wire price that adds on products of positive dimensions
equals its binary price times the logarithm of the dimension. -/
theorem dimension_price_eq_logb {p : ℕ → ℝ} (hmono : ∀ i j, 0 < i → i ≤ j → p i ≤ p j)
    (hone : p 1 = 0) (hmul : ∀ i j, 0 < i → 0 < j → p (i * j) = p i + p j)
    {q : ℕ} (hq : 0 < q) : p q = p 2 * Real.logb 2 q := by
  have hp (i : ℕ) (hi : 0 < i) (n : ℕ) : p (i ^ n) = n * p i := by
    induction n with
    | zero => simp [hone]
    | succ n ih => rw [pow_succ, hmul _ _ (pow_pos hi _) hi, ih, Nat.cast_succ, add_mul, one_mul]
  have hp2 : 0 ≤ p 2 := by simpa [hone] using hmono 1 2 (by decide) (by decide)
  have happrox (k : ℕ) : k * p q ≤ k * (p 2 * Real.logb 2 q) + p 2 ∧
      k * (p 2 * Real.logb 2 q) ≤ k * p q + p 2 := by
    let b := Nat.log 2 (q ^ k)
    have hlo : 2 ^ b ≤ q ^ k := Nat.pow_log_le_self _ (pow_pos hq _).ne'
    have hhi : q ^ k ≤ 2 ^ (b + 1) := (Nat.lt_pow_succ_log_self (by decide) _).le
    have hplo := hmono _ _ (pow_pos (by decide : 0 < 2) _) hlo
    have hphi := hmono _ _ (pow_pos hq _) hhi
    rw [hp _ (by decide) _, hp _ hq _] at hplo
    rw [hp _ hq _, hp _ (by decide) _, Nat.cast_add_one] at hphi
    have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : 0 < (2 : ℝ) ^ b) (by exact_mod_cast hlo : (2 : ℝ)^b ≤ (q : ℝ)^k)
    have hu := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : 0 < (q : ℝ)^k) (by exact_mod_cast hhi : (q : ℝ)^k ≤ (2 : ℝ)^(b+1))
    simp only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
      Nat.cast_add_one, mul_one] at hl hu
    constructor <;> nlinarith only [hphi, hplo, mul_le_mul_of_nonneg_left hl hp2,
      mul_le_mul_of_nonneg_left hu hp2]
  apply eq_of_nat_mul_close (C := p 2)
  intro k
  rw [abs_le, mul_sub]
  obtain ⟨hu, hl⟩ := happrox k
  constructor <;> linarith

/-- Its multiplicative form applies to the normalized spectral value of a wire,
or of square matrix multiplication as a function of its order. -/
theorem dimension_value_eq_rpow {v : ℕ → ℝ} (hmono : Monotone v) (hone : v 1 = 1)
    (hmul : ∀ m n, v (m * n) = v m * v n) {q : ℕ} (hq : 0 < q) :
    v q = (q : ℝ) ^ (Real.logb 2 (v 2)) := by
  have hpos (n : ℕ) (hn : 0 < n) : 0 < v n := by
    have h := hmono (show 1 ≤ n from hn)
    linarith
  have h := dimension_price_eq_logb (p := fun n => Real.logb 2 (v n))
    (fun i j hi hij => Real.logb_le_logb_of_le (by norm_num) (hpos i hi) (hmono hij))
    (by simp [hone]) (fun i j hi hj => by rw [hmul, Real.logb_mul (hpos _ hi).ne' (hpos _ hj).ne']) hq
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hr := Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) (hpos q hq)
  have hR := Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
    (Real.rpow_pos_of_pos hq' (Real.logb 2 (v 2)))
  rw [Real.logb_rpow_eq_mul_logb_of_pos hq', ← h] at hR
  exact hr.symm.trans hR

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI.LinearAlgebra.SpectralBooks.NatSpectralExponent
section
/-! # Natural diagonal evaluations

Monotonicity on positive integer diagonals and multiplicativity force their
evaluation to be a single power, determined by the binary diagonal.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Real
open scoped NNReal

variable {A : Type*} [Semiring A] (v : A →* ℝ≥0)
  (hmono : ∀ {a b : ℕ}, 0 < a → a ≤ b → v (a : A) ≤ v (b : A))

include hmono in
theorem spectral_natCast_one_le (n : ℕ) (hn : 0 < n) : 1 ≤ v (n : A) := by
  simpa using hmono (a := 1) (b := n) (by decide) hn

include hmono in
/-- Positive integer diagonals have a nonnegative logarithmic price. -/
theorem spectral_natCast_logb_nonneg (n : ℕ) (hn : 0 < n) : 0 ≤ logb 2 (v (n : A)) :=
  logb_nonneg (by norm_num) (by exact_mod_cast spectral_natCast_one_le v hmono n hn)

include hmono in
private theorem spectral_natCast_logb_mono {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    logb 2 (v (a : A)) ≤ logb 2 (v (b : A)) :=
  logb_le_logb_of_le (by norm_num)
    (by exact_mod_cast zero_lt_one.trans_le (spectral_natCast_one_le v hmono a ha))
    (by exact_mod_cast hmono ha hab)

include hmono in
/-- The logarithmic price of the `n`-diagonal is the binary price times
`log₂ n`. -/
theorem spectral_natCast_logb (n : ℕ) (hn : 0 < n) :
    logb 2 (v (n : A)) = logb 2 (v (2 : A)) * logb 2 n := by
  refine dimension_price_eq_logb (p := fun i => logb 2 (v (i : A)))
    (fun _ _ => spectral_natCast_logb_mono v hmono) (by simp) ?_ hn
  intro i j hi hj
  have hpos {k : ℕ} (hk : 0 < k) : (v (k : A) : ℝ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans_le (spectral_natCast_one_le v hmono k hk)).ne'
  rw [Nat.cast_mul, map_mul, NNReal.coe_mul, logb_mul (hpos hi) (hpos hj)]

include hmono in
/-- The diagonal exponent is `log₂(v 2)` over every semiring carrying a
monotone multiplicative evaluation on positive integer diagonals. -/
theorem spectral_natCast_eq_rpow (n : ℕ) (hn : 0 < n) :
    v (n : A) = (n : ℝ≥0) ^ logb 2 (v (2 : A)) := by
  apply NNReal.eq
  rw [NNReal.coe_rpow, NNReal.coe_natCast]
  have hv : 0 < (v (n : A) : ℝ) := by
    exact_mod_cast zero_lt_one.trans_le (spectral_natCast_one_le v hmono n hn)
  apply (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2)).injOn
      (show 0 < (v (n : A) : ℝ) from hv) (Real.rpow_pos_of_pos (by exact_mod_cast hn : 0 < (n : ℝ)) _)
  rw [Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]
  exact spectral_natCast_logb v hmono n hn

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI.LinearAlgebra.SpectralBooks.Doubling
section
/-!
# Selecting a single spectral price

This is the compactness and separation argument in the proof of the doubling
theorem. Nonzero tensors modulo mutual restriction form a commutative monoid
under tensor product. We use additive notation for that monoid, so `n • t`
means a tensor power and a log spectral evaluation is an additive map.

The submonoid `G` is generated by the private tensors and the binary diagonal
on their union. The finite comparison hypothesis applies only to targets of
the form `Δ + x` with `x ∈ G`. Thus the separating construction keeps a
positive power of the diagonal in every target.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Finset Set

/-- Clear denominators in a strict comparison of two nonnegative ratios. -/
private theorem exists_integral_cut {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hd : 0 < d) (hab : a / b < c / d) :
    ∃ m n : ℕ, (n : ℝ) * a < m * b ∧ (m : ℝ) * d < n * c := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hab)
  let n := k + 1
  have hn : (0 : ℝ) < n := by dsimp [n]; positivity
  have hgap : 1 < (c / d - a / b) * n := by
    apply (div_lt_iff₀ hn).mp
    simpa [n] using hk
  let m := ⌊a / b * n⌋₊ + 1
  have hm₁ : a / b * n < m := by simpa [m] using Nat.lt_floor_add_one (a / b * n)
  have hm₂ : (m : ℝ) < c / d * n := by
    have hfloor := Nat.floor_le (mul_nonneg (div_nonneg ha hb.le) hn.le : 0 ≤ a / b * n)
    dsimp [m]
    push_cast
    linarith only [hfloor, hgap]
  refine ⟨m, n, ?_, ?_⟩
  · calc
      (n : ℝ) * a = (a / b * n) * b := by field_simp
      _ < m * b := mul_lt_mul_of_pos_right hm₁ hb
  · calc
      (m : ℝ) * d < (c / d * n) * d := mul_lt_mul_of_pos_right hm₂ hd
      _ = n * c := by field_simp

variable {T : Type*} [AddCommMonoid T]

/-- At a single normalized point, failure of every rescaling yields two actual
tensor products in opposite strict order. The more expensive product for
`h` belongs to the submonoid generated by the equality requirements. -/
private theorem local_price_separator
    (F h : T →+ ℝ) (G : AddSubmonoid T) {u : T} (hu : u ∈ G)
    (hU : 0 < h u) (hF : ∀ t, 0 ≤ F t) (hh : ∀ t, 0 ≤ h t)
    (hfull : ∃ t, 0 < F t)
    (hfail : ¬ ∃ c : ℝ, 0 < c ∧ (∀ t, c * F t ≤ h t) ∧
      ∀ t ∈ G, c * F t = h t) :
    ∃ x ∈ G, ∃ y : T, F x < F y ∧ h y < h x := by
  by_cases hzero : F u = 0
  · obtain ⟨y, hpos⟩ := hfull
    obtain ⟨n, hn⟩ := exists_nat_gt (h y / h u)
    refine ⟨n • u, G.nsmul_mem hu n, y, ?_, ?_⟩
    · simpa [hzero] using hpos
    · simpa [nsmul_eq_mul] using (div_lt_iff₀ hU).mp hn
  have hFu : 0 < F u := lt_of_le_of_ne (hF u) (Ne.symm hzero)
  by_cases hover : ∃ t, h t / h u < F t / F u
  · obtain ⟨t, ht⟩ := hover
    obtain ⟨m, n, h₁, h₂⟩ := exists_integral_cut (hh t) hU hFu ht
    refine ⟨m • u, G.nsmul_mem hu m, n • t, ?_, ?_⟩
    · simpa [nsmul_eq_mul] using h₂
    · simpa [nsmul_eq_mul] using h₁
  by_cases hunder : ∃ t ∈ G, F t / F u < h t / h u
  · obtain ⟨t, htG, ht⟩ := hunder
    obtain ⟨m, n, h₁, h₂⟩ := exists_integral_cut (hF t) hFu hU ht
    refine ⟨n • t, G.nsmul_mem htG n, m • u, ?_, ?_⟩
    · simpa [nsmul_eq_mul] using h₁
    · simpa [nsmul_eq_mul] using h₂
  push Not at hover hunder
  exfalso
  apply hfail
  refine ⟨h u / F u, div_pos hU hFu, ?_, ?_⟩
  · intro t
    have hle := (div_le_div_iff₀ hFu hU).mp (hover t)
    rw [div_mul_eq_mul_div, div_le_iff₀ hFu]
    linarith
  · intro t ht
    have heq := (div_eq_div_iff hFu.ne' hU.ne').mp
      (le_antisymm (hover t) (hunder t ht))
    rw [div_mul_eq_mul_div, div_eq_iff hFu.ne']
    linarith

/-- Given finite strict spectral comparison for stretched targets, a single
rescaled point is bounded above by `h` everywhere and attains `h` on `G`.

Take `G` to be the submonoid generated by the private tensors and `Δ`.
In the doubling theorem `h = λ a + b + c` and `u` is the binary diagonal
on the first private set. The estimate turning an ordinary sum into the
finite comparison hypothesis is a separate input to this theorem. -/
theorem select_spectral_price_of_finite_comparison
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    (F : S → T →+ ℝ) (h : T →+ ℝ) (G : AddSubmonoid T) (Δ u : T)
    (hcont : ∀ t, Continuous (fun s => F s t)) (hF : ∀ s t, 0 ≤ F s t)
    (hh : ∀ t, 0 ≤ h t) (hu : u ∈ G) (hU : 0 < h u)
    (hfull : ∀ s, ∃ t, 0 < F s t)
    (hcompare : ∀ (x : T), x ∈ G → ∀ (j : ℕ) (y : Fin j → T),
      (∀ s, ∃ i, F s (Δ + x) < F s (y i)) → ∃ i, h (Δ + x) ≤ h (y i)) :
    ∃ (s : S) (c : ℝ), 0 < c ∧ (∀ t, c * F s t ≤ h t) ∧
      ∀ t ∈ G, c * F s t = h t := by
  classical
  by_contra hnone
  have hlocal (s : S) := local_price_separator (F s) h G hu hU (hF s) hh (hfull s)
    (fun he => hnone ⟨s, he⟩)
  choose x hx y hxy hyx using hlocal
  let U (s : S) := {q : S | F q (x s) < F q (y s)}
  have hcover : (univ : Set S) ⊆ ⋃ s, U s := fun q _ => mem_iUnion.mpr ⟨q, hxy q⟩
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover U
    (fun s => isOpen_lt (hcont _) (hcont _)) hcover
  let E := Fintype.equivFin ↥J
  let X := ∑ s ∈ J, x s
  let Y (s : S) := Δ + (∑ q ∈ J.erase s, x q) + y s
  have hX : X ∈ G := G.sum_mem fun s _ => hx s
  have hrewrite (s : ↥J) : X = (∑ q ∈ J.erase s.val, x q) + x s :=
    (Finset.sum_erase_add J x s.property).symm
  have hdominates (q : S) : ∃ i, F q (Δ + X) < F q (Y ((E.symm i).val)) := by
    obtain ⟨s, hs⟩ := mem_iUnion.mp (hJ (mem_univ q))
    obtain ⟨hsJ, hqs⟩ := mem_iUnion.mp hs
    let i : ↥J := ⟨s, hsJ⟩
    refine ⟨E i, ?_⟩
    rw [Equiv.symm_apply_apply, hrewrite i]
    simpa [Y, i, add_assoc] using
      add_lt_add_left (show F q (x s) < F q (y s) from hqs)
        (F q Δ + F q (∑ a ∈ J.erase s, x a))
  obtain ⟨i, hi⟩ := hcompare X hX _ (fun i => Y (E.symm i).val) hdominates
  rw [hrewrite (E.symm i)] at hi
  exact (not_le.mpr (hyx (E.symm i).val)) (by simpa only [Y, map_add, ← add_assoc, add_le_add_iff_left] using hi)

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI.LinearAlgebra.SpectralBooks.StrictComparison
section
/-!
# Selecting a summand by amplified strict comparison

In this file addition in `T` denotes tensor product of nonzero tensors, so a
logarithmic price is an additive homomorphism. Ordinary sums and restrictions
remain separate relations. We use the consequence of strict comparison obtained
by expanding a restriction of `K` direct copies of a tensor power and dropping
the zero images. The constant `K` may vary with the initial power `k`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators

variable {T : Type*} [AddCommMonoid T]

/-- The expanded conclusion of strict spectral comparison for a finite direct sum.
Every nonzero summand in the target is the image of a word of length `n` in the
sources. Its price will be bounded using restriction monotonicity. -/
def ExpandedStrictComparison (spectrum : Set (T →+ ℝ))
    (restricts : T → T → Prop) (ordinarySum : T → (L : ℕ) → (Fin L → T) → Prop) : Prop :=
  ∀ {J : ℕ} (X : T) (Y : Fin J → T), 0 < J →
    (∀ f ∈ spectrum, ∃ i, f X < f (Y i)) →
    ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, 0 < n →
      ∃ L : ℕ, 0 < L ∧ L ≤ K * J ^ n ∧ ∃ Z : Fin L → T,
        ordinarySum (n • X) L Z ∧
        ∀ l, ∃ w : Fin n → Fin J, restricts (Z l) (∑ t, Y (w t))

private theorem remove_constant {a b c : ℝ}
    (h : ∀ n : ℕ, 0 < n → (n : ℝ) * a ≤ c + n * b) : a ≤ b := by
  by_contra! hab
  obtain ⟨m, hm⟩ := exists_lt_nsmul (sub_pos.mpr hab) c
  have hh := h (m + 1) (Nat.succ_pos _)
  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hm hh
  linarith

/-- The finite alternative used in the proof of doubling. If each normalized
point prefers some `Y i` to `X`, a monotone price satisfying the ordinary-sum
estimate on all positive powers of `X` weakly prefers some `Y i` as well.
The two amplifications absorb first the constant number of direct copies and
then the cost of choosing one of the `J` sources. -/
theorem finite_comparison_of_ordinary_sum
    {spectrum : Set (T →+ ℝ)} {restricts : T → T → Prop}
    {ordinarySum : T → (L : ℕ) → (Fin L → T) → Prop}
    (compare : ExpandedStrictComparison spectrum restricts ordinarySum)
    (h : T →+ ℝ) (mono : ∀ {x y}, restricts x y → h x ≤ h y)
    {C : ℝ} (hC : 0 ≤ C) {X : T}
    (stretch : ∀ (m L : ℕ) (Z : Fin L → T), 0 < m →
      ordinarySum (m • X) L Z → ∃ l, h (m • X) ≤ h (Z l) + C * Real.logb 2 L)
    {J : ℕ} (hJ : 0 < J) (Y : Fin J → T)
    (cover : ∀ f ∈ spectrum, ∃ i, f X < f (Y i)) : ∃ i, h X ≤ h (Y i) := by
  classical
  have : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
  obtain ⟨i, _, hmax⟩ := Finset.univ.exists_max_image (fun j => h (Y j)) Finset.univ_nonempty
  refine ⟨i, remove_constant (c := C * Real.logb 2 J) fun k hk => ?_⟩
  have hlarge (f : T →+ ℝ) (hf : f ∈ spectrum) : ∃ j, f (k • X) < f (k • Y j) := by
    obtain ⟨j, hj⟩ := cover f hf
    refine ⟨j, ?_⟩
    simpa only [map_nsmul, nsmul_eq_mul] using
      mul_lt_mul_of_pos_left hj (show (0 : ℝ) < k by exact_mod_cast hk)
  obtain ⟨K, hK, decompose⟩ := compare (k • X) (fun j => k • Y j) hJ hlarge
  apply remove_constant (c := C * Real.logb 2 K)
  intro n hn
  obtain ⟨L, hL, hcount, Z, hZ, hword⟩ := decompose n hn
  have hsum : ordinarySum ((n * k) • X) L Z := by rwa [Nat.mul_comm, mul_nsmul]
  obtain ⟨l, hprice⟩ := stretch (n * k) L Z (Nat.mul_pos hn hk) hsum
  obtain ⟨w, hw⟩ := hword l
  have hfactor : h (Z l) ≤ n * (k * h (Y i)) := calc
    h (Z l) ≤ h (∑ t, k • Y (w t)) := mono hw
    _ = ∑ t, k * h (Y (w t)) := by simp
    _ ≤ ∑ _t : Fin n, k * h (Y i) := Finset.sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left (hmax (w t) (Finset.mem_univ _)) (Nat.cast_nonneg _)
    _ = n * (k * h (Y i)) := by simp
  have hlog : Real.logb 2 L ≤ Real.logb 2 K + n * Real.logb 2 J := calc
    Real.logb 2 L ≤ Real.logb 2 ((K * J ^ n : ℕ) : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hL) (by exact_mod_cast hcount)
    _ = _ := by
      rw [Nat.cast_mul, Nat.cast_pow, Real.logb_mul (by positivity) (by positivity), Real.logb_pow]
  simp only [map_nsmul, nsmul_eq_mul, Nat.cast_mul] at hprice
  linarith only [hprice, hfactor, mul_le_mul_of_nonneg_left hlog hC]

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI.LinearAlgebra.SpectralBooks.PriceSelection
section
/-!
# Doubling via the normalized spectrum

The rank bound makes the space of normalized spectral points compact. On the
multiplicative monoid of nonzero tensors, taking logarithms gives additive
real-valued maps. The subsequent selection argument uses the restriction
expansion from strict comparison and the permutation-stretch estimate.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section
open scoped NNReal

variable {A : Type*} [CommSemiring A] {res : A → A → Prop} {P : Submonoid A}

/-- The log price is nonnegative because every nonzero tensor restricts to the unit. -/
theorem one_le_spectral_value (f : normalizedSpectrum res) {t : A} (ht : res 1 t) :
    1 ≤ f.val t := by
  simpa only [f.property.2.1] using f.property.2.2.2.2 1 t ht

/-- The nonzero tensor classes use tensor product as their additive operation.
The logarithm is base two, as in the manuscript. -/
def spectralLogHom (hunit : ∀ t : P, res 1 t) (f : normalizedSpectrum res) :
    Additive P →+ ℝ where
  toFun x := Real.logb 2 (f.val x.toMul.val : ℝ)
  map_zero' := by simp [f.property.2.1]
  map_add' x y := by
    have hpos (t : P) : (f.val t.val : ℝ) ≠ 0 := by
      exact_mod_cast (zero_lt_one.trans_le (one_le_spectral_value f (hunit t))).ne'
    simp only [toMul_add, Submonoid.coe_mul, f.property.2.2.2.1, NNReal.coe_mul]
    exact Real.logb_mul (hpos x.toMul) (hpos y.toMul)

theorem spectralLogHom_nonneg (hunit : ∀ t : P, res 1 t) (f : normalizedSpectrum res)
    (x : Additive P) : 0 ≤ spectralLogHom hunit f x := by
  apply Real.logb_nonneg (by norm_num)
  exact_mod_cast one_le_spectral_value f (hunit x.toMul)

theorem continuous_spectralLogHom (hunit : ∀ t : P, res 1 t) (x : Additive P) :
    Continuous (fun f : normalizedSpectrum res => spectralLogHom hunit f x) :=
  continuous_log_price (hunit x.toMul)

/-- Every normalized point assigns log price one to the full binary diagonal. -/
theorem spectralLogHom_two (hunit : ∀ t : P, res 1 t) (f : normalizedSpectrum res)
    (h₂ : (2 : A) ∈ P) :
    spectralLogHom hunit f (Additive.ofMul (⟨2, h₂⟩ : P)) = 1 := by
  change Real.logb 2 (f.val 2 : ℝ) = 1
  have htwo : f.val 2 = (2 : ℝ≥0) := map_ofNat (normalizedSpectrum.toRingHom f) 2
  rw [htwo]
  exact Real.logb_self_eq_one (by norm_num)

/-- A spectral price is a common positive multiple of a normalized log
evaluation, or the zero price of a collapsed placement. -/
def IsSpectralPrice (hunit : ∀ t : P, res 1 t) (g : Additive P →+ ℝ) : Prop :=
  g = 0 ∨ ∃ (f : normalizedSpectrum res) (c : ℝ), 0 < c ∧ g = c • spectralLogHom hunit f

theorem IsSpectralPrice.nonneg {hunit : ∀ t : P, res 1 t} {g : Additive P →+ ℝ}
    (hg : IsSpectralPrice hunit g) (t : Additive P) : 0 ≤ g t := by
  rcases hg with rfl | ⟨f, c, hc, rfl⟩
  · rfl
  · exact mul_nonneg hc.le (spectralLogHom_nonneg hunit f t)

theorem IsSpectralPrice.mono {hunit : ∀ t : P, res 1 t} {g : Additive P →+ ℝ}
    (hg : IsSpectralPrice hunit g) {x y : Additive P} (hxy : res x.toMul.val y.toMul.val) :
    g x ≤ g y := by
  rcases hg with rfl | ⟨f, c, hc, rfl⟩
  · rfl
  · apply mul_le_mul_of_nonneg_left _ hc.le
    apply Real.logb_le_logb_of_le (by norm_num)
    · exact_mod_cast zero_lt_one.trans_le (one_le_spectral_value f (hunit x.toMul))
    · exact_mod_cast f.property.2.2.2.2 _ _ hxy

/-- The price selected from the actual normalized spectrum. The inputs from
tensor theory are finite rank, strict comparison and the ordinary-sum estimate
on positive powers of a diagonal times private products; all numerical
amplification, denominator clearing and compactness arguments are proved. -/
theorem spectral_price_of_permutation_stretch
    (hunit : ∀ t : P, res 1 t) (h₂ : (2 : A) ∈ P)
    (hfinite : ∀ t : A, ∃ n : ℕ, res t n)
    (hne : (normalizedSpectrum res).Nonempty)
    (ordinarySum : Additive P → (L : ℕ) → (Fin L → Additive P) → Prop)
    (compare : ExpandedStrictComparison (Set.range (spectralLogHom hunit))
      (fun x y => res x.toMul.val y.toMul.val) ordinarySum)
    (G : AddSubmonoid (Additive P)) (Δ u : Additive P) (hu : u ∈ G)
    (a b c : Additive P →+ ℝ) (ha : IsSpectralPrice hunit a)
    (hb : IsSpectralPrice hunit b) (hc : IsSpectralPrice hunit c)
    (lam C : ℝ) (hlam : 0 ≤ lam) (hC : 0 ≤ C)
    (hU : 0 < (lam • a + b + c) u)
    (stretch : ∀ x ∈ G, ∀ (m L : ℕ) (Z : Fin L → Additive P), 0 < m →
      ordinarySum (m • (Δ + x)) L Z → ∃ l,
        (lam • a + b + c) (m • (Δ + x)) ≤
          (lam • a + b + c) (Z l) + C * Real.logb 2 L) :
    ∃ g : Additive P →+ ℝ, IsSpectralPrice hunit g ∧
      (∀ t, g t ≤ (lam • a + b + c) t) ∧ ∀ t ∈ G, g t = (lam • a + b + c) t := by
  classical
  let h := lam • a + b + c
  let : CompactSpace (normalizedSpectrum res) :=
    isCompact_iff_compactSpace.mp (isCompact_normalizedSpectrum res hfinite)
  let : Nonempty (normalizedSpectrum res) := hne.to_subtype
  have hh (t : Additive P) : 0 ≤ h t :=
    add_nonneg (add_nonneg (mul_nonneg hlam (ha.nonneg t)) (hb.nonneg t)) (hc.nonneg t)
  have hmono {x y : Additive P} (hxy : res x.toMul.val y.toMul.val) : h x ≤ h y :=
    add_le_add (add_le_add (mul_le_mul_of_nonneg_left (ha.mono hxy) hlam) (hb.mono hxy))
      (hc.mono hxy)
  have hfull (f : normalizedSpectrum res) : ∃ t, 0 < spectralLogHom hunit f t := by
    refine ⟨Additive.ofMul (⟨2,h₂⟩ : P), ?_⟩
    rw [spectralLogHom_two]
    norm_num
  obtain ⟨f, d, hd, hle, heq⟩ := select_spectral_price_of_finite_comparison
    (spectralLogHom hunit) h G Δ u (continuous_spectralLogHom hunit)
    (spectralLogHom_nonneg hunit) hh hu hU hfull (by
      intro x hx J Y hcover
      obtain ⟨i₀, _⟩ := hcover (Classical.choice inferInstance)
      apply finite_comparison_of_ordinary_sum compare h hmono hC (stretch x hx) (Fin.pos i₀) Y
      rintro _ ⟨q, rfl⟩
      exact hcover q)
  exact ⟨d • spectralLogHom hunit f, Or.inr ⟨f, d, hd, rfl⟩, hle, heq⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI.LinearAlgebra.SpectralBooks.RawLogPrice
section
/-!
# Scaled logarithmic prices on finite-site tensor classes

A nonzero field tensor restricts to the scalar unit, so every normalized point takes
values in `{0} ∪ [1,∞)`. Lean's convention `log 0 = 0` therefore extends a log
price monotonically to the zero tensor.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open scoped NNReal

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → _))

/-- The price of a raw tensor at a normalized spectral point and a common scale. -/
def rawLogPrice (c : ℝ) (X : Raw.{v} I K) : ℝ :=
  c * Real.logb 2 (φ.val (ofRaw X) : ℝ)

/-- The positivity needed when taking the logarithm of a nonzero tensor. -/
theorem one_le_raw_spectralValue (X : Raw.{v} I K) (h : X.coeff ≠ 0) :
    1 ≤ φ.val (ofRaw X) :=
  one_le_spectral_value φ (X.one_restricts_of_nonzero h)

/-- The zero tensor has price zero. -/
theorem rawLogPrice_zero (c : ℝ) (X : Raw.{v} I K) (h : X.coeff = 0) :
    rawLogPrice φ c X = 0 := by
  simp [rawLogPrice, (ofRaw_eq_zero_iff X).mpr h, φ.property.1]

/-- At a nonnegative scale every tensor has nonnegative price. -/
theorem rawLogPrice_nonneg {c : ℝ} (hc : 0 ≤ c) (X : Raw.{v} I K) :
    0 ≤ rawLogPrice φ c X := by
  by_cases h : X.coeff = 0
  · rw [rawLogPrice_zero φ c X h]
  · apply mul_nonneg hc (Real.logb_nonneg (by norm_num) _)
    exact_mod_cast one_le_raw_spectralValue φ X h

/-- Scaled log price respects the actual local-matrix restriction preorder,
including when a restriction annihilates the input. -/
theorem rawLogPrice_mono {c : ℝ} (hc : 0 ≤ c) {X Y : Raw.{v} I K}
    (h : X.Restricts Y) : rawLogPrice φ c X ≤ rawLogPrice φ c Y := by
  by_cases hX : X.coeff = 0
  · rw [rawLogPrice_zero φ c X hX]
    exact rawLogPrice_nonneg φ hc _
  · apply mul_le_mul_of_nonneg_left _ hc
    apply Real.logb_le_logb_of_le (by norm_num)
    · exact_mod_cast zero_lt_one.trans_le (one_le_raw_spectralValue φ X hX)
    · exact_mod_cast φ.property.2.2.2.2 (ofRaw X) (ofRaw Y) h

/-- Multiplicativity of a normalized point gives additivity of price on nonzero
tensor factors. -/
theorem rawLogPrice_mul (c : ℝ) (X Y : Raw.{v} I K)
    (hX : X.coeff ≠ 0) (hY : Y.coeff ≠ 0) :
    rawLogPrice φ c (X.mul Y) = rawLogPrice φ c X + rawLogPrice φ c Y := by
  have pos (T : Raw.{v} I K) (h : T.coeff ≠ 0) : (φ.val (ofRaw T) : ℝ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans_le (one_le_raw_spectralValue φ T h)).ne'
  simp only [rawLogPrice, ofRaw_mul, φ.property.2.2.2.1, NNReal.coe_mul,
    Real.logb_mul (pos X hX) (pos Y hY), mul_add]

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI.LinearAlgebra.SpectralBooks.MaskDiagonalPrice
section
/-! # Prices of partial diagonals on a fixed set of sites

The same spectral point evaluates all the partial diagonals. Their positive
label dimensions form a monotone multiplicative family, so its entire
logarithmic price law is determined by the binary label.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SiteTensor

open scoped Classical NNReal

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

/-- A partial diagonal coefficient tests consistency with any specified occupied site. -/
theorem Raw.maskDiagonal_coeff_at (S : Finset I) {i₀ : I} (hi₀ : i₀ ∈ S)
    {α : Type} [Fintype α] (x : ∀ i, MaskLeg S α i) :
    (Raw.maskDiagonal K S α).coeff x = if ∀ (i : I) (hi : i ∈ S), x i hi = x i₀ hi₀ then 1 else 0 := by
  unfold Raw.maskDiagonal Crossing.basisTensor
  dsimp only
  rw [Finset.sum_eq_single (x i₀ hi₀)]
  · simp only [funext_iff]
  · intro a _ hne
    exact ite_eq_right fun ha ↦ hne (congrFun (congrFun ha i₀) hi₀).symm
  · simp

omit [DecidableEq I] in
/-- Selecting one input coefficient at each output basis index is a local restriction. -/
theorem Raw.restrict_by_read {X Y : Raw.{0} I K} (g : ∀ i, X.Leg i → Y.Leg i)
    (hcoeff : ∀ x, X.coeff x = Y.coeff (fun i ↦ g i (x i))) : X.Restricts Y := by
  classical
  refine ⟨fun i x y ↦ if y = g i x then 1 else 0, fun x ↦ ?_⟩
  rw [hcoeff x]
  simp_rw [Fintype.prod_boole]
  have heq (y : ∀ i, Y.Leg i) : (∀ i, y i = g i (x i)) ↔ y = fun i ↦ g i (x i) :=
    funext_iff.symm
  simp [heq, mul_ite]

/-- Projecting the labels at all occupied sites realizes embeddings of label sets. -/
theorem Raw.maskDiagonal_restricts_of_embedding (S : Finset I) (hS : S.Nonempty)
    {α β : Type} [Fintype α] [Fintype β] (e : α ↪ β) :
    (Raw.maskDiagonal K S α).Restricts (Raw.maskDiagonal K S β) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hS
  let g (i : I) (x : MaskLeg S α i) : MaskLeg S β i := fun hi ↦ e (x hi)
  apply Raw.restrict_by_read (X := Raw.maskDiagonal K S α) (Y := Raw.maskDiagonal K S β) g
  intro x
  calc
    _ = _ := Raw.maskDiagonal_coeff_at (K := K) S hi₀ x
    _ = _ := ?_
    _ = _ := (Raw.maskDiagonal_coeff_at (K := K) S hi₀ (fun i ↦ g i (x i))).symm
  simp [g]


theorem ofRaw_maskDiagonal_equiv (S : Finset I) (hS : S.Nonempty)
    {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) :
    ofRaw (Raw.maskDiagonal K S α) = ofRaw (Raw.maskDiagonal K S β) :=
  ofRaw_eq_iff.mpr ⟨Raw.maskDiagonal_restricts_of_embedding S hS e.toEmbedding,
    Raw.maskDiagonal_restricts_of_embedding S hS e.symm.toEmbedding⟩

omit [DecidableEq I] in
/-- Multiplicativity in the dimension, using independent pairs of labels. -/
theorem ofRaw_maskDiagonal_prod (S : Finset I) (α β : Type) [Fintype α] [Fintype β] :
    ofRaw (Raw.maskDiagonal K S (α × β)) =
      ofRaw (Raw.maskDiagonal K S α) * ofRaw (Raw.maskDiagonal K S β) := by
  let a (x : α) (i : I) (_ : i ∈ S) := x
  let b (x : β) (i : I) (_ : i ∈ S) := x
  let c (x : α × β) (i : I) (_ : i ∈ S) := x
  let e (i : I) : MaskLeg S (α × β) i ≃ MaskLeg S α i × MaskLeg S β i :=
    { toFun := fun f ↦ (fun j ↦ (f j).1, fun j ↦ (f j).2)
      invFun := fun f j ↦ (f.1 j, f.2 j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let : ∀ i, Fintype (MaskLeg S α i) := (Raw.maskDiagonal K S α).finiteLeg
  let : ∀ i, Fintype (MaskLeg S β i) := (Raw.maskDiagonal K S β).finiteLeg
  let : ∀ i, Fintype (MaskLeg S (α × β) i) := (Raw.maskDiagonal K S (α × β)).finiteLeg
  exact basisTensor_paired_eq_mul (K := K) (A := MaskLeg S α) (B := MaskLeg S β)
    (C := MaskLeg S (α × β)) a b c e (fun _ _ _ ↦ rfl)

variable [Nonempty I]

/-- The natural label dimensions as a monoid homomorphism into tensor classes. -/
def maskDiagonalHom (K : Type*) [Field K] (S : Finset I) (hS : S.Nonempty) :
    ℕ →* TensorClass.{0} I K where
  toFun n := ofRaw (Raw.maskDiagonal K S (Fin n))
  map_one' := by
    obtain ⟨i, hi⟩ := hS
    apply ofRaw_eq_iff.mpr
    apply Raw.reindex_equivalent (X := Raw.maskDiagonal K S (Fin 1)) (Y := Raw.one I K)
      (fun j ↦ Equiv.ofUnique (MaskLeg S (Fin 1) j) PUnit)
    intro x
    calc
      _ = _ := Raw.maskDiagonal_coeff_at (K := K) S hi x
      _ = _ := ite_eq_left (fun _ _ ↦ Subsingleton.elim (α := Fin 1) _ _)
  map_mul' n m := (ofRaw_maskDiagonal_equiv S hS finProdFinEquiv.symm).trans
    (ofRaw_maskDiagonal_prod S (Fin n) (Fin m))

/-- Increasing dimension gives a restriction comparison inside the fixed ambient format. -/
theorem maskDiagonalHom_mono (S : Finset I) (hS : S.Nonempty) : Monotone (maskDiagonalHom K S hS) :=
  fun _ _ h ↦ Raw.maskDiagonal_restricts_of_embedding S hS (Fin.castLEEmb h)

/-- Exact base-two price of a common label on a nonempty support. -/
theorem maskDiagonal_log_price
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop))
    (S : Finset I) (hS : S.Nonempty) {q : ℕ} (hq : 0 < q) :
    Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal K S (Fin q))) : ℝ) =
      Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal K S (Fin 2))) : ℝ) * Real.logb 2 q := by
  let v := (normalizedSpectrum.toRingHom φ).toMonoidHom.comp (maskDiagonalHom K S hS)
  apply spectral_natCast_logb (A := ℕ) (v := v) _ q hq
  intro a b _ hab
  exact φ.property.2.2.2.2 _ _ (maskDiagonalHom_mono S hS hab)

omit [Nonempty I] in
/-- A partial diagonal on a nonempty support with at least one label is nonzero. -/
theorem Raw.maskDiagonal_ne_zero (S : Finset I) (hS : S.Nonempty)
    (α : Type) [Fintype α] [Nonempty α] : (Raw.maskDiagonal K S α).coeff ≠ 0 := by
  obtain ⟨i, hi⟩ := hS
  let a : α := Classical.choice inferInstance
  intro hzero
  have h := congrFun hzero (fun _ _ ↦ a)
  change (Raw.maskDiagonal K S α).coeff (fun _ _ ↦ a) = 0 at h
  exact one_ne_zero (by simpa only [Raw.maskDiagonal_coeff_at (K := K) S hi (fun _ _ ↦ a),
    implies_true, ite_true] using h)

omit [Nonempty I] in
/-- Deleting occurrences of the common label is a local restriction. -/
theorem Raw.maskDiagonal_restricts_of_subset {S T : Finset I} (h : S ⊆ T)
    (α : Type) [Fintype α] :
    (Raw.maskDiagonal K S α).Restricts (Raw.maskDiagonal K T α) := by
  let c (a : α) (i : I) (_ : i ∈ T) := a
  let : ∀ i, Fintype (MaskLeg T α i) := (Raw.maskDiagonal K T α).finiteLeg
  apply (Crossing.restriction_basisTensor_iff (F := K) (A := MaskLeg T α) (B := MaskLeg S α)
    c (Raw.maskDiagonal K S α).coeff).mpr
  refine ⟨fun i x y ↦ if x = (fun hi ↦ y (h hi)) then 1 else 0, fun x ↦ ?_⟩
  simp only [Raw.maskDiagonal, Crossing.basisTensor, Fintype.prod_boole, c, funext_iff]

/-- One site's diagonal is the tensor class of the scalar unit. -/
theorem ofRaw_maskDiagonal_singleton (i : I) (α : Type) [Fintype α] [Nonempty α] :
    ofRaw (Raw.maskDiagonal K {i} α) = 1 := by
  apply ofRaw_eq_iff.mpr
  refine ⟨Raw.restrict_by_read (Y := Raw.one I K) (fun _ _ ↦ PUnit.unit) ?_,
    Raw.one_restricts_of_nonzero _ (Raw.maskDiagonal_ne_zero _ (Finset.singleton_nonempty i) α)⟩
  intro x
  calc
    _ = _ := Raw.maskDiagonal_coeff_at (K := K) {i} (Finset.mem_singleton_self i) x
    _ = _ := ite_eq_left (fun j hj ↦ by obtain rfl := Finset.mem_singleton.mp hj; rfl)

omit [Nonempty I] in
/-- Equating the common labels where two nonempty diagonals overlap supplies
the diagonal on their union. -/
theorem Raw.maskDiagonal_union_restricts_mul (A B : Finset I) (hI : (A ∩ B).Nonempty)
    (α : Type) [Fintype α] :
    (Raw.maskDiagonal K (A ∪ B) α).Restricts
      ((Raw.maskDiagonal K A α).mul (Raw.maskDiagonal K B α)) := by
  obtain ⟨i₀, hi₀⟩ := hI
  obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hi₀
  let g₁ (i : I) (x : MaskLeg (A ∪ B) α i) (hi : i ∈ A) := x (Finset.mem_union_left _ hi)
  let g₂ (i : I) (x : MaskLeg (A ∪ B) α i) (hi : i ∈ B) := x (Finset.mem_union_right _ hi)
  apply Raw.restrict_by_read (fun i x ↦ (g₁ i x, g₂ i x))
  intro x
  change (maskDiagonal K (A ∪ B) α).coeff x =
    (maskDiagonal K A α).coeff (fun i ↦ g₁ i (x i)) *
      (maskDiagonal K B α).coeff (fun i ↦ g₂ i (x i))
  rw [Raw.maskDiagonal_coeff_at (K := K) (A ∪ B) (Finset.mem_union_left _ ha) x,
    Raw.maskDiagonal_coeff_at (K := K) A ha (fun i ↦ g₁ i (x i)),
    Raw.maskDiagonal_coeff_at (K := K) B hb (fun i ↦ g₂ i (x i))]
  let v := x i₀ (Finset.mem_union_left B ha)
  have heq : (∀ (i : I) (hi : i ∈ A ∪ B), x i hi = v) ↔
      (∀ (i : I) (hi : i ∈ A), g₁ i (x i) hi = v) ∧
      ∀ (i : I) (hi : i ∈ B), g₂ i (x i) hi = v := by
    constructor
    · intro H
      exact ⟨fun _ _ ↦ H _ _, fun _ _ ↦ H _ _⟩
    · rintro ⟨H₁, H₂⟩ i hi
      rcases Finset.mem_union.mp hi with h | h
      · exact H₁ i h
      · exact H₂ i h
  change (if ∀ (i : I) (hi : i ∈ A ∪ B), x i hi = v then (1 : K) else 0) =
    (if ∀ (i : I) (hi : i ∈ A), g₁ i (x i) hi = v then 1 else 0) *
      (if ∀ (i : I) (hi : i ∈ B), g₂ i (x i) hi = v then 1 else 0)
  split_ifs <;> simp_all

variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop))

/-- The common binary label price at the chosen sites, evaluated at a single
ambient spectral point and scale. -/
def maskDiagonalPrice (c : ℝ) (S : Finset I) : ℝ := rawLogPrice φ c (Raw.maskDiagonal K S (Fin 2))

theorem rawLogPrice_maskDiagonal (c : ℝ) (S : Finset I) (hS : S.Nonempty) {q : ℕ} (hq : 0 < q) :
    rawLogPrice φ c (Raw.maskDiagonal K S (Fin q)) = maskDiagonalPrice φ c S * Real.logb 2 q := by
  unfold maskDiagonalPrice rawLogPrice
  rw [maskDiagonal_log_price φ S hS hq, mul_assoc]

theorem maskDiagonalPrice_mono {c : ℝ} (hc : 0 ≤ c) : Monotone (maskDiagonalPrice φ c) :=
  fun _ _ h ↦ rawLogPrice_mono φ hc (Raw.maskDiagonal_restricts_of_subset h (Fin 2))

omit [DecidableEq I] in
theorem maskDiagonalPrice_nonneg {c : ℝ} (hc : 0 ≤ c) (S : Finset I) :
    0 ≤ maskDiagonalPrice φ c S := rawLogPrice_nonneg φ hc _

theorem maskDiagonalPrice_singleton (c : ℝ) (i : I) : maskDiagonalPrice φ c {i} = 0 := by
  simp [maskDiagonalPrice, rawLogPrice, ofRaw_maskDiagonal_singleton, φ.property.2.1]

/-- Sending the independent labels on overlapping sets can supply one common
label on their union. -/
theorem maskDiagonalPrice_union_le {c : ℝ} (hc : 0 ≤ c) (A B : Finset I) (hAB : (A ∩ B).Nonempty) :
    maskDiagonalPrice φ c (A ∪ B) ≤ maskDiagonalPrice φ c A + maskDiagonalPrice φ c B := by
  have hm := rawLogPrice_mono φ hc (Raw.maskDiagonal_union_restricts_mul A B hAB (Fin 2))
  rwa [rawLogPrice_mul φ c _ _
    (Raw.maskDiagonal_ne_zero A (hAB.mono Finset.inter_subset_left) (Fin 2))
    (Raw.maskDiagonal_ne_zero B (hAB.mono Finset.inter_subset_right) (Fin 2))] at hm

/-- A wire from any occupied site suffices to append a common label at another site. -/
theorem maskDiagonalPrice_insert_le_wire {c : ℝ} (hc : 0 ≤ c) (A : Finset I) {x : I}
    (hx : x ∈ A) (z : I) :
    maskDiagonalPrice φ c (insert z A) ≤ maskDiagonalPrice φ c A + maskDiagonalPrice φ c {x, z} := by
  have hunion : A ∪ {x,z} = insert z A := by ext w; simp; grind
  rw [← hunion]
  apply maskDiagonalPrice_union_le φ hc
  exact ⟨x, Finset.mem_inter.mpr ⟨hx, Finset.mem_insert_self _ _⟩⟩

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- Coordinate presentation (adapted from pull request 4572)
section
namespace OMAPort

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

abbrev T (I : Type) := Σ d : I → ℕ, (∀ i, Fin (d i)) → ℂ

section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Reading one coordinate at each site against Kronecker deltas. -/
theorem sum_read {A : I → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (F : (∀ i, A i) → ℂ) (g : ∀ i, A i) :
    ∑ z, F z * ∏ i, (if g i = z i then (1 : ℂ) else 0) = F g := by
  classical
  rw [Finset.sum_eq_single g]
  · simp
  · intro b _ hb
    obtain ⟨i, hi⟩ : ∃ i, g i ≠ b i := by
      by_contra h
      push Not at h
      exact hb (funext fun i => (h i).symm)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), mul_zero]
  · simp

variable (Φ : T I → ℝ)
variable (hmono : ∀ X Y : T I,
        (∃ A : ∀ i, Matrix (Fin (Y.1 i)) (Fin (X.1 i)) ℂ,
          ∀ y, Y.2 y = ∑ z, (∏ i, A i (y i) (z i)) * X.2 z) → Φ Y ≤ Φ X)
include hmono

/-- Reading coordinates through maps: the smaller tensor is a restriction. -/
theorem read_le {X S : T I} (g : ∀ i, Fin (X.1 i) → Fin (S.1 i))
    (h : ∀ x, X.2 x = S.2 (fun i => g i (x i))) : Φ X ≤ Φ S := by
  apply hmono S X
  refine ⟨fun i p q => if g i p = q then 1 else 0, fun y => ?_⟩
  rw [h y, ← sum_read S.2 (fun i => g i (y i))]
  exact Finset.sum_congr rfl fun z _ => mul_comm _ _

/-- The coordinate presentation of a raw tensor. -/
noncomputable def toSig (X : Raw.{0} I ℂ) : T I :=
  ⟨fun i => Fintype.card (X.Leg i), fun z => X.coeff (fun i => (Fintype.equivFin (X.Leg i)).symm (z i))⟩

omit hmono [Fintype I] [DecidableEq I] in
@[simp] theorem toSig_snd (X : Raw.{0} I ℂ) (z) :
    (toSig X).2 z = X.coeff (fun i => (Fintype.equivFin (X.Leg i)).symm (z i)) := rfl

theorem raw_read_le {X : Raw.{0} I ℂ} {S : T I} (g : ∀ i, X.Leg i → Fin (S.1 i))
    (h : ∀ x, X.coeff x = S.2 (fun i => g i (x i))) : Φ (toSig X) ≤ Φ S :=
  read_le Φ hmono (X := toSig X) (fun i p => g i ((Fintype.equivFin (X.Leg i)).symm p))
    (fun x => h _)

theorem read_raw_le {X : Raw.{0} I ℂ} {S : T I} (g : ∀ i, Fin (S.1 i) → X.Leg i)
    (h : ∀ z, S.2 z = X.coeff (fun i => g i (z i))) : Φ S ≤ Φ (toSig X) :=
  read_le Φ hmono (X := S) (S := toSig X) (fun i p => Fintype.equivFin (X.Leg i) (g i p))
    (fun z => by rw [h z]; show _ = X.coeff _; simp)

theorem raw_eq {X : Raw.{0} I ℂ} {S : T I} (e : ∀ i, X.Leg i ≃ Fin (S.1 i))
    (h : ∀ x, X.coeff x = S.2 (fun i => e i (x i))) : Φ (toSig X) = Φ S :=
  le_antisymm (raw_read_le Φ hmono (fun i => e i) h)
    (read_raw_le Φ hmono (fun i => (e i).symm) fun z => by simp [h])

theorem raw_mono {X Y : Raw.{0} I ℂ} (h : X.Restricts Y) : Φ (toSig X) ≤ Φ (toSig Y) := by
  obtain ⟨M, hM⟩ := h
  apply hmono (toSig Y) (toSig X)
  refine ⟨fun i p q => M i ((Fintype.equivFin _).symm p) ((Fintype.equivFin _).symm q),
    fun y => ?_⟩
  simp only [toSig_snd]
  rw [hM]
  have key := Fintype.sum_equiv (Equiv.piCongrRight fun i => (Fintype.equivFin (Y.Leg i))).symm
    (fun z => (∏ i, M i ((Fintype.equivFin (X.Leg i)).symm (y i))
      ((Fintype.equivFin (Y.Leg i)).symm (z i))) *
        Y.coeff (fun i => (Fintype.equivFin (Y.Leg i)).symm (z i)))
    (fun a => Y.coeff a * ∏ i, M i ((Fintype.equivFin (X.Leg i)).symm (y i)) (a i))
    (fun z => by rw [mul_comm]; rfl)
  refine Eq.trans ?_ (Eq.trans key.symm ?_)
  · convert rfl
  · rfl

end


section ops
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The coordinate direct sum, as in the target statement. -/
def sigAdd (X Y : T I) : T I :=
  ⟨fun i => X.1 i + Y.1 i, fun z =>
          if h : ∀ i, (z i : ℕ) < X.1 i then X.2 (fun i => ⟨z i, h i⟩)
          else if h' : ∀ i, X.1 i ≤ z i then
            Y.2 (fun i => ⟨z i - X.1 i, by have h2 : (z i : ℕ) < X.1 i + Y.1 i := (z i).2; have := h' i; omega⟩)
          else 0⟩

/-- The coordinate tensor product, as in the target statement. -/
def sigMul (X Y : T I) : T I :=
  ⟨fun i => X.1 i * Y.1 i, fun z => X.2 (fun i => (finProdFinEquiv.symm (z i)).1) *
          Y.2 (fun i => (finProdFinEquiv.symm (z i)).2)⟩

/-- The one-bit partial diagonal on `S`, as in the target statement. -/
def maskSig (S : Finset I) : T I :=
  ⟨fun i => if i ∈ S then 2 else 1,
          fun z => if ∀ i ∈ S, ∀ j ∈ S, (z i : ℕ) = z j then 1 else 0⟩

noncomputable def addEquiv (X Y : Raw.{0} I ℂ) (i : I) :
    X.Leg i ⊕ Y.Leg i ≃ Fin (Fintype.card (X.Leg i) + Fintype.card (Y.Leg i)) :=
  (Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _)).trans finSumFinEquiv

noncomputable def mulEquiv (X Y : Raw.{0} I ℂ) (i : I) :
    X.Leg i × Y.Leg i ≃ Fin (Fintype.card (X.Leg i) * Fintype.card (Y.Leg i)) :=
  (Equiv.prodCongr (Fintype.equivFin _) (Fintype.equivFin _)).trans finProdFinEquiv

theorem mulEquiv_symm (X Y : Raw.{0} I ℂ) (i : I) (p : X.Leg i × Y.Leg i) :
    finProdFinEquiv.symm (mulEquiv X Y i p) =
      (Fintype.equivFin _ p.1, Fintype.equivFin _ p.2) := by
  rw [mulEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]; rfl

theorem addEquiv_inl (X Y : Raw.{0} I ℂ) (i : I) (a : X.Leg i) :
    ((addEquiv X Y i (Sum.inl a) : Fin _) : ℕ) = (Fintype.equivFin _ a : ℕ) := by
  rw [addEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
    finSumFinEquiv_apply_left, Fin.coe_castAdd]

theorem addEquiv_inr (X Y : Raw.{0} I ℂ) (i : I) (b : Y.Leg i) :
    ((addEquiv X Y i (Sum.inr b) : Fin _) : ℕ) = Fintype.card (X.Leg i) + (Fintype.equivFin _ b : ℕ) := by
  rw [addEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    finSumFinEquiv_apply_right, Fin.coe_natAdd]

theorem mul_coeff (X Y : Raw.{0} I ℂ) (x : ∀ i, X.Leg i × Y.Leg i) :
    (X.mul Y).coeff x = (sigMul (toSig X) (toSig Y)).2 (fun i => mulEquiv X Y i (x i)) := by
  dsimp only [sigMul, toSig, Raw.mul]
  simp only [mulEquiv_symm, Equiv.symm_apply_apply]

theorem add_coeff [Nonempty I] (X Y : Raw.{0} I ℂ) (x : ∀ i, X.Leg i ⊕ Y.Leg i) :
    (X.add Y).coeff x = (sigAdd (toSig X) (toSig Y)).2 (fun i => addEquiv X Y i (x i)) := by
  classical
  show sumCoeff X.coeff Y.coeff x = _
  dsimp only [sigAdd, toSig]
  by_cases hL : ∀ i, ∃ a, x i = Sum.inl a
  · choose a ha using hL
    obtain rfl : x = fun i => Sum.inl (a i) := funext ha
    rw [sumCoeff_inl]
    have hlt : ∀ i, ((addEquiv X Y i (Sum.inl (a i)) : Fin _) : ℕ) < Fintype.card (X.Leg i) := by
      intro i; rw [addEquiv_inl]; exact (Fintype.equivFin _ (a i)).isLt
    rw [dif_pos hlt]
    congr 1
    funext i
    apply (Fintype.equivFin _).injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext (addEquiv_inl X Y i (a i)).symm
  · by_cases hR : ∀ i, ∃ b, x i = Sum.inr b
    · choose b hb using hR
      obtain rfl : x = fun i => Sum.inr (b i) := funext hb
      rw [sumCoeff_inr]
      obtain ⟨i₀⟩ := ‹Nonempty I›
      have hnlt : ¬ ∀ i, ((addEquiv X Y i (Sum.inr (b i)) : Fin _) : ℕ) < Fintype.card (X.Leg i) := by
        intro h; have := h i₀; rw [addEquiv_inr] at this
        omega
      have hge : ∀ i, Fintype.card (X.Leg i) ≤ ((addEquiv X Y i (Sum.inr (b i)) : Fin _) : ℕ) := by
        intro i; rw [addEquiv_inr]; exact Nat.le_add_right _ _
      rw [dif_neg hnlt, dif_pos hge]
      congr 1
      funext i
      apply (Fintype.equivFin _).injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      simp only [addEquiv_inr]
      omega
    · push Not at hL hR
      obtain ⟨i, hi⟩ := hL
      obtain ⟨j, hj⟩ := hR
      rw [sumCoeff_mixed]
      · obtain ⟨b, hb⟩ : ∃ b, x i = Sum.inr b := by
          rcases h : x i with a | b
          · exact absurd h (hi a)
          · exact ⟨b, rfl⟩
        obtain ⟨a, ha⟩ : ∃ a, x j = Sum.inl a := by
          rcases h : x j with a | b
          · exact ⟨a, rfl⟩
          · exact absurd h (hj b)
        have h1 : ¬ ∀ k, ((addEquiv X Y k (x k) : Fin _) : ℕ) < Fintype.card (X.Leg k) := by
          intro h; have := h i; rw [hb, addEquiv_inr] at this
          omega
        have h2 : ¬ ∀ k, Fintype.card (X.Leg k) ≤ ((addEquiv X Y k (x k) : Fin _) : ℕ) := by
          intro h; have := h j; rw [ha, addEquiv_inl] at this
          have := (Fintype.equivFin _ a).isLt
          omega
        rw [dif_neg h1, dif_neg h2]
      · intro a h; exact hi (a i) (congrFun h i).symm
      · intro b h; exact hj (b j) (congrFun h j).symm

end ops


section mask
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Reading a mask leg as a coordinate. -/
def maskTo (S : Finset I) (i : I) (f : MaskLeg S (Fin 2) i) : Fin (if i ∈ S then 2 else 1) :=
  ⟨if h : i ∈ S then (f h : ℕ) else 0, by
    split_ifs with h
    · exact (f h).isLt
    · exact Nat.zero_lt_one⟩

/-- Reading a coordinate as a mask leg. -/
def maskFrom (S : Finset I) (i : I) (z : Fin (if i ∈ S then 2 else 1)) : MaskLeg S (Fin 2) i :=
  fun h => ⟨z, by have := z.isLt; simp only [h, if_true] at this; exact this⟩

theorem maskTo_val (S : Finset I) (i : I) (hi : i ∈ S) (f : MaskLeg S (Fin 2) i) :
    ((maskTo S i f : Fin _) : ℕ) = (f hi : ℕ) := by
  simp [maskTo, hi]

theorem mask_le (Φ : T I → ℝ) (hmono : ∀ X Y : T I,
        (∃ A : ∀ i, Matrix (Fin (Y.1 i)) (Fin (X.1 i)) ℂ,
          ∀ y, Y.2 y = ∑ z, (∏ i, A i (y i) (z i)) * X.2 z) → Φ Y ≤ Φ X)
    (S : Finset I) (hS : S.Nonempty) :
    Φ (toSig (Raw.maskDiagonal ℂ S (Fin 2))) = Φ (maskSig S) := by
  obtain ⟨i₀, hi₀⟩ := hS
  apply le_antisymm
  · refine raw_read_le Φ hmono (S := maskSig S) (fun i f => maskTo S i f) (fun x => ?_)
    refine (Raw.maskDiagonal_coeff_at S hi₀ x).trans ?_
    show _ = if ∀ i ∈ S, ∀ j ∈ S, ((maskTo S i (x i) : Fin _) : ℕ) = maskTo S j (x j) then 1 else 0
    by_cases hc : ∀ (i : I) (hi : i ∈ S), x i hi = x i₀ hi₀
    · rw [if_pos hc, if_pos]
      intro i hi j hj
      exact (maskTo_val S i hi (x i)).trans ((congrArg Fin.val (hc i hi)).trans
        ((congrArg Fin.val (hc j hj)).symm.trans (maskTo_val S j hj (x j)).symm))
    · rw [if_neg hc, if_neg]
      intro hall
      apply hc
      intro i hi
      apply Fin.ext
      have := hall i hi i₀ hi₀
      exact (maskTo_val S i hi (x i)).symm.trans (this.trans (maskTo_val S i₀ hi₀ (x i₀)))
  · refine read_raw_le Φ hmono (X := Raw.maskDiagonal ℂ S (Fin 2)) (S := maskSig S)
      (fun i z => maskFrom S i z) (fun z => ?_)
    refine Eq.trans ?_ (Raw.maskDiagonal_coeff_at S hi₀ (fun i => maskFrom S i (z i))).symm
    show (if ∀ i ∈ S, ∀ j ∈ S, (z i : ℕ) = z j then (1 : ℂ) else 0) = _
    by_cases hc : ∀ i ∈ S, ∀ j ∈ S, (z i : ℕ) = z j
    · rw [if_pos hc, if_pos]
      intro i hi
      exact Fin.ext (hc i hi i₀ hi₀)
    · rw [if_neg hc, if_neg]
      intro hall
      apply hc
      intro i hi j hj
      have h1 := congrArg Fin.val (hall i hi)
      have h2 := congrArg Fin.val (hall j hj)
      exact h1.trans h2.symm

end mask


section spec
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The spectral point on tensor classes induced by a coordinate spectral point. -/
noncomputable def phiClass (Φ : T I → ℝ) (h0 : ∀ X, 0 ≤ Φ X) (hmono : ∀ X Y : T I,
        (∃ A : ∀ i, Matrix (Fin (Y.1 i)) (Fin (X.1 i)) ℂ,
          ∀ y, Y.2 y = ∑ z, (∏ i, A i (y i) (z i)) * X.2 z) → Φ Y ≤ Φ X) :
    TensorClass.{0} I ℂ → NNReal :=
  Quotient.lift (s := Raw.setoid.{0} I ℂ) (fun X => ⟨Φ (toSig X), h0 _⟩)
    (fun _ _ h => Subtype.ext (le_antisymm (raw_mono Φ hmono h.1) (raw_mono Φ hmono h.2)))

theorem phiClass_mem [Nonempty I] (Φ : T I → ℝ) (h0 : ∀ X, 0 ≤ Φ X)
    (h1 : Φ ⟨fun _ => 1, fun _ => 1⟩ = 1)
    (hz : ∀ X : T I, (∀ z, X.2 z = 0) → Φ X = 0)
    (hmono : ∀ X Y : T I,
        (∃ A : ∀ i, Matrix (Fin (Y.1 i)) (Fin (X.1 i)) ℂ,
          ∀ y, Y.2 y = ∑ z, (∏ i, A i (y i) (z i)) * X.2 z) → Φ Y ≤ Φ X)
    (hmul : ∀ X Y : T I, Φ (sigMul X Y) = Φ X * Φ Y)
    (hadd : ∀ X Y : T I, Φ (sigAdd X Y) = Φ X + Φ Y) :
    phiClass Φ h0 hmono ∈ normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Subtype.ext
    show Φ (toSig (Raw.zero I ℂ)) = 0
    exact hz _ (fun _ => rfl)
  · apply Subtype.ext
    show Φ (toSig (Raw.one I ℂ)) = 1
    rw [raw_eq Φ hmono (S := ⟨fun _ => 1, fun _ => 1⟩) (fun _ => ⟨fun _ => 0, fun _ => PUnit.unit, fun _ => rfl,
        fun _ => Subsingleton.elim _ _⟩)
      (fun _ => rfl)]
    exact h1
  · intro x y
    refine Quotient.inductionOn₂ (s₁ := Raw.setoid.{0} I ℂ) (s₂ := Raw.setoid.{0} I ℂ) x y
      fun X Y => ?_
    apply Subtype.ext
    show Φ (toSig (X.add Y)) = Φ (toSig X) + Φ (toSig Y)
    rw [raw_eq Φ hmono (S := sigAdd (toSig X) (toSig Y)) (addEquiv X Y) (add_coeff X Y)]
    exact hadd _ _
  · intro x y
    refine Quotient.inductionOn₂ (s₁ := Raw.setoid.{0} I ℂ) (s₂ := Raw.setoid.{0} I ℂ) x y
      fun X Y => ?_
    apply Subtype.ext
    show Φ (toSig (X.mul Y)) = Φ (toSig X) * Φ (toSig Y)
    rw [raw_eq Φ hmono (S := sigMul (toSig X) (toSig Y)) (mulEquiv X Y) (mul_coeff X Y)]
    exact hmul _ _
  · intro x y
    refine Quotient.inductionOn₂ (s₁ := Raw.setoid.{0} I ℂ) (s₂ := Raw.setoid.{0} I ℂ) x y
      fun X Y h => ?_
    exact raw_mono Φ hmono h

end spec

end OMAPort
end

namespace OMA.PlanarInterval

open OMAPort OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I]

def CoordMono (F : T I → ℝ) : Prop :=
  ∀ X Y : T I, (∃ A : ∀ i, Matrix (Fin (Y.1 i)) (Fin (X.1 i)) ℂ,
    ∀ y, Y.2 y = ∑ z, (∏ i, A i (y i) (z i)) * X.2 z) → F Y ≤ F X

def CoordPoint (F : T I → ℝ) : Prop :=
  (∀ X, 0 ≤ F X) ∧ F ⟨fun _ => 1, fun _ => 1⟩ = 1 ∧
  (∀ X, (∀ z, X.2 z = 0) → F X = 0) ∧ CoordMono F ∧
  (∀ X Y, F (sigMul X Y) = F X * F Y) ∧ ∀ X Y, F (sigAdd X Y) = F X + F Y

abbrev coordRaw (X : T I) : Raw.{0} I ℂ :=
  ⟨fun i => Fin (X.1 i), fun _ => inferInstance, X.2⟩

noncomputable def coordEval [Nonempty I]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop)) (X : T I) : ℝ :=
  (φ.val (ofRaw (coordRaw X)) : ℝ)

theorem coord_eval_mono [Nonempty I]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop)) : CoordMono (coordEval φ) := by
  intro X Y h
  apply NNReal.coe_le_coe.mpr
  apply φ.property.2.2.2.2
  apply ofRaw_le_iff.mpr
  obtain ⟨A,hA⟩ := h
  exact ⟨A, fun y => (hA y).trans (Finset.sum_congr (by ext; simp) fun z _ => mul_comm _ _)⟩

theorem coord_mul (X Y : T I) :
    ofRaw (coordRaw (sigMul X Y)) = ofRaw ((coordRaw X).mul (coordRaw Y)) := by
  symm
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent (fun _ => finProdFinEquiv) ?_)
  intro x
  change (∀ i, Fin (X.1 i) × Fin (Y.1 i)) at x
  change X.2 (fun i => (x i).1) * Y.2 (fun i => (x i).2) =
    X.2 (fun i => (finProdFinEquiv.symm (finProdFinEquiv (x i))).1) *
    Y.2 (fun i => (finProdFinEquiv.symm (finProdFinEquiv (x i))).2)
  simp only [Equiv.symm_apply_apply]

theorem coord_add [Nonempty I] (X Y : T I) :
    ofRaw (coordRaw (sigAdd X Y)) = ofRaw ((coordRaw X).add (coordRaw Y)) := by
  classical
  symm
  apply ofRaw_eq_iff.mpr
  apply Raw.reindex_equivalent (fun i => finSumFinEquiv)
  intro x
  change (∀ i, Fin (X.1 i) ⊕ Fin (Y.1 i)) at x
  change sumCoeff X.2 Y.2 x = (sigAdd X Y).2 (fun i => finSumFinEquiv (x i))
  dsimp only [sigAdd]
  by_cases hL : ∀ i, ∃ a, x i = Sum.inl a
  · choose a ha using hL
    obtain rfl : x = fun i => Sum.inl (a i) := funext ha
    rw [sumCoeff_inl, dif_pos (by simpa only [finSumFinEquiv_apply_left, Fin.val_castAdd] using fun i => (a i).isLt)]
    apply congrArg X.2
    funext i
    exact Fin.ext (by simp [finSumFinEquiv_apply_left])
  · by_cases hR : ∀ i, ∃ b, x i = Sum.inr b
    · choose b hb using hR
      obtain rfl : x = fun i => Sum.inr (b i) := funext hb
      have hn : ¬∀ i, (finSumFinEquiv (Sum.inr (b i) : Fin (X.1 i) ⊕ Fin (Y.1 i)) : ℕ) < X.1 i := by
        intro hall
        have h := hall (Classical.choice ‹Nonempty I›)
        simpa [finSumFinEquiv_apply_right] using h
      rw [sumCoeff_inr, dif_neg hn, dif_pos (by simp [finSumFinEquiv_apply_right])]
      apply congrArg Y.2
      funext i
      exact Fin.ext (by simp [finSumFinEquiv_apply_right])
    · rw [sumCoeff_mixed]
      · rw [dif_neg, dif_neg]
        · intro hall
          apply hR
          intro i
          have hi := hall i
          cases hx : x i with
          | inl a => simp [hx, finSumFinEquiv_apply_left, a.isLt.not_ge] at hi
          | inr b => exact ⟨b,rfl⟩
        · intro hall
          apply hL
          intro i
          have hi := hall i
          cases hx : x i with
          | inl a => exact ⟨a,rfl⟩
          | inr b => simp [hx, finSumFinEquiv_apply_right] at hi
      · rintro a rfl
        exact hL fun i => ⟨a i,rfl⟩
      · rintro b rfl
        exact hR fun i => ⟨b i,rfl⟩

theorem coord_eval_point [Nonempty I]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop)) : CoordPoint (coordEval φ) := by
  refine ⟨fun _ => NNReal.coe_nonneg _, ?_, ?_, coord_eval_mono φ, ?_, ?_⟩
  · have h : ofRaw (coordRaw (I := I) ⟨fun _ => 1,fun _ => 1⟩) = 1 :=
      ofRaw_eq_iff.mpr (Raw.reindex_equivalent (fun _ => Equiv.equivPUnit (Fin 1)) (fun _ => rfl))
    simp [coordEval, h, φ.property.2.1]
  · intro X h
    have hz : ofRaw (coordRaw X) = 0 := (ofRaw_eq_zero_iff _).mpr (funext h)
    simp [coordEval, hz, φ.property.1]
  · intro X Y
    simp only [coordEval, coord_mul, ofRaw_mul, φ.property.2.2.2.1, NNReal.coe_mul]
  · intro X Y
    simp only [coordEval, coord_add, ofRaw_add, φ.property.2.2.1, NNReal.coe_add]

noncomputable def classPoint [Nonempty I] (F : T I → ℝ) (h : CoordPoint F) :
    normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop) :=
  ⟨phiClass F h.1 h.2.2.2.1, phiClass_mem F h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2⟩

theorem coord_class_point [Nonempty I] (F : T I → ℝ) (h : CoordPoint F) (X : T I) :
    coordEval (classPoint F h) X = F X :=
  raw_eq F h.2.2.2.1 (X := coordRaw X) (S := X) (fun _ => Equiv.refl _) (fun _ => rfl)

theorem coord_eval_toSig [Nonempty I]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop)) (X : Raw.{0} I ℂ) :
    coordEval φ (toSig X) = (φ.val (ofRaw X) : ℝ) := by
  apply congrArg (fun c => (φ.val c : ℝ))
  symm
  apply ofRaw_eq_iff.mpr
  apply Raw.reindex_equivalent (fun i => @Fintype.equivFin (X.Leg i) (X.finiteLeg i))
  intro x
  exact congrArg X.coeff (funext fun i => ((@Fintype.equivFin _ (X.finiteLeg i)).symm_apply_apply (x i)).symm)

end OMA.PlanarInterval

namespace OMA.PlanarInterval

open OMAPort OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

theorem compact_mask_vectors (I : Type) [Fintype I] [DecidableEq I] [Nontrivial I] :
    IsCompact {g : ({S : Finset I // S.Nonempty} → ℝ) |
      ∃ F, CoordPoint F ∧ ∀ s, g s = Real.logb 2 (F (maskSig s.val))} := by
  let D := normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop)
  letI : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_spectrum (I := I) (K := ℂ))
  let eval (φ : D) (s : {S : Finset I // S.Nonempty}) : ℝ :=
    (φ.val (ofRaw (Raw.maskDiagonal ℂ s.val (Fin 2))) : ℝ)
  have cont (s : {S : Finset I // S.Nonempty}) : Continuous (fun φ : D => eval φ s) :=
    NNReal.continuous_coe.comp ((continuous_apply _).comp continuous_subtype_val)
  have pos (φ : D) (s : {S : Finset I // S.Nonempty}) : 0 < eval φ s := by
    exact_mod_cast spectral_value_pos φ (fun hz =>
      Raw.maskDiagonal_ne_zero s.val s.property (Fin 2) ((ofRaw_eq_zero_iff _).mp hz))
  let F (φ : D) (s : {S : Finset I // S.Nonempty}) := Real.logb 2 (eval φ s)
  have continuousF : Continuous F := continuous_pi fun s => continuous_iff_continuousAt.mpr
    fun φ => (cont s).continuousAt.logb (pos φ s).ne'
  have rangeF : {g : ({S : Finset I // S.Nonempty} → ℝ) |
      ∃ f, CoordPoint f ∧ ∀ s, g s = Real.logb 2 (f (maskSig s.val))} = Set.range F := by
    ext g
    constructor
    · rintro ⟨f,hf,hg⟩
      refine ⟨classPoint f hf, funext fun s => ?_⟩
      change Real.logb 2 (f (toSig (Raw.maskDiagonal ℂ s.val (Fin 2)))) = g s
      rw [mask_le f hf.2.2.2.1 s.val s.property, hg]
    · rintro ⟨φ,rfl⟩
      refine ⟨coordEval φ,coord_eval_point φ,fun s => ?_⟩
      change Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal ℂ s.val (Fin 2))) : ℝ) = _
      rw [← coord_eval_toSig, mask_le (coordEval φ) (coord_eval_mono φ) s.val s.property]
  rw [rangeF]
  exact isCompact_range continuousF

end OMA.PlanarInterval

theorem OMA.solution : OMA.R_Erdos20_erdos_20_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
  exact OMA.PlanarInterval.compact_mask_vectors

/-
Original openai/math license

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
