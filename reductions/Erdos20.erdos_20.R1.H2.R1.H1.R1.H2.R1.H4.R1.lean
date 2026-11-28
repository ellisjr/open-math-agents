import OMAReductions.R_Erdos20_erdos_20_R1_H2_R1_H1_R1_H2_R1

/-!
# Finite pair distances and compactness of planar spectral prices

A single finite planar configuration asks for one spectral point realizing its pair distances,
up to scale. This is the finite geometric consequence of the non-tree construction in
OpenAI's Euclidean geometry in the asymptotic spectrum of tensors. The second hypothesis
asks for bounded prices only on each finite patch and the third for compactness of
the mask-price vectors of one fixed set of sites. The proof glues the patches by
compactness of a product of closed intervals. It uses the undivided mask equation
until the final step, when a pair of distinct sites bounds the denominator away from zero.
-/

namespace OMA.R_Erdos20_erdos_20_R1_H2_R1_H1_R1_H2_R1_H4_R1

def H1 : Prop :=
let T := fun J : Type => Σ d : J → ℕ, (∀ j, Fin (d j)) → ℂ
 let E := EuclideanSpace ℝ (Fin 2)
 let P : ∀ (J : Type) [Fintype J] [DecidableEq J], (T J → ℝ) → Prop := fun J _ _ Φ =>
 (∀ X, 0 ≤ Φ X) ∧ Φ ⟨fun _ => 1, fun _ => 1⟩ = 1 ∧ (∀ X : T J, (∀ z, X.2 z = 0) → Φ X = 0) ∧
 (∀ X Y : T J, (∃ A : ∀ j, Matrix (Fin (Y.1 j)) (Fin (X.1 j)) ℂ, ∀ y, Y.2 y = ∑ z, (∏ j, A j (y j) (z j)) * X.2 z) → Φ Y ≤ Φ X) ∧
 (∀ X Y : T J, Φ ⟨fun j => X.1 j * Y.1 j, fun z => X.2 (fun j => (finProdFinEquiv.symm (z j)).1) * Y.2 (fun j => (finProdFinEquiv.symm (z j)).2)⟩ = Φ X * Φ Y) ∧
 ∀ X Y : T J, Φ ⟨fun j => X.1 j + Y.1 j, fun z => if h : ∀ j, (z j : ℕ) < X.1 j then X.2 (fun j => ⟨z j, h j⟩)
 else if h' : ∀ j, X.1 j ≤ z j then Y.2 (fun j => ⟨z j - X.1 j, by have h2 : (z j : ℕ) < X.1 j + Y.1 j := (z j).2; have := h' j; omega⟩) else 0⟩ = Φ X + Φ Y
 let W : ∀ {J : Type} [DecidableEq J], (T J → ℝ) → J → J → ℝ :=
 fun Φ s t => Real.logb 2 (Φ ⟨fun j => if j = s ∨ j = t then 2 else 1, fun y => if (y s : ℕ) = y t then 1 else 0⟩)
 (∀ (I : Type) [Fintype I] [DecidableEq I] Φ, P I Φ → ∀ (a b : I) (x y : ℝ), 0 ≤ x → 0 ≤ y → x + y = W Φ a b →
 ∃ Ψ, P (Option I) Ψ ∧ (∀ X : T I, Ψ ⟨fun o => o.elim 1 X.1, fun z => X.2 (fun i => z (some i))⟩ = Φ X) ∧ W Ψ none (some a) = x ∧ W Ψ none (some b) = y) ∧
 (∀ (J : Type) [Fintype J] [DecidableEq J] Φ, P J Φ → ∀ (a b c d z w : J) (u : ℝ), 0 ≤ u → u ≤ 1 →
 W Φ a z = u * W Φ a b → W Φ z b = (1-u) * W Φ a b → W Φ c w = u * W Φ c d → W Φ w d = (1-u) * W Φ c d → W Φ z w ≤ (1-u) * W Φ a c + u * W Φ b d) →
 ∀ (J : Type) [Fintype J] [DecidableEq J] Φ (a b c e : J), P J Φ → max (W Φ a c + W Φ b e) (W Φ a e + W Φ b c) < W Φ a b + W Φ c e →
 ∀ (I : Type) [Fintype I] [DecidableEq I] [Nontrivial I] (e : I ↪ E), ∃ Ψ c, P I Ψ ∧ 0 < c ∧ ∀ i j, c * W Ψ i j = dist (e i) (e j)

def H2 : Prop :=
let T := fun J : Type => Σ d : J → ℕ, (∀ j, Fin (d j)) → ℂ
 let E := EuclideanSpace ℝ (Fin 2)
 let P : ∀ (J : Type) [Fintype J] [DecidableEq J], (T J → ℝ) → Prop := fun J _ _ Φ =>
 (∀ X, 0 ≤ Φ X) ∧ Φ ⟨fun _ => 1, fun _ => 1⟩ = 1 ∧ (∀ X : T J, (∀ z, X.2 z = 0) → Φ X = 0) ∧
 (∀ X Y : T J, (∃ A : ∀ j, Matrix (Fin (Y.1 j)) (Fin (X.1 j)) ℂ, ∀ y, Y.2 y = ∑ z, (∏ j, A j (y j) (z j)) * X.2 z) → Φ Y ≤ Φ X) ∧
 (∀ X Y : T J, Φ ⟨fun j => X.1 j * Y.1 j, fun z => X.2 (fun j => (finProdFinEquiv.symm (z j)).1) * Y.2 (fun j => (finProdFinEquiv.symm (z j)).2)⟩ = Φ X * Φ Y) ∧
 ∀ X Y : T J, Φ ⟨fun j => X.1 j + Y.1 j, fun z => if h : ∀ j, (z j : ℕ) < X.1 j then X.2 (fun j => ⟨z j, h j⟩)
 else if h' : ∀ j, X.1 j ≤ z j then Y.2 (fun j => ⟨z j - X.1 j, by have h2 : (z j : ℕ) < X.1 j + Y.1 j := (z j).2; have := h' j; omega⟩) else 0⟩ = Φ X + Φ Y
 let W : ∀ {J : Type} [DecidableEq J], (T J → ℝ) → J → J → ℝ :=
 fun Φ s t => Real.logb 2 (Φ ⟨fun j => if j = s ∨ j = t then 2 else 1, fun y => if (y s : ℕ) = y t then 1 else 0⟩)
 (∀ (I : Type) [Fintype I] [DecidableEq I] [Nontrivial I] (e : I ↪ E), ∃ Ψ c, P I Ψ ∧ 0 < c ∧ ∀ i j, c * W Ψ i j = dist (e i) (e j)) →
 ∃ b : Finset E → ℝ, ∀ B : Finset E, ∃ f : Finset E → ℝ,
 (∀ S, f S ∈ Set.Icc 0 (b S)) ∧ Monotone f ∧ (∀ x ∈ B, ∀ y ∈ B, f {x,y} = dist x y) ∧
 ∀ (I : Type) [Fintype I] [DecidableEq I] [Nontrivial I] (e : I ↪ E), Finset.univ.image e ⊆ B → ∃ Ψ, P I Ψ ∧
 ∀ S : Finset I, S.Nonempty → f (S.image e) = f (Finset.univ.image e) * Real.logb 2 (Ψ ⟨fun i => if i ∈ S then 2 else 1, fun z => if ∀ i ∈ S, ∀ j ∈ S, (z i : ℕ) = z j then 1 else 0⟩)

def H3 : Prop :=
let T := fun J : Type => Σ d : J → ℕ, (∀ j, Fin (d j)) → ℂ
 let P : ∀ (J : Type) [Fintype J] [DecidableEq J], (T J → ℝ) → Prop := fun J _ _ Φ =>
 (∀ X, 0 ≤ Φ X) ∧ Φ ⟨fun _ => 1, fun _ => 1⟩ = 1 ∧ (∀ X : T J, (∀ z, X.2 z = 0) → Φ X = 0) ∧
 (∀ X Y : T J, (∃ A : ∀ j, Matrix (Fin (Y.1 j)) (Fin (X.1 j)) ℂ, ∀ y, Y.2 y = ∑ z, (∏ j, A j (y j) (z j)) * X.2 z) → Φ Y ≤ Φ X) ∧
 (∀ X Y : T J, Φ ⟨fun j => X.1 j * Y.1 j, fun z => X.2 (fun j => (finProdFinEquiv.symm (z j)).1) * Y.2 (fun j => (finProdFinEquiv.symm (z j)).2)⟩ = Φ X * Φ Y) ∧
 ∀ X Y : T J, Φ ⟨fun j => X.1 j + Y.1 j, fun z => if h : ∀ j, (z j : ℕ) < X.1 j then X.2 (fun j => ⟨z j, h j⟩)
 else if h' : ∀ j, X.1 j ≤ z j then Y.2 (fun j => ⟨z j - X.1 j, by have h2 : (z j : ℕ) < X.1 j + Y.1 j := (z j).2; have := h' j; omega⟩) else 0⟩ = Φ X + Φ Y
 ∀ (I : Type) [Fintype I] [DecidableEq I] [Nontrivial I],
 IsCompact {g : ({S : Finset I // S.Nonempty} → ℝ) | ∃ Ψ, P I Ψ ∧ ∀ s,
 let S := s.val
 g s = Real.logb 2 (Ψ ⟨fun i => if i ∈ S then 2 else 1, fun z => if ∀ i ∈ S, ∀ j ∈ S, (z i : ℕ) = z j then 1 else 0⟩)}

lemma closed_forall_tests {X : Type*} [TopologicalSpace X] {ι : Sort*}
    (P : ι → X → Prop) (h : ∀ i, IsClosed {x | P i x}) : IsClosed {x | ∀ i, P i x} := by
  convert isClosed_iInter h using 1
  ext x
  simp

/-- Project a closed system of scaled coordinate equalities along its compact vector factor. -/
lemma closed_scaled_evaluations {ι κ : Type*} (V : Set (ι → ℝ)) (hV : IsCompact V)
    (p : ι → κ) (k : κ) : IsClosed {f : κ → ℝ |
      ∃ v ∈ V, ∀ i, f (p i) = f k * v i} := by
  letI : CompactSpace V := isCompact_iff_compactSpace.mp hV
  let Z : Set ((κ → ℝ) × V) := {q | ∀ i, q.1 (p i) = q.1 k * q.2.val i}
  have hZ : IsClosed Z := closed_forall_tests _ fun i => isClosed_eq
    ((continuous_apply (p i)).comp continuous_fst)
    (((continuous_apply k).comp continuous_fst).mul
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)))
  have hp := isClosedMap_fst_of_compactSpace (X := κ → ℝ) (Y := V) Z hZ
  convert hp using 1
  ext f
  constructor
  · rintro ⟨v,hv,h⟩
    exact ⟨(f,⟨v,hv⟩),h,rfl⟩
  · rintro ⟨⟨f,v⟩,h,rfl⟩
    exact ⟨v.val,v.property,h⟩

/-- Closed tests on finite patches have a common bounded solution. -/
lemma glue_bounded_tests {E : Type*} [DecidableEq E] (b : Finset E → ℝ)
    (R : Finset E → Set (Finset E → ℝ)) (hclosed : ∀ B, IsClosed (R B))
    (hanti : Antitone R) (hfinite : ∀ B, ∃ f ∈ Set.Icc (0 : Finset E → ℝ) b, f ∈ R B) :
    ∃ f, ∀ B, f ∈ R B := by
  let Q (B : Finset E) := Set.Icc (0 : Finset E → ℝ) b ∩ R B
  obtain ⟨f,hf⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed Q
    (fun A B => ⟨A ∪ B, Set.inter_subset_inter_right _ (hanti Finset.subset_union_left),
      Set.inter_subset_inter_right _ (hanti Finset.subset_union_right)⟩)
    (fun B => by obtain ⟨f,hb,hf⟩ := hfinite B; exact ⟨f,hb,hf⟩)
    (fun B => isCompact_Icc.inter_right (hclosed B)) (fun B => isClosed_Icc.inter (hclosed B))
  exact ⟨f,fun B => (Set.mem_iInter.mp hf B).2⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos20_erdos_20_R1_H2_R1_H1_R1_H2_R1.H4 := by
  classical
  intro h1 h2 h3 hinter J _ _ Φ a b c e hΦ hbad
  obtain ⟨bound, hfin⟩ := h2 (h1 hinter J Φ a b c e hΦ hbad)
  let T := fun J : Type => Σ d : J → ℕ, (∀ j, Fin (d j)) → ℂ
  let E := EuclideanSpace ℝ (Fin 2)
  let P : ∀ (J : Type) [Fintype J] [DecidableEq J], (T J → ℝ) → Prop := fun J _ _ Φ =>
  (∀ X, 0 ≤ Φ X) ∧ Φ ⟨fun _ => 1, fun _ => 1⟩ = 1 ∧ (∀ X : T J, (∀ z, X.2 z = 0) → Φ X = 0) ∧
  (∀ X Y : T J, (∃ A : ∀ j, Matrix (Fin (Y.1 j)) (Fin (X.1 j)) ℂ, ∀ y, Y.2 y = ∑ z, (∏ j, A j (y j) (z j)) * X.2 z) → Φ Y ≤ Φ X) ∧
  (∀ X Y : T J, Φ ⟨fun j => X.1 j * Y.1 j, fun z => X.2 (fun j => (finProdFinEquiv.symm (z j)).1) * Y.2 (fun j => (finProdFinEquiv.symm (z j)).2)⟩ = Φ X * Φ Y) ∧
  ∀ X Y : T J, Φ ⟨fun j => X.1 j + Y.1 j, fun z => if h : ∀ j, (z j : ℕ) < X.1 j then X.2 (fun j => ⟨z j, h j⟩)
  else if h' : ∀ j, X.1 j ≤ z j then Y.2 (fun j => ⟨z j - X.1 j, by have h2 : (z j : ℕ) < X.1 j + Y.1 j := (z j).2; have := h' j; omega⟩) else 0⟩ = Φ X + Φ Y
  let V (I : Type) [Fintype I] [DecidableEq I] : Set ({S : Finset I // S.Nonempty} → ℝ) :=
    {g | ∃ Ψ, P I Ψ ∧ ∀ s, let S := s.val
      g s = Real.logb 2 (Ψ ⟨fun i => if i ∈ S then 2 else 1, fun z =>
        if ∀ i ∈ S, ∀ j ∈ S, (z i : ℕ) = z j then 1 else 0⟩)}
  let R (B : Finset E) : Set (Finset E → ℝ) := {f | Monotone f ∧
    (∀ x ∈ B, ∀ y ∈ B, f {x,y} = dist x y) ∧
    ∀ (I : Type) [Fintype I] [DecidableEq I] [Nontrivial I] (x : I ↪ E),
      Finset.univ.image x ⊆ B → ∃ g ∈ V I, ∀ s : {S : Finset I // S.Nonempty},
        f (s.val.image x) = f (Finset.univ.image x) * g s}
  have hr (B : Finset E) : IsClosed (R B) := by
    apply IsClosed.inter
    · exact closed_forall_tests _ fun A => closed_forall_tests _ fun C => closed_forall_tests _ fun _ =>
        isClosed_le (continuous_apply A) (continuous_apply C)
    apply IsClosed.inter
    · exact closed_forall_tests _ fun x => closed_forall_tests _ fun _ =>
        closed_forall_tests _ fun y => closed_forall_tests _ fun _ =>
        isClosed_eq (continuous_apply {x,y}) continuous_const
    repeat' apply closed_forall_tests _; intro
    apply closed_scaled_evaluations
    apply h3
  have ha : Antitone R := by
    intro A B h f hf
    exact ⟨hf.1, fun x hx y hy => hf.2.1 x (h hx) y (h hy),
      fun I _ _ _ x hsub => hf.2.2 I x (hsub.trans h)⟩
  obtain ⟨δ,hδ⟩ := glue_bounded_tests bound R hr ha (by
    intro B
    obtain ⟨f,hb,hm,hp,hs⟩ := hfin B
    refine ⟨f,⟨fun S => (hb S).1, fun S => (hb S).2⟩,hm,hp,?_⟩
    intro I _ _ _ x hsub
    obtain ⟨Ψ,hΨ,hw⟩ := hs I x hsub
    let g (s : {S : Finset I // S.Nonempty}) := Real.logb 2 (Ψ ⟨fun i => if i ∈ s.val then 2 else 1,
      fun z => if ∀ i ∈ s.val, ∀ j ∈ s.val, (z i : ℕ) = z j then 1 else 0⟩)
    exact ⟨g,⟨Ψ,hΨ,fun _ => rfl⟩,fun s => hw s.val s.property⟩)
  have hm := (hδ ∅).1
  have hp (p q : E) : δ {p,q} = dist p q := (hδ {p,q}).2.1 p (by simp) q (by simp)
  refine ⟨δ,hm,hp,?_⟩
  intro I _ _ _ x
  obtain ⟨g,⟨Ψ,hΨ,hg⟩,hw⟩ := (hδ (Finset.univ.image x)).2.2 I x (Finset.Subset.refl _)
  obtain ⟨i,j,hij⟩ := exists_pair_ne I
  have hsub : ({x i,x j} : Finset E) ⊆ Finset.univ.image x := by
    simp [Finset.insert_subset_iff, Finset.mem_image]
  have hd := (dist_pos.mpr (x.injective.ne hij)).trans_le ((hp _ _).symm.le.trans (hm hsub))
  refine ⟨Ψ,hΨ,fun S hS => ?_⟩
  apply (eq_div_iff hd.ne').mpr
  have hv := hw ⟨S,hS⟩
  rw [mul_comm, ← hg ⟨S,hS⟩]
  exact hv.symm

end OMA.R_Erdos20_erdos_20_R1_H2_R1_H1_R1_H2_R1_H4_R1
