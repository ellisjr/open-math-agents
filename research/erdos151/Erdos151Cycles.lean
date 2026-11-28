import OMAReductions.R_Erdos151_erdos_151_R3
import Mathlib

/-!
# Erdős 151 for components with one cycle or a shared cycle vertex

The edges in three triangles are marked. Strict Hall on triangle-edge incidences
proves the original clique-transversal bound when the marked graph is 3-degenerate.
The component theorems use Mathlib simple cycles, with equality of their traced
subgraphs independent of their starting points. The last three theorems count
and protect a selected neighborhood through distance two.

The Ramsey and guarded deletion lemmas are imported from the merged R3 reduction.
Project notes 169500 and 181799 record the development under the handle ellisjr.
-/

namespace Erdos151.Cycle

open Finset SimpleGraph
open scoped Classical

/-- A family with strictly more variables than clauses in every nonempty subfamily
admits a coloring in which every clause contains opposite colors. -/
theorem color_of_strict_hall {I E : Type*} [Fintype I] [DecidableEq E]
    (p : I → Finset E) (strict : ∀ s : Finset I, s.Nonempty → s.card < (s.biUnion p).card) :
    ∃ c : E → Bool, ∀ i, ∃ x ∈ p i, ∃ y ∈ p i, c x ≠ c y := by
  classical
  have hall (s : Finset I) : s.card ≤ (s.biUnion p).card := by
    rcases s.eq_empty_or_nonempty with rfl | ne
    · simp
    · exact (strict s ne).le
  obtain ⟨f, inj, mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' p).mp hall
  have extend (s : Finset I) (c : E → Bool) : ∃ d : E → Bool,
      (∀ x ∉ s.image f, d x = c x) ∧ ∀ i ∈ s, ∃ x ∈ p i, ∃ y ∈ p i, d x ≠ d y := by
    induction s using Finset.strongInductionOn generalizing c with
    | _ s ih =>
      rcases s.eq_empty_or_nonempty with rfl | ne
      · exact ⟨c, by simp, by simp⟩
      have hlt : (s.image f).card < (s.biUnion p).card := (card_image_le).trans_lt (strict s ne)
      obtain ⟨x, hx, fresh⟩ := exists_mem_notMem_of_card_lt_card hlt
      obtain ⟨i, hi, xi⟩ := mem_biUnion.mp hx
      let old : E → Bool := fun y => if y = f i then !(c x) else c y
      obtain ⟨d, keep, colored⟩ := ih (s.erase i) (erase_ssubset hi) old
      have subimg : (s.erase i).image f ⊆ s.image f := image_subset_image (erase_subset i s)
      have fi : f i ∉ (s.erase i).image f := by
        rintro h
        obtain ⟨j, hj, eq⟩ := mem_image.mp h
        exact (mem_erase.mp hj).1 (inj eq)
      refine ⟨d, ?_, ?_⟩
      · intro y hy
        rw [keep y (fun h => hy (subimg h))]
        have yn : y ≠ f i := fun eq => hy (eq ▸ mem_image_of_mem f hi)
        simp [old, yn]
      · intro j hj
        by_cases eq : j = i
        · subst j
          refine ⟨f i, mem i, x, xi, ?_⟩
          rw [keep _ fi, keep _ (fun h => fresh (subimg h))]
          have xn : x ≠ f i := fun eq => fresh (eq ▸ mem_image_of_mem f hi)
          simp [old, xn]
        · exact colored j (mem_erase.mpr ⟨eq, hj⟩)
  obtain ⟨c, _, hc⟩ := extend univ (fun _ => false)
  exact ⟨c, fun i => hc i (mem_univ _)⟩

/-- For a three-uniform family of maximum multiplicity three, one strict column
in every subfamily suffices for the strict Hall condition. -/
theorem strict_of_sparse_triples {I E : Type*} [Fintype I] [DecidableEq E]
    (p : I → Finset E) (three : ∀ i, (p i).card = 3)
    (cap : ∀ (s : Finset I) (e : E), (s.filter fun i => e ∈ p i).card ≤ 3)
    (defect : ∀ s : Finset I, s.Nonempty → ∃ e ∈ s.biUnion p,
      (s.filter fun i => e ∈ p i).card < 3) :
    ∀ s : Finset I, s.Nonempty → s.card < (s.biUnion p).card := by
  classical
  intro s hne
  let u := s.biUnion p
  let r (i : I) (e : E) := e ∈ p i
  have row (i) (hi : i ∈ s) : u.bipartiteAbove r i = p i := by
    ext x
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hi,h⟩,h⟩⟩
  obtain ⟨e, he, low⟩ := defect s hne
  have count : s.card * 3 < u.card * 3 := calc
    s.card * 3 = ∑ i ∈ s, (u.bipartiteAbove r i).card := by
      simpa using (sum_congr rfl (fun i hi => (row i hi ▸ three i).symm) :
        (∑ _i ∈ s, 3) = ∑ i ∈ s, (u.bipartiteAbove r i).card)
    _ = ∑ x ∈ u, (s.bipartiteBelow r x).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    _ < ∑ _x ∈ u, 3 := sum_lt_sum (fun x _ => cap s x) ⟨e,he,low⟩
    _ = _ := by simp
  change s.card < u.card
  omega

/-- The third vertex determines a triangle on a fixed pair. -/
lemma count_pair_through {I V : Type*} [DecidableEq V]
    (t : I → Finset V) (inj : Function.Injective t) (ht : ∀ i, (t i).card = 3)
    (s : Finset I) (x y : V) (xy : x ≠ y) (W : Finset V)
    (third : ∀ i ∈ s, x ∈ t i → y ∈ t i → ∀ z ∈ t i, z ≠ x → z ≠ y → z ∈ W) :
    (s.filter fun i => {x,y} ∈ (t i).powersetCard 2).card ≤ W.card := by
  classical
  apply le_trans _ (card_image_le (f := fun z => insert z ({x,y} : Finset V)) (s := W))
  apply card_le_card_of_injOn t _ inj.injOn
  intro i hi
  obtain ⟨his, pairIn⟩ := mem_filter.mp hi
  have sub := (mem_powersetCard.mp pairIn).1
  have hx := sub (mem_insert_self x {y})
  have hy := sub (mem_insert_of_mem (mem_singleton_self y))
  have lt : ({x,y} : Finset V).card < (t i).card := by simp [xy, ht]
  obtain ⟨z, hz, nz⟩ := exists_mem_notMem_of_card_lt_card lt
  have zw := third i his hx hy z hz (fun h => nz (h ▸ mem_insert_self _ _))
    (fun h => nz (h ▸ mem_insert_of_mem (mem_singleton_self _)))
  apply mem_image.mpr ⟨z, zw, ?_⟩
  apply eq_of_subset_of_card_le (insert_subset hz sub)
  simp [ht, nz, xy]

/-- The strict column follows from a vertex with at most three marked neighbors
in every nonempty vertex set. Equality would give it four distinct marked neighbors. -/
theorem strict_triangle_family {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (t : I → Finset V) (inj : Function.Injective t)
    (tri : ∀ i, G.IsNClique 3 (t i))
    (cap : ∀ x y, G.Adj x y → ((univ.filter (G.Adj x)).filter (G.Adj y)).card ≤ 3)
    (peel : ∀ W : Finset V, W.Nonempty → ∃ x ∈ W,
      (W.filter fun y => G.Adj x y ∧ 3 ≤ ((univ.filter (G.Adj x)).filter (G.Adj y)).card).card ≤ 3) :
    ∀ s : Finset I, s.Nonempty → s.card < (s.biUnion fun i => (t i).powersetCard 2).card := by
  classical
  let p (i : I) := (t i).powersetCard 2
  let common (x y : V) := (univ.filter (G.Adj x)).filter (G.Adj y)
  have sizes (i) : (t i).card = 3 := (tri i).card_eq
  have pairLe (s : Finset I) (x y : V) (hne : x ≠ y) :
      (s.filter fun i => {x,y} ∈ p i).card ≤ (common x y).card := by
    apply count_pair_through t inj sizes s x y hne
    intro i _ hx hy z hz zx zy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (tri i).isClique hx hz zx.symm⟩,
      (tri i).isClique hy hz zy.symm⟩
  apply strict_of_sparse_triples p
  · intro i
    simp [p, sizes]
  · intro s e
    by_cases ne : (s.filter fun i => e ∈ p i).Nonempty
    · obtain ⟨i, hi⟩ := ne
      obtain ⟨sub, size⟩ := mem_powersetCard.mp (mem_filter.mp hi).2
      obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp size
      have adj := (tri i).isClique (sub (mem_insert_self _ _))
        (sub (mem_insert_of_mem (mem_singleton_self _))) xy
      exact (pairLe s x y xy).trans (cap x y adj)
    · rw [not_nonempty_iff_eq_empty.mp ne]
      simp
  · intro s ne
    by_contra! dense
    let W := s.biUnion t
    obtain ⟨i, hi⟩ := ne
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (t i).card by rw [sizes]; decide)
    obtain ⟨v, hv, few⟩ := peel W ⟨w, mem_biUnion.mpr ⟨i,hi,hw⟩⟩
    let N := W.filter fun y => G.Adj v y ∧ 3 ≤ (common v y).card
    change N.card ≤ 3 at few
    have mark (j) (hj : j ∈ s) (vj : v ∈ t j) (x) (xj : x ∈ t j) (vx : v ≠ x) : x ∈ N := by
      have edge : {v,x} ∈ p j := mem_powersetCard.mpr ⟨insert_subset vj (singleton_subset_iff.mpr xj), by simp [vx]⟩
      have lower := dense {v,x} (mem_biUnion.mpr ⟨j,hj,edge⟩)
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,hj,xj⟩, (tri j).isClique vj xj vx,
        lower.trans (pairLe s v x vx)⟩
    obtain ⟨j, hj, vj⟩ := mem_biUnion.mp hv
    obtain ⟨x, xj, xv⟩ := exists_mem_notMem_of_card_lt_card
      (show ({v} : Finset V).card < (t j).card by simp [sizes])
    have vx : v ≠ x := (show x ≠ v by simpa using xv).symm
    have xin := mark j hj vj x xj vx
    have edge : {v,x} ∈ p j := mem_powersetCard.mpr ⟨insert_subset vj (singleton_subset_iff.mpr xj), by simp [vx]⟩
    have lower := dense {v,x} (mem_biUnion.mpr ⟨j,hj,edge⟩)
    have upper := count_pair_through t inj sizes s v x vx (N.erase x) (by
      intro k hk vk _ z zk zv zx
      exact mem_erase.mpr ⟨zx, mark k hk vk z zk zv.symm⟩)
    change (s.filter fun i => {v,x} ∈ p i).card ≤ (N.erase x).card at upper
    rw [card_erase_of_mem xin] at upper
    omega

/-- A condition on triangle families alone suffices, even without a bound on
the number of triangles per edge. Each family must use more edges than triangles. -/
theorem bound_of_strict_triangle_hall {n : ℕ} (G : SimpleGraph (Fin n))
    (strict : ∀ s : Finset ↥(G.cliqueFinset 3), s.Nonempty →
      s.card < (s.biUnion fun i => i.val.powersetCard 2).card) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  classical
  let I := ↥(G.cliqueFinset 3)
  obtain ⟨c, hc⟩ := color_of_strict_hall (fun i : I => i.val.powersetCard 2) strict
  have both (q : Finset (Fin n)) (hq : G.IsNClique 3 q) (b : Bool) :
      ∃ e ∈ q.powersetCard 2, c e = b := by
    obtain ⟨e, he, d, hd, diff⟩ := hc ⟨q, mem_cliqueFinset_iff.mpr hq⟩
    by_cases eq : c e = b
    · exact ⟨e, he, eq⟩
    · exact ⟨d, hd, by cases h₁ : c e <;> cases h₂ : c d <;> cases b <;> simp_all⟩
  let F : SimpleGraph (Fin n) := {
    Adj := fun x y => G.Adj x y ∧ (c {x,y} = true ∨ G.IsBigMaximalClique {x,y})
    symm := ⟨by intro x y h; refine ⟨h.1.symm, ?_⟩; rw [pair_comm y x]; exact h.2⟩
    loopless := ⟨fun x h => G.irrefl h.1⟩ }
  have sub : F ≤ G := fun _ _ h => h.1
  apply OMA.R_Erdos151_erdos_151_R3.bound_of_hitting G F
  · intro q hq
    have gq := IsNClique.mono sub hq
    obtain ⟨e, he, blue⟩ := both q gq false
    obtain ⟨inside, size⟩ := mem_powersetCard.mp he
    obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp size
    have red := hq.isClique (inside (mem_insert_self _ _))
      (inside (mem_insert_of_mem (mem_singleton_self _))) xy
    rcases red.2 with clash | maximal
    · simp [blue] at clash
    · have small := card_le_card (maximal.1.2 gq.isClique inside)
      simp [hq.card_eq, xy] at small
  · intro q hq
    by_cases size : q.card = 2
    · obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp size
      have hx : x ∈ ({x,y} : Finset (Fin n)) := by simp
      have hy : y ∈ ({x,y} : Finset (Fin n)) := by simp
      exact ⟨x,hx,y,hy,hq.1.1 hx hy xy,Or.inr hq⟩
    · have large := hq.2
      obtain ⟨u, uq, three⟩ := exists_subset_card_eq (show 3 ≤ q.card by omega)
      have cl : G.IsNClique 3 u := ⟨fun _ hx _ hy ne => hq.1.1 (uq hx) (uq hy) ne, three⟩
      obtain ⟨e, he, red⟩ := both u cl true
      obtain ⟨inside, size⟩ := mem_powersetCard.mp he
      obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp size
      have hx := uq (inside (mem_insert_self _ _))
      have hy := uq (inside (mem_insert_of_mem (mem_singleton_self _)))
      exact ⟨x,hx,y,hy,hq.1.1 hx hy xy,Or.inl red⟩

/-- If the edges in three triangles form a 3-degenerate graph, the original
clique-transversal inequality holds at every order. -/
theorem bound_of_marked_degeneracy_three {n : ℕ} (G : SimpleGraph (Fin n))
    (cap : ∀ x y, G.Adj x y → ((univ.filter (G.Adj x)).filter (G.Adj y)).card ≤ 3)
    (peel : ∀ W : Finset (Fin n), W.Nonempty → ∃ x ∈ W,
      (W.filter fun y => G.Adj x y ∧ 3 ≤ ((univ.filter (G.Adj x)).filter (G.Adj y)).card).card ≤ 3) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  classical
  apply bound_of_strict_triangle_hall G
  exact strict_triangle_family G (fun i : ↥(G.cliqueFinset 3) => i.val) Subtype.val_injective
    (fun i => mem_cliqueFinset_iff.mp i.property) cap peel

/-- An edge surplus of one in each tested induced vertex set allows a connected
pair of cycles, including a figure-eight. The sum counts each marked edge twice. -/
theorem bound_of_one_extra_marked_edge {n : ℕ} (G : SimpleGraph (Fin n))
    (cap : ∀ x y, G.Adj x y → ((univ.filter (G.Adj x)).filter (G.Adj y)).card ≤ 3)
    (sparse : ∀ W : Finset (Fin n), (∑ x ∈ W, (W.filter fun y => G.Adj x y ∧
      3 ≤ ((univ.filter (G.Adj x)).filter (G.Adj y)).card).card) ≤ 2 * W.card + 2) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  classical
  apply bound_of_marked_degeneracy_three G cap
  intro W ne
  by_contra! high
  obtain ⟨x, hx⟩ := ne
  have atLeast := high x hx
  have large := atLeast.trans_le (card_filter_le W _)
  have total := sum_le_sum (fun v (hv : v ∈ W) => Nat.succ_le_of_lt (high v hv))
  simp only [sum_const, smul_eq_mul] at total
  have upper := sparse W
  omega

/-- Finite pseudoforests are exactly the graphs with at most as many edges as
vertices in every induced subgraph. This degree sum counts each edge twice. -/
theorem bound_of_pseudoforest {n : ℕ} (G : SimpleGraph (Fin n))
    (cap : ∀ x y, G.Adj x y → ((univ.filter (G.Adj x)).filter (G.Adj y)).card ≤ 3)
    (pseudo : ∀ W : Finset (Fin n), (∑ x ∈ W, (W.filter fun y => G.Adj x y ∧
      3 ≤ ((univ.filter (G.Adj x)).filter (G.Adj y)).card).card) ≤ 2 * W.card) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n :=
  bound_of_one_extra_marked_edge G cap fun W => (pseudo W).trans (by omega)

/-- The simple graph consisting of the edges in at least three triangles. -/
noncomputable def markedGraph {V : Type*} [Fintype V] (G : SimpleGraph V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ 3 ≤ ((univ.filter (G.Adj x)).filter (G.Adj y)).card
  symm := ⟨by
    intro x y h
    refine ⟨h.1.symm, ?_⟩
    have eq : (univ.filter (G.Adj y)).filter (G.Adj x) = (univ.filter (G.Adj x)).filter (G.Adj y) := by
      ext z
      simp [and_comm]
    rw [eq]
    exact h.2⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

/-- All neighbors of one endpoint of a longest path in a forest coincide. -/
lemma forest_endpoint {V : Type*} [Finite V] [Nonempty V] (D : SimpleGraph V)
    (forest : D.IsAcyclic) : ∃ u a : V, ∀ y, D.Adj u y → y = a := by
  obtain ⟨u,v,p,path,longest⟩ := Walk.exists_isPath_forall_isPath_length_le_length D
  refine ⟨u,p.snd,fun y hy => forest.eq_snd_of_adj_start path hy ?_⟩
  by_contra h
  have bad := longest _ _ (p.cons hy.symm) (path.cons h)
  simp at bad

/-- Each component may have two vertices whose deletion makes it acyclic.
This implies the degree-three deletion criterion even on arbitrary vertex subsets. -/
lemma low_degree_of_component_feedback {V : Type*} [Fintype V] [DecidableEq V]
    (D : SimpleGraph V) (feedback : ∀ C : D.ConnectedComponent, ∃ K : Finset V,
      K.card ≤ 2 ∧ (D.induce (C.supp \ (K : Set V))).IsAcyclic)
    (W : Finset V) (hne : W.Nonempty) : ∃ x ∈ W, (W.filter (D.Adj x)).card ≤ 3 := by
  classical
  obtain ⟨w, hw⟩ := hne
  let C := D.connectedComponentMk w
  have wc : w ∈ C.supp := rfl
  obtain ⟨K,hK,acy⟩ := feedback C
  let A := W.filter (fun x => x ∈ C.supp ∧ x ∉ K)
  by_cases ne : A.Nonempty
  · let _ : Nonempty ↥A := ⟨⟨ne.choose,ne.choose_spec⟩⟩
    let incl : D.induce (A : Set V) →g D.induce (C.supp \ (K : Set V)) := {
      toFun := fun x => ⟨x.val, (mem_filter.mp x.property).2⟩
      map_rel' := fun h => h }
    have inj : Function.Injective incl := fun _ _ h =>
      Subtype.ext (congrArg (fun z : ↥(C.supp \ (K : Set V)) => z.val) h)
    obtain ⟨u,a,leaf⟩ := forest_endpoint _ (acy.comap incl inj)
    refine ⟨u.val,(mem_filter.mp u.property).1, ?_⟩
    have sub : W.filter (D.Adj u.val) ⊆ insert a.val K := by
      intro y hy
      obtain ⟨yw,uy⟩ := mem_filter.mp hy
      by_cases yk : y ∈ K
      · exact mem_insert_of_mem yk
      · have ya : y ∈ A := mem_filter.mpr ⟨yw,C.mem_supp_of_adj_mem_supp (mem_filter.mp u.property).2.1 uy,yk⟩
        have eq := congrArg Subtype.val (leaf ⟨y,ya⟩ uy)
        exact mem_insert.mpr (Or.inl eq)
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by omega))
  · refine ⟨w,hw,?_⟩
    have sub : W.filter (D.Adj w) ⊆ K := by
      intro y hy
      obtain ⟨yw,wy⟩ := mem_filter.mp hy
      by_contra yk
      exact ne ⟨y, mem_filter.mpr ⟨yw,C.mem_supp_of_adj_mem_supp wc wy,yk⟩⟩
    exact (card_le_card sub).trans (by omega)

/-- A component with at most one cycle becomes acyclic on removing one vertex.
Cycle equality here means equality of the traced subgraphs, so the start and
orientation of a simple cycle are immaterial. -/
lemma feedback_of_one_cycle {V : Type*} [Fintype V] [DecidableEq V] (D : SimpleGraph V)
    (uniqueCycle : ∀ {x y}, D.Reachable x y → ∀ (p : D.Walk x x) (q : D.Walk y y),
      p.IsCycle → q.IsCycle → p.toSubgraph = q.toSubgraph) (C : D.ConnectedComponent) :
    ∃ K : Finset V, K.card ≤ 2 ∧ (D.induce (C.supp \ (K : Set V))).IsAcyclic := by
  classical
  by_cases found : ∃ x ∈ C.supp, ∃ p : D.Walk x x, p.IsCycle
  · obtain ⟨x,xc,p,pc⟩ := found
    refine ⟨{x}, by simp, ?_⟩
    intro y q qc
    let f := (SimpleGraph.Embedding.induce (G := D) (C.supp \ (({x} : Finset V) : Set V))).toHom
    have inj : Function.Injective f := Subtype.val_injective
    have reach : D.Reachable x y.val := ConnectedComponent.exact (xc.trans y.property.1.symm)
    have eq := uniqueCycle reach p (q.map f) pc (qc.map inj)
    have mem := p.start_mem_verts_toSubgraph
    rw [eq] at mem
    have inSupport := (q.map f).mem_verts_toSubgraph.mp mem
    rw [Walk.support_map] at inSupport
    obtain ⟨z, _, eqz⟩ := List.mem_map.mp inSupport
    exact z.property.2 (show z.val ∈ ({x} : Finset V) from mem_singleton.mpr eqz)
  · refine ⟨∅, by simp, ?_⟩
    intro y q qc
    let f := (SimpleGraph.Embedding.induce (G := D) (C.supp \ ((∅ : Finset V) : Set V))).toHom
    exact found ⟨y.val, y.property.1, q.map f, qc.map (show Function.Injective f from Subtype.val_injective)⟩

/-- In particular two cycles in a component may share a vertex. Deleting
their common vertex breaks both, even when trees are attached. -/
theorem bound_of_component_feedback {n : ℕ} (G : SimpleGraph (Fin n))
    (cap : ∀ x y, G.Adj x y → ((univ.filter (G.Adj x)).filter (G.Adj y)).card ≤ 3)
    (feedback : ∀ C : (markedGraph G).ConnectedComponent, ∃ K : Finset (Fin n),
      K.card ≤ 2 ∧ ((markedGraph G).induce (C.supp \ (K : Set (Fin n)))).IsAcyclic) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  apply bound_of_marked_degeneracy_three G cap
  intro W ne
  obtain ⟨v, hv, low⟩ := low_degree_of_component_feedback _ feedback W ne
  refine ⟨v,hv,?_⟩
  apply le_trans _ low
  apply card_le_card
  intro y hy
  obtain ⟨yh, adj, codeg⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨yh, adj, ?_⟩
  apply codeg.trans
  apply card_le_card
  intro z hz
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hz).1).2⟩,
    (mem_filter.mp hz).2⟩

/-- Literal component form: all simple cycles in each marked component trace
the same subgraph. There is no maximum-degree or Ramsey-threshold restriction. -/
theorem bound_of_one_cycle_per_component {n : ℕ} (G : SimpleGraph (Fin n))
    (cap : ∀ x y, G.Adj x y → ((univ.filter (G.Adj x)).filter (G.Adj y)).card ≤ 3)
    (uniqueCycle : ∀ {x y}, (markedGraph G).Reachable x y →
      ∀ (p : (markedGraph G).Walk x x) (q : (markedGraph G).Walk y y),
        p.IsCycle → q.IsCycle → p.toSubgraph = q.toSubgraph) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n :=
  bound_of_component_feedback G cap (feedback_of_one_cycle _ uniqueCycle)

/-- The cycles of each marked component may all pass through one vertex.
In particular this includes two cycles sharing just their junction. -/
theorem bound_of_shared_cycle_vertex {n : ℕ} (G : SimpleGraph (Fin n))
    (cap : ∀ x y, G.Adj x y → ((univ.filter (G.Adj x)).filter (G.Adj y)).card ≤ 3)
    (meet : ∀ C : (markedGraph G).ConnectedComponent, ∃ v : Fin n,
      ∀ x ∈ C.supp, ∀ p : (markedGraph G).Walk x x, p.IsCycle → v ∈ p.support) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  classical
  apply bound_of_component_feedback G cap
  intro C
  obtain ⟨v, common⟩ := meet C
  refine ⟨{v}, by simp, ?_⟩
  intro y q cycle
  let f := (SimpleGraph.Embedding.induce (G := markedGraph G) (C.supp \ (({v} : Finset (Fin n)) : Set (Fin n)))).toHom
  have meets := common (f y) y.property.1 (q.map f) (cycle.map (show Function.Injective f from Subtype.val_injective))
  rw [Walk.support_map] at meets
  obtain ⟨z, _, eqz⟩ := List.mem_map.mp meets
  exact z.property.2 (show z.val ∈ ({v} : Finset (Fin n)) from mem_singleton.mpr eqz)

/-- Keep any selected neighbors of one center. Only the center and the union
of their neighbors outside its closed neighborhood are paid for. -/
theorem two_step_deletion {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (S : Finset (Fin n)) (near : ∀ x ∈ S, G.Adj v x) :
    let X := univ.filter fun z => z ≠ v ∧ ¬ G.Adj v z ∧ ∃ x ∈ S, G.Adj x z
    ∃ e : Fin (n - (S.card + 1 + X.card)) ↪ Fin n,
      G.cliqueTransversalNumber ≤ (G.comap e).cliqueTransversalNumber + (1 + X.card) := by
  classical
  intro X
  let D := insert v X
  let B := S ∪ D
  have vX : v ∉ X := fun h => (mem_filter.mp h).2.1 rfl
  have sep : Disjoint S D := by
    apply Finset.disjoint_left.mpr
    intro x hx hd
    rcases mem_insert.mp hd with rfl | h
    · exact G.irrefl (near _ hx)
    · exact (mem_filter.mp h).2.2.1 (near x hx)
  have price : D.card = 1 + X.card := by simp [D, vX, Nat.add_comm]
  have size : B.card = S.card + 1 + X.card := by
    change (S ∪ D).card = _
    rw [card_union_of_disjoint sep, price]
    omega
  have guarded := OMA.R_Erdos151_erdos_151_R3.common_neighbor_guards G S D sep (by
    intro x hx
    refine ⟨v, near x hx, ?_⟩
    intro y xy vy
    by_cases eq : y = v
    · exact eq ▸ mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, eq, vy, x, hx, xy⟩))
  let W := Bᶜ
  rw [← size]
  have hW : Fintype.card (↥W) = n - B.card := by simp [W]
  let f := Fintype.equivFinOfCardEq hW
  let e := f.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ W))
  have cover (z) (hz : z ∉ B) : ∃ i, e i = z := by
    let a : ↥W := ⟨z, mem_compl.mpr hz⟩
    exact ⟨f a, by simp [e,a]⟩
  refine ⟨e, ?_⟩
  have result := OMA.R_Erdos151_erdos_151_R3.delete_block G S B subset_union_left guarded e cover
  rwa [show B.card - S.card = 1 + X.card by omega] at result

/-- The four marked neighbors at a shared vertex can be kept together whenever
the remaining order pays the indicated Ramsey gap. -/
theorem four_neighbor_gap {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (S : Finset (Fin n)) (four : S.card = 4) (near : ∀ x ∈ S, G.Adj v x)
    (smaller : ∀ m < n, ∀ F : SimpleGraph (Fin m), F.cliqueTransversalNumber ≤ m - Erdos151.H m) :
    let X := univ.filter fun z => z ≠ v ∧ ¬ G.Adj v z ∧ ∃ x ∈ S, G.Adj x z
    Erdos151.H n ≤ 4 + Erdos151.H (n - (5 + X.card)) →
      G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  classical
  intro X gap
  have reduction := two_step_deletion G v S near
  change ∃ e : Fin (n - (S.card+1+X.card)) ↪ Fin n,
    G.cliqueTransversalNumber ≤ (G.comap e).cliqueTransversalNumber + (1+X.card) at reduction
  rw [four] at reduction
  obtain ⟨e, bound⟩ := reduction
  have dis : Disjoint S (insert v X) := by
    apply Finset.disjoint_left.mpr
    intro x hx hz
    rcases mem_insert.mp hz with rfl | h
    · exact G.irrefl (near _ hx)
    · exact (mem_filter.mp h).2.2.1 (near x hx)
  have vx : v ∉ X := fun h => (mem_filter.mp h).2.1 rfl
  have space := card_le_univ (S ∪ insert v X)
  rw [card_union_of_disjoint dis, card_insert_of_notMem vx, four, Fintype.card_fin] at space
  have ih := smaller _ (show n - (5 + X.card) < n by omega) (G.comap e)
  have h := OMA.R_Erdos151_erdos_151_R3.H_le (n - (5 + X.card))
  omega

/-- At a shared vertex, each marked spoke spends one neighbor on the center
and three on common neighbors. Every repeated exterior neighbor is counted exactly. -/
theorem junction_incidence {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (S : Finset (Fin n)) (near : ∀ x ∈ S, G.Adj v x)
    (spokes : ∀ x ∈ S, ((univ.filter (G.Adj v)).filter (G.Adj x)).card = 3) :
    let X := univ.filter fun z => z ≠ v ∧ ¬ G.Adj v z ∧ ∃ x ∈ S, G.Adj x z
    X.card + (∑ z ∈ X, ((S.filter fun x => G.Adj x z).card - 1)) + 4 * S.card =
      ∑ x ∈ S, (univ.filter (G.Adj x)).card := by
  classical
  intro X
  have row (x) (hx : x ∈ S) : (univ.filter (G.Adj x)).card = (X.bipartiteAbove G.Adj x).card + 4 := by
    let N := univ.filter (G.Adj x)
    let C := (univ.filter (G.Adj v)).filter (G.Adj x)
    have vc : v ∉ C := fun h => G.irrefl (mem_filter.mp (mem_filter.mp h).1).2
    have sub : insert v C ⊆ N := by
      apply insert_subset (mem_filter.mpr ⟨mem_univ _, (near _ hx).symm⟩)
      intro z hz
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩
    have four : (insert v C).card = 4 := by rw [card_insert_of_notMem vc, spokes x hx]
    have parts : X.bipartiteAbove G.Adj x = N \ insert v C := by
      ext z
      constructor
      · intro hz
        obtain ⟨inX, xz⟩ := mem_filter.mp hz
        obtain ⟨_, zv, vz, _⟩ := mem_filter.mp inX
        refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, xz⟩, ?_⟩
        intro h
        rcases mem_insert.mp h with eq | zc
        · exact zv eq
        · exact vz (mem_filter.mp (mem_filter.mp zc).1).2
      · intro hz
        obtain ⟨zn, out⟩ := mem_sdiff.mp hz
        have xz := (mem_filter.mp zn).2
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun eq => out (eq ▸ mem_insert_self _ _), ?_, x,hx,xz⟩,xz⟩
        intro adj
        exact out (mem_insert_of_mem (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, adj⟩, xz⟩))
    change N.card = _
    rw [parts, card_sdiff_of_subset sub, four]
    have le := card_le_card sub
    omega
  have column (z) (hz : z ∈ X) : (S.bipartiteBelow G.Adj z).card = 1 + ((S.filter fun x => G.Adj x z).card - 1) := by
    obtain ⟨x, hx, xz⟩ := (mem_filter.mp hz).2.2.2
    have pos := card_pos.mpr (show (S.filter fun x => G.Adj x z).Nonempty from ⟨x,mem_filter.mpr ⟨hx,xz⟩⟩)
    change (S.filter fun x => G.Adj x z).card = _
    omega
  rw [sum_congr rfl row, sum_add_distrib, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow,
    sum_congr rfl column, sum_add_distrib]
  simp [Nat.mul_comm]

end Erdos151.Cycle
