module

public import MathLean.Erdos151.D1_GeneralBraces

/-!
# Fase D, Bloque D2: General planar bipartite maps, 4-sums, and disjoint C₄ inheritance

Generalizes the combinatorial planar map and Euler C₄ lower bound of C4e-2 from cubic bipartite
graphs to arbitrary finite bipartite graphs of minimum degree ≥ 3, formalizes 2-part and 3-part
4-sums (trisums along a C₄) and their recursive decomposition trees, and proves:

1. **General 4-cycles and minimum degree:**
   - BipGraph.edgeFinset, BipGraph.MinDegGeThree, BipC4, and exact bridge with CubicBip / BipartiteC4.
   - minDegGeThree_of_isBrace: every bipartite brace of order ≥ 4 has minimum degree ≥ 3.
   - three_mul_vertices_le_two_mul_edges: 3(|U| + |W|) ≤ 2|E(G)| under MinDegGeThree.

2. **General combinatorial planar bipartite maps (PlanarBipMap):**
   - Exact bridge with PlanarCubicBipMap (toPlanarBipMap / toPlanarCubicBipMap).
   - euler_fourFaces_lower_bound: 2|E| + 6 ≤ 3(|U| + |W|) + f₄.
   - six_le_card_fourFaces_of_minDeg_ge_three: 6 ≤ f₄ whenever MinDegGeThree holds.
   - exists_disjoint_fourFace_of_gluing_face_general & exists_c4_disjoint_from_face_general:
     for any gluing 4-face f₀, at least 6 - 1 - 4 = 1 other 4-face is completely edge-disjoint
     from f₀ (surviving intact in any 4-sum along f₀).
   - exists_two_edge_disjoint_c4_of_planar_general.

3. **4-sums (2-part and 3-part trisums) and decomposition trees:**
   - FourSumPiece, IsTwoFourSum, IsThreeFourSum, FourSumBranch, FourSumDecomp.
   - FourSumBranch.exists_c4_disjoint: every branch contributes a C₄ disjoint from its gluing C₄.
   - exists_two_edge_disjoint_c4_of_fourSumDecomp: every FourSumDecomp yields two edge-disjoint
     4-cycles in the root graph (and exists_three_edge_disjoint_c4_of_sum3 for trisums).

4. **Bridge to C4e-4 (RSTCubicPfaffianBraceDichotomy):**
   - McCuaigGeneralPfaffianDecomposition → McCuaigPfaffianFourSumDecomposition →
     RSTCubicPfaffianBraceDichotomy → TriangleTwoColorableLe3 → Erdős #151 at n = 40 ∨ 41.
-/

@[expose] public section

namespace MathLean.Erdos151.D2

open Finset MathLean.Erdos151 MathLean.Erdos151.C1 MathLean.Erdos151.C3
  MathLean.Erdos151.C4 MathLean.Erdos151.D1

/-! ### 1. General 4-cycles, edge finset, and minimum degree ≥ 3 -/

/-- The finset of edges of a finite bipartite graph G : BipGraph U W. -/
def edgeFinset {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W) : Finset (U × W) :=
  letI := G.decAdj
  Finset.univ.filter (fun e : U × W ↦ G.adj e.1 e.2)

lemma mem_edgeFinset {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {G : BipGraph U W} {e : U × W} :
    e ∈ edgeFinset G ↔ G.adj e.1 e.2 := by
  letI := G.decAdj
  simp [edgeFinset]

/-- Minimum degree at least 3 on both sides of a finite bipartite graph. -/
def MinDegGeThree {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W) : Prop :=
  letI := G.decAdj
  (∀ u : U, 3 ≤ (Finset.univ.filter (fun w : W ↦ G.adj u w)).card) ∧
  (∀ w : W, 3 ≤ (Finset.univ.filter (fun u : U ↦ G.adj u w)).card)

/-- Every cubic bipartite graph has minimum degree ≥ 3. -/
lemma minDegGeThree_of_cubicBip {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (B : CubicBip U W) :
    MinDegGeThree B.toBipGraph := by
  letI := B.decAdj
  refine ⟨fun u ↦ ?_, fun w ↦ ?_⟩
  · change 3 ≤ (Finset.univ.filter (fun w : W ↦ B.adj u w)).card
    rw [B.degU u]
  · change 3 ≤ (Finset.univ.filter (fun u : U ↦ B.adj u w)).card
    rw [B.degW w]

/-- Every bipartite brace of order ≥ 4 has minimum degree ≥ 3 on both sides. -/
theorem minDegGeThree_of_isBrace {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (hbr : G.IsBrace) (hcard : 4 ≤ Fintype.card U) :
    MinDegGeThree G := by
  letI := G.decAdj
  refine ⟨fun u ↦ ?_, fun w ↦ ?_⟩
  · have h1 := hbr.2 {u} (Finset.singleton_nonempty u) (by simp; omega)
    have hEq : (Finset.univ.filter (fun w : W ↦ ∃ x ∈ ({u} : Finset U), G.adj x w)) =
        Finset.univ.filter (fun w : W ↦ G.adj u w) := by
      ext w; simp
    rw [hEq, Finset.card_singleton] at h1
    exact h1
  · by_contra hlt
    push_neg at hlt
    let Nw : Finset U := Finset.univ.filter (fun u : U ↦ G.adj u w)
    have hNw : Nw.card ≤ 2 := by change (Finset.univ.filter (fun u : U ↦ G.adj u w)).card ≤ 2; omega
    let T : Finset U := Finset.univ \ Nw
    have hTcard : Fintype.card U - 2 ≤ T.card := by
      have hsub : Nw ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_univ] at this
      change Fintype.card U - 2 ≤ (Finset.univ \ Nw).card
      omega
    obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq hTcard
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hSle : S.card + 2 ≤ Fintype.card U := by omega
    have hNS := hbr.2 S hSne hSle
    let NS : Finset W := Finset.univ.filter (fun y : W ↦ ∃ u ∈ S, G.adj u y)
    have hw_not : w ∉ NS := by
      intro hw
      rcases (Finset.mem_filter.mp hw).2 with ⟨u, huS, hadj⟩
      have huT : u ∈ T := hST huS
      exact (Finset.mem_sdiff.mp huT).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hadj⟩)
    have hNS_lt : NS.card < Fintype.card W := by
      have hss : NS ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun h ↦ hw_not (h.symm ▸ Finset.mem_univ w)⟩
      exact (Finset.card_lt_card hss).trans_eq Finset.card_univ
    have hcard_eq : Fintype.card U = Fintype.card W := hbr.1
    change S.card + 2 ≤ NS.card at hNS
    omega

/-- Double-counting edge incidences: under MinDegGeThree, 3(|U| + |W|) ≤ 2|E(G)|. -/
lemma three_mul_vertices_le_two_mul_edges {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hmin : MinDegGeThree G) :
    3 * (Fintype.card U + Fintype.card W) ≤ 2 * (edgeFinset G).card := by
  letI := G.decAdj
  have hU : 3 * Fintype.card U ≤ (edgeFinset G).card := by
    have hsum : (edgeFinset G).card = ∑ u : U, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card := by
      simp only [edgeFinset, Finset.card_filter, Fintype.sum_prod_type]
    rw [hsum]
    calc 3 * Fintype.card U = ∑ _u : U, 3 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ u : U, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card :=
        Finset.sum_le_sum (fun u _ ↦ hmin.1 u)
  have hW : 3 * Fintype.card W ≤ (edgeFinset G).card := by
    have hsum : (edgeFinset G).card = ∑ w : W, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card := by
      simp only [edgeFinset, Finset.card_filter, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
    rw [hsum]
    calc 3 * Fintype.card W = ∑ _w : W, 3 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ w : W, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card :=
        Finset.sum_le_sum (fun w _ ↦ hmin.2 w)
  omega

/-- A 4-cycle in a general bipartite graph G : BipGraph U W. -/
structure BipC4 {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W) where
  u₁ : U
  u₂ : U
  w₁ : W
  w₂ : W
  hu : u₁ ≠ u₂
  hw : w₁ ≠ w₂
  adj11 : G.adj u₁ w₁
  adj12 : G.adj u₁ w₂
  adj21 : G.adj u₂ w₁
  adj22 : G.adj u₂ w₂

/-- The 4 edges of a BipC4 as a Finset of U × W pairs. -/
def BipC4.edges {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {G : BipGraph U W} (C : BipC4 G) : Finset (U × W) :=
  {(C.u₁, C.w₁), (C.u₁, C.w₂), (C.u₂, C.w₁), (C.u₂, C.w₂)}

lemma BipC4.edges_subset {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {G : BipGraph U W} (C : BipC4 G) : C.edges ⊆ edgeFinset G := by
  intro e he
  rw [mem_edgeFinset]
  simp only [BipC4.edges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact C.adj11
  · exact C.adj12
  · exact C.adj21
  · exact C.adj22

lemma BipC4.card_edges {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {G : BipGraph U W} (C : BipC4 G) : C.edges.card = 4 := by
  have h12 : (C.u₁, C.w₁) ≠ (C.u₁, C.w₂) := fun h ↦ C.hw (Prod.mk.inj h).2
  have h13 : (C.u₁, C.w₁) ≠ (C.u₂, C.w₁) := fun h ↦ C.hu (Prod.mk.inj h).1
  have h14 : (C.u₁, C.w₁) ≠ (C.u₂, C.w₂) := fun h ↦ C.hu (Prod.mk.inj h).1
  have h23 : (C.u₁, C.w₂) ≠ (C.u₂, C.w₁) := fun h ↦ C.hu (Prod.mk.inj h).1
  have h24 : (C.u₁, C.w₂) ≠ (C.u₂, C.w₂) := fun h ↦ C.hu (Prod.mk.inj h).1
  have h34 : (C.u₂, C.w₁) ≠ (C.u₂, C.w₂) := fun h ↦ C.hw (Prod.mk.inj h).2
  simp [BipC4.edges, h12, h13, h14, h23, h24, h34]

/-- Convert a BipartiteC4 in B to a BipC4 in B.toBipGraph. -/
def toBipC4 {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {B : CubicBip U W} (C : BipartiteC4 B) : BipC4 B.toBipGraph where
  u₁ := C.u₁
  u₂ := C.u₂
  w₁ := C.w₁
  w₂ := C.w₂
  hu := C.hu
  hw := C.hw
  adj11 := C.adj11
  adj12 := C.adj12
  adj21 := C.adj21
  adj22 := C.adj22

/-- Convert a BipC4 in B.toBipGraph back to a BipartiteC4 in B. -/
def toBipartiteC4 {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {B : CubicBip U W} (C : BipC4 B.toBipGraph) : BipartiteC4 B where
  u₁ := C.u₁
  u₂ := C.u₂
  w₁ := C.w₁
  w₂ := C.w₂
  hu := C.hu
  hw := C.hw
  adj11 := C.adj11
  adj12 := C.adj12
  adj21 := C.adj21
  adj22 := C.adj22

@[simp]
lemma toBipC4_edges {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {B : CubicBip U W} (C : BipartiteC4 B) :
    (toBipC4 C).edges = C.edges := rfl

@[simp]
lemma toBipartiteC4_edges {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {B : CubicBip U W} (C : BipC4 B.toBipGraph) :
    (toBipartiteC4 C).edges = C.edges := rfl

/-! ### 2. General combinatorial planar bipartite maps and Euler's C₄ bound -/

/-- A combinatorial planar map (2-cell embedding on the sphere) of a general finite bipartite graph. -/
structure PlanarBipMap {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W) where
  F : Type
  instFintypeF : Fintype F
  instDecEqF : DecidableEq F
  faceEdges : F → Finset (U × W)
  faceEdges_adj : ∀ f e, e ∈ faceEdges f → G.adj e.1 e.2
  euler : Fintype.card U + Fintype.card W + Fintype.card F = (edgeFinset G).card + 2
  edge_two_faces : ∀ e : U × W, G.adj e.1 e.2 →
    (Finset.univ.filter (fun f : F ↦ e ∈ faceEdges f)).card = 2
  face_even_ge_four : ∀ f : F, 4 ≤ (faceEdges f).card ∧ (faceEdges f).card % 2 = 0
  fourFace_c4 : ∀ f : F, (faceEdges f).card = 4 → ∃ C : BipC4 G, C.edges = faceEdges f

attribute [instance] PlanarBipMap.instFintypeF PlanarBipMap.instDecEqF

/-- Helper: for a CubicBip B, |edgeFinset B.toBipGraph| = 3 * |U|. -/
lemma cubicBip_edgeFinset_card {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (B : CubicBip U W) :
    (edgeFinset B.toBipGraph).card = 3 * Fintype.card U := by
  letI := B.decAdj
  have hsum : (edgeFinset B.toBipGraph).card =
      ∑ u : U, (Finset.univ.filter (fun w : W ↦ B.adj u w)).card := by
    change (Finset.univ.filter (fun e : U × W ↦ B.adj e.1 e.2)).card = _
    simp only [Finset.card_filter, Fintype.sum_prod_type]
  rw [hsum]
  have h3 : ∑ u : U, (Finset.univ.filter (fun w : W ↦ B.adj u w)).card = ∑ _u : U, 3 :=
    Finset.sum_congr rfl (fun u _ ↦ B.degU u)
  rw [h3, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- Bridge: every PlanarCubicBipMap B yields a PlanarBipMap B.toBipGraph. -/
def toPlanarBipMap {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {B : CubicBip U W} (M : PlanarCubicBipMap B) : PlanarBipMap B.toBipGraph where
  F := M.F
  instFintypeF := M.instFintypeF
  instDecEqF := M.instDecEqF
  faceEdges := M.faceEdges
  faceEdges_adj := M.faceEdges_adj
  euler := by rw [cubicBip_edgeFinset_card]; exact M.euler
  edge_two_faces := M.edge_two_faces
  face_even_ge_four := M.face_even_ge_four
  fourFace_c4 := fun f hf ↦ by
    rcases M.fourFace_c4 f hf with ⟨C, hC⟩
    exact ⟨toBipC4 C, hC⟩

/-- Bridge: every PlanarBipMap B.toBipGraph yields a PlanarCubicBipMap B. -/
def toPlanarCubicBipMap {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {B : CubicBip U W} (M : PlanarBipMap B.toBipGraph) : PlanarCubicBipMap B where
  F := M.F
  instFintypeF := M.instFintypeF
  instDecEqF := M.instDecEqF
  faceEdges := M.faceEdges
  faceEdges_adj := M.faceEdges_adj
  euler := by have := M.euler; rw [cubicBip_edgeFinset_card] at this; exact this
  edge_two_faces := M.edge_two_faces
  face_even_ge_four := M.face_even_ge_four
  fourFace_c4 := fun f hf ↦ by
    rcases M.fourFace_c4 f hf with ⟨C, hC⟩
    exact ⟨toBipartiteC4 C, hC⟩

/-- Double-counting edge-face incidences in a general planar bipartite map:
the sum of face lengths equals 2 * |E(G)|. -/
lemma sum_faceEdges_card_general {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (M : PlanarBipMap G) :
    ∑ f : M.F, (M.faceEdges f).card = 2 * (edgeFinset G).card := by
  let E : Finset (U × W) := edgeFinset G
  have hswap : ∑ f : M.F, (M.faceEdges f).card =
      ∑ e ∈ E, (Finset.univ.filter (fun f : M.F ↦ e ∈ M.faceEdges f)).card := by
    have h1 : ∀ f : M.F, (M.faceEdges f).card = ∑ e ∈ E, if e ∈ M.faceEdges f then 1 else 0 := by
      intro f
      rw [← Finset.card_filter]
      congr 1
      ext e
      simp only [Finset.mem_filter, E, mem_edgeFinset]
      exact ⟨fun h ↦ ⟨M.faceEdges_adj f e h, h⟩, fun h ↦ h.2⟩
    simp_rw [h1, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap]
  have h2 : ∑ e ∈ E, (Finset.univ.filter (fun f : M.F ↦ e ∈ M.faceEdges f)).card =
      ∑ _e ∈ E, 2 := by
    refine Finset.sum_congr rfl (fun e he ↦ M.edge_two_faces e (mem_edgeFinset.mp he))
  rw [h2, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Generalized Euler C₄ lower bound:**
In any planar bipartite map M of G, 2|E(G)| + 6 ≤ 3(|U| + |W|) + f₄. -/
theorem euler_fourFaces_lower_bound {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (M : PlanarBipMap G) :
    2 * (edgeFinset G).card + 6 ≤
      3 * (Fintype.card U + Fintype.card W) +
      (Finset.univ.filter (fun f : M.F ↦ (M.faceEdges f).card = 4)).card := by
  let F4 : Finset M.F := Finset.univ.filter (fun f : M.F ↦ (M.faceEdges f).card = 4)
  let F6 : Finset M.F := Finset.univ.filter (fun f : M.F ↦ (M.faceEdges f).card ≠ 4)
  have hpart : F4.card + F6.card = Fintype.card M.F := by
    have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset M.F)
      (fun f ↦ (M.faceEdges f).card = 4) (fun _ ↦ (1 : ℕ))
    simpa [F4, F6] using this
  have hsum_split : (∑ f ∈ F4, (M.faceEdges f).card) + (∑ f ∈ F6, (M.faceEdges f).card) =
      2 * (edgeFinset G).card := by
    rw [← sum_faceEdges_card_general M]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun f ↦ (M.faceEdges f).card = 4) (fun f ↦ (M.faceEdges f).card)
  have hF4 : ∑ f ∈ F4, (M.faceEdges f).card = 4 * F4.card := by
    have h1 : ∑ f ∈ F4, (M.faceEdges f).card = ∑ _f ∈ F4, 4 :=
      Finset.sum_congr rfl (fun f hf ↦ (Finset.mem_filter.mp hf).2)
    rw [h1, Finset.sum_const, smul_eq_mul, mul_comm]
  have hF6 : 6 * F6.card ≤ ∑ f ∈ F6, (M.faceEdges f).card := by
    have h1 : ∑ _f ∈ F6, 6 ≤ ∑ f ∈ F6, (M.faceEdges f).card := by
      refine Finset.sum_le_sum (fun f hf ↦ ?_)
      have hne4 : (M.faceEdges f).card ≠ 4 := (Finset.mem_filter.mp hf).2
      have ⟨hge4, heven⟩ := M.face_even_ge_four f
      omega
    simpa [Finset.sum_const, smul_eq_mul, mul_comm] using h1
  have heuler := M.euler
  change 2 * (edgeFinset G).card + 6 ≤ 3 * (Fintype.card U + Fintype.card W) + F4.card
  omega

/-- **Generalized Euler 6-face bound:**
Every planar bipartite map of a graph with minimum degree ≥ 3 has at least 6 faces of length 4. -/
theorem six_le_card_fourFaces_of_minDeg_ge_three {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (M : PlanarBipMap G) (hmin : MinDegGeThree G) :
    6 ≤ (Finset.univ.filter (fun f : M.F ↦ (M.faceEdges f).card = 4)).card := by
  have h1 := euler_fourFaces_lower_bound M
  have h2 := three_mul_vertices_le_two_mul_edges hmin
  omega

/-- **4-sum leaf survival (general min-degree ≥ 3):**
For any 4-face f₀ of a planar bipartite map with MinDegGeThree, there exists another 4-face f₁
completely edge-disjoint from f₀ (6 - 1 - 4 = 1 intact 4-face). -/
theorem exists_disjoint_fourFace_of_gluing_face_general {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (M : PlanarBipMap G) (hmin : MinDegGeThree G)
    (f₀ : M.F) (hf₀ : (M.faceEdges f₀).card = 4) :
    ∃ f₁ : M.F, (M.faceEdges f₁).card = 4 ∧ Disjoint (M.faceEdges f₀) (M.faceEdges f₁) := by
  let F4 : Finset M.F := Finset.univ.filter (fun f : M.F ↦ (M.faceEdges f).card = 4)
  have hF4ge : 6 ≤ F4.card := six_le_card_fourFaces_of_minDeg_ge_three M hmin
  let Bad : Finset M.F :=
    (M.faceEdges f₀).biUnion (fun e ↦
      (Finset.univ.filter (fun f : M.F ↦ e ∈ M.faceEdges f)).erase f₀)
  have hBad_card : Bad.card ≤ 4 := by
    calc Bad.card
        ≤ ∑ e ∈ M.faceEdges f₀,
            ((Finset.univ.filter (fun f : M.F ↦ e ∈ M.faceEdges f)).erase f₀).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ M.faceEdges f₀, 1 := by
          refine Finset.sum_le_sum (fun e he ↦ ?_)
          have h2 : (Finset.univ.filter (fun f : M.F ↦ e ∈ M.faceEdges f)).card = 2 :=
            M.edge_two_faces e (M.faceEdges_adj f₀ e he)
          have hmem : f₀ ∈ Finset.univ.filter (fun f : M.F ↦ e ∈ M.faceEdges f) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
          rw [Finset.card_erase_of_mem hmem, h2]
      _ = 4 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hf₀]
  let Good : Finset M.F := (F4.erase f₀) \ Bad
  have hf₀_mem : f₀ ∈ F4 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₀⟩
  have hGood_pos : 0 < Good.card := by
    have h1 : (F4.erase f₀).card = F4.card - 1 := Finset.card_erase_of_mem hf₀_mem
    have h2 : (F4.erase f₀).card - Bad.card ≤ Good.card := Finset.le_card_sdiff Bad (F4.erase f₀)
    omega
  rcases Finset.card_pos.mp hGood_pos with ⟨f₁, hf₁⟩
  have hf₁_er : f₁ ∈ F4.erase f₀ := (Finset.mem_sdiff.mp hf₁).1
  have hf₁_not_bad : f₁ ∉ Bad := (Finset.mem_sdiff.mp hf₁).2
  have hf₁_ne : f₁ ≠ f₀ := (Finset.mem_erase.mp hf₁_er).1
  have hf₁_len : (M.faceEdges f₁).card = 4 :=
    (Finset.mem_filter.mp (Finset.mem_erase.mp hf₁_er).2).2
  refine ⟨f₁, hf₁_len, Finset.disjoint_left.mpr (fun e he₀ he₁ ↦ hf₁_not_bad ?_)⟩
  exact Finset.mem_biUnion.mpr ⟨e, he₀,
    Finset.mem_erase.mpr ⟨hf₁_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₁⟩⟩⟩

/-- Corollary: for any gluing 4-face f₀ of a planar map with MinDegGeThree, there exists a
4-cycle C in G completely edge-disjoint from M.faceEdges f₀. -/
theorem exists_c4_disjoint_from_face_general {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (M : PlanarBipMap G) (hmin : MinDegGeThree G)
    (f₀ : M.F) (hf₀ : (M.faceEdges f₀).card = 4) :
    ∃ C : BipC4 G, Disjoint C.edges (M.faceEdges f₀) := by
  rcases exists_disjoint_fourFace_of_gluing_face_general M hmin f₀ hf₀ with ⟨f₁, hf₁, hdisj⟩
  rcases M.fourFace_c4 f₁ hf₁ with ⟨C, hC⟩
  exact ⟨C, hC.symm ▸ hdisj.symm⟩

/-- Every planar bipartite map of a graph with MinDegGeThree contains two edge-disjoint 4-cycles. -/
theorem exists_two_edge_disjoint_c4_of_planar_general {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W}
    (M : PlanarBipMap G) (hmin : MinDegGeThree G) :
    ∃ C₁ C₂ : BipC4 G, Disjoint C₁.edges C₂.edges := by
  have hge6 := six_le_card_fourFaces_of_minDeg_ge_three M hmin
  have hpos : 0 < (Finset.univ.filter (fun f : M.F ↦ (M.faceEdges f).card = 4)).card := by omega
  rcases Finset.card_pos.mp hpos with ⟨f₀, hf₀⟩
  have hf₀_len : (M.faceEdges f₀).card = 4 := (Finset.mem_filter.mp hf₀).2
  rcases M.fourFace_c4 f₀ hf₀_len with ⟨C₁, hC₁⟩
  rcases exists_c4_disjoint_from_face_general M hmin f₀ hf₀_len with ⟨C₂, hdisj⟩
  exact ⟨C₁, C₂, hC₁.symm ▸ hdisj.symm⟩

/-! ### 3. 4-sums (2-part and 3-part trisums along a C₄) and decomposition trees -/

/-- A piece Gᵢ embedded into a 4-sum host graph G along a distinguished gluing 4-cycle gluingC4:
outside gluingC4, adjacency in Gᵢ matches adjacency in G bidirectionally (while any subset of
gluingC4's edges may be deleted in the 4-sum). -/
structure FourSumPiece {U W Uᵢ Wᵢ : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    [Fintype Uᵢ] [Fintype Wᵢ] [DecidableEq Uᵢ] [DecidableEq Wᵢ]
    (G : BipGraph U W) (Gᵢ : BipGraph Uᵢ Wᵢ) where
  ιU : Uᵢ ↪ U
  ιW : Wᵢ ↪ W
  gluingC4 : BipC4 Gᵢ
  map_ext_adj : ∀ u w, Gᵢ.adj u w → (u, w) ∉ gluingC4.edges → G.adj (ιU u) (ιW w)
  map_ext_adj_inv : ∀ u w, (u, w) ∉ gluingC4.edges → G.adj (ιU u) (ιW w) → Gᵢ.adj u w

lemma FourSumPiece.map_ext_adj_iff {U W Uᵢ Wᵢ : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] [Fintype Uᵢ] [Fintype Wᵢ] [DecidableEq Uᵢ] [DecidableEq Wᵢ]
    {G : BipGraph U W} {Gᵢ : BipGraph Uᵢ Wᵢ} (P : FourSumPiece G Gᵢ)
    (u : Uᵢ) (w : Wᵢ) (hnot : (u, w) ∉ P.gluingC4.edges) :
    Gᵢ.adj u w ↔ G.adj (P.ιU u) (P.ιW w) :=
  ⟨fun h ↦ P.map_ext_adj u w h hnot, P.map_ext_adj_inv u w hnot⟩

/-- The image in G of the four potential edges of the gluing 4-cycle of a 4-sum piece Gᵢ. -/
def FourSumPiece.gluingEdges {U W Uᵢ Wᵢ : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    [Fintype Uᵢ] [Fintype Wᵢ] [DecidableEq Uᵢ] [DecidableEq Wᵢ]
    {G : BipGraph U W} {Gᵢ : BipGraph Uᵢ Wᵢ} (P : FourSumPiece G Gᵢ) : Finset (U × W) :=
  P.gluingC4.edges.image (fun e ↦ (P.ιU e.1, P.ιW e.2))

/-- The image in G of all external (non-gluing) edges of a 4-sum piece Gᵢ. -/
def FourSumPiece.extEdges {U W Uᵢ Wᵢ : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    [Fintype Uᵢ] [Fintype Wᵢ] [DecidableEq Uᵢ] [DecidableEq Wᵢ]
    {G : BipGraph U W} {Gᵢ : BipGraph Uᵢ Wᵢ} (P : FourSumPiece G Gᵢ) : Finset (U × W) :=
  (edgeFinset Gᵢ \ P.gluingC4.edges).image (fun e ↦ (P.ιU e.1, P.ιW e.2))

/-- Any 4-cycle D in a 4-sum piece Gᵢ that is edge-disjoint from P.gluingC4 lifts intact into G,
and all 4 of its edges lie inside P.extEdges. -/
def FourSumPiece.liftC4 {U W Uᵢ Wᵢ : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    [Fintype Uᵢ] [Fintype Wᵢ] [DecidableEq Uᵢ] [DecidableEq Wᵢ]
    {G : BipGraph U W} {Gᵢ : BipGraph Uᵢ Wᵢ} (P : FourSumPiece G Gᵢ)
    (D : BipC4 Gᵢ) (hdisj : Disjoint D.edges P.gluingC4.edges) : BipC4 G where
  u₁ := P.ιU D.u₁
  u₂ := P.ιU D.u₂
  w₁ := P.ιW D.w₁
  w₂ := P.ιW D.w₂
  hu := fun h ↦ D.hu (P.ιU.injective h)
  hw := fun h ↦ D.hw (P.ιW.injective h)
  adj11 := P.map_ext_adj D.u₁ D.w₁ D.adj11
    (Finset.disjoint_left.mp hdisj (by simp [BipC4.edges]))
  adj12 := P.map_ext_adj D.u₁ D.w₂ D.adj12
    (Finset.disjoint_left.mp hdisj (by simp [BipC4.edges]))
  adj21 := P.map_ext_adj D.u₂ D.w₁ D.adj21
    (Finset.disjoint_left.mp hdisj (by simp [BipC4.edges]))
  adj22 := P.map_ext_adj D.u₂ D.w₂ D.adj22
    (Finset.disjoint_left.mp hdisj (by simp [BipC4.edges]))

lemma FourSumPiece.liftC4_edges_subset {U W Uᵢ Wᵢ : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] [Fintype Uᵢ] [Fintype Wᵢ] [DecidableEq Uᵢ] [DecidableEq Wᵢ]
    {G : BipGraph U W} {Gᵢ : BipGraph Uᵢ Wᵢ} (P : FourSumPiece G Gᵢ)
    (D : BipC4 Gᵢ) (hdisj : Disjoint D.edges P.gluingC4.edges) :
    (P.liftC4 D hdisj).edges ⊆ P.extEdges := by
  intro e he
  simp only [FourSumPiece.liftC4, BipC4.edges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact Finset.mem_image.mpr ⟨(D.u₁, D.w₁),
      Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr D.adj11,
        Finset.disjoint_left.mp hdisj (by simp [BipC4.edges])⟩, rfl⟩
  · exact Finset.mem_image.mpr ⟨(D.u₁, D.w₂),
      Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr D.adj12,
        Finset.disjoint_left.mp hdisj (by simp [BipC4.edges])⟩, rfl⟩
  · exact Finset.mem_image.mpr ⟨(D.u₂, D.w₁),
      Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr D.adj21,
        Finset.disjoint_left.mp hdisj (by simp [BipC4.edges])⟩, rfl⟩
  · exact Finset.mem_image.mpr ⟨(D.u₂, D.w₂),
      Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr D.adj22,
        Finset.disjoint_left.mp hdisj (by simp [BipC4.edges])⟩, rfl⟩

/-- A genuine 2-part 4-sum of G₁ and G₂ along a common 4-cycle producing G (RST 1999 §1):
the two pieces cover every vertex and every non-gluing edge of G, intersect solely in the four
vertices of their aligned gluing 4-cycle, have disjoint external edge sets, and are each
nontrivial (having at least one vertex outside the gluing 4-cycle). -/
structure IsTwoFourSum {U W U₁ W₁ U₂ W₂ : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    (G : BipGraph U W) (G₁ : BipGraph U₁ W₁) (G₂ : BipGraph U₂ W₂) where
  P₁ : FourSumPiece G G₁
  P₂ : FourSumPiece G G₂
  align_u₁ : P₁.ιU P₁.gluingC4.u₁ = P₂.ιU P₂.gluingC4.u₁
  align_u₂ : P₁.ιU P₁.gluingC4.u₂ = P₂.ιU P₂.gluingC4.u₂
  align_w₁ : P₁.ιW P₁.gluingC4.w₁ = P₂.ιW P₂.gluingC4.w₁
  align_w₂ : P₁.ιW P₁.gluingC4.w₂ = P₂.ιW P₂.gluingC4.w₂
  coverU : ∀ u : U, (∃ u₁, P₁.ιU u₁ = u) ∨ (∃ u₂, P₂.ιU u₂ = u)
  coverW : ∀ w : W, (∃ w₁, P₁.ιW w₁ = w) ∨ (∃ w₂, P₂.ιW w₂ = w)
  interU : ∀ u₁ u₂, P₁.ιU u₁ = P₂.ιU u₂ → u₁ = P₁.gluingC4.u₁ ∨ u₁ = P₁.gluingC4.u₂
  interW : ∀ w₁ w₂, P₁.ιW w₁ = P₂.ιW w₂ → w₁ = P₁.gluingC4.w₁ ∨ w₁ = P₁.gluingC4.w₂
  cover_edges : ∀ u w, G.adj u w → (u, w) ∈ P₁.extEdges ∪ P₂.extEdges ∪ P₁.gluingEdges
  disj_ext : Disjoint P₁.extEdges P₂.extEdges
  nontriv₁ : (∃ u, u ≠ P₁.gluingC4.u₁ ∧ u ≠ P₁.gluingC4.u₂) ∨
             (∃ w, w ≠ P₁.gluingC4.w₁ ∧ w ≠ P₁.gluingC4.w₂)
  nontriv₂ : (∃ u, u ≠ P₂.gluingC4.u₁ ∧ u ≠ P₂.gluingC4.u₂) ∨
             (∃ w, w ≠ P₂.gluingC4.w₁ ∧ w ≠ P₂.gluingC4.w₂)

/-- A genuine 3-part 4-sum (trisum) of G₁, G₂, G₃ along a common 4-cycle producing G
(McCuaig 2004 §1): the three pieces cover every vertex and every non-gluing edge of G, intersect
pairwise solely in the four vertices of their aligned gluing 4-cycle, have pairwise disjoint
external edge sets, and are each nontrivial. -/
structure IsThreeFourSum {U W U₁ W₁ U₂ W₂ U₃ W₃ : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    [Fintype U₃] [Fintype W₃] [DecidableEq U₃] [DecidableEq W₃]
    (G : BipGraph U W) (G₁ : BipGraph U₁ W₁) (G₂ : BipGraph U₂ W₂) (G₃ : BipGraph U₃ W₃) where
  P₁ : FourSumPiece G G₁
  P₂ : FourSumPiece G G₂
  P₃ : FourSumPiece G G₃
  align12_u₁ : P₁.ιU P₁.gluingC4.u₁ = P₂.ιU P₂.gluingC4.u₁
  align12_u₂ : P₁.ιU P₁.gluingC4.u₂ = P₂.ιU P₂.gluingC4.u₂
  align12_w₁ : P₁.ιW P₁.gluingC4.w₁ = P₂.ιW P₂.gluingC4.w₁
  align12_w₂ : P₁.ιW P₁.gluingC4.w₂ = P₂.ιW P₂.gluingC4.w₂
  align13_u₁ : P₁.ιU P₁.gluingC4.u₁ = P₃.ιU P₃.gluingC4.u₁
  align13_u₂ : P₁.ιU P₁.gluingC4.u₂ = P₃.ιU P₃.gluingC4.u₂
  align13_w₁ : P₁.ιW P₁.gluingC4.w₁ = P₃.ιW P₃.gluingC4.w₁
  align13_w₂ : P₁.ιW P₁.gluingC4.w₂ = P₃.ιW P₃.gluingC4.w₂
  coverU : ∀ u : U, (∃ u₁, P₁.ιU u₁ = u) ∨ (∃ u₂, P₂.ιU u₂ = u) ∨ (∃ u₃, P₃.ιU u₃ = u)
  coverW : ∀ w : W, (∃ w₁, P₁.ιW w₁ = w) ∨ (∃ w₂, P₂.ιW w₂ = w) ∨ (∃ w₃, P₃.ιW w₃ = w)
  interU12 : ∀ u₁ u₂, P₁.ιU u₁ = P₂.ιU u₂ → u₁ = P₁.gluingC4.u₁ ∨ u₁ = P₁.gluingC4.u₂
  interW12 : ∀ w₁ w₂, P₁.ιW w₁ = P₂.ιW w₂ → w₁ = P₁.gluingC4.w₁ ∨ w₁ = P₁.gluingC4.w₂
  interU13 : ∀ u₁ u₃, P₁.ιU u₁ = P₃.ιU u₃ → u₁ = P₁.gluingC4.u₁ ∨ u₁ = P₁.gluingC4.u₂
  interW13 : ∀ w₁ w₃, P₁.ιW w₁ = P₃.ιW w₃ → w₁ = P₁.gluingC4.w₁ ∨ w₁ = P₁.gluingC4.w₂
  interU23 : ∀ u₂ u₃, P₂.ιU u₂ = P₃.ιU u₃ → u₂ = P₂.gluingC4.u₁ ∨ u₂ = P₂.gluingC4.u₂
  interW23 : ∀ w₂ w₃, P₂.ιW w₂ = P₃.ιW w₃ → w₂ = P₂.gluingC4.w₁ ∨ w₂ = P₂.gluingC4.w₂
  cover_edges : ∀ u w, G.adj u w →
    (u, w) ∈ P₁.extEdges ∪ P₂.extEdges ∪ P₃.extEdges ∪ P₁.gluingEdges
  disj12 : Disjoint P₁.extEdges P₂.extEdges
  disj13 : Disjoint P₁.extEdges P₃.extEdges
  disj23 : Disjoint P₂.extEdges P₃.extEdges
  nontriv₁ : (∃ u, u ≠ P₁.gluingC4.u₁ ∧ u ≠ P₁.gluingC4.u₂) ∨
             (∃ w, w ≠ P₁.gluingC4.w₁ ∧ w ≠ P₁.gluingC4.w₂)
  nontriv₂ : (∃ u, u ≠ P₂.gluingC4.u₁ ∧ u ≠ P₂.gluingC4.u₂) ∨
             (∃ w, w ≠ P₂.gluingC4.w₁ ∧ w ≠ P₂.gluingC4.w₂)
  nontriv₃ : (∃ u, u ≠ P₃.gluingC4.u₁ ∧ u ≠ P₃.gluingC4.u₂) ∨
             (∃ w, w ≠ P₃.gluingC4.w₁ ∧ w ≠ P₃.gluingC4.w₂)

/-- A full recursive branch of a 4-sum decomposition tree rooted at (G, C), where C is the gluing
4-cycle connecting G to its parent in the tree:
- leaf: G has a planar map M with MinDegGeThree in which C is a 4-face.
- step2: G is a genuine 2-part 4-sum of G₁ and G₂, BOTH child pieces have full recursive
  FourSumBranch decompositions along their gluing 4-cycles, and at least one piece's external
  edges are disjoint from C.
- step3: G is a genuine 3-part 4-sum (trisum) of G₁, G₂, G₃, ALL THREE child pieces have full
  recursive FourSumBranch decompositions along their gluing 4-cycles, and at least one piece's
  external edges are disjoint from C. -/
inductive FourSumBranch : ∀ {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W), BipC4 G → Type 1 where
  | leaf {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
      {G : BipGraph U W} {C : BipC4 G}
      (M : PlanarBipMap G) (hmin : MinDegGeThree G)
      (f₀ : M.F) (hf₀ : M.faceEdges f₀ = C.edges) :
      FourSumBranch G C
  | step2 {U W U₁ W₁ U₂ W₂ : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
      [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
      [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
      {G : BipGraph U W} {C : BipC4 G} {G₁ : BipGraph U₁ W₁} {G₂ : BipGraph U₂ W₂}
      (S : IsTwoFourSum G G₁ G₂)
      (b₁ : FourSumBranch G₁ S.P₁.gluingC4)
      (b₂ : FourSumBranch G₂ S.P₂.gluingC4)
      (hdisj : Disjoint S.P₁.extEdges C.edges ∨ Disjoint S.P₂.extEdges C.edges) :
      FourSumBranch G C
  | step3 {U W U₁ W₁ U₂ W₂ U₃ W₃ : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
      [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
      [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
      [Fintype U₃] [Fintype W₃] [DecidableEq U₃] [DecidableEq W₃]
      {G : BipGraph U W} {C : BipC4 G}
      {G₁ : BipGraph U₁ W₁} {G₂ : BipGraph U₂ W₂} {G₃ : BipGraph U₃ W₃}
      (S : IsThreeFourSum G G₁ G₂ G₃)
      (b₁ : FourSumBranch G₁ S.P₁.gluingC4)
      (b₂ : FourSumBranch G₂ S.P₂.gluingC4)
      (b₃ : FourSumBranch G₃ S.P₃.gluingC4)
      (hdisj : Disjoint S.P₁.extEdges C.edges ∨ Disjoint S.P₂.extEdges C.edges ∨
               Disjoint S.P₃.extEdges C.edges) :
      FourSumBranch G C

/-- **Branch survival theorem:**
Every FourSumBranch G C produces a 4-cycle D in G completely edge-disjoint from C. -/
theorem FourSumBranch.exists_c4_disjoint {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} {C : BipC4 G}
    (b : FourSumBranch G C) :
    ∃ D : BipC4 G, Disjoint D.edges C.edges := by
  induction b with
  | @leaf U W _ _ _ _ G C M hmin f₀ hf₀ =>
    have hf₀_len : (M.faceEdges f₀).card = 4 := by rw [hf₀]; exact C.card_edges
    rcases exists_c4_disjoint_from_face_general M hmin f₀ hf₀_len with ⟨D, hD⟩
    exact ⟨D, hf₀ ▸ hD⟩
  | @step2 U W U₁ W₁ U₂ W₂ _ _ _ _ _ _ _ _ _ _ _ _ G C G₁ G₂ S b₁ b₂ hdisj ih₁ ih₂ =>
    rcases hdisj with hd₁ | hd₂
    · rcases ih₁ with ⟨D₁, hD₁⟩
      exact ⟨S.P₁.liftC4 D₁ hD₁,
        Finset.disjoint_of_subset_left (S.P₁.liftC4_edges_subset D₁ hD₁) hd₁⟩
    · rcases ih₂ with ⟨D₂, hD₂⟩
      exact ⟨S.P₂.liftC4 D₂ hD₂,
        Finset.disjoint_of_subset_left (S.P₂.liftC4_edges_subset D₂ hD₂) hd₂⟩
  | @step3 U W U₁ W₁ U₂ W₂ U₃ W₃ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G C G₁ G₂ G₃ S b₁ b₂ b₃ hdisj
      ih₁ ih₂ ih₃ =>
    rcases hdisj with hd₁ | hd₂ | hd₃
    · rcases ih₁ with ⟨D₁, hD₁⟩
      exact ⟨S.P₁.liftC4 D₁ hD₁,
        Finset.disjoint_of_subset_left (S.P₁.liftC4_edges_subset D₁ hD₁) hd₁⟩
    · rcases ih₂ with ⟨D₂, hD₂⟩
      exact ⟨S.P₂.liftC4 D₂ hD₂,
        Finset.disjoint_of_subset_left (S.P₂.liftC4_edges_subset D₂ hD₂) hd₂⟩
    · rcases ih₃ with ⟨D₃, hD₃⟩
      exact ⟨S.P₃.liftC4 D₃ hD₃,
        Finset.disjoint_of_subset_left (S.P₃.liftC4_edges_subset D₃ hD₃) hd₃⟩

/-- A full 4-sum decomposition of a bipartite graph G into planar min-degree-≥-3 leaves:
either G itself is planar with MinDegGeThree, or G is a 2-part or 3-part 4-sum of branches. -/
inductive FourSumDecomp : ∀ {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W],
    BipGraph U W → Type 1 where
  | planar {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
      {G : BipGraph U W} (M : PlanarBipMap G) (hmin : MinDegGeThree G) :
      FourSumDecomp G
  | sum2 {U W U₁ W₁ U₂ W₂ : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
      [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
      [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
      {G : BipGraph U W} {G₁ : BipGraph U₁ W₁} {G₂ : BipGraph U₂ W₂}
      (S : IsTwoFourSum G G₁ G₂)
      (b₁ : FourSumBranch G₁ S.P₁.gluingC4)
      (b₂ : FourSumBranch G₂ S.P₂.gluingC4) :
      FourSumDecomp G
  | sum3 {U W U₁ W₁ U₂ W₂ U₃ W₃ : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
      [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
      [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
      [Fintype U₃] [Fintype W₃] [DecidableEq U₃] [DecidableEq W₃]
      {G : BipGraph U W} {G₁ : BipGraph U₁ W₁} {G₂ : BipGraph U₂ W₂} {G₃ : BipGraph U₃ W₃}
      (S : IsThreeFourSum G G₁ G₂ G₃)
      (b₁ : FourSumBranch G₁ S.P₁.gluingC4)
      (b₂ : FourSumBranch G₂ S.P₂.gluingC4)
      (b₃ : FourSumBranch G₃ S.P₃.gluingC4) :
      FourSumDecomp G

/-- **Trisum 3-C₄ theorem:**
A 3-part 4-sum (trisum) of three branches yields three pairwise edge-disjoint 4-cycles in G. -/
theorem exists_three_edge_disjoint_c4_of_sum3 {U W U₁ W₁ U₂ W₂ U₃ W₃ : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    [Fintype U₃] [Fintype W₃] [DecidableEq U₃] [DecidableEq W₃]
    {G : BipGraph U W} {G₁ : BipGraph U₁ W₁} {G₂ : BipGraph U₂ W₂} {G₃ : BipGraph U₃ W₃}
    (S : IsThreeFourSum G G₁ G₂ G₃)
    (b₁ : FourSumBranch G₁ S.P₁.gluingC4)
    (b₂ : FourSumBranch G₂ S.P₂.gluingC4)
    (b₃ : FourSumBranch G₃ S.P₃.gluingC4) :
    ∃ C₁ C₂ C₃ : BipC4 G,
      Disjoint C₁.edges C₂.edges ∧ Disjoint C₁.edges C₃.edges ∧ Disjoint C₂.edges C₃.edges := by
  rcases b₁.exists_c4_disjoint with ⟨D₁, hD₁⟩
  rcases b₂.exists_c4_disjoint with ⟨D₂, hD₂⟩
  rcases b₃.exists_c4_disjoint with ⟨D₃, hD₃⟩
  refine ⟨S.P₁.liftC4 D₁ hD₁, S.P₂.liftC4 D₂ hD₂, S.P₃.liftC4 D₃ hD₃, ?_, ?_, ?_⟩
  · exact S.disj12.mono (S.P₁.liftC4_edges_subset D₁ hD₁) (S.P₂.liftC4_edges_subset D₂ hD₂)
  · exact S.disj13.mono (S.P₁.liftC4_edges_subset D₁ hD₁) (S.P₃.liftC4_edges_subset D₃ hD₃)
  · exact S.disj23.mono (S.P₂.liftC4_edges_subset D₂ hD₂) (S.P₃.liftC4_edges_subset D₃ hD₃)

/-- **Main D2 theorem (disjoint C₄ inheritance from 4-sum decompositions):**
Every bipartite graph admitting a FourSumDecomp into planar min-degree-≥-3 leaves contains
two edge-disjoint 4-cycles. -/
theorem exists_two_edge_disjoint_c4_of_fourSumDecomp {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (T : FourSumDecomp G) :
    ∃ C₁ C₂ : BipC4 G, Disjoint C₁.edges C₂.edges := by
  cases T with
  | planar M hmin =>
    exact exists_two_edge_disjoint_c4_of_planar_general M hmin
  | sum2 S b₁ b₂ =>
    rcases b₁.exists_c4_disjoint with ⟨D₁, hD₁⟩
    rcases b₂.exists_c4_disjoint with ⟨D₂, hD₂⟩
    exact ⟨S.P₁.liftC4 D₁ hD₁, S.P₂.liftC4 D₂ hD₂,
      S.disj_ext.mono (S.P₁.liftC4_edges_subset D₁ hD₁) (S.P₂.liftC4_edges_subset D₂ hD₂)⟩
  | sum3 S b₁ b₂ b₃ =>
    rcases exists_three_edge_disjoint_c4_of_sum3 S b₁ b₂ b₃ with ⟨C₁, C₂, _, h12, _, _⟩
    exact ⟨C₁, C₂, h12⟩

/-- Dichotomy form for a CubicBip B: any FourSumDecomp of B.toBipGraph yields either a
PlanarCubicBipMap B or two edge-disjoint BipartiteC4s in B (in fact always two edge-disjoint C₄s). -/
theorem planar_or_two_c4_of_fourSumDecomp {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {B : CubicBip U W} (T : FourSumDecomp B.toBipGraph) :
    Nonempty (PlanarCubicBipMap B) ∨ (∃ C₁ C₂ : BipartiteC4 B, Disjoint C₁.edges C₂.edges) := by
  cases T with
  | planar M _ => exact Or.inl ⟨toPlanarCubicBipMap M⟩
  | sum2 S b₁ b₂ =>
    rcases exists_two_edge_disjoint_c4_of_fourSumDecomp (FourSumDecomp.sum2 S b₁ b₂) with
      ⟨C₁, C₂, hdisj⟩
    exact Or.inr ⟨toBipartiteC4 C₁, toBipartiteC4 C₂, hdisj⟩
  | sum3 S b₁ b₂ b₃ =>
    rcases exists_two_edge_disjoint_c4_of_fourSumDecomp (FourSumDecomp.sum3 S b₁ b₂ b₃) with
      ⟨C₁, C₂, hdisj⟩
    exact Or.inr ⟨toBipartiteC4 C₁, toBipartiteC4 C₂, hdisj⟩

/-! ### 4. Bridge to C4e-4 (RSTCubicPfaffianBraceDichotomy and Erdős #151) -/

/-- **General McCuaig (2004) / RST (1999) 4-sum decomposition statement (explicit Prop, never an axiom):**
Every Pfaffian bipartite brace G with 8 ≤ |U| admits a 4-sum decomposition into planar
min-degree-≥-3 leaves (since the Heawood graph has |U| = 7 and is the unique non-4-sum
non-planar Pfaffian brace). -/
def McCuaigGeneralPfaffianDecomposition : Prop :=
  ∀ {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W),
    8 ≤ Fintype.card U →
    G.IsBrace →
    HasBipartitePfaffianSigning G →
    Nonempty (FourSumDecomp G)

/-- **Cubic specialization of McCuaig's 4-sum decomposition (explicit Prop, never an axiom):**
Every Pfaffian cubic brace B with 8 ≤ |U| admits a FourSumDecomp of B.toBipGraph. -/
def McCuaigPfaffianFourSumDecomposition : Prop :=
  ∀ {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (B : CubicBip U W),
    8 ≤ Fintype.card U →
    IsCubicBrace B →
    (∃ M : U ≃ W, (∀ u, B.adj u (M u)) ∧
      DigraphStronglyConnected (B.digraph M) ∧
      HasPfaffianSigning (B.digraph M)) →
    Nonempty (FourSumDecomp B.toBipGraph)

/-- Bridge using D1: the general Pfaffian brace 4-sum decomposition implies the cubic version. -/
theorem mccuaigCubic_of_general (hgen : McCuaigGeneralPfaffianDecomposition) :
    McCuaigPfaffianFourSumDecomposition := by
  intro U W _ _ _ _ B h8 hbrace ⟨M, hM, hsc, hpf⟩
  have hbr : B.toBipGraph.IsBrace :=
    isBrace_of_isCubicBrace_of_stronglyConnected hbrace M hM hsc
  have hpfB : HasBipartitePfaffianSigning B.toBipGraph :=
    (hasBipartitePfaffianSigning_iff_hasPfaffianSigning B.toBipGraph M hM).mpr hpf
  exact hgen B.toBipGraph h8 hbr hpfB

/-- **Main D2 → C4e-4 reduction:**
McCuaigPfaffianFourSumDecomposition implies RSTCubicPfaffianBraceDichotomy. -/
theorem rstCubicPfaffianBraceDichotomy_of_fourSumDecomp
    (hdec : McCuaigPfaffianFourSumDecomposition) :
    RSTCubicPfaffianBraceDichotomy := by
  intro U W _ _ _ _ B h8 hbrace hpf
  rcases hdec B h8 hbrace hpf with ⟨T⟩
  exact planar_or_two_c4_of_fourSumDecomp T

/-- **Assembled D2 → TriangleTwoColorableLe3 theorem:** -/
theorem triangleTwoColorableLe3_of_fourSumDecomp
    (hdec : McCuaigPfaffianFourSumDecomposition) :
    TriangleTwoColorableLe3 :=
  triangleTwoColorableLe3_of_rst (rstCubicPfaffianBraceDichotomy_of_fourSumDecomp hdec)

/-- **Direct Erdős #151 frontier corollary of D2:** -/
theorem erdos_151_n40_or_n41_of_ramsey_and_fourSumDecomp
    (hR : KnownRamsey3BoundsUpTo39) (h41 : H 41 ≤ 10)
    (hdec : McCuaigPfaffianFourSumDecomposition) :
    (∀ G : SimpleGraph (Fin 40), cliqueTransversalNumber G ≤ 40 - H 40) ∨
    (∀ G : SimpleGraph (Fin 41), cliqueTransversalNumber G ≤ 41 - H 41) :=
  erdos_151_n40_or_n41_of_ramsey_and_rst hR h41
    (rstCubicPfaffianBraceDichotomy_of_fourSumDecomp hdec)

end MathLean.Erdos151.D2
