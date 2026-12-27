module

public import MathLean.Erdos151.C4e1_PfaffianMinor

/-!
# Fase C, Bloque C4e-2: Combinatorial planar bipartite maps and Euler's C₄ bound

Formalizes combinatorial planar maps for cubic bipartite graphs (via faces, edge-face incidence,
and Euler's formula V - E + F = 2) and proves:
- six_le_card_fourFaces: every planar cubic bipartite map has at least 6 faces of length 4.
- exists_disjoint_fourFace_of_gluing_face: for any 4-face f₀, there exists another 4-face f₁
  completely edge-disjoint from f₀ (6 - 1 - 4 = 1 intact 4-face; 4-sum leaf survival).
- exists_two_edge_disjoint_c4_of_planar: every planar cubic bipartite map contains two
  edge-disjoint 4-cycles.
- not_isC4FreeMinusOneVertex_of_planar: no planar cubic bipartite graph satisfies
  IsC4FreeMinusOneVertex.
-/

@[expose] public section

namespace MathLean.Erdos151.C4

open Finset MathLean.Erdos151 MathLean.Erdos151.C1 MathLean.Erdos151.C3

/-- A combinatorial planar map (2-cell embedding on the sphere) of a cubic bipartite graph B. -/
structure PlanarCubicBipMap {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (B : CubicBip U W) where
  F : Type
  instFintypeF : Fintype F
  instDecEqF : DecidableEq F
  faceEdges : F → Finset (U × W)
  faceEdges_adj : ∀ f e, e ∈ faceEdges f → B.adj e.1 e.2
  euler : Fintype.card U + Fintype.card W + Fintype.card F = 3 * Fintype.card U + 2
  edge_two_faces : ∀ e : U × W, B.adj e.1 e.2 →
    (Finset.univ.filter (fun f : F ↦ e ∈ faceEdges f)).card = 2
  face_even_ge_four : ∀ f : F, 4 ≤ (faceEdges f).card ∧ (faceEdges f).card % 2 = 0
  fourFace_c4 : ∀ f : F, (faceEdges f).card = 4 → ∃ C : BipartiteC4 B, C.edges = faceEdges f

attribute [instance] PlanarCubicBipMap.instFintypeF PlanarCubicBipMap.instDecEqF

/-- Double-counting edge-face incidences in a planar cubic bipartite map:
the sum of face lengths equals 2 * |E(B)| = 6 * |U|. -/
lemma sum_faceEdges_card {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {B : CubicBip U W} (M : PlanarCubicBipMap B) :
    ∑ f : M.F, (M.faceEdges f).card = 6 * Fintype.card U := by
  let E : Finset (U × W) := Finset.univ.filter (fun e : U × W ↦ B.adj e.1 e.2)
  have hEcard : E.card = 3 * Fintype.card U := by
    have hsum : E.card = ∑ u : U, (Finset.univ.filter (fun w : W ↦ B.adj u w)).card := by
      simp only [E, Finset.card_filter, Fintype.sum_prod_type]
    rw [hsum]
    simp [B.degU, mul_comm]
  have hswap : ∑ f : M.F, (M.faceEdges f).card =
      ∑ e ∈ E, (Finset.univ.filter (fun f : M.F ↦ e ∈ M.faceEdges f)).card := by
    have h1 : ∀ f : M.F, (M.faceEdges f).card = ∑ e ∈ E, if e ∈ M.faceEdges f then 1 else 0 := by
      intro f
      rw [← Finset.card_filter]
      congr 1
      ext e
      simp only [Finset.mem_filter, E, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨M.faceEdges_adj f e h, h⟩, fun h ↦ h.2⟩
    simp_rw [h1, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap]
  have h2 : ∑ e ∈ E, (Finset.univ.filter (fun f : M.F ↦ e ∈ M.faceEdges f)).card =
      ∑ _e ∈ E, 2 := by
    refine Finset.sum_congr rfl (fun e he ↦ M.edge_two_faces e (Finset.mem_filter.mp he).2)
  rw [h2, Finset.sum_const, smul_eq_mul, hEcard]
  omega

/-- **Euler's C₄ lower bound:** every planar cubic bipartite map has at least 6 faces of length 4. -/
theorem six_le_card_fourFaces {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {B : CubicBip U W} (M : PlanarCubicBipMap B) :
    6 ≤ (Finset.univ.filter (fun f : M.F ↦ (M.faceEdges f).card = 4)).card := by
  let F4 : Finset M.F := Finset.univ.filter (fun f : M.F ↦ (M.faceEdges f).card = 4)
  let F6 : Finset M.F := Finset.univ.filter (fun f : M.F ↦ (M.faceEdges f).card ≠ 4)
  have hpart : F4.card + F6.card = Fintype.card M.F := by
    have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset M.F)
      (fun f ↦ (M.faceEdges f).card = 4) (fun _ ↦ (1 : ℕ))
    simpa [F4, F6] using this
  have hsum_split : ∑ f : M.F, (M.faceEdges f).card =
      (∑ f ∈ F4, (M.faceEdges f).card) + ∑ f ∈ F6, (M.faceEdges f).card := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun f : M.F ↦ (M.faceEdges f).card = 4)]
  have hF4 : ∑ f ∈ F4, (M.faceEdges f).card = 4 * F4.card := by
    have : ∑ f ∈ F4, (M.faceEdges f).card = ∑ _f ∈ F4, 4 :=
      Finset.sum_congr rfl (fun f hf ↦ (Finset.mem_filter.mp hf).2)
    rw [this, Finset.sum_const, smul_eq_mul]; omega
  have hF6 : 6 * F6.card ≤ ∑ f ∈ F6, (M.faceEdges f).card := by
    have : ∑ _f ∈ F6, 6 ≤ ∑ f ∈ F6, (M.faceEdges f).card := by
      refine Finset.sum_le_sum (fun f hf ↦ ?_)
      have hne : (M.faceEdges f).card ≠ 4 := (Finset.mem_filter.mp hf).2
      have ⟨hge, heven⟩ := M.face_even_ge_four f
      omega
    simpa [Finset.sum_const, smul_eq_mul, mul_comm] using this
  have htot := sum_faceEdges_card M
  have heul := M.euler
  have hUW := B.card_eq
  change 6 ≤ F4.card
  omega

/-- **4-sum leaf survival:** given any 4-face f₀ of a planar cubic bipartite map, there exists
another 4-face f₁ completely edge-disjoint from f₀ (since f₀ has 4 edges, each lying on only 1
other face, leaving at least 6 - 1 - 4 = 1 edge-disjoint 4-face). -/
theorem exists_disjoint_fourFace_of_gluing_face {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {B : CubicBip U W} (M : PlanarCubicBipMap B)
    (f₀ : M.F) (hf₀ : (M.faceEdges f₀).card = 4) :
    ∃ f₁ : M.F, f₁ ≠ f₀ ∧ (M.faceEdges f₁).card = 4 ∧
      Disjoint (M.faceEdges f₁) (M.faceEdges f₀) := by
  let F4 : Finset M.F := Finset.univ.filter (fun f : M.F ↦ (M.faceEdges f).card = 4)
  let bad : Finset M.F :=
    insert f₀ ((M.faceEdges f₀).biUnion (fun e ↦
      (Finset.univ.filter (fun f : M.F ↦ e ∈ M.faceEdges f)).erase f₀))
  have hbad_le : bad.card ≤ 5 := by
    have h1 : bad.card ≤ 1 + ((M.faceEdges f₀).biUnion (fun e ↦
        (Finset.univ.filter (fun f : M.F ↦ e ∈ M.faceEdges f)).erase f₀)).card :=
      (Finset.card_insert_le _ _).trans (by omega)
    have h2 : ((M.faceEdges f₀).biUnion (fun e ↦
        (Finset.univ.filter (fun f : M.F ↦ e ∈ M.faceEdges f)).erase f₀)).card ≤
        ∑ e ∈ M.faceEdges f₀, ((Finset.univ.filter (fun f : M.F ↦ e ∈ M.faceEdges f)).erase f₀).card :=
      Finset.card_biUnion_le
    have h3 : ∑ e ∈ M.faceEdges f₀,
        ((Finset.univ.filter (fun f : M.F ↦ e ∈ M.faceEdges f)).erase f₀).card = 4 := by
      have hterm : ∀ e ∈ M.faceEdges f₀,
          ((Finset.univ.filter (fun f : M.F ↦ e ∈ M.faceEdges f)).erase f₀).card = 1 := by
        intro e he
        have hmem : f₀ ∈ Finset.univ.filter (fun f : M.F ↦ e ∈ M.faceEdges f) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
        rw [Finset.card_erase_of_mem hmem, M.edge_two_faces e (M.faceEdges_adj f₀ e he)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hf₀]
    omega
  have hF4_ge : 6 ≤ F4.card := six_le_card_fourFaces M
  have hdiff_ne : (F4 \ bad).Nonempty := by
    refine Finset.card_pos.mp ?_
    have h1 := Finset.card_sdiff_add_card_inter F4 bad
    have h2 : (F4 ∩ bad).card ≤ bad.card := Finset.card_le_card Finset.inter_subset_right
    omega
  rcases hdiff_ne with ⟨f₁, hf₁⟩
  have hf₁F4 : f₁ ∈ F4 := (Finset.mem_sdiff.mp hf₁).1
  have hf₁bad : f₁ ∉ bad := (Finset.mem_sdiff.mp hf₁).2
  have hne : f₁ ≠ f₀ := fun h ↦ hf₁bad (h ▸ Finset.mem_insert_self f₀ _)
  refine ⟨f₁, hne, (Finset.mem_filter.mp hf₁F4).2, ?_⟩
  rw [Finset.disjoint_left]
  intro e he1 he0
  apply hf₁bad
  refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨e, he0, ?_⟩)
  exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he1⟩⟩

/-- Every planar cubic bipartite map contains two edge-disjoint 4-cycles. -/
theorem exists_two_edge_disjoint_c4_of_planar {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {B : CubicBip U W} (M : PlanarCubicBipMap B) :
    ∃ C₁ C₂ : BipartiteC4 B, Disjoint C₁.edges C₂.edges := by
  have hF4_ge := six_le_card_fourFaces M
  have hne : (Finset.univ.filter (fun f : M.F ↦ (M.faceEdges f).card = 4)).Nonempty :=
    Finset.card_pos.mp (by omega)
  rcases hne with ⟨f₀, hf₀⟩
  have hf₀4 : (M.faceEdges f₀).card = 4 := (Finset.mem_filter.mp hf₀).2
  rcases exists_disjoint_fourFace_of_gluing_face M f₀ hf₀4 with ⟨f₁, _, hf₁4, hdisj⟩
  rcases M.fourFace_c4 f₀ hf₀4 with ⟨C₀, hC₀⟩
  rcases M.fourFace_c4 f₁ hf₁4 with ⟨C₁, hC₁⟩
  exact ⟨C₁, C₀, hC₁.symm ▸ hC₀.symm ▸ hdisj⟩

/-- **Planar cubic exclusion:** no planar cubic bipartite graph satisfies IsC4FreeMinusOneVertex. -/
theorem not_isC4FreeMinusOneVertex_of_planar {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {B : CubicBip U W} (M : PlanarCubicBipMap B) :
    ¬ B.IsC4FreeMinusOneVertex := by
  rcases exists_two_edge_disjoint_c4_of_planar M with ⟨C₁, C₂, hdisj⟩
  exact not_isC4FreeMinusOneVertex_of_two_edge_disjoint_c4 C₁ C₂ hdisj

end MathLean.Erdos151.C4
