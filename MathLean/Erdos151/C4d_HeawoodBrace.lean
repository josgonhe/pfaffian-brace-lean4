module

public import MathLean.Erdos151.C4c_SumTree

/-!
# Fase C, Bloque C4d: Heawood properties, Moore bound, and the assembled C1–C4d theorem

Proves:
- HeawoodGraph is 3-regular of order 7, C₄-free, non-2-colorable (as the Fano hypergraph),
  and a cubic brace (IsCubicBrace HeawoodGraph).
- Moore bound (seven_le_card_of_c4Free_cubicBip): every nonempty C₄-free cubic bipartite graph
  satisfies 7 ≤ Fintype.card U (so no smaller C₄-free cubic bipartite graph exists).
- Grand assembled C1–C4d theorem:
    triangleTwoColorableLe3_of_heawood_unique_brace :
      HeawoodUniqueCubicBrace → TriangleTwoColorableLe3
  and its direct Erdős #151 frontier corollary:
    erdos_151_n40_or_n41_of_ramsey_and_heawood_unique_brace.
-/

@[expose] public section

namespace MathLean.Erdos151.C4

open Finset MathLean.Erdos151 MathLean.Erdos151.C1 MathLean.Erdos151.C3

/-! ### Properties of the Heawood graph / Fano hypergraph -/

/-- The 7-edge Fano hypergraph on Fin 7 corresponding to HeawoodGraph. -/
def heawoodHypergraph : Finset (Finset (Fin 7)) :=
  Finset.univ.image (fun w : Fin 7 ↦ Finset.univ.filter (fun u : Fin 7 ↦ HeawoodGraph.adj u w))

lemma heawoodGraph_card : Fintype.card (Fin 7) = 7 := rfl

private lemma heawood_not_two_colorable_aux :
    ∀ c0 c1 c2 c3 c4 c5 c6 : Bool,
      let f : Fin 7 → Bool := ![c0, c1, c2, c3, c4, c5, c6]
      ∃ w : Fin 7,
        ¬ ((∃ u : Fin 7, HeawoodGraph.adj u w ∧ f u = true) ∧
           (∃ u : Fin 7, HeawoodGraph.adj u w ∧ f u = false)) := by
  decide

/-- The Fano hypergraph (HeawoodGraph) is not 2-colorable. -/
theorem heawoodGraph_not_two_colorable : ¬ HypergraphTwoColorable heawoodHypergraph := by
  rintro ⟨c, hc⟩
  rcases heawood_not_two_colorable_aux (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) with ⟨w, hw⟩
  have hfeq : ![c 0, c 1, c 2, c 3, c 4, c 5, c 6] = c := by
    funext i; fin_cases i <;> rfl
  have hmem : Finset.univ.filter (fun u : Fin 7 ↦ HeawoodGraph.adj u w) ∈ heawoodHypergraph :=
    Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩
  rcases hc _ hmem with ⟨⟨u₁, hu₁, hcu₁⟩, ⟨u₂, hu₂, hcu₂⟩⟩
  exact hw ⟨⟨u₁, (Finset.mem_filter.mp hu₁).2, hfeq.symm ▸ hcu₁⟩,
    ⟨u₂, (Finset.mem_filter.mp hu₂).2, hfeq.symm ▸ hcu₂⟩⟩

/-- Helper: in HeawoodGraph, any 2 distinct W-vertices cover ≥ 5 U-vertices. -/
private lemma heawood_two_lines_cover :
    ∀ w₁ w₂ : Fin 7, w₁ ≠ w₂ →
      5 ≤ (Finset.univ.filter (fun u : Fin 7 ↦
        HeawoodGraph.adj u w₁ ∨ HeawoodGraph.adj u w₂)).card := by
  decide

private lemma heawood_three_lines_cover :
    ∀ w₁ w₂ w₃ : Fin 7, w₁ ≠ w₂ → w₁ ≠ w₃ → w₂ ≠ w₃ →
      6 ≤ (Finset.univ.filter (fun u : Fin 7 ↦
        HeawoodGraph.adj u w₁ ∨ HeawoodGraph.adj u w₂ ∨ HeawoodGraph.adj u w₃)).card := by
  decide

private lemma heawood_two_points_cover :
    ∀ u₁ u₂ : Fin 7, u₁ ≠ u₂ →
      5 ≤ (Finset.univ.filter (fun w : Fin 7 ↦
        HeawoodGraph.adj u₁ w ∨ HeawoodGraph.adj u₂ w)).card := by
  decide

private lemma heawood_three_points_cover :
    ∀ u₁ u₂ u₃ : Fin 7, u₁ ≠ u₂ → u₁ ≠ u₃ → u₂ ≠ u₃ →
      6 ≤ (Finset.univ.filter (fun w : Fin 7 ↦
        HeawoodGraph.adj u₁ w ∨ HeawoodGraph.adj u₂ w ∨ HeawoodGraph.adj u₃ w)).card := by
  decide

/-- HeawoodGraph is a cubic brace (no nontrivial left or right tight 3-cut). -/
theorem heawoodGraph_isCubicBrace : IsCubicBrace HeawoodGraph := by
  have hno_left : ∀ A X, ¬ IsLeftTightCut HeawoodGraph A X := by
    intro A X hcut
    have hge := leftTightCut_card_ge hcut
    have hAlt : A.card < 7 := by
      rcases hcut.2.2.1 with ⟨u, hu⟩
      have hss : A ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ A, fun h ↦
          (Finset.mem_sdiff.mp hu).2 (h.symm ▸ Finset.mem_univ u)⟩
      exact (Finset.card_lt_card hss).trans_eq (by decide)
    have hXcard : X.card = 2 ∨ X.card = 3 ∨ X.card = 4 ∨ X.card = 5 := by
      have := hcut.1; omega
    rcases hXcard with h2 | h3 | h4 | h5
    · rcases Finset.card_eq_two.mp h2 with ⟨w₁, w₂, hne, rfl⟩
      have hsub : Finset.univ.filter
          (fun u : Fin 7 ↦ HeawoodGraph.adj u w₁ ∨ HeawoodGraph.adj u w₂) ⊆ A := by
        intro u hu
        by_contra huA
        rcases (Finset.mem_filter.mp hu).2 with h | h
        · exact hcut.2.2.2 u huA w₁ (by simp) h
        · exact hcut.2.2.2 u huA w₂ (by simp) h
      have h5 := heawood_two_lines_cover w₁ w₂ hne
      have hle := Finset.card_le_card hsub
      have := hcut.1; omega
    · rcases Finset.card_eq_three.mp h3 with ⟨w₁, w₂, w₃, h12, h13, h23, rfl⟩
      have hsub : Finset.univ.filter (fun u : Fin 7 ↦
          HeawoodGraph.adj u w₁ ∨ HeawoodGraph.adj u w₂ ∨ HeawoodGraph.adj u w₃) ⊆ A := by
        intro u hu
        by_contra huA
        rcases (Finset.mem_filter.mp hu).2 with h | h | h
        · exact hcut.2.2.2 u huA w₁ (by simp) h
        · exact hcut.2.2.2 u huA w₂ (by simp) h
        · exact hcut.2.2.2 u huA w₃ (by simp) h
      have h6 := heawood_three_lines_cover w₁ w₂ w₃ h12 h13 h23
      have hle := Finset.card_le_card hsub
      have := hcut.1; omega
    · -- |X| = 4, |A| = 5, so |U \ A| = 2 and |W \ X| = 3; two points in U \ A cover ≥ 5 in W \ X!
      have hcA : (Finset.univ \ A).card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]; have := hcut.1; omega
      have hcX : (Finset.univ \ X).card = 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ, Fintype.card_fin]; omega
      rcases Finset.card_eq_two.mp hcA with ⟨u₁, u₂, hne, hUA⟩
      have hu₁ : u₁ ∉ A := by
        have : u₁ ∈ Finset.univ \ A := hUA.symm ▸ by simp
        exact (Finset.mem_sdiff.mp this).2
      have hu₂ : u₂ ∉ A := by
        have : u₂ ∈ Finset.univ \ A := hUA.symm ▸ by simp
        exact (Finset.mem_sdiff.mp this).2
      have hsub : Finset.univ.filter
          (fun w : Fin 7 ↦ HeawoodGraph.adj u₁ w ∨ HeawoodGraph.adj u₂ w) ⊆ Finset.univ \ X := by
        intro w hw
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hwX ↦ ?_⟩
        rcases (Finset.mem_filter.mp hw).2 with h | h
        · exact hcut.2.2.2 u₁ hu₁ w hwX h
        · exact hcut.2.2.2 u₂ hu₂ w hwX h
      have h5 := heawood_two_points_cover u₁ u₂ hne
      have hle := Finset.card_le_card hsub
      omega
    · -- |X| = 5, |A| = 6, so |U \ A| = 1 and |W \ X| = 2, but degU u = 3!
      rcases hcut.2.2.1 with ⟨u, hu⟩
      have huA : u ∉ A := (Finset.mem_sdiff.mp hu).2
      have hsub : Finset.univ.filter (fun w : Fin 7 ↦ HeawoodGraph.adj u w) ⊆ Finset.univ \ X := by
        intro w hw
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hwX ↦
          hcut.2.2.2 u huA w hwX (Finset.mem_filter.mp hw).2⟩
      have hcX : (Finset.univ \ X).card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ, Fintype.card_fin]; omega
      have hle := Finset.card_le_card hsub
      rw [HeawoodGraph.degU u] at hle
      omega
  have hno_right : ∀ A X, ¬ IsRightTightCut HeawoodGraph A X := by
    intro A X hcut
    have hge := leftTightCut_card_ge hcut
    have hXlt : X.card < 7 := by
      rcases hcut.2.2.1 with ⟨w, hw⟩
      have hss : X ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ X, fun h ↦
          (Finset.mem_sdiff.mp hw).2 (h.symm ▸ Finset.mem_univ w)⟩
      exact (Finset.card_lt_card hss).trans_eq (by decide)
    have hAcard : A.card = 2 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 := by
      have := hcut.1; omega
    rcases hAcard with h2 | h3 | h4 | h5
    · rcases Finset.card_eq_two.mp h2 with ⟨u₁, u₂, hne, rfl⟩
      have hsub : Finset.univ.filter
          (fun w : Fin 7 ↦ HeawoodGraph.adj u₁ w ∨ HeawoodGraph.adj u₂ w) ⊆ X := by
        intro w hw
        by_contra hwX
        rcases (Finset.mem_filter.mp hw).2 with h | h
        · exact hcut.2.2.2 w hwX u₁ (by simp) h
        · exact hcut.2.2.2 w hwX u₂ (by simp) h
      have h5 := heawood_two_points_cover u₁ u₂ hne
      have hle := Finset.card_le_card hsub
      have := hcut.1; omega
    · rcases Finset.card_eq_three.mp h3 with ⟨u₁, u₂, u₃, h12, h13, h23, rfl⟩
      have hsub : Finset.univ.filter (fun w : Fin 7 ↦
          HeawoodGraph.adj u₁ w ∨ HeawoodGraph.adj u₂ w ∨ HeawoodGraph.adj u₃ w) ⊆ X := by
        intro w hw
        by_contra hwX
        rcases (Finset.mem_filter.mp hw).2 with h | h | h
        · exact hcut.2.2.2 w hwX u₁ (by simp) h
        · exact hcut.2.2.2 w hwX u₂ (by simp) h
        · exact hcut.2.2.2 w hwX u₃ (by simp) h
      have h6 := heawood_three_points_cover u₁ u₂ u₃ h12 h13 h23
      have hle := Finset.card_le_card hsub
      have := hcut.1; omega
    · have hcX : (Finset.univ \ X).card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ, Fintype.card_fin]; have := hcut.1; omega
      have hcA : (Finset.univ \ A).card = 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]; omega
      rcases Finset.card_eq_two.mp hcX with ⟨w₁, w₂, hne, hWX⟩
      have hw₁ : w₁ ∉ X := by
        have : w₁ ∈ Finset.univ \ X := hWX.symm ▸ by simp
        exact (Finset.mem_sdiff.mp this).2
      have hw₂ : w₂ ∉ X := by
        have : w₂ ∈ Finset.univ \ X := hWX.symm ▸ by simp
        exact (Finset.mem_sdiff.mp this).2
      have hsub : Finset.univ.filter
          (fun u : Fin 7 ↦ HeawoodGraph.adj u w₁ ∨ HeawoodGraph.adj u w₂) ⊆ Finset.univ \ A := by
        intro u hu
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun huA ↦ ?_⟩
        rcases (Finset.mem_filter.mp hu).2 with h | h
        · exact hcut.2.2.2 w₁ hw₁ u huA h
        · exact hcut.2.2.2 w₂ hw₂ u huA h
      have h5 := heawood_two_lines_cover w₁ w₂ hne
      have hle := Finset.card_le_card hsub
      omega
    · rcases hcut.2.2.1 with ⟨w, hw⟩
      have hwX : w ∉ X := (Finset.mem_sdiff.mp hw).2
      have hsub : Finset.univ.filter (fun u : Fin 7 ↦ HeawoodGraph.adj u w) ⊆ Finset.univ \ A := by
        intro u hu
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun huA ↦
          hcut.2.2.2 w hwX u huA (Finset.mem_filter.mp hu).2⟩
      have hcA : (Finset.univ \ A).card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]; omega
      have hle := Finset.card_le_card hsub
      rw [HeawoodGraph.degW w] at hle
      omega
  exact ⟨hno_left, hno_right⟩

/-! ### Moore bound: no C₄-free cubic bipartite graph has order < 7 -/

/-- **Moore bound:** every nonempty C₄-free cubic bipartite graph has at least 7 vertices in each
part (so HeawoodGraph achieves the minimum possible order). -/
theorem seven_le_card_of_c4Free_cubicBip {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (B : CubicBip U W) [Nonempty U] (hc4 : B.IsC4Free) :
    7 ≤ Fintype.card U := by
  let u₀ : U := Classical.arbitrary U
  let N : Finset W := Finset.univ.filter (fun w ↦ B.adj u₀ w)
  have hN3 : N.card = 3 := B.degU u₀
  let f : W → Finset U := fun w ↦ (Finset.univ.filter (fun u ↦ B.adj u w)).erase u₀
  have hf2 : ∀ w ∈ N, (f w).card = 2 := by
    intro w hw
    have hadj : B.adj u₀ w := (Finset.mem_filter.mp hw).2
    have hmem : u₀ ∈ Finset.univ.filter (fun u ↦ B.adj u w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
    change ((Finset.univ.filter (fun u ↦ B.adj u w)).erase u₀).card = 2
    rw [Finset.card_erase_of_mem hmem, B.degW w]
  have hdisj : Set.PairwiseDisjoint (N : Set W) f := by
    intro w₁ hw₁ w₂ hw₂ hne
    change Disjoint (f w₁) (f w₂)
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    have hu₁' := Finset.mem_erase.mp hu₁
    have hu₂' := Finset.mem_erase.mp hu₂
    have hadj1 : B.adj u w₁ := (Finset.mem_filter.mp hu₁'.2).2
    have hadj2 : B.adj u w₂ := (Finset.mem_filter.mp hu₂'.2).2
    have hu₀1 : B.adj u₀ w₁ := (Finset.mem_filter.mp hw₁).2
    have hu₀2 : B.adj u₀ w₂ := (Finset.mem_filter.mp hw₂).2
    have h2 : ({u₀, u} : Finset U) ⊆ Finset.univ.filter (fun x ↦ B.adj x w₁ ∧ B.adj x w₂) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀1, hu₀2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj1, hadj2⟩
    have hle := hc4 w₁ w₂ hne
    have hcard2 := Finset.card_le_card h2
    rw [Finset.card_pair hu₁'.1.symm] at hcard2
    omega
  have hsub : N.biUnion f ⊆ Finset.univ.erase u₀ := by
    intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨w, _, huw⟩
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp huw).1, Finset.mem_univ _⟩
  have hbi : (N.biUnion f).card = 6 := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hf2, Finset.sum_const, smul_eq_mul, hN3]
  have hle := Finset.card_le_card hsub
  rw [hbi, Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ] at hle
  have hpos : 1 ≤ Fintype.card U := Fintype.card_pos
  omega

/-! ### Grand assembled C1–C4d theorems -/

/-- **Grand assembled C1–C4d theorem:**
Uniqueness of the Heawood graph among Pfaffian cubic braces that are C₄-free after deleting at
most one vertex (C4e) implies TriangleTwoColorableLe3. -/
theorem triangleTwoColorableLe3_of_heawood_unique_brace
    (huniq : HeawoodUniqueCubicBrace) : TriangleTwoColorableLe3 :=
  triangleTwoColorableLe3_of_punctured_fano_leaf
    (puncturedFanoLeafConjecture_of_heawood_unique_brace huniq)

/-- **Direct Erdős #151 frontier corollary of C1–C4d:**
Under the known Ramsey bounds up to 39, H(41) ≤ 10, and HeawoodUniqueCubicBrace (C4e),
Erdős #151 holds for n = 40 or for n = 41. -/
theorem erdos_151_n40_or_n41_of_ramsey_and_heawood_unique_brace
    (hR : KnownRamsey3BoundsUpTo39) (h41 : H 41 ≤ 10)
    (huniq : HeawoodUniqueCubicBrace) :
    (∀ G : SimpleGraph (Fin 40), cliqueTransversalNumber G ≤ 40 - H 40) ∨
    (∀ G : SimpleGraph (Fin 41), cliqueTransversalNumber G ≤ 41 - H 41) :=
  erdos_151_n40_or_n41_of_ramsey_and_tri3 hR h41
    (triangleTwoColorableLe3_of_heawood_unique_brace huniq)

end MathLean.Erdos151.C4
