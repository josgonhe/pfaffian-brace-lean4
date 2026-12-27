module

public import MathLean.Erdos151.D5.Base
public import MathLean.Erdos151.D5.BicWCaseB_Part1
public import MathLean.Erdos151.D5.BicWCaseB_Case3
public import MathLean.Erdos151.D5.BicWCaseB_H32
public import MathLean.Erdos151.D5.BicWCaseB_Close
public import MathLean.Erdos151.D5.BicBoth_CaseA
public import MathLean.Erdos151.D5.BicBoth_Case6_Part1
public import MathLean.Erdos151.D5.BicBoth_Case6_Part2
public import MathLean.Erdos151.D5.BicBoth_Case7_Part1
public import MathLean.Erdos151.D5.BicBoth_Case7_Part2
public import MathLean.Erdos151.D5.BicBoth_Case5_Part1
public import MathLean.Erdos151.D5.BicBoth_Case5_Part2
public import MathLean.Erdos151.D5.BicBoth_Case5_Part3

/-!
# Phase D5: Pfaffian Structure Theorem (Robertson–Seymour–Thomas / McCuaig)

Top-level module re-exporting all D5 submodules and unconditionally proving:
- `hbicBoth_strong` (double-bicontraction lifting step)
- `strongPfaffianRetractLiftingStep` (all 3 retraction branches: edge deletion,
  single bicontraction `hbicW_strong`, and double bicontraction `hbicBoth_strong`)
- `pfaffianBraceStructuralDichotomy` (Robertson–Seymour–Thomas 1999 / McCuaig 2004)
- `mcCuaigGeneralPfaffianDecomposition`
- `mcCuaigPfaffianFourSumDecomposition`
- `rstCubicPfaffianBraceDichotomy`
- `triangleTwoColorableLe3` (Erdős #151 ≤ 3 triangles per edge)
- `erdos_151_n40_or_n41_of_ramsey` (Erdős #151 frontier corollary for `n = 40` or `n = 41`)
-/

@[expose] public section

namespace MathLean.Erdos151.D5.BicW

open MathLean.Erdos151.C4
open MathLean.Erdos151.D1
open MathLean.Erdos151.D2
open MathLean.Erdos151.D3
open MathLean.Erdos151.D4
open MathLean.Erdos151.D5
open MathLean.Erdos151.D5.SphereMap
open MathLean.Erdos151.D5.CaseB2

/-- 1-parameter reduction of `StrongPfaffianRetractLiftingStep` with both `hdel_strong`
and `hbicW_strong` unconditionally discharged. -/
theorem strongPfaffianRetractLiftingStep_of_bicBoth
    (hbicBoth : ∀ {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
      (G : BipGraph U W) (u₀ u₁ u₂ : U) (w₀ : W) (hu₀ : u₀ ≠ u₂)
      (w₁ w₂ : {w : W // w ≠ w₀}),
      5 ≤ Fintype.card U → G.IsBrace → HasBipartitePfaffianSigning G →
      ¬ HasMatchingMinor HeawoodGraph.toBipGraph G → ¬ IsMcCuaigPrimitiveBrace G →
      G.adj u₀ w₀ → HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂ →
      HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂ →
      (bicontractU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂).IsBrace →
      StrongPfaffianDichotomyAt
        (bicontractU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂) →
      StrongPfaffianDichotomyAt G) :
    StrongPfaffianRetractLiftingStep :=
  strongPfaffianRetractLiftingStep_of_bicW_and_bicBoth
    (fun _ u₀ u₁ u₂ w₀ h5 hGbr hpf hnoH hnp hadj hdeg hHbr hHD ↦
      BicWCaseB.hbicW_strong u₀ u₁ u₂ w₀ h5 hGbr hpf hnoH hnp hadj hdeg hHbr hHD)
    hbicBoth

end MathLean.Erdos151.D5.BicW

namespace MathLean.Erdos151.D5.BicBoth

open MathLean.Erdos151.C4
open MathLean.Erdos151.D1
open MathLean.Erdos151.D2
open MathLean.Erdos151.D3
open MathLean.Erdos151.D4
open MathLean.Erdos151.D5
open MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.SphereMap
open MathLean.Erdos151.D5.CaseB2
open MathLean.Erdos151.D5.BicW
open MathLean.Erdos151.D5.BicWCaseB

/-- Unconditional double-bicontraction lifting step (`hbicBoth_strong`). -/
theorem hbicBoth_strong
    {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W) (u₀ u₁ u₂ : U) (w₀ : W) (hu₀ : u₀ ≠ u₂)
    (w₁ w₂ : {w : W // w ≠ w₀})
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hnoH : ¬ HasMatchingMinor HeawoodGraph.toBipGraph G)
    (_hnp : ¬ IsMcCuaigPrimitiveBrace G)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicontractU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂).IsBrace)
    (hHD : StrongPfaffianDichotomyAt
      (bicontractU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)) :
    StrongPfaffianDichotomyAt G := by
  change (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace at hHbr
  change StrongPfaffianDichotomyAt (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) at hHD
  rcases hHD with hM | ⟨T, hm1, hm2, hm3⟩
  · -- Case B: H admits a SphereBipMap M
    obtain ⟨M⟩ := hM
    let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
    let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
    let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
    by_cases hxy : H.adj x y
    · -- Case 7: x and y are adjacent in H
      exact hbicBoth_case7 h5 hGbr hpf hadj hdegW hdegU hHbr M hxy
    · -- Case 5 / Case 6: ¬ H.adj x y
      by_cases hcf : ∃ d1 d2 : Dart H, d1.tail = Sum.inl x ∧ d2.tail = Sum.inr y ∧ M.faceOf d1 = M.faceOf d2
      · -- Case 6: x and y share a face in M
        obtain ⟨d1, d2, hd1, hd2, hface⟩ := hcf
        let d_x := M.φ.symm d1
        let d_y := M.φ.symm d2
        have hface_x : M.faceOf d_x = M.faceOf d1 := by
          rw [← M.faceOf_φ d_x]; simp [d_x]
        have hface_y : M.faceOf d_y = M.faceOf d2 := by
          rw [← M.faceOf_φ d_y]; simp [d_y]
        have hdx_head : d_x.head = Sum.inl x := by
          have h1 : (M.φ d_x).tail = d_x.head := M.tail_φ d_x
          simpa [d_x, hd1] using h1.symm
        have hdy_head : d_y.head = Sum.inr y := by
          have h1 : (M.φ d_y).tail = d_y.head := M.tail_φ d_y
          simpa [d_y, hd2] using h1.symm
        exact Or.inl (hbicBoth_case6 h5 hGbr hpf hadj hdegW hdegU hHbr M hxy d_x d_y
          (hface_x.trans (hface.trans hface_y.symm)) hdx_head hdy_head)
      · -- Case 5: x and y are non-adjacent and do not share a face → Heawood minor, contradicting hnoH
        have : Nonempty ({u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ⊕ {w : {w : W // w ≠ w₀} // w ≠ w₂}) :=
          ⟨Sum.inl x⟩
        have hcard3 : 3 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := by
          have h1 : Fintype.card {u : U // u ≠ u₂} = Fintype.card U - 1 := by
            simp [Fintype.card_subtype_compl]
          have h2 : Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} = Fintype.card {u : U // u ≠ u₂} - 1 := by
            simp [Fintype.card_subtype_compl]
          omega
        have hdegx : 3 ≤ (Finset.univ.filter (fun w ↦ H.adj x w)).card :=
          degU_ge_three_of_isBrace hHbr hcard3 x
        have hne_w : (Finset.univ.filter (fun w ↦ H.adj x w)).Nonempty :=
          Finset.card_pos.mp (by omega)
        obtain ⟨w_ex, hw_ex⟩ := hne_w
        have hadj_ex : H.adj x w_ex := (Finset.mem_filter.mp hw_ex).2
        have : Nonempty M.F := ⟨M.faceOf ⟨((x, w_ex), false), hadj_ex⟩⟩
        exact False.elim (hnoH (hbicBoth_case5 h5 hGbr hpf hadj hdegW hdegU hHbr M hxy hcf))
  · -- Case A: H has a Trisector T with matching-minor pieces
    exact Or.inr (hbicBoth_caseA h5 hGbr hpf hadj hdegW hdegU hHbr T hm1 hm2 hm3)

end MathLean.Erdos151.D5.BicBoth

namespace MathLean.Erdos151.D5

open MathLean.Erdos151.C4
open MathLean.Erdos151.D1
open MathLean.Erdos151.D2
open MathLean.Erdos151.D3
open MathLean.Erdos151.D4
open MathLean.Erdos151.D5.SphereMap

/-- **Unconditional `StrongPfaffianRetractLiftingStep`** (all 3 retraction branches closed). -/
theorem strongPfaffianRetractLiftingStep : StrongPfaffianRetractLiftingStep :=
  BicW.strongPfaffianRetractLiftingStep_of_bicBoth
    (fun G u₀ u₁ u₂ w₀ hu₀ w₁ w₂ h5 hGbr hpf hnoH hnp hadj hdegW hdegU hHbr hHD ↦
      BicBoth.hbicBoth_strong G u₀ u₁ u₂ w₀ hu₀ w₁ w₂ h5 hGbr hpf hnoH hnp hadj hdegW hdegU hHbr hHD)

/-- **Unconditional Pfaffian Brace Structural Dichotomy (Robertson–Seymour–Thomas 1999 / McCuaig 2004).** -/
theorem pfaffianBraceStructuralDichotomy : PfaffianBraceStructuralDichotomy :=
  pfaffianBraceStructuralDichotomy_of_strongRetractLiftingStep strongPfaffianRetractLiftingStep

/-- **Unconditional McCuaig General Pfaffian Decomposition Theorem.** -/
theorem mcCuaigGeneralPfaffianDecomposition : McCuaigGeneralPfaffianDecomposition :=
  mcCuaigGeneralPfaffianDecomposition_of_structuralDichotomy pfaffianBraceStructuralDichotomy

/-- **Unconditional McCuaig Cubic Pfaffian 4-Sum Decomposition Theorem.** -/
theorem mcCuaigPfaffianFourSumDecomposition : McCuaigPfaffianFourSumDecomposition :=
  mcCuaigPfaffianFourSumDecomposition_of_structuralDichotomy pfaffianBraceStructuralDichotomy

/-- **Unconditional RST Cubic Pfaffian Brace Dichotomy.** -/
theorem rstCubicPfaffianBraceDichotomy : RSTCubicPfaffianBraceDichotomy :=
  rstCubicPfaffianBraceDichotomy_of_structuralDichotomy pfaffianBraceStructuralDichotomy

/-- **Unconditional `TriangleTwoColorableLe3` (Erdős #151 ≤ 3 triangles per edge).** -/
theorem triangleTwoColorableLe3 : TriangleTwoColorableLe3 :=
  triangleTwoColorableLe3_of_structuralDichotomy pfaffianBraceStructuralDichotomy

/-- **Unconditional Erdős #151 frontier corollary for `n = 40` or `n = 41` given Ramsey bounds.** -/
theorem erdos_151_n40_or_n41_of_ramsey
    (hR : KnownRamsey3BoundsUpTo39) (h41 : H 41 ≤ 10) :
    (∀ G : SimpleGraph (Fin 40), cliqueTransversalNumber G ≤ 40 - H 40) ∨
    (∀ G : SimpleGraph (Fin 41), cliqueTransversalNumber G ≤ 41 - H 41) :=
  erdos_151_n40_or_n41_of_ramsey_and_structuralDichotomy hR h41 pfaffianBraceStructuralDichotomy

end MathLean.Erdos151.D5
