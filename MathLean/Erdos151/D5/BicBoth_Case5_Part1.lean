module

public import MathLean.Erdos151.D5.BicBoth_Case7_Part2

@[expose] public section
-- === Merged from hbicBoth_caseB_case5.lean ===
namespace MathLean.Erdos151.D5.BicBoth

open MathLean.Erdos151.C1 MathLean.Erdos151.C3 MathLean.Erdos151.C4
open MathLean.Erdos151.D1 MathLean.Erdos151.D2 MathLean.Erdos151.D3 MathLean.Erdos151.D4
open MathLean.Erdos151.D5 MathLean.Erdos151.D5.SphereMap MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.CaseB2 MathLean.Erdos151.D5.BicW MathLean.Erdos151.D5.BicWCaseB

/-! ## Case 5 of McCuaig (2004) Theorem 56: `¬ H.adj x y`, `x` and `y` not cofacial

Since `hbicBoth` already receives `hnoH : ¬ HasMatchingMinor HeawoodGraph.toBipGraph G`,
every subcase of Case 5 derives `False`:
- `H29g` (4 internally disjoint `(x,y)`-paths covering all 4 color pairs) → `K_{3,3}` (`False`).
- `H29l` (`H35b`: 3 `(x,y)`-paths + ear `Q` from `x₂` to internal vertex `z` of `P₀`) → `K_{3,3}` (`False`).
- `H29i` (`H34b`, `H34d`, `H35f`) → `not_pfaffian_bicBoth_H36f` (`False`).
- `H34e` → `H34f` (`HeawoodGraph` bisubdivision) → `HasMatchingMinor HeawoodGraph.toBipGraph G` (`False`).
-/

section Case5Killers

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- **`H29g` killer:** If `G` has the bicBoth frame `{u₀, u₁, u₂} × {w₀, w₁, w₂}` with
`pmG u₀ = w₂`, `pmG u₂ = w₀`, a `MatchedChain` `P₁₁` from `u₁` to `w₁`, and three
`AltChain`s `P₁₂` (`u₁ → w₂`), `P₂₁` (`u₂ → w₁`), `P₂₂` (`u₂ → w₂`), all internally
disjoint and avoiding `{u₀, u₁, u₂}`, then `G` is not Pfaffian (`K_{3,3}` bisubdivision). -/
theorem not_pfaffian_bicBoth_H29g {G : BipGraph U W}
    (hpf : HasBipartitePfaffianSigning G)
    (u₀ u₁ u₂ : U) (w₀ w₁ w₂ : W)
    (hu01 : u₀ ≠ u₁) (hu02 : u₀ ≠ u₂) (hu12 : u₁ ≠ u₂)
    (hw01 : w₀ ≠ w₁) (hw02 : w₀ ≠ w₂) (hw12 : w₁ ≠ w₂)
    (hadj00 : G.adj u₀ w₀) (hadj10 : G.adj u₁ w₀) (hadj01 : G.adj u₀ w₁)
    (pmG : U ≃ W) (hpmG : ∀ u, G.adj u (pmG u))
    (hpm0 : pmG u₀ = w₂) (hpm2 : pmG u₂ = w₀)
    (P11 P12 P21 P22 : List U)
    (hP11 : MatchedChain G pmG u₁ w₁ P11)
    (hP12 : AltChain G pmG u₁ w₂ P12)
    (hP21 : AltChain G pmG u₂ w₁ P21)
    (hP22 : AltChain G pmG u₂ w₂ P22)
    (hP11_av : ∀ v ∈ P11, v ≠ u₀ ∧ v ≠ u₁ ∧ v ≠ u₂)
    (hP12_av : ∀ v ∈ P12, v ≠ u₀ ∧ v ≠ u₁ ∧ v ≠ u₂)
    (hP21_av : ∀ v ∈ P21, v ≠ u₀ ∧ v ≠ u₁ ∧ v ≠ u₂)
    (hP22_av : ∀ v ∈ P22, v ≠ u₀ ∧ v ≠ u₁ ∧ v ≠ u₂)
    (h11_12 : ∀ v ∈ P11, v ∉ P12) (h11_21 : ∀ v ∈ P11, v ∉ P21) (h11_22 : ∀ v ∈ P11, v ∉ P22)
    (h12_21 : ∀ v ∈ P12, v ∉ P21) (h12_22 : ∀ v ∈ P12, v ∉ P22) (h21_22 : ∀ v ∈ P21, v ∉ P22) :
    False := by
  let fU : Fin 3 → U := ![u₀, u₁, u₂]
  let fW : Fin 3 → W := ![w₂, w₁, w₀]
  have hfU_inj : Function.Injective fU := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [fU] at hab ⊢
    all_goals first
      | exact absurd hab hu01 | exact absurd hab.symm hu01
      | exact absurd hab hu02 | exact absurd hab.symm hu02
      | exact absurd hab hu12 | exact absurd hab.symm hu12
  have hfW_inj : Function.Injective fW := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [fW] at hab ⊢
    all_goals first
      | exact absurd hab hw01 | exact absurd hab.symm hw01
      | exact absurd hab hw02 | exact absurd hab.symm hw02
      | exact absurd hab hw12 | exact absurd hab.symm hw12
  have hnot_range : ∀ v, v ≠ u₀ ∧ v ≠ u₁ ∧ v ≠ u₂ → v ∉ Set.range fU := by
    intro v ⟨h0, h1, h2⟩ ⟨a, ha⟩
    fin_cases a <;> simp [fU] at ha
    · exact h0 ha.symm
    · exact h1 ha.symm
    · exact h2 ha.symm
  let M_int : Fin 3 → List U := ![[], P11, []]
  let Ls : Fin 3 → Fin 3 → List U := fun i j ↦
    match i, j with
    | 0, 1 => []
    | 0, 2 => []
    | 1, 0 => P12
    | 1, 2 => []
    | 2, 0 => P22
    | 2, 1 => P21
    | _, _ => []
  exact not_pfaffian_of_k33_bisubdivision ((M_int 0).length + (M_int 1).length + (M_int 2).length)
    hpf pmG hpmG fU fW hfU_inj hfW_inj M_int
    (fun i ↦ by
      fin_cases i
      · change MatchedChain G pmG u₀ w₂ []; exact ⟨List.nodup_nil, fun _ ↦ hpm0, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · exact hP11
      · change MatchedChain G pmG u₂ w₀ []; exact ⟨List.nodup_nil, fun _ ↦ hpm2, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩)
    Ls
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
      · change AltChain G pmG u₀ w₁ []; exact ⟨List.nodup_nil, fun _ ↦ hadj01, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · change AltChain G pmG u₀ w₀ []; exact ⟨List.nodup_nil, fun _ ↦ hadj00, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · exact hP12
      · change AltChain G pmG u₁ w₀ []; exact ⟨List.nodup_nil, fun _ ↦ hadj10, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · exact hP22
      · exact hP21)
    (fun i v hv ↦ by
      fin_cases i <;> simp [M_int] at hv
      exact hnot_range v (hP11_av v hv))
    (fun i j hij v hv ↦ by
      fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;> simp [Ls] at hv
      · exact hnot_range v (hP12_av v hv)
      · exact hnot_range v (hP22_av v hv)
      · exact hnot_range v (hP21_av v hv))
    (fun i₁ i₂ hne v hv1 hv2 ↦ by
      fin_cases i₁ <;> fin_cases i₂ <;> simp [M_int] at hne hv1 hv2)
    (fun i₁ i₂ j₂ hij v hv1 hv2 ↦ by
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> simp [M_int, Ls] at hij hv1 hv2
      · exact h11_12 v hv1 hv2
      · exact h11_22 v hv1 hv2
      · exact h11_21 v hv1 hv2)
    (fun i₁ j₁ i₂ j₂ h1 h2 hne v hv1 hv2 ↦ by
      fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
        simp [Ls] at h1 h2 hne hv1 hv2
      · exact h12_22 v hv1 hv2
      · exact h12_21 v hv1 hv2
      · exact h12_22 v hv2 hv1
      · exact h21_22 v hv2 hv1
      · exact h12_21 v hv2 hv1
      · exact h21_22 v hv1 hv2)
    rfl

/-- **`H29l` (`H35b`) killer:** If `G` has the bicBoth frame `{u₀, u₁, u₂} × {w₀, w₁, w₂}`
with `pmG u₀ = w₂`, `pmG u₂ = w₀`, a vertex `z : W` distinct from `w₀, w₁`,
a `MatchedChain` `P0_hi` from `u₀` to `z` (starting `u₀ → w₂ → ... → z`),
a `MatchedChain` `P1` from `u₁` to `w₁`, and three `AltChain`s:
`P0_lo` (`u₁ → z`), `P2` (`u₂ → w₁`), `Q` (`u₂ → z`), all internally disjoint
and avoiding `{u₀, u₁, u₂}`, then `G` is not Pfaffian (`K_{3,3}` bisubdivision). -/
theorem not_pfaffian_bicBoth_H29l {G : BipGraph U W}
    (hpf : HasBipartitePfaffianSigning G)
    (u₀ u₁ u₂ : U) (w₀ w₁ : W) (z : W)
    (hu01 : u₀ ≠ u₁) (hu02 : u₀ ≠ u₂) (hu12 : u₁ ≠ u₂)
    (hw01 : w₀ ≠ w₁) (hz0 : z ≠ w₀) (hz1 : z ≠ w₁)
    (hadj00 : G.adj u₀ w₀) (hadj10 : G.adj u₁ w₀) (hadj01 : G.adj u₀ w₁)
    (pmG : U ≃ W) (hpmG : ∀ u, G.adj u (pmG u))
    (hpm2 : pmG u₂ = w₀)
    (P0_hi P1 P0_lo P2 Q : List U)
    (hP0_hi : MatchedChain G pmG u₀ z P0_hi)
    (hP1 : MatchedChain G pmG u₁ w₁ P1)
    (hP0_lo : AltChain G pmG u₁ z P0_lo)
    (hP2 : AltChain G pmG u₂ w₁ P2)
    (hQ : AltChain G pmG u₂ z Q)
    (hP0hi_av : ∀ v ∈ P0_hi, v ≠ u₀ ∧ v ≠ u₁ ∧ v ≠ u₂)
    (hP1_av : ∀ v ∈ P1, v ≠ u₀ ∧ v ≠ u₁ ∧ v ≠ u₂)
    (hP0lo_av : ∀ v ∈ P0_lo, v ≠ u₀ ∧ v ≠ u₁ ∧ v ≠ u₂)
    (hP2_av : ∀ v ∈ P2, v ≠ u₀ ∧ v ≠ u₁ ∧ v ≠ u₂)
    (hQ_av : ∀ v ∈ Q, v ≠ u₀ ∧ v ≠ u₁ ∧ v ≠ u₂)
    (h_hi_1 : ∀ v ∈ P0_hi, v ∉ P1)
    (h_hi_lo : ∀ v ∈ P0_hi, v ∉ P0_lo) (h_hi_2 : ∀ v ∈ P0_hi, v ∉ P2) (h_hi_Q : ∀ v ∈ P0_hi, v ∉ Q)
    (h_1_lo : ∀ v ∈ P1, v ∉ P0_lo) (h_1_2 : ∀ v ∈ P1, v ∉ P2) (h_1_Q : ∀ v ∈ P1, v ∉ Q)
    (h_lo_2 : ∀ v ∈ P0_lo, v ∉ P2) (h_lo_Q : ∀ v ∈ P0_lo, v ∉ Q) (h_2_Q : ∀ v ∈ P2, v ∉ Q) :
    False := by
  let fU : Fin 3 → U := ![u₀, u₁, u₂]
  let fW : Fin 3 → W := ![z, w₁, w₀]
  have hfU_inj : Function.Injective fU := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [fU] at hab ⊢
    all_goals first
      | exact absurd hab hu01 | exact absurd hab.symm hu01
      | exact absurd hab hu02 | exact absurd hab.symm hu02
      | exact absurd hab hu12 | exact absurd hab.symm hu12
  have hfW_inj : Function.Injective fW := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [fW] at hab ⊢
    all_goals first
      | exact absurd hab hw01 | exact absurd hab.symm hw01
      | exact absurd hab hz0 | exact absurd hab.symm hz0
      | exact absurd hab hz1 | exact absurd hab.symm hz1
  have hnot_range : ∀ v, v ≠ u₀ ∧ v ≠ u₁ ∧ v ≠ u₂ → v ∉ Set.range fU := by
    intro v ⟨h0, h1, h2⟩ ⟨a, ha⟩
    fin_cases a <;> simp [fU] at ha
    · exact h0 ha.symm
    · exact h1 ha.symm
    · exact h2 ha.symm
  let M_int : Fin 3 → List U := ![P0_hi, P1, []]
  let Ls : Fin 3 → Fin 3 → List U := fun i j ↦
    match i, j with
    | 0, 1 => []
    | 0, 2 => []
    | 1, 0 => P0_lo
    | 1, 2 => []
    | 2, 0 => Q
    | 2, 1 => P2
    | _, _ => []
  exact not_pfaffian_of_k33_bisubdivision ((M_int 0).length + (M_int 1).length + (M_int 2).length)
    hpf pmG hpmG fU fW hfU_inj hfW_inj M_int
    (fun i ↦ by
      fin_cases i
      · exact hP0_hi
      · exact hP1
      · change MatchedChain G pmG u₂ w₀ []; exact ⟨List.nodup_nil, fun _ ↦ hpm2, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩)
    Ls
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
      · change AltChain G pmG u₀ w₁ []; exact ⟨List.nodup_nil, fun _ ↦ hadj01, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · change AltChain G pmG u₀ w₀ []; exact ⟨List.nodup_nil, fun _ ↦ hadj00, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · exact hP0_lo
      · change AltChain G pmG u₁ w₀ []; exact ⟨List.nodup_nil, fun _ ↦ hadj10, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · exact hQ
      · exact hP2)
    (fun i v hv ↦ by
      fin_cases i <;> simp [M_int] at hv
      · exact hnot_range v (hP0hi_av v hv)
      · exact hnot_range v (hP1_av v hv))
    (fun i j hij v hv ↦ by
      fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;> simp [Ls] at hv
      · exact hnot_range v (hP0lo_av v hv)
      · exact hnot_range v (hQ_av v hv)
      · exact hnot_range v (hP2_av v hv))
    (fun i₁ i₂ hne v hv1 hv2 ↦ by
      fin_cases i₁ <;> fin_cases i₂ <;> simp [M_int] at hne hv1 hv2
      · exact h_hi_1 v hv1 hv2
      · exact h_hi_1 v hv2 hv1)
    (fun i₁ i₂ j₂ hij v hv1 hv2 ↦ by
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> simp [M_int, Ls] at hij hv1 hv2
      · exact h_hi_lo v hv1 hv2
      · exact h_hi_Q v hv1 hv2
      · exact h_hi_2 v hv1 hv2
      · exact h_1_lo v hv1 hv2
      · exact h_1_Q v hv1 hv2
      · exact h_1_2 v hv1 hv2)
    (fun i₁ j₁ i₂ j₂ h1 h2 hne v hv1 hv2 ↦ by
      fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
        simp [Ls] at h1 h2 hne hv1 hv2
      · exact h_lo_Q v hv1 hv2
      · exact h_lo_2 v hv1 hv2
      · exact h_lo_Q v hv2 hv1
      · exact h_2_Q v hv2 hv1
      · exact h_lo_2 v hv2 hv1
      · exact h_2_Q v hv1 hv2)
    rfl

/-- **Base case (`N = 0`) for `HeawoodGraph` matching minor:**
Given 7 `pmG`-matched branch pairs `(fU i, fW i)` and 14 pairwise internally disjoint
`AltChain`s for `j - i = 1` and `j - i = 3` (avoiding `Set.range fU`),
`G` has `HeawoodGraph.toBipGraph` as a matching minor! -/
theorem hasMatchingMinor_heawood_of_altChains {G : BipGraph U W}
    (pmG : U ≃ W) (hpmG : ∀ u, G.adj u (pmG u))
    (fU : Fin 7 → U) (fW : Fin 7 → W)
    (hfU_inj : Function.Injective fU) (hfW_inj : Function.Injective fW)
    (hpm_eq : ∀ i : Fin 7, pmG (fU i) = fW i)
    (Ls1 Ls3 : Fin 7 → List U)
    (hL1 : ∀ i : Fin 7, AltChain G pmG (fU i) (fW (i + 1)) (Ls1 i))
    (hL3 : ∀ i : Fin 7, AltChain G pmG (fU i) (fW (i + 3)) (Ls3 i))
    (hL1_av : ∀ i : Fin 7, ∀ u ∈ Ls1 i, u ∉ Set.range fU)
    (hL3_av : ∀ i : Fin 7, ∀ u ∈ Ls3 i, u ∉ Set.range fU)
    (h11 : ∀ i₁ i₂ : Fin 7, i₁ ≠ i₂ → ∀ u ∈ Ls1 i₁, u ∉ Ls1 i₂)
    (h33 : ∀ i₁ i₂ : Fin 7, i₁ ≠ i₂ → ∀ u ∈ Ls3 i₁, u ∉ Ls3 i₂)
    (h13 : ∀ i₁ i₂ : Fin 7, ∀ u ∈ Ls1 i₁, u ∉ Ls3 i₂) :
    HasMatchingMinor HeawoodGraph.toBipGraph G := by
  classical
  let ιU : Fin 7 ↪ U := ⟨fU, hfU_inj⟩
  let ιW : Fin 7 ↪ W := ⟨fW, hfW_inj⟩
  have hpm_out : ∀ u : U, u ∉ Set.range ιU → pmG u ∉ Set.range ιW := by
    intro u hu ⟨j, hj⟩
    exact hu ⟨j, pmG.injective ((hpm_eq j).trans hj)⟩
  let fRest : {u : U // u ∉ Set.range ιU} → {w : W // w ∉ Set.range ιW} :=
    fun u ↦ ⟨pmG u.1, hpm_out u.1 u.2⟩
  have hfRest_inj : Function.Injective fRest := fun a b h ↦
    Subtype.ext (pmG.injective (congrArg Subtype.val h))
  have hcard_eq : Fintype.card {u : U // u ∉ Set.range ιU} = Fintype.card {w : W // w ∉ Set.range ιW} := by
    have hU7 : Fintype.card {u : U // u ∈ Set.range ιU} = 7 := by
      rw [Fintype.card_congr (Equiv.ofInjective ιU ιU.injective).symm, Fintype.card_fin]
    have hW7 : Fintype.card {w : W // w ∈ Set.range ιW} = 7 := by
      rw [Fintype.card_congr (Equiv.ofInjective ιW ιW.injective).symm, Fintype.card_fin]
    have hU := Fintype.card_subtype_compl (fun u : U ↦ u ∈ Set.range ιU)
    have hW := Fintype.card_subtype_compl (fun w : W ↦ w ∈ Set.range ιW)
    have hUW : Fintype.card U = Fintype.card W := Fintype.card_congr pmG
    omega
  let M_rest : {u : U // u ∉ Set.range ιU} ≃ {w : W // w ∉ Set.range ιW} :=
    Equiv.ofBijective fRest ((Fintype.bijective_iff_injective_and_card fRest).mpr ⟨hfRest_inj, hcard_eq⟩)
  let K₀ : BipGraph (Fin 7) (Fin 7) :=
    { adj := fun i j ↦ i = j
      decAdj := inferInstance }
  let cs : ConformalSubgraph K₀ G :=
    { ιU := ιU
      ιW := ιW
      map_adj := fun i j hij ↦ by subst hij; show G.adj (fU i) (fW i); rw [← hpm_eq i]; exact hpmG (fU i)
      M_rest := M_rest
      M_rest_adj := fun u ↦ hpmG u.1 }
  let xs : Fin 14 → Fin 7 := fun k ↦ if h : k.val < 7 then ⟨k.val, h⟩ else ⟨k.val - 7, by omega⟩
  let ys : Fin 14 → Fin 7 := fun k ↦ if h : k.val < 7 then ⟨k.val, h⟩ + 1 else ⟨k.val - 7, by omega⟩ + 3
  let Ls : Fin 14 → List U := fun k ↦ if h : k.val < 7 then Ls1 ⟨k.val, h⟩ else Ls3 ⟨k.val - 7, by omega⟩
  have hL : ∀ k : Fin 14, AltChain G pmG (fU (xs k)) (fW (ys k)) (Ls k) := fun k ↦ by
    dsimp only [xs, ys, Ls]; split_ifs with h
    · exact hL1 ⟨k.val, h⟩
    · exact hL3 ⟨k.val - 7, by omega⟩
  have hL_av : ∀ k : Fin 14, ∀ u ∈ Ls k, u ∉ Set.range fU := fun k ↦ by
    dsimp only [Ls]; split_ifs with h
    · exact hL1_av ⟨k.val, h⟩
    · exact hL3_av ⟨k.val - 7, by omega⟩
  let Ps : ∀ k : Fin 14, AltPath cs (xs k) (ys k) := fun k ↦
    { len := (Ls k).length
      us := fun i ↦ ⟨(Ls k)[i.val]'i.isLt, hL_av k _ (List.getElem_mem i.isLt)⟩
      us_inj := fun a b hab ↦ (List.nodup_iff_injective_getElem.mp (hL k).nodup) (congrArg Subtype.val hab)
      adj_first := by
        split_ifs with h
        · exact (hL k).empty_adj h
        · exact (hL k).head_adj (Nat.pos_of_ne_zero h)
      adj_mid := fun i hi ↦ (hL k).mid_adj i.val hi
      adj_last := fun h ↦ (hL k).last_adj h }
  have hdisj : ∀ k₁ k₂ : Fin 14, k₁ ≠ k₂ → ∀ a b, (Ps k₁).us a ≠ (Ps k₂).us b := by
    intro k₁ k₂ hne a b heq
    have hval : (Ls k₁)[a.val]'a.isLt = (Ls k₂)[b.val]'b.isLt := congrArg Subtype.val heq
    have hm1 : (Ls k₁)[a.val]'a.isLt ∈ Ls k₁ := List.getElem_mem a.isLt
    have hm2 : (Ls k₁)[a.val]'a.isLt ∈ Ls k₂ := hval ▸ List.getElem_mem b.isLt
    dsimp only [Ls] at hm1 hm2
    by_cases h1 : k₁.val < 7 <;> by_cases h2 : k₂.val < 7 <;> simp only [h1, h2, ↓reduceDIte] at hm1 hm2
    · exact h11 ⟨k₁.val, h1⟩ ⟨k₂.val, h2⟩ (fun h ↦ hne (Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) h))) _ hm1 hm2
    · exact h13 ⟨k₁.val, h1⟩ ⟨k₂.val - 7, by omega⟩ _ hm1 hm2
    · exact h13 ⟨k₂.val, h2⟩ ⟨k₁.val - 7, by omega⟩ _ hm2 hm1
    · exact h33 ⟨k₁.val - 7, by omega⟩ ⟨k₂.val - 7, by omega⟩
        (fun h ↦ hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))) _ hm1 hm2
  have hminor := hasMatchingMinor_addEdgesList_of_altPaths cs 14 xs ys Ps hdisj
  have hiso : BipGraph.Iso HeawoodGraph.toBipGraph
      (addEdgesList K₀ (List.ofFn (fun k : Fin 14 ↦ (xs k, ys k)))) :=
    { eU := Equiv.refl (Fin 7)
      eW := Equiv.refl (Fin 7)
      map_adj := fun i j ↦ Iff.symm <| by
        change (HeawoodGraph.adj i j) ↔ (addEdgesList K₀ (List.ofFn (fun k : Fin 14 ↦ (xs k, ys k)))).adj i j
        rw [addEdgesList_adj_iff]
        simp only [K₀, List.mem_ofFn]
        constructor
        · rintro (h0 | h1 | h3)
          · left; exact (sub_eq_zero.mp h0).symm
          · right
            refine ⟨⟨i.val, by omega⟩, ?_⟩
            simp only [xs, ys, i.isLt, ↓reduceDIte, Fin.eta, Prod.mk.injEq, true_and]
            exact (eq_add_of_sub_eq' h1).symm
          · right
            refine ⟨⟨i.val + 7, by omega⟩, ?_⟩
            simp only [xs, ys, show ¬ (i.val + 7 < 7) by omega, ↓reduceDIte,
              show i.val + 7 - 7 = i.val by omega, Fin.eta, Prod.mk.injEq, true_and]
            exact (eq_add_of_sub_eq' h3).symm
        · rintro (rfl | ⟨k, hk⟩)
          · left; exact sub_self i
          · simp only [Prod.mk.injEq] at hk
            rcases hk with ⟨hxi, hyj⟩
            dsimp only [xs, ys] at hxi hyj
            split_ifs at hxi hyj with hk7
            · right; left; rw [← hyj, ← hxi]; exact add_sub_cancel_left _ _
            · right; right; rw [← hyj, ← hxi]; exact add_sub_cancel_left _ _ }
  exact HasMatchingMinor.trans (HasMatchingMinor.iso hiso) hminor


set_option linter.unusedVariables false in
/-- **Full `HeawoodGraph` matching-minor bisubdivision theorem:**
If `G` has 7 branch pairs `(fU i, fW i)`, 7 `MatchedChain`s `M_int i` (`fU i → fW i`),
and 14 `AltChain`s `Ls1 i` (`fU i → fW (i+1)`) and `Ls3 i` (`fU i → fW (i+3)`),
all internally pairwise disjoint and avoiding `Set.range fU`, then
`HasMatchingMinor HeawoodGraph.toBipGraph G`. -/
theorem hasMatchingMinor_heawood_of_bisubdivision :
    ∀ (N : ℕ) {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
      {G : BipGraph U W}
      (pmG : U ≃ W) (hpmG : ∀ u, G.adj u (pmG u))
      (fU : Fin 7 → U) (fW : Fin 7 → W)
      (hfU_inj : Function.Injective fU) (hfW_inj : Function.Injective fW)
      (M_int : Fin 7 → List U)
      (hM : ∀ i : Fin 7, MatchedChain G pmG (fU i) (fW i) (M_int i))
      (Ls1 Ls3 : Fin 7 → List U)
      (hL1 : ∀ i : Fin 7, AltChain G pmG (fU i) (fW (i + 1)) (Ls1 i))
      (hL3 : ∀ i : Fin 7, AltChain G pmG (fU i) (fW (i + 3)) (Ls3 i))
      (hM_av : ∀ i : Fin 7, ∀ u ∈ M_int i, u ∉ Set.range fU)
      (hL1_av : ∀ i : Fin 7, ∀ u ∈ Ls1 i, u ∉ Set.range fU)
      (hL3_av : ∀ i : Fin 7, ∀ u ∈ Ls3 i, u ∉ Set.range fU)
      (hMM : ∀ i₁ i₂ : Fin 7, i₁ ≠ i₂ → ∀ u ∈ M_int i₁, u ∉ M_int i₂)
      (hML1 : ∀ i₁ i₂ : Fin 7, ∀ u ∈ M_int i₁, u ∉ Ls1 i₂)
      (hML3 : ∀ i₁ i₂ : Fin 7, ∀ u ∈ M_int i₁, u ∉ Ls3 i₂)
      (h11 : ∀ i₁ i₂ : Fin 7, i₁ ≠ i₂ → ∀ u ∈ Ls1 i₁, u ∉ Ls1 i₂)
      (h33 : ∀ i₁ i₂ : Fin 7, i₁ ≠ i₂ → ∀ u ∈ Ls3 i₁, u ∉ Ls3 i₂)
      (h13 : ∀ i₁ i₂ : Fin 7, ∀ u ∈ Ls1 i₁, u ∉ Ls3 i₂)
      (hN : (Finset.univ.sum fun i : Fin 7 ↦ (M_int i).length) = N),
    HasMatchingMinor HeawoodGraph.toBipGraph G := by
  intro N
  induction N with
  | zero =>
    intro U W _ _ _ _ G pmG hpmG fU fW hfU_inj hfW_inj M_int hM Ls1 Ls3 hL1 hL3
      hM_av hL1_av hL3_av hMM hML1 hML3 h11 h33 h13 hN
    have hM0 : ∀ i : Fin 7, (M_int i).length = 0 := fun i ↦
      Nat.eq_zero_of_le_zero (hN ▸ Finset.single_le_sum (f := fun j : Fin 7 ↦ (M_int j).length) (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i))
    exact hasMatchingMinor_heawood_of_altChains pmG hpmG fU fW hfU_inj hfW_inj
      (fun i ↦ (hM i).empty_eq (hM0 i)) Ls1 Ls3 hL1 hL3 hL1_av hL3_av h11 h33 h13
  | succ N ih =>
    intro U W _ _ _ _ G pmG hpmG fU fW hfU_inj hfW_inj M_int hM Ls1 Ls3 hL1 hL3
      hM_av hL1_av hL3_av hMM hML1 hML3 h11 h33 h13 hN
    classical
    have hex : ∃ i₀ : Fin 7, 0 < (M_int i₀).length := by
      by_contra h; push Not at h
      have h0 : (Finset.univ.sum fun i : Fin 7 ↦ (M_int i).length) = 0 :=
        Finset.sum_eq_zero (fun i _ ↦ Nat.eq_zero_of_le_zero (h i))
      omega
    rcases hex with ⟨i₀, hi₀⟩
    let u₀ : U := fU i₀
    let a₀ : U := (M_int i₀)[0]'hi₀
    let w₁ : W := pmG u₀
    have ha₀_mem : a₀ ∈ M_int i₀ := List.getElem_mem hi₀
    have hu₀_ne_a₀ : u₀ ≠ a₀ := fun h ↦ hM_av i₀ a₀ ha₀_mem ⟨i₀, h⟩
    have ha₀_not_fU : ∀ i : Fin 7, fU i ≠ a₀ := fun i h ↦ hM_av i₀ a₀ ha₀_mem ⟨i, h⟩
    have ha₀_not_M : ∀ i : Fin 7, i ≠ i₀ → a₀ ∉ M_int i := fun i hi hm ↦ hMM i₀ i hi.symm a₀ ha₀_mem hm
    have ha₀_not_L1 : ∀ i : Fin 7, a₀ ∉ Ls1 i := fun i hm ↦ hML1 i₀ i a₀ ha₀_mem hm
    have ha₀_not_L3 : ∀ i : Fin 7, a₀ ∉ Ls3 i := fun i hm ↦ hML3 i₀ i a₀ ha₀_mem hm
    have hw₁_not_fW : ∀ j : Fin 7, fW j ≠ w₁ := by
      intro j hj
      by_cases hlen : (M_int j).length = 0
      · have h1 := (hM j).empty_eq hlen
        have : j = i₀ := hfU_inj (pmG.injective (h1.trans hj))
        subst this; omega
      · have hpos : 0 < (M_int j).length := Nat.pos_of_ne_zero hlen
        have h1 := (hM j).last_eq hpos
        have : (M_int j)[(M_int j).length - 1]'(by omega) = u₀ := pmG.injective (h1.trans hj)
        exact hM_av j _ (List.getElem_mem (by omega)) ⟨i₀, this.symm⟩
    let G_sub : BipGraph U W :=
      { adj := fun u w ↦ G.adj u w ∧ (w = w₁ → u = u₀ ∨ u = a₀)
        decAdj := inferInstance }
    let cs_sub : ConformalSubgraph G_sub G :=
      { ιU := Function.Embedding.refl U
        ιW := Function.Embedding.refl W
        map_adj := fun _ _ h ↦ h.1
        M_rest :=
          { toFun := fun x ↦ False.elim (x.2 ⟨x.1, rfl⟩)
            invFun := fun y ↦ False.elim (y.2 ⟨y.1, rfl⟩)
            left_inv := fun x ↦ False.elim (x.2 ⟨x.1, rfl⟩)
            right_inv := fun y ↦ False.elim (y.2 ⟨y.1, rfl⟩) }
        M_rest_adj := fun x ↦ False.elim (x.2 ⟨x.1, rfl⟩) }
    have hdeg_w₁ : HasDegTwoW G_sub w₁ u₀ a₀ := by
      refine ⟨hu₀_ne_a₀, fun u ↦ ⟨fun h ↦ h.2 rfl, ?_⟩⟩
      rintro (rfl | rfl)
      · exact ⟨hpmG u₀, fun _ ↦ Or.inl rfl⟩
      · exact ⟨(hM i₀).head_adj hi₀, fun _ ↦ Or.inr rfl⟩
    let G' := bicontractW G_sub w₁ u₀ a₀
    let pm' : {u : U // u ≠ a₀} ≃ {w : W // w ≠ w₁} :=
      { toFun := fun u ↦
          if h : u.1 = u₀ then ⟨pmG a₀, fun heq ↦ hu₀_ne_a₀ (pmG.injective heq).symm⟩
          else ⟨pmG u.1, fun heq ↦ h (pmG.injective heq)⟩
        invFun := fun w ↦
          if h : pmG.symm w.1 = a₀ then ⟨u₀, hu₀_ne_a₀⟩
          else ⟨pmG.symm w.1, h⟩
        left_inv := fun ⟨u, hu⟩ ↦ by
          by_cases h : u = u₀
          · subst h; simp
          · simp [h, hu]
        right_inv := fun ⟨w, hw⟩ ↦ by
          by_cases h : pmG.symm w = a₀
          · simp [h, show pmG a₀ = w by rw [← h, Equiv.apply_symm_apply]]
          · have hne : pmG.symm w ≠ u₀ := fun heq ↦ hw (by dsimp [w₁]; rw [← heq, Equiv.apply_symm_apply])
            simp [h, hne] }
    have hpm'_u0_val : ∀ (hu : u₀ ≠ a₀), (pm' ⟨u₀, hu⟩).1 = pmG a₀ := fun _ ↦ by simp [pm']
    have hpm'_val : ∀ (u : {u : U // u ≠ a₀}), u.1 ≠ u₀ → (pm' u).1 = pmG u.1 := by
      intro ⟨u, hu⟩ hne; simp [pm', hne]
    have hpm'_adj : ∀ u : {u : U // u ≠ a₀}, G'.adj u (pm' u) := by
      intro ⟨u, hu⟩
      by_cases h : u = u₀
      · subst h
        simp only [G', bicontractW, ↓reduceIte, G_sub, hpm'_u0_val]
        exact Or.inr ⟨hpmG a₀, fun _ ↦ Or.inr trivial⟩
      · simp only [G', bicontractW, h, ↓reduceIte, G_sub, hpm'_val ⟨u, hu⟩ h]
        exact ⟨hpmG u, fun heq ↦ False.elim (h (pmG.injective heq))⟩
    have hadj_G' : ∀ (u : {u : U // u ≠ a₀}) (w : {w : W // w ≠ w₁}), G.adj u.1 w.1 → G'.adj u w := by
      intro ⟨u, hu⟩ ⟨w, hw⟩ hadj
      by_cases h : u = u₀
      · subst h; simp only [G', bicontractW, ↓reduceIte, G_sub]
        exact Or.inl ⟨hadj, fun heq ↦ False.elim (hw heq)⟩
      · simp only [G', bicontractW, h, ↓reduceIte, G_sub]
        exact ⟨hadj, fun heq ↦ False.elim (hw heq)⟩
    let fU' : Fin 7 → {u : U // u ≠ a₀} := fun i ↦ ⟨fU i, ha₀_not_fU i⟩
    let fW' : Fin 7 → {w : W // w ≠ w₁} := fun j ↦ ⟨fW j, hw₁_not_fW j⟩
    have hfU'_inj : Function.Injective fU' := fun a b h ↦ hfU_inj (congrArg Subtype.val h)
    have hfW'_inj : Function.Injective fW' := fun a b h ↦ hfW_inj (congrArg Subtype.val h)
    let liftList : ∀ (L : List U), (∀ u ∈ L, u ≠ a₀) → List {u : U // u ≠ a₀} :=
      fun L hL ↦ L.attach.map (fun x ↦ ⟨x.1, hL x.1 x.2⟩)
    have hlift_len : ∀ (L : List U) (h : ∀ u ∈ L, u ≠ a₀), (liftList L h).length = L.length := by
      intro L h; simp [liftList]
    have hlift_get : ∀ (L : List U) (h : ∀ u ∈ L, u ≠ a₀) (k : ℕ) (hk : k < L.length),
        ((liftList L h)[k]'(by rw [hlift_len]; exact hk)).1 = L[k]'hk := by
      intro L h k hk; simp [liftList]
    have hlift_mem : ∀ (L : List U) (h : ∀ u ∈ L, u ≠ a₀) (u : {u : U // u ≠ a₀}),
        u ∈ liftList L h ↔ u.1 ∈ L := by
      intro L h ⟨u, hu⟩; simp [liftList]
    have hlift_nd : ∀ (L : List U) (h : ∀ u ∈ L, u ≠ a₀), L.Nodup → (liftList L h).Nodup := by
      intro L h hnd
      exact List.Nodup.map (fun x y hxy ↦ Subtype.ext (congrArg (fun z : {u : U // u ≠ a₀} ↦ z.1) hxy)) (List.nodup_attach.mpr hnd)
    have htail_not_a0 : ∀ u ∈ (M_int i₀).tail, u ≠ a₀ := by
      intro u hu heq; subst heq
      have hnd := (hM i₀).nodup
      rcases hcons : M_int i₀ with _ | ⟨hd, tl⟩
      · rw [hcons] at hi₀; simp at hi₀
      · rw [hcons] at hnd hu
        have hhd : hd = a₀ := by dsimp [a₀]; simp [hcons]
        rw [hhd] at hnd
        exact (List.nodup_cons.mp hnd).1 hu
    let M_int' : Fin 7 → List {u : U // u ≠ a₀} := fun i ↦
      if h : i = i₀ then liftList (M_int i₀).tail htail_not_a0
      else liftList (M_int i) (fun u hu heq ↦ ha₀_not_M i h (heq ▸ hu))
    let Ls1' : Fin 7 → List {u : U // u ≠ a₀} := fun i ↦
      liftList (Ls1 i) (fun u hu heq ↦ ha₀_not_L1 i (heq ▸ hu))
    let Ls3' : Fin 7 → List {u : U // u ≠ a₀} := fun i ↦
      liftList (Ls3 i) (fun u hu heq ↦ ha₀_not_L3 i (heq ▸ hu))
    have hM' : ∀ i : Fin 7, MatchedChain G' pm' (fU' i) (fW' i) (M_int' i) := by
      intro i
      by_cases hi : i = i₀
      · rw [hi]
        have hM_eq : M_int' i₀ = liftList (M_int i₀).tail htail_not_a0 := by simp [M_int']
        rw [hM_eq]
        have hpm'_u0 : (pm' (fU' i₀)).1 = pmG a₀ := hpm'_u0_val _
        refine ⟨hlift_nd _ _ (hM i₀).nodup.tail, ?_, ?_, ?_, ?_⟩
        · intro hlen
          rw [hlift_len, List.length_tail] at hlen
          have h1 : (M_int i₀).length = 1 := by omega
          apply Subtype.ext; rw [hpm'_u0]
          have hlast := (hM i₀).last_eq hi₀
          have h0eq : (M_int i₀)[(M_int i₀).length - 1]'(by omega) = a₀ := by dsimp [a₀]; congr 1
          rw [← h0eq]; exact hlast
        · intro hpos
          rw [hlift_len, List.length_tail] at hpos
          apply hadj_G'
          rw [hlift_get _ _ 0 (by rw [List.length_tail]; omega), List.getElem_tail, hpm'_u0]
          exact (hM i₀).mid_adj 0 (by omega)
        · intro k hk
          rw [hlift_len, List.length_tail] at hk
          apply hadj_G'
          have hne_u0 : ((liftList (M_int i₀).tail htail_not_a0)[k]'(by rw [hlift_len, List.length_tail]; omega)).1 ≠ u₀ := by
            rw [hlift_get _ _ k (by rw [List.length_tail]; omega)]
            intro heq; exact hM_av i₀ _ (List.mem_of_mem_tail (List.getElem_mem _)) ⟨i₀, heq.symm⟩
          rw [hpm'_val _ hne_u0, hlift_get _ _ (k + 1) (by rw [List.length_tail]; omega),
              hlift_get _ _ k (by rw [List.length_tail]; omega), List.getElem_tail, List.getElem_tail]
          simpa [Nat.add_assoc] using (hM i₀).mid_adj (k + 1) (by omega)
        · intro hpos
          have hpos' : 0 < (M_int i₀).tail.length := by rwa [hlift_len] at hpos
          apply Subtype.ext
          have hne_u0 : ((liftList (M_int i₀).tail htail_not_a0)[(liftList (M_int i₀).tail htail_not_a0).length - 1]'(by omega)).1 ≠ u₀ := by
            rw [hlift_get _ _ _ (by rw [hlift_len]; omega)]
            intro heq; exact hM_av i₀ _ (List.mem_of_mem_tail (List.getElem_mem _)) ⟨i₀, heq.symm⟩
          rw [hpm'_val _ hne_u0, hlift_get _ _ _ (by rw [hlift_len]; omega), List.getElem_tail]
          have hidx : (liftList (M_int i₀).tail htail_not_a0).length - 1 + 1 = (M_int i₀).length - 1 := by
            rw [hlift_len, List.length_tail]; rw [List.length_tail] at hpos'; omega
          simpa [hidx] using (hM i₀).last_eq hi₀
      · have hne_M : ∀ u ∈ M_int i, u ≠ a₀ := fun u hu heq ↦ ha₀_not_M i hi (heq ▸ hu)
        have hM_eq : M_int' i = liftList (M_int i) hne_M := by simp [M_int', hi]
        rw [hM_eq]
        have hfi_ne : fU i ≠ u₀ := fun h ↦ hi (hfU_inj h)
        have hpm'_fi : (pm' (fU' i)).1 = pmG (fU i) := hpm'_val (fU' i) hfi_ne
        refine ⟨hlift_nd (M_int i) hne_M (hM i).nodup, ?_, ?_, ?_, ?_⟩
        · intro hlen; rw [hlift_len] at hlen; apply Subtype.ext; rw [hpm'_fi]; exact (hM i).empty_eq hlen
        · intro hpos; rw [hlift_len] at hpos; apply hadj_G'
          rw [hlift_get _ _ 0 hpos, hpm'_fi]; exact (hM i).head_adj hpos
        · intro k hk; rw [hlift_len] at hk; apply hadj_G'
          have hne_u0 : ((liftList (M_int i) hne_M)[k]'(by rw [hlift_len]; omega)).1 ≠ u₀ := by
            rw [hlift_get _ _ k (by omega)]
            intro heq; exact hM_av i _ (List.getElem_mem _) ⟨i₀, heq.symm⟩
          rw [hpm'_val _ hne_u0, hlift_get _ _ (k + 1) hk, hlift_get _ _ k (by omega)]
          exact (hM i).mid_adj k hk
        · intro hpos
          have hpos' : 0 < (M_int i).length := by rwa [hlift_len] at hpos
          apply Subtype.ext
          have hne_u0 : ((liftList (M_int i) hne_M)[(liftList (M_int i) hne_M).length - 1]'(by omega)).1 ≠ u₀ := by
            rw [hlift_get _ _ _ (by rw [hlift_len]; omega)]
            intro heq; exact hM_av i _ (List.getElem_mem _) ⟨i₀, heq.symm⟩
          rw [hpm'_val _ hne_u0, hlift_get _ _ _ (by rw [hlift_len]; omega)]
          have hidx : (liftList (M_int i) hne_M).length - 1 = (M_int i).length - 1 := by rw [hlift_len]
          simpa [hidx] using (hM i).last_eq hpos'
    have liftAlt : ∀ (i j : Fin 7) (L : List U) (hL : AltChain G pmG (fU i) (fW j) L)
        (hav : ∀ u ∈ L, u ∉ Set.range fU) (hna : ∀ u ∈ L, u ≠ a₀),
        AltChain G' pm' (fU' i) (fW' j) (liftList L hna) := by
      intro i j L hL hav hna
      refine ⟨hlift_nd L hna hL.nodup, ?_, ?_, ?_, ?_⟩
      · intro hlen; rw [hlift_len] at hlen; exact hadj_G' _ _ (hL.empty_adj hlen)
      · intro hpos; rw [hlift_len] at hpos; apply hadj_G'
        have hne_u0 : ((liftList L hna)[0]'(by rw [hlift_len]; exact hpos)).1 ≠ u₀ := by
          rw [hlift_get _ _ 0 hpos]; intro heq; exact hav _ (List.getElem_mem hpos) ⟨i₀, heq.symm⟩
        rw [hpm'_val _ hne_u0, hlift_get _ _ 0 hpos]; exact hL.head_adj hpos
      · intro k hk; rw [hlift_len] at hk; apply hadj_G'
        have hne_u0 : ((liftList L hna)[k + 1]'(by rw [hlift_len]; exact hk)).1 ≠ u₀ := by
          rw [hlift_get _ _ (k + 1) hk]; intro heq; exact hav _ (List.getElem_mem hk) ⟨i₀, heq.symm⟩
        rw [hpm'_val _ hne_u0, hlift_get _ _ (k + 1) hk, hlift_get _ _ k (by omega)]
        exact hL.mid_adj k hk
      · intro hpos
        have hpos' : 0 < L.length := by rwa [hlift_len] at hpos
        apply hadj_G'
        rw [hlift_get _ _ _ (by rw [hlift_len]; omega)]
        have hidx : (liftList L hna).length - 1 = L.length - 1 := by rw [hlift_len]
        simpa [hidx] using hL.last_adj hpos'
    have hM'_mem : ∀ i : Fin 7, ∀ u ∈ M_int' i, u.1 ∈ M_int i := by
      intro i u hu
      by_cases hi : i = i₀
      · subst hi; simp only [M_int', ↓reduceDIte, hlift_mem] at hu; exact List.mem_of_mem_tail hu
      · simp only [M_int', hi, ↓reduceDIte, hlift_mem] at hu; exact hu
    have hN' : (Finset.univ.sum fun i : Fin 7 ↦ (M_int' i).length) = N := by
      have hsub : ∀ i : Fin 7, (M_int' i).length = if i = i₀ then (M_int i₀).length - 1 else (M_int i).length := by
        intro i; by_cases hi : i = i₀
        · subst hi; simp [M_int', hlift_len, List.length_tail]
        · simp [M_int', hi, hlift_len]
      simp_rw [hsub]
      have hsum := Finset.add_sum_erase Finset.univ (fun i : Fin 7 ↦ (M_int i).length) (Finset.mem_univ i₀)
      have hsum' := Finset.add_sum_erase Finset.univ (fun i : Fin 7 ↦ if i = i₀ then (M_int i₀).length - 1 else (M_int i).length) (Finset.mem_univ i₀)
      have heq : (Finset.univ.erase i₀).sum (fun i : Fin 7 ↦ if i = i₀ then (M_int i₀).length - 1 else (M_int i).length) =
          (Finset.univ.erase i₀).sum (fun i : Fin 7 ↦ (M_int i).length) :=
        Finset.sum_congr rfl (fun i hi ↦ by simp [Finset.ne_of_mem_erase hi])
      simp only [↓reduceIte, heq] at hsum'
      omega
    have hLs1'_mem : ∀ i u, u ∈ Ls1' i → u.1 ∈ Ls1 i := fun i u hu ↦ (hlift_mem (Ls1 i) (fun v hv heq ↦ ha₀_not_L1 i (heq ▸ hv)) u).mp hu
    have hLs3'_mem : ∀ i u, u ∈ Ls3' i → u.1 ∈ Ls3 i := fun i u hu ↦ (hlift_mem (Ls3 i) (fun v hv heq ↦ ha₀_not_L3 i (heq ▸ hv)) u).mp hu
    have hminor' : HasMatchingMinor HeawoodGraph.toBipGraph G' :=
      ih pm' hpm'_adj fU' fW' hfU'_inj hfW'_inj M_int' hM' Ls1' Ls3'
        (fun i ↦ liftAlt i (i + 1) (Ls1 i) (hL1 i) (hL1_av i) (fun u hu heq ↦ ha₀_not_L1 i (heq ▸ hu)))
        (fun i ↦ liftAlt i (i + 3) (Ls3 i) (hL3 i) (hL3_av i) (fun u hu heq ↦ ha₀_not_L3 i (heq ▸ hu)))
        (fun i u hu ⟨j, hj⟩ ↦ hM_av i u.1 (hM'_mem i u hu) ⟨j, congrArg Subtype.val hj⟩)
        (fun i u hu ⟨j, hj⟩ ↦ hL1_av i u.1 (hLs1'_mem i u hu) ⟨j, congrArg Subtype.val hj⟩)
        (fun i u hu ⟨j, hj⟩ ↦ hL3_av i u.1 (hLs3'_mem i u hu) ⟨j, congrArg Subtype.val hj⟩)
        (fun i₁ i₂ hne u hu1 hu2 ↦ hMM i₁ i₂ hne u.1 (hM'_mem i₁ u hu1) (hM'_mem i₂ u hu2))
        (fun i₁ i₂ u hu1 hu2 ↦ hML1 i₁ i₂ u.1 (hM'_mem i₁ u hu1) (hLs1'_mem i₂ u hu2))
        (fun i₁ i₂ u hu1 hu2 ↦ hML3 i₁ i₂ u.1 (hM'_mem i₁ u hu1) (hLs3'_mem i₂ u hu2))
        (fun i₁ i₂ hne u hu1 hu2 ↦ h11 i₁ i₂ hne u.1 (hLs1'_mem i₁ u hu1) (hLs1'_mem i₂ u hu2))
        (fun i₁ i₂ hne u hu1 hu2 ↦ h33 i₁ i₂ hne u.1 (hLs3'_mem i₁ u hu1) (hLs3'_mem i₂ u hu2))
        (fun i₁ i₂ u hu1 hu2 ↦ h13 i₁ i₂ u.1 (hLs1'_mem i₁ u hu1) (hLs3'_mem i₂ u hu2))
        hN'
    exact HasMatchingMinor.trans hminor'
      (HasMatchingMinor.trans (HasMatchingMinor.bicontractW G_sub w₁ u₀ a₀ hdeg_w₁)
        (HasMatchingMinor.conformal cs_sub))


/-- **`H34e` → `H34f` (`HeawoodGraph`) killer:**
Given the bicBoth frame `{u₀, u₁, u₂} × {w₀, w₁, w₂}`, 4 penultimate vertices `a₀, a₁, a₂, a₃ ∈ U`
and 4 internal targets `b₀, b₁, b₂, b₃ ∈ W`, the 4 `MatchedChain`s `M₀..M₃` and 8 `AltChain`s
`A₀..A₃, Q₀..Q₃` of `H34f`, all pairwise internally disjoint and avoiding `{u₀, u₁, u₂, a₀, a₁, a₂, a₃}`,
`G` has `HeawoodGraph.toBipGraph` as a matching minor! -/
theorem hasMatchingMinor_heawood_of_H34e {G : BipGraph U W}
    (pmG : U ≃ W) (hpmG : ∀ u, G.adj u (pmG u))
    (u₀ u₁ u₂ a₀ a₁ a₂ a₃ : U) (w₀ w₁ w₂ b₀ b₁ b₂ b₃ : W)
    (hfU_inj : Function.Injective (![u₀, a₀, u₁, u₂, a₁, a₂, a₃] : Fin 7 → U))
    (hfW_inj : Function.Injective (![w₂, w₁, b₀, w₀, b₁, b₂, b₃] : Fin 7 → W))
    (hpm0 : pmG u₀ = w₂) (hpma0 : pmG a₀ = w₁) (hpm2 : pmG u₂ = w₀)
    (hadj00 : G.adj u₀ w₀) (hadj01 : G.adj u₀ w₁) (hadj10 : G.adj u₁ w₀)
    (hadja1 : G.adj a₁ w₂) (hadja2 : G.adj a₂ w₁) (hadja3 : G.adj a₃ w₂)
    (M0 M1 M2 M3 A0 A1 A2 A3 Q0 Q1 Q2 Q3 : List U)
    (hM0 : MatchedChain G pmG u₁ b₀ M0)
    (hM1 : MatchedChain G pmG a₁ b₁ M1)
    (hM2 : MatchedChain G pmG a₂ b₂ M2)
    (hM3 : MatchedChain G pmG a₃ b₃ M3)
    (hA0 : AltChain G pmG a₀ b₀ A0)
    (hA1 : AltChain G pmG u₂ b₁ A1)
    (hA2 : AltChain G pmG u₁ b₂ A2)
    (hA3 : AltChain G pmG u₂ b₃ A3)
    (hQ0 : AltChain G pmG a₀ b₁ Q0)
    (hQ1 : AltChain G pmG a₁ b₂ Q1)
    (hQ2 : AltChain G pmG a₂ b₃ Q2)
    (hQ3 : AltChain G pmG a₃ b₀ Q3)
    (hav : ∀ L ∈ ([M0, M1, M2, M3, A0, A1, A2, A3, Q0, Q1, Q2, Q3] : List (List U)),
      ∀ u ∈ L, u ∉ Set.range (![u₀, a₀, u₁, u₂, a₁, a₂, a₃] : Fin 7 → U))
    (hdisj : ∀ (p q : Fin 12), p ≠ q →
      ∀ u ∈ (![M0, M1, M2, M3, A0, A1, A2, A3, Q0, Q1, Q2, Q3] : Fin 12 → List U) p,
        u ∉ (![M0, M1, M2, M3, A0, A1, A2, A3, Q0, Q1, Q2, Q3] : Fin 12 → List U) q) :
    HasMatchingMinor HeawoodGraph.toBipGraph G := by
  let fU : Fin 7 → U := ![u₀, a₀, u₁, u₂, a₁, a₂, a₃]
  let fW : Fin 7 → W := ![w₂, w₁, b₀, w₀, b₁, b₂, b₃]
  let M_int : Fin 7 → List U := ![[], [], M0, [], M1, M2, M3]
  let Ls1 : Fin 7 → List U := ![[], A0, [], A1, Q1, Q2, []]
  let Ls3 : Fin 7 → List U := ![[], Q0, A2, A3, [], [], Q3]
  have hav' : ∀ (p : Fin 12), ∀ u ∈ (![M0, M1, M2, M3, A0, A1, A2, A3, Q0, Q1, Q2, Q3] : Fin 12 → List U) p,
      u ∉ Set.range fU := fun p ↦ by
    fin_cases p <;> exact hav _ (by simp)
  exact hasMatchingMinor_heawood_of_bisubdivision
    (Finset.univ.sum fun i : Fin 7 ↦ (M_int i).length)
    pmG hpmG fU fW hfU_inj hfW_inj M_int
    (fun i ↦ by
      fin_cases i
      · change MatchedChain G pmG u₀ w₂ []; exact ⟨List.nodup_nil, fun _ ↦ hpm0, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · change MatchedChain G pmG a₀ w₁ []; exact ⟨List.nodup_nil, fun _ ↦ hpma0, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · exact hM0
      · change MatchedChain G pmG u₂ w₀ []; exact ⟨List.nodup_nil, fun _ ↦ hpm2, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · exact hM1
      · exact hM2
      · exact hM3)
    Ls1 Ls3
    (fun i ↦ by
      fin_cases i
      · change AltChain G pmG u₀ w₁ []; exact ⟨List.nodup_nil, fun _ ↦ hadj01, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · exact hA0
      · change AltChain G pmG u₁ w₀ []; exact ⟨List.nodup_nil, fun _ ↦ hadj10, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · exact hA1
      · exact hQ1
      · exact hQ2
      · change AltChain G pmG a₃ w₂ []; exact ⟨List.nodup_nil, fun _ ↦ hadja3, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩)
    (fun i ↦ by
      fin_cases i
      · change AltChain G pmG u₀ w₀ []; exact ⟨List.nodup_nil, fun _ ↦ hadj00, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · exact hQ0
      · exact hA2
      · exact hA3
      · change AltChain G pmG a₁ w₂ []; exact ⟨List.nodup_nil, fun _ ↦ hadja1, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · change AltChain G pmG a₂ w₁ []; exact ⟨List.nodup_nil, fun _ ↦ hadja2, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · exact hQ3)
    (fun i u hu ↦ by
      fin_cases i <;> simp [M_int] at hu
      · exact hav' 0 u hu
      · exact hav' 1 u hu
      · exact hav' 2 u hu
      · exact hav' 3 u hu)
    (fun i u hu ↦ by
      fin_cases i <;> simp [Ls1] at hu
      · exact hav' 4 u hu
      · exact hav' 5 u hu
      · exact hav' 9 u hu
      · exact hav' 10 u hu)
    (fun i u hu ↦ by
      fin_cases i <;> simp [Ls3] at hu
      · exact hav' 8 u hu
      · exact hav' 6 u hu
      · exact hav' 7 u hu
      · exact hav' 11 u hu)
    (fun i₁ i₂ hne u hu1 hu2 ↦ by
      fin_cases i₁ <;> fin_cases i₂ <;> simp [M_int] at hne hu1 hu2
      all_goals first
        | exact hdisj 0 1 (by decide) u hu1 hu2 | exact hdisj 0 2 (by decide) u hu1 hu2 | exact hdisj 0 3 (by decide) u hu1 hu2
        | exact hdisj 1 0 (by decide) u hu1 hu2 | exact hdisj 1 2 (by decide) u hu1 hu2 | exact hdisj 1 3 (by decide) u hu1 hu2
        | exact hdisj 2 0 (by decide) u hu1 hu2 | exact hdisj 2 1 (by decide) u hu1 hu2 | exact hdisj 2 3 (by decide) u hu1 hu2
        | exact hdisj 3 0 (by decide) u hu1 hu2 | exact hdisj 3 1 (by decide) u hu1 hu2 | exact hdisj 3 2 (by decide) u hu1 hu2)
    (fun i₁ i₂ u hu1 hu2 ↦ by
      fin_cases i₁ <;> fin_cases i₂ <;> simp [M_int, Ls1] at hu1 hu2
      all_goals first
        | exact hdisj 0 4 (by decide) u hu1 hu2 | exact hdisj 0 5 (by decide) u hu1 hu2 | exact hdisj 0 9 (by decide) u hu1 hu2 | exact hdisj 0 10 (by decide) u hu1 hu2
        | exact hdisj 1 4 (by decide) u hu1 hu2 | exact hdisj 1 5 (by decide) u hu1 hu2 | exact hdisj 1 9 (by decide) u hu1 hu2 | exact hdisj 1 10 (by decide) u hu1 hu2
        | exact hdisj 2 4 (by decide) u hu1 hu2 | exact hdisj 2 5 (by decide) u hu1 hu2 | exact hdisj 2 9 (by decide) u hu1 hu2 | exact hdisj 2 10 (by decide) u hu1 hu2
        | exact hdisj 3 4 (by decide) u hu1 hu2 | exact hdisj 3 5 (by decide) u hu1 hu2 | exact hdisj 3 9 (by decide) u hu1 hu2 | exact hdisj 3 10 (by decide) u hu1 hu2)
    (fun i₁ i₂ u hu1 hu2 ↦ by
      fin_cases i₁ <;> fin_cases i₂ <;> simp [M_int, Ls3] at hu1 hu2
      all_goals first
        | exact hdisj 0 8 (by decide) u hu1 hu2 | exact hdisj 0 6 (by decide) u hu1 hu2 | exact hdisj 0 7 (by decide) u hu1 hu2 | exact hdisj 0 11 (by decide) u hu1 hu2
        | exact hdisj 1 8 (by decide) u hu1 hu2 | exact hdisj 1 6 (by decide) u hu1 hu2 | exact hdisj 1 7 (by decide) u hu1 hu2 | exact hdisj 1 11 (by decide) u hu1 hu2
        | exact hdisj 2 8 (by decide) u hu1 hu2 | exact hdisj 2 6 (by decide) u hu1 hu2 | exact hdisj 2 7 (by decide) u hu1 hu2 | exact hdisj 2 11 (by decide) u hu1 hu2
        | exact hdisj 3 8 (by decide) u hu1 hu2 | exact hdisj 3 6 (by decide) u hu1 hu2 | exact hdisj 3 7 (by decide) u hu1 hu2 | exact hdisj 3 11 (by decide) u hu1 hu2)
    (fun i₁ i₂ hne u hu1 hu2 ↦ by
      fin_cases i₁ <;> fin_cases i₂ <;> simp [Ls1] at hne hu1 hu2
      all_goals first
        | exact hdisj 4 5 (by decide) u hu1 hu2 | exact hdisj 4 9 (by decide) u hu1 hu2 | exact hdisj 4 10 (by decide) u hu1 hu2
        | exact hdisj 5 4 (by decide) u hu1 hu2 | exact hdisj 5 9 (by decide) u hu1 hu2 | exact hdisj 5 10 (by decide) u hu1 hu2
        | exact hdisj 9 4 (by decide) u hu1 hu2 | exact hdisj 9 5 (by decide) u hu1 hu2 | exact hdisj 9 10 (by decide) u hu1 hu2
        | exact hdisj 10 4 (by decide) u hu1 hu2 | exact hdisj 10 5 (by decide) u hu1 hu2 | exact hdisj 10 9 (by decide) u hu1 hu2)
    (fun i₁ i₂ hne u hu1 hu2 ↦ by
      fin_cases i₁ <;> fin_cases i₂ <;> simp [Ls3] at hne hu1 hu2
      all_goals first
        | exact hdisj 8 6 (by decide) u hu1 hu2 | exact hdisj 8 7 (by decide) u hu1 hu2 | exact hdisj 8 11 (by decide) u hu1 hu2
        | exact hdisj 6 8 (by decide) u hu1 hu2 | exact hdisj 6 7 (by decide) u hu1 hu2 | exact hdisj 6 11 (by decide) u hu1 hu2
        | exact hdisj 7 8 (by decide) u hu1 hu2 | exact hdisj 7 6 (by decide) u hu1 hu2 | exact hdisj 7 11 (by decide) u hu1 hu2
        | exact hdisj 11 8 (by decide) u hu1 hu2 | exact hdisj 11 6 (by decide) u hu1 hu2 | exact hdisj 11 7 (by decide) u hu1 hu2)
    (fun i₁ i₂ u hu1 hu2 ↦ by
      fin_cases i₁ <;> fin_cases i₂ <;> simp [Ls1, Ls3] at hu1 hu2
      all_goals first
        | exact hdisj 4 8 (by decide) u hu1 hu2 | exact hdisj 4 6 (by decide) u hu1 hu2 | exact hdisj 4 7 (by decide) u hu1 hu2 | exact hdisj 4 11 (by decide) u hu1 hu2
        | exact hdisj 5 8 (by decide) u hu1 hu2 | exact hdisj 5 6 (by decide) u hu1 hu2 | exact hdisj 5 7 (by decide) u hu1 hu2 | exact hdisj 5 11 (by decide) u hu1 hu2
        | exact hdisj 9 8 (by decide) u hu1 hu2 | exact hdisj 9 6 (by decide) u hu1 hu2 | exact hdisj 9 7 (by decide) u hu1 hu2 | exact hdisj 9 11 (by decide) u hu1 hu2
        | exact hdisj 10 8 (by decide) u hu1 hu2 | exact hdisj 10 6 (by decide) u hu1 hu2 | exact hdisj 10 7 (by decide) u hu1 hu2 | exact hdisj 10 11 (by decide) u hu1 hu2)
    rfl

end Case5Killers

end MathLean.Erdos151.D5.BicBoth

-- === Merged from hbicBoth_caseB_case5_part2.lean ===
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000

namespace MathLean.Erdos151.D5.BicBoth

open MathLean.Erdos151.C1 MathLean.Erdos151.C3 MathLean.Erdos151.C4
open MathLean.Erdos151.D1 MathLean.Erdos151.D2 MathLean.Erdos151.D3 MathLean.Erdos151.D4
open MathLean.Erdos151.D5 MathLean.Erdos151.D5.SphereMap MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.CaseB2 MathLean.Erdos151.D5.BicW MathLean.Erdos151.D5.BicWCaseB

section Case5DirPathTools

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- Truncate a non-empty nodup directed path `L` (with `L.head ∈ S` and `L.getLast ∈ T`)
at its LAST visit to `S` and then its FIRST visit to `T` after that, so all strictly internal
vertices avoid `S ∪ T`. -/
lemma dpath_trim_ST {H : BipGraph U W} (pm : U ≃ W)
    (S T : Finset U) (hdisj : Disjoint S T)
    (L : List U) (hne : L ≠ []) (hnd : L.Nodup)
    (hhd : L.head hne ∈ S) (hlt : L.getLast hne ∈ T)
    (hed : ∀ i (hi : i + 1 < L.length), H.adj L[i] (pm L[i + 1])) :
    ∃ (P : DirPath H pm),
      P.head ∈ S ∧ P.last ∈ T ∧ 2 ≤ P.verts.length ∧
      (∀ u ∈ P.verts, u ∈ L) ∧
      (∀ u ∈ P.verts.tail.dropLast, u ∉ S ∧ u ∉ T) := by
  classical
  have hexS : ∃ i : Fin L.length, L[i.val] ∈ S :=
    ⟨⟨0, List.length_pos_of_ne_nil hne⟩, by rwa [← List.head_eq_getElem_zero hne]⟩
  let idxS : Finset (Fin L.length) := Finset.univ.filter (fun i ↦ L[i.val] ∈ S)
  have hidxS_ne : idxS.Nonempty := by
    rcases hexS with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let i₀ := idxS.max' hidxS_ne
  have hi₀_S : L[i₀.val] ∈ S := (Finset.mem_filter.mp (Finset.max'_mem idxS hidxS_ne)).2
  have hi₀_max : ∀ j : Fin L.length, i₀.val < j.val → L[j.val] ∉ S := by
    intro j hj hS
    have hle := Finset.le_max' idxS j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)
    exact Nat.not_lt_of_ge hle hj
  let L₁ := L.drop i₀.val
  have hL1_len : L₁.length = L.length - i₀.val := List.length_drop
  have hL1_pos : 0 < L₁.length := by omega
  have hL1_ne : L₁ ≠ [] := List.ne_nil_of_length_pos hL1_pos
  have hL1_get : ∀ k (hk : k < L₁.length), L₁[k] = L[i₀.val + k]'(by omega) := fun k hk ↦
    List.getElem_drop
  have hL1_hd : L₁[0] ∈ S := by rw [hL1_get 0 hL1_pos]; simpa using hi₀_S
  have hL1_lt : L₁[L₁.length - 1]'(by omega) ∈ T := by
    rw [hL1_get (L₁.length - 1) (by omega)]
    have : i₀.val + (L₁.length - 1) = L.length - 1 := by omega
    simp only [this, ← List.getLast_eq_getElem hne]; exact hlt
  let idxT : Finset (Fin L₁.length) := Finset.univ.filter (fun j ↦ L₁[j.val] ∈ T)
  have hidxT_ne : idxT.Nonempty :=
    ⟨⟨L₁.length - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL1_lt⟩⟩
  let j₀ := idxT.min' hidxT_ne
  have hj₀_T : L₁[j₀.val] ∈ T := (Finset.mem_filter.mp (Finset.min'_mem idxT hidxT_ne)).2
  have hj₀_min : ∀ k : Fin L₁.length, k.val < j₀.val → L₁[k.val] ∉ T := by
    intro k hk hT
    have hle := Finset.min'_le idxT k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)
    exact Nat.not_lt_of_ge hle hk
  have hj₀_pos : 0 < j₀.val := by
    by_contra h0; push Not at h0
    have hj0 : j₀.val = 0 := by omega
    have hmemT : L₁[0] ∈ T := by simpa [hj0] using hj₀_T
    exact Finset.disjoint_left.mp hdisj hL1_hd hmemT
  let vs := L₁.take (j₀.val + 1)
  have hvs_len : vs.length = j₀.val + 1 := List.length_take_of_le (by omega)
  have hvs_ne : vs ≠ [] := by intro h; rw [h] at hvs_len; simp at hvs_len
  have hvs_nd : vs.Nodup := (hnd.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
  have hvs_get : ∀ k (hk : k < vs.length), vs[k] = L[i₀.val + k]'(by omega) := by
    intro k hk; simp only [vs, List.getElem_take, hL1_get k (by omega)]
  have hvs_step : ∀ k (hk : k + 1 < vs.length), H.adj (vs[k]'(by omega)) (pm (vs[k + 1]'hk)) := by
    intro k hk; rw [hvs_get k (by omega), hvs_get (k + 1) hk]
    have := hed (i₀.val + k) (by omega)
    simpa [Nat.add_assoc] using this
  let P : DirPath H pm := ⟨vs, hvs_ne, hvs_nd, hvs_step⟩
  refine ⟨P, ?_, ?_, by change 2 ≤ vs.length; omega, ?_, ?_⟩
  · change vs.head hvs_ne ∈ S
    rw [List.head_eq_getElem_zero, hvs_get 0 (by omega)]; simpa using hi₀_S
  · change vs.getLast hvs_ne ∈ T
    rw [List.getLast_eq_getElem, hvs_get (vs.length - 1) (by omega)]
    have : i₀.val + (vs.length - 1) = i₀.val + j₀.val := by omega
    simpa [this, hL1_get j₀.val j₀.2] using hj₀_T
  · intro u hu
    exact List.drop_subset i₀.val L (List.take_subset (j₀.val + 1) L₁ hu)
  · intro u hu
    change u ∈ vs.tail.dropLast at hu
    rw [List.mem_iff_getElem] at hu
    rcases hu with ⟨k, hk, rfl⟩
    have hlen_td : vs.tail.dropLast.length = j₀.val - 1 := by
      simp [List.length_dropLast, List.length_tail, hvs_len]
    have hk_lt : k + 1 < j₀.val := by omega
    have hget_td : vs.tail.dropLast[k]'hk = vs[k + 1]'(by omega) := by
      rw [List.getElem_dropLast, List.getElem_tail]
    rw [hget_td, hvs_get (k + 1) (by omega)]
    refine ⟨hi₀_max ⟨i₀.val + (k + 1), by omega⟩ (by dsimp; omega), ?_⟩
    have := hj₀_min ⟨k + 1, by omega⟩ (by dsimp; omega)
    rwa [hL1_get (k + 1) (by omega)] at this

/-- **Brace 2-disjoint directed paths:** In a brace `H` with PM `pm`, given disjoint
`S, T : Finset U` with `2 ≤ S.card` and `2 ≤ T.card`, there exist two vertex-disjoint
`DirPath H pm` paths `P₁, P₂` from `S` to `T` whose strictly internal vertices avoid `S ∪ T`. -/
lemma brace_two_disjoint_dpaths {H : BipGraph U W} (hbr : H.IsBrace)
    (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    (S T : Finset U) (hS2 : 2 ≤ S.card) (hT2 : 2 ≤ T.card) (hdisj : Disjoint S T) :
    ∃ (P₁ P₂ : DirPath H pm),
      P₁.head ∈ S ∧ P₁.last ∈ T ∧ 2 ≤ P₁.verts.length ∧
      P₂.head ∈ S ∧ P₂.last ∈ T ∧ 2 ≤ P₂.verts.length ∧
      (∀ u ∈ P₁.verts, u ∉ P₂.verts) ∧
      (∀ u ∈ P₁.verts.tail.dropLast, u ∉ S ∧ u ∉ T) ∧
      (∀ u ∈ P₂.verts.tail.dropLast, u ∉ S ∧ u ∉ T) := by
  classical
  have hM := exists_two_disjoint_dpaths_or_cut (fun u v : U ↦ H.adj u (pm v))
    (fun v ↦ v ∈ S) (fun v ↦ v ∈ T) (fun v ↦ v ∈ T)
  rcases hM with ⟨Pa, Pb, hPa_ne, hPa_nd, hPa_hd, hPa_lt, hPa_ed,
                  hPb_ne, hPb_nd, hPb_hd, hPb_lt, hPb_ed, hPaPb⟩ |
    ⟨K, hKS, hKcl, hKnoT⟩ | ⟨K, hKS, hKcl, hKnoT⟩ | ⟨z, K, hzK, hKS, hKcl, hKnoT⟩
  · obtain ⟨P₁, h1S, h1T, h1len, h1sub, h1int⟩ :=
      dpath_trim_ST pm S T hdisj Pa hPa_ne hPa_nd (hPa_hd hPa_ne) (hPa_lt hPa_ne) hPa_ed
    obtain ⟨P₂, h2S, h2T, h2len, h2sub, h2int⟩ :=
      dpath_trim_ST pm S T hdisj Pb hPb_ne hPb_nd (hPb_hd hPb_ne) (hPb_lt hPb_ne) hPb_ed
    exact ⟨P₁, P₂, h1S, h1T, h1len, h2S, h2T, h2len,
      fun u hu1 hu2 ↦ hPaPb u (h1sub u hu1) (h2sub u hu2), h1int, h2int⟩
  · exfalso
    have hKne : K.Nonempty := by
      rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨s, hs⟩
      exact ⟨s, hKS s hs⟩
    have hK_le : K.card + 2 ≤ Fintype.card U := by
      have hdisjKT : Disjoint K T := Finset.disjoint_left.mpr (fun u hu hT ↦ hKnoT u hu hT)
      have := Finset.card_le_univ (K ∪ T)
      rw [Finset.card_union_of_disjoint hdisjKT] at this; omega
    have hbrK : K.card + 2 ≤ (nbrU H K).card := hbr.2 K hKne hK_le
    have hsub : nbrU H K ⊆ K.image pm := by
      intro w hw; rcases (Finset.mem_filter.mp hw).2 with ⟨u, hu, huw⟩
      exact Finset.mem_image.mpr ⟨pm.symm w, hKcl u hu (pm.symm w) (by rwa [pm.apply_symm_apply]), pm.apply_symm_apply w⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ pm.injective] at hle; omega
  · exfalso
    have hKne : K.Nonempty := by
      rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨s, hs⟩
      exact ⟨s, hKS s hs⟩
    have hK_le : K.card + 2 ≤ Fintype.card U := by
      have hdisjKT : Disjoint K T := Finset.disjoint_left.mpr (fun u hu hT ↦ hKnoT u hu hT)
      have := Finset.card_le_univ (K ∪ T)
      rw [Finset.card_union_of_disjoint hdisjKT] at this; omega
    have hbrK : K.card + 2 ≤ (nbrU H K).card := hbr.2 K hKne hK_le
    have hsub : nbrU H K ⊆ K.image pm := by
      intro w hw; rcases (Finset.mem_filter.mp hw).2 with ⟨u, hu, huw⟩
      exact Finset.mem_image.mpr ⟨pm.symm w, hKcl u hu (pm.symm w) (by rwa [pm.apply_symm_apply]), pm.apply_symm_apply w⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ pm.injective] at hle; omega
  · exfalso
    have hKne : K.Nonempty := by
      obtain ⟨s₁, hs1, s₂, hs2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      by_cases h1 : s₁ = z
      · exact ⟨s₂, hKS s₂ hs2 (fun h ↦ hne (h1.trans h.symm))⟩
      · exact ⟨s₁, hKS s₁ hs1 h1⟩
    have hK_le : K.card + 2 ≤ Fintype.card U := by
      have hdisjKT : Disjoint K T := Finset.disjoint_left.mpr (fun u hu hT ↦ (hKnoT u hu).1 hT)
      have := Finset.card_le_univ (K ∪ T)
      rw [Finset.card_union_of_disjoint hdisjKT] at this; omega
    have hbrK : K.card + 2 ≤ (nbrU H K).card := hbr.2 K hKne hK_le
    have hsub : nbrU H K ⊆ (insert z K).image pm := by
      intro w hw; rcases (Finset.mem_filter.mp hw).2 with ⟨u, hu, huw⟩
      have hcl := hKcl u hu (pm.symm w) (by rwa [pm.apply_symm_apply])
      refine Finset.mem_image.mpr ⟨pm.symm w, ?_, pm.apply_symm_apply w⟩
      rcases hcl with h | h
      · exact Finset.mem_insert_of_mem h
      · exact h ▸ Finset.mem_insert_self z K
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ pm.injective, Finset.card_insert_of_notMem hzK] at hle; omega

/-- **McCuaig Lemma 30a:** Given a brace `H`, PM `pm`, `s₀ ≠ s₁`, `T : Finset U` (`2 ≤ T.card`,
disjoint from `{s₀, s₁}`), and a `DirPath` `P` from `s₀` to `t₀ ∈ T` (length ≥ 2, internal
vertices outside `{s₀, s₁} ∪ T`), there exist two internally disjoint `DirPath`s `Q, R` from
`{s₀, s₁}` to `T` (internal vertices outside `{s₀, s₁} ∪ T`) such that:
- `{Q.head, R.head} = {s₀, s₁}` (distinct heads),
- `Q.last = P.last` and `Q` has the **exact same penultimate vertex** as `P`,
- `Q.verts.dropLast` is disjoint from `R.verts` and `R.verts.dropLast` is disjoint from `Q.verts`. -/
lemma mccuaig_lemma30a {H : BipGraph U W} (hbr : H.IsBrace)
    (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    (s₀ s₁ : U) (hsne : s₀ ≠ s₁)
    (T : Finset U) (hT2 : 2 ≤ T.card) (hs0T : s₀ ∉ T) (hs1T : s₁ ∉ T)
    (P : DirPath H pm) (hP_hd : P.head = s₀) (hP_lt : P.last ∈ T) (hP_len : 2 ≤ P.verts.length)
    (hP_int : ∀ u ∈ P.verts.tail.dropLast, u ≠ s₀ ∧ u ≠ s₁ ∧ u ∉ T) :
    ∃ (Q R : DirPath H pm) (hQ_len : 2 ≤ Q.verts.length),
      (Q.head = s₀ ∨ Q.head = s₁) ∧ (R.head = s₀ ∨ R.head = s₁) ∧ Q.head ≠ R.head ∧
      Q.last = P.last ∧
      Q.verts[Q.verts.length - 2]'(by omega) = P.verts[P.verts.length - 2]'(by omega) ∧
      R.last ∈ T ∧ 2 ≤ R.verts.length ∧
      (∀ u ∈ Q.verts.dropLast, u ∉ R.verts) ∧
      (∀ u ∈ R.verts.dropLast, u ∉ Q.verts) ∧
      (∀ u ∈ Q.verts.tail.dropLast, u ≠ s₀ ∧ u ≠ s₁ ∧ u ∉ T) ∧
      (∀ u ∈ R.verts.tail.dropLast, u ≠ s₀ ∧ u ≠ s₁ ∧ u ∉ T) := by
  classical
  let S : Finset U := {s₀, s₁}
  have hS2 : 2 ≤ S.card := by rw [Finset.card_pair hsne]
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]; intro u hu hT
    rcases Finset.mem_insert.mp hu with rfl | h
    · exact hs0T hT
    · exact hs1T ((Finset.mem_singleton.mp h) ▸ hT)
  obtain ⟨Q₀, R₀, hQ0S, hQ0T, hQ0len, hR0S, hR0T, hR0len, hQ0R0, hQ0int, hR0int⟩ :=
    brace_two_disjoint_dpaths hbr pm hpm S T hS2 hT2 hdisj
  have hQR_hd_ne : Q₀.head ≠ R₀.head := fun h ↦
    hQ0R0 Q₀.head (List.head_mem Q₀.hne) (h ▸ List.head_mem R₀.hne)
  have hs0_in : s₀ ∈ Q₀.verts ∨ s₀ ∈ R₀.verts := by
    rcases Finset.mem_insert.mp hQ0S with hQ | hQ
    · exact Or.inl (hQ ▸ List.head_mem Q₀.hne)
    · have hQ1 : Q₀.head = s₁ := Finset.mem_singleton.mp hQ
      rcases Finset.mem_insert.mp hR0S with hR | hR
      · exact Or.inr (hR ▸ List.head_mem R₀.hne)
      · exact absurd (hQ1.trans (Finset.mem_singleton.mp hR).symm) hQR_hd_ne
  let idxHit : Finset (Fin (P.verts.length - 1)) :=
    Finset.univ.filter (fun k ↦ P.verts[k.val]'(by omega) ∈ Q₀.verts ∨ P.verts[k.val]'(by omega) ∈ R₀.verts)
  have hidx_ne : idxHit.Nonempty := by
    refine ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have : P.verts[0]'(by omega) = s₀ := by rw [← List.head_eq_getElem_zero P.hne]; exact hP_hd
    rwa [this]
  let k₀ := idxHit.max' hidx_ne
  have hk₀_hit : P.verts[k₀.val]'(by omega) ∈ Q₀.verts ∨ P.verts[k₀.val]'(by omega) ∈ R₀.verts :=
    (Finset.mem_filter.mp (Finset.max'_mem idxHit hidx_ne)).2
  have hk₀_max : ∀ j (hj : j < P.verts.length - 1), k₀.val < j →
      P.verts[j]'(by omega) ∉ Q₀.verts ∧ P.verts[j]'(by omega) ∉ R₀.verts := by
    intro j hj hkj
    have hnot : ⟨j, hj⟩ ∉ idxHit := fun h ↦
      Nat.not_lt_of_ge (Finset.le_max' idxHit ⟨j, hj⟩ h) hkj
    simp only [idxHit, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
    exact hnot
  have hsplice : ∀ (A B : DirPath H pm),
      A.head ∈ S → A.last ∈ T → 2 ≤ A.verts.length →
      B.head ∈ S → B.last ∈ T → 2 ≤ B.verts.length →
      (∀ u ∈ A.verts, u ∉ B.verts) →
      (∀ u ∈ A.verts.tail.dropLast, u ∉ S ∧ u ∉ T) →
      (∀ u ∈ B.verts.tail.dropLast, u ∉ S ∧ u ∉ T) →
      P.verts[k₀.val]'(by omega) ∈ A.verts →
      (∀ j (hj : j < P.verts.length - 1), k₀.val < j → P.verts[j]'(by omega) ∉ A.verts ∧ P.verts[j]'(by omega) ∉ B.verts) →
      ∃ (Q R : DirPath H pm) (hQ_len : 2 ≤ Q.verts.length),
        (Q.head = s₀ ∨ Q.head = s₁) ∧ (R.head = s₀ ∨ R.head = s₁) ∧ Q.head ≠ R.head ∧
        Q.last = P.last ∧
        Q.verts[Q.verts.length - 2]'(by omega) = P.verts[P.verts.length - 2]'(by omega) ∧
        R.last ∈ T ∧ 2 ≤ R.verts.length ∧
        (∀ u ∈ Q.verts.dropLast, u ∉ R.verts) ∧
        (∀ u ∈ R.verts.dropLast, u ∉ Q.verts) ∧
        (∀ u ∈ Q.verts.tail.dropLast, u ≠ s₀ ∧ u ≠ s₁ ∧ u ∉ T) ∧
        (∀ u ∈ R.verts.tail.dropLast, u ≠ s₀ ∧ u ≠ s₁ ∧ u ∉ T) := by
    intro A B hAS hAT hAlen hBS hBT hBlen hAB hAint hBint hhit hmax
    obtain ⟨idxA, hidxA, hAeq⟩ := List.mem_iff_getElem.mp hhit
    have hPk0_notT : P.verts[k₀.val]'(by omega) ∉ T := by
      by_cases hk0 : k₀.val = 0
      · have : P.verts[k₀.val]'(by omega) = s₀ := by
          have h0 : P.verts[0]'(by omega) = s₀ := by rw [← List.head_eq_getElem_zero P.hne]; exact hP_hd
          simpa [hk0] using h0
        rw [this]; exact hs0T
      · have hmem : P.verts[k₀.val]'(by omega) ∈ P.verts.tail.dropLast := by
          rw [List.mem_iff_getElem]
          refine ⟨k₀.val - 1, by simp [List.length_dropLast, List.length_tail]; omega, ?_⟩
          rw [List.getElem_dropLast, List.getElem_tail]
          congr 1; omega
        exact (hP_int _ hmem).2.2
    have hidxA_lt : idxA < A.verts.length - 1 := by
      by_contra hge; push Not at hge
      have heq : idxA = A.verts.length - 1 := by omega
      have : A.verts[idxA]'hidxA = A.last := by
        simp only [heq, DirPath.last, List.getLast_eq_getElem A.hne]
      rw [hAeq] at this; exact hPk0_notT (this ▸ hAT)
    have hAtake_notT : ∀ u ∈ A.verts.take (idxA + 1), u ∉ T := by
      intro u hu
      rw [List.mem_iff_getElem] at hu
      rcases hu with ⟨r, hr, rfl⟩
      rw [List.length_take_of_le (by omega)] at hr
      rw [List.getElem_take]
      by_cases hr0 : r = 0
      · subst hr0
        have : A.verts[0]'(by omega) = A.head := (List.head_eq_getElem_zero A.hne).symm
        rw [this]; exact Finset.disjoint_left.mp hdisj hAS
      · have hmem : A.verts[r]'(by omega) ∈ A.verts.tail.dropLast := by
          rw [List.mem_iff_getElem]
          refine ⟨r - 1, by simp [List.length_dropLast, List.length_tail]; omega, ?_⟩
          rw [List.getElem_dropLast, List.getElem_tail]
          congr 1; omega
        exact (hAint _ hmem).2
    let Qvs := A.verts.take (idxA + 1) ++ P.verts.drop (k₀.val + 1)
    have hQvs_len : Qvs.length = (idxA + 1) + (P.verts.length - (k₀.val + 1)) := by
      simp [Qvs, List.length_take_of_le (by omega : idxA + 1 ≤ A.verts.length), List.length_drop]
    have hQvs_2 : 2 ≤ Qvs.length := by have := k₀.2; omega
    have hQvs_ne : Qvs ≠ [] := by intro h; rw [h] at hQvs_2; simp at hQvs_2
    have hQvs_nd : Qvs.Nodup := by
      rw [List.nodup_append]
      refine ⟨A.hnodup.sublist (List.take_sublist _ _), P.hnodup.sublist (List.drop_sublist _ _), ?_⟩
      intro u hu1 v hv2 huv; subst huv
      rw [List.mem_iff_getElem] at hv2
      rcases hv2 with ⟨r, hr, rfl⟩
      rw [List.length_drop] at hr
      rw [List.getElem_drop] at hu1
      by_cases hlast : k₀.val + 1 + r = P.verts.length - 1
      · have heq : P.verts[k₀.val + 1 + r]'(by omega) = P.last := by
          simp only [hlast, DirPath.last, List.getLast_eq_getElem P.hne]
        exact hAtake_notT _ hu1 (heq ▸ hP_lt)
      · exact (hmax (k₀.val + 1 + r) (by omega) (by omega)).1 (List.take_subset _ _ hu1)
    have hQvs_get : ∀ i (hi : i < Qvs.length),
        Qvs[i] = if h : i < idxA + 1 then A.verts[i]'(by omega)
                 else P.verts[k₀.val + 1 + (i - (idxA + 1))]'(by omega) := by
      intro i hi
      simp only [Qvs]
      split_ifs with h
      · rw [List.getElem_append_left (by rw [List.length_take_of_le (by omega)]; exact h), List.getElem_take]
      · rw [List.getElem_append_right (by rw [List.length_take_of_le (by omega)]; omega)]
        simp only [List.length_take_of_le (by omega : idxA + 1 ≤ A.verts.length), List.getElem_drop]
    have hQvs_step : ∀ i (hi : i + 1 < Qvs.length), H.adj (Qvs[i]'(by omega)) (pm (Qvs[i + 1]'hi)) := by
      intro i hi
      rw [hQvs_get i (by omega), hQvs_get (i + 1) hi]
      split_ifs with h1 h2
      · exact A.hstep i (by omega)
      · have hi_eq : i = idxA := by omega
        have h1' : A.verts[i]'(by omega) = P.verts[k₀.val]'(by omega) := by simpa [hi_eq] using hAeq
        rw [h1']
        have hstep := P.hstep k₀.val (by have := k₀.2; omega)
        have h2' : P.verts[k₀.val + 1 + (i + 1 - (idxA + 1))]'(by omega) = P.verts[k₀.val + 1]'(by have := k₀.2; omega) := by
          congr 1; omega
        rw [h2']; exact hstep
      · omega
      · have := P.hstep (k₀.val + 1 + (i - (idxA + 1))) (by omega)
        have hidx_eq : k₀.val + 1 + (i - (idxA + 1)) + 1 = k₀.val + 1 + (i + 1 - (idxA + 1)) := by omega
        simpa [hidx_eq] using this
    let Q : DirPath H pm := ⟨Qvs, hQvs_ne, hQvs_nd, hQvs_step⟩
    have hQ_hd : Q.head = A.head := by
      change Qvs.head hQvs_ne = A.verts.head A.hne
      rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero, hQvs_get 0 (by omega)]
      simp
    have hQ_lt : Q.last = P.last := by
      change Qvs.getLast hQvs_ne = P.verts.getLast P.hne
      rw [List.getLast_eq_getElem, List.getLast_eq_getElem, hQvs_get (Qvs.length - 1) (by omega)]
      have hge : ¬ (Qvs.length - 1 < idxA + 1) := by have := k₀.2; omega
      simp only [hge, ↓reduceDIte]
      congr 1; have := k₀.2; rw [hQvs_len]; omega
    have hQ_pen : Q.verts[Q.verts.length - 2]'(by change Qvs.length - 2 < Qvs.length; omega) = P.verts[P.verts.length - 2]'(by omega) := by
      change Qvs[Qvs.length - 2]'(by omega) = P.verts[P.verts.length - 2]'(by omega)
      rw [hQvs_get (Qvs.length - 2) (by omega)]
      split_ifs with h
      · have hk_eq : k₀.val = P.verts.length - 2 := by have := k₀.2; omega
        have hi_eq : Qvs.length - 2 = idxA := by omega
        simpa [hi_eq, hk_eq] using hAeq
      · congr 1; have := k₀.2; omega
    have hQ_drop_B : ∀ u ∈ Q.verts.dropLast, u ∉ B.verts := by
      intro u hu
      change u ∈ Qvs.dropLast at hu
      rw [List.mem_iff_getElem] at hu
      rcases hu with ⟨i, hi, rfl⟩
      rw [List.length_dropLast] at hi
      rw [List.getElem_dropLast, hQvs_get i (by omega)]
      split_ifs with h
      · exact hAB _ (List.getElem_mem _)
      · exact (hmax (k₀.val + 1 + (i - (idxA + 1))) (by omega) (by omega)).2
    have hB_drop_Q : ∀ u ∈ B.verts.dropLast, u ∉ Q.verts := by
      intro u huB huQ
      have huB_notT : u ∉ T := by
        rw [List.mem_iff_getElem] at huB
        rcases huB with ⟨r, hr, rfl⟩
        rw [List.length_dropLast] at hr
        rw [List.getElem_dropLast]
        by_cases hr0 : r = 0
        · subst hr0
          have : B.verts[0]'(by omega) = B.head := (List.head_eq_getElem_zero B.hne).symm
          rw [this]; exact Finset.disjoint_left.mp hdisj hBS
        · have hmem : B.verts[r]'(by omega) ∈ B.verts.tail.dropLast := by
            rw [List.mem_iff_getElem]
            refine ⟨r - 1, by simp [List.length_dropLast, List.length_tail]; omega, ?_⟩
            rw [List.getElem_dropLast, List.getElem_tail]; congr 1; omega
          exact (hBint _ hmem).2
      change u ∈ Qvs at huQ
      rw [List.mem_iff_getElem] at huQ
      rcases huQ with ⟨i, hi, rfl⟩
      by_cases hil : i = Qvs.length - 1
      · have : Qvs[i]'hi = Q.last := by simp only [hil, Q, DirPath.last, List.getLast_eq_getElem hQvs_ne]
        rw [this, hQ_lt] at huB_notT; exact huB_notT hP_lt
      · have hmem : Qvs[i]'hi ∈ Q.verts.dropLast := by
          change Qvs[i]'hi ∈ Qvs.dropLast
          rw [List.mem_iff_getElem]
          exact ⟨i, by rw [List.length_dropLast]; omega, by rw [List.getElem_dropLast]⟩
        exact hQ_drop_B _ hmem (List.dropLast_subset _ huB)
    have hQ_int : ∀ u ∈ Q.verts.tail.dropLast, u ≠ s₀ ∧ u ≠ s₁ ∧ u ∉ T := by
      intro u hu
      change u ∈ Qvs.tail.dropLast at hu
      rw [List.mem_iff_getElem] at hu
      rcases hu with ⟨i, hi, rfl⟩
      have hlen_td : Qvs.tail.dropLast.length = Qvs.length - 2 := by
        simp [List.length_dropLast, List.length_tail]; omega
      rw [List.getElem_dropLast, List.getElem_tail, hQvs_get (i + 1) (by omega)]
      split_ifs with h
      · have hmem : A.verts[i + 1]'(by omega) ∈ A.verts.tail.dropLast := by
          rw [List.mem_iff_getElem]
          refine ⟨i, by simp [List.length_dropLast, List.length_tail]; omega, ?_⟩
          rw [List.getElem_dropLast, List.getElem_tail]
        have ⟨hnS, hnT⟩ := hAint _ hmem
        exact ⟨fun h0 ↦ hnS (by rw [h0]; exact Finset.mem_insert_self s₀ {s₁}),
               fun h1 ↦ hnS (by rw [h1]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self s₁)), hnT⟩
      · have hmem : P.verts[k₀.val + 1 + (i + 1 - (idxA + 1))]'(by omega) ∈ P.verts.tail.dropLast := by
          rw [List.mem_iff_getElem]
          refine ⟨k₀.val + (i + 1 - (idxA + 1)), by simp [List.length_dropLast, List.length_tail]; omega, ?_⟩
          rw [List.getElem_dropLast, List.getElem_tail]; congr 1; omega
        exact hP_int _ hmem
    have hB_int' : ∀ u ∈ B.verts.tail.dropLast, u ≠ s₀ ∧ u ≠ s₁ ∧ u ∉ T := by
      intro u hu
      have ⟨hnS, hnT⟩ := hBint u hu
      exact ⟨fun h0 ↦ hnS (by rw [h0]; exact Finset.mem_insert_self s₀ {s₁}),
             fun h1 ↦ hnS (by rw [h1]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self s₁)), hnT⟩
    refine ⟨Q, B, hQvs_2, ?_, ?_, ?_, hQ_lt, hQ_pen, hBT, hBlen, hQ_drop_B, hB_drop_Q, hQ_int, hB_int'⟩
    · rw [hQ_hd]; rcases Finset.mem_insert.mp hAS with h | h
      · exact Or.inl h
      · exact Or.inr (Finset.mem_singleton.mp h)
    · rcases Finset.mem_insert.mp hBS with h | h
      · exact Or.inl h
      · exact Or.inr (Finset.mem_singleton.mp h)
    · rw [hQ_hd]; exact fun h ↦ hAB A.head (List.head_mem A.hne) (h ▸ List.head_mem B.hne)
  rcases hk₀_hit with hQ | hR
  · exact hsplice Q₀ R₀ hQ0S hQ0T hQ0len hR0S hR0T hR0len hQ0R0 hQ0int hR0int hQ hk₀_max
  · exact hsplice R₀ Q₀ hR0S hR0T hR0len hQ0S hQ0T hQ0len (fun u h1 h2 ↦ hQ0R0 u h2 h1)
      hR0int hQ0int hR (fun j hj hkj ↦ ⟨(hk₀_max j hj hkj).2, (hk₀_max j hj hkj).1⟩)

/-- **McCuaig Lemma 30b:** Given a brace `H`, PM `pm`, `s₀ : U`, `T : Finset U` (`2 ≤ T.card`,
`s₀ ∉ T`), and a `DirPath` `P` from `s₀` to `t₀ ∈ T` (length ≥ 2, internal vertices outside
`{s₀} ∪ T`), there exist two internally disjoint `DirPath`s `Q, R` from `s₀` to **distinct**
vertices of `T` (internal vertices outside `{s₀} ∪ T`) such that `Q.last = P.last`. -/
lemma mccuaig_lemma30b {H : BipGraph U W} (hbr : H.IsBrace)
    (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    (s₀ : U) (T : Finset U) (hT2 : 2 ≤ T.card) (hs0T : s₀ ∉ T)
    (P : DirPath H pm) (hP_hd : P.head = s₀) (hP_lt : P.last ∈ T) (hP_len : 2 ≤ P.verts.length)
    (hP_int : ∀ u ∈ P.verts.tail.dropLast, u ≠ s₀ ∧ u ∉ T) :
    ∃ (Q R : DirPath H pm),
      Q.head = s₀ ∧ R.head = s₀ ∧
      Q.last = P.last ∧ R.last ∈ T ∧ R.last ≠ P.last ∧
      2 ≤ Q.verts.length ∧ 2 ≤ R.verts.length ∧
      (∀ u ∈ Q.verts.tail, u ∉ R.verts.tail) ∧
      (∀ u ∈ Q.verts.tail.dropLast, u ≠ s₀ ∧ u ∉ T) ∧
      (∀ u ∈ R.verts.tail.dropLast, u ≠ s₀ ∧ u ∉ T) := by
  classical
  -- Step 1: Two vertex-disjoint paths in D(H, pm) - {s₀} from N⁺(s₀)  {s₀} to T
  let Src : U → Prop := fun u ↦ u ≠ s₀ ∧ H.adj s₀ (pm u)
  have hM := exists_two_disjoint_dpaths_or_cut (fun u v : U ↦ u ≠ s₀ ∧ v ≠ s₀ ∧ H.adj u (pm v))
    Src (fun v ↦ v ∈ T) (fun v ↦ v ∈ T)
  have hpair : ∃ (Qa Ra : DirPath H pm),
      Qa.head = s₀ ∧ Ra.head = s₀ ∧
      Qa.last ∈ T ∧ Ra.last ∈ T ∧ Qa.last ≠ Ra.last ∧
      2 ≤ Qa.verts.length ∧ 2 ≤ Ra.verts.length ∧
      (∀ u ∈ Qa.verts.tail, u ∉ Ra.verts.tail) ∧
      (∀ u ∈ Qa.verts.tail.dropLast, u ≠ s₀ ∧ u ∉ T) ∧
      (∀ u ∈ Ra.verts.tail.dropLast, u ≠ s₀ ∧ u ∉ T) := by
    rcases hM with ⟨Pa, Pb, hPa_ne, hPa_nd, hPa_hd, hPa_lt, hPa_ed,
                    hPb_ne, hPb_nd, hPb_hd, hPb_lt, hPb_ed, hPaPb⟩ |
      ⟨K, hKS, hKcl, hKnoT⟩ | ⟨K, hKS, hKcl, hKnoT⟩ | ⟨z, K, hzK, hKS, hKcl, hKnoT⟩
    · -- Prepend s₀ to Pa and Pb, then trim at first hit of T
      have hbuild : ∀ (L : List U) (hne : L ≠ []), L.Nodup →
          Src (L.head hne) → L.getLast hne ∈ T →
          (∀ i (hi : i + 1 < L.length), L[i] ≠ s₀ ∧ L[i + 1] ≠ s₀ ∧ H.adj L[i] (pm L[i + 1])) →
          ∃ Q : DirPath H pm, Q.head = s₀ ∧ Q.last ∈ T ∧ 2 ≤ Q.verts.length ∧
            (∀ u ∈ Q.verts.tail, u ∈ L) ∧
            (∀ u ∈ Q.verts.tail.dropLast, u ≠ s₀ ∧ u ∉ T) := by
        intro L hne hnd hhd hlt hed
        have hs0_notL : s₀ ∉ L := by
          intro hmem; rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, heq⟩
          by_cases hi0 : i = 0
          · subst hi0; have : L[0]'hi = L.head hne := (List.head_eq_getElem_zero hne).symm
            rw [this] at heq; exact hhd.1 heq
          · have hstep := (hed (i - 1) (by omega)).2.1
            have hi' : i - 1 + 1 = i := by omega
            exact hstep (by simpa [hi'] using heq)
        let idxT : Finset (Fin L.length) := Finset.univ.filter (fun j ↦ L[j.val] ∈ T)
        have hidxT_ne : idxT.Nonempty :=
          ⟨⟨L.length - 1, by have := List.length_pos_of_ne_nil hne; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← List.getLast_eq_getElem hne]⟩⟩
        let j₀ := idxT.min' hidxT_ne
        have hj₀_T : L[j₀.val] ∈ T := (Finset.mem_filter.mp (Finset.min'_mem idxT hidxT_ne)).2
        have hj₀_min : ∀ k : Fin L.length, k.val < j₀.val → L[k.val] ∉ T := fun k hk hT ↦
          Nat.not_lt_of_ge (Finset.min'_le idxT k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)) hk
        let vs := s₀ :: L.take (j₀.val + 1)
        have hvs_len : vs.length = j₀.val + 2 := by
          simp [vs, List.length_take_of_le (by have := j₀.2; omega : j₀.val + 1 ≤ L.length)]
        have hvs_ne : vs ≠ [] := List.cons_ne_nil _ _
        have hvs_nd : vs.Nodup :=
          List.nodup_cons.mpr ⟨fun h ↦ hs0_notL (List.take_subset _ _ h), hnd.sublist (List.take_sublist _ _)⟩
        have hvs_step : ∀ i (hi : i + 1 < vs.length), H.adj (vs[i]'(by omega)) (pm (vs[i + 1]'hi)) := by
          intro i hi
          cases i with
          | zero =>
            simp only [vs, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_take]
            rw [← List.head_eq_getElem_zero hne]; exact hhd.2
          | succ k =>
            simp only [vs, List.getElem_cons_succ, List.getElem_take]
            have := j₀.2; exact (hed k (by omega)).2.2
        refine ⟨⟨vs, hvs_ne, hvs_nd, hvs_step⟩, rfl, ?_, by change 2 ≤ vs.length; omega, ?_, ?_⟩
        · change vs.getLast hvs_ne ∈ T
          rw [List.getLast_eq_getElem]
          have h1 : vs[vs.length - 1]'(by omega) = L[j₀.val] := by
            have : vs.length - 1 = j₀.val + 1 := by omega
            simp only [this, vs, List.getElem_cons_succ, List.getElem_take]
          rwa [h1]
        · intro u hu; exact List.take_subset _ _ hu
        · intro u hu
          change u ∈ (L.take (j₀.val + 1)).dropLast at hu
          rw [List.mem_iff_getElem] at hu
          rcases hu with ⟨k, hk, rfl⟩
          have hlen_td : (L.take (j₀.val + 1)).dropLast.length = j₀.val := by
            simp [List.length_dropLast, List.length_take_of_le (by have := j₀.2; omega : j₀.val + 1 ≤ L.length)]
          rw [List.getElem_dropLast, List.getElem_take]
          exact ⟨fun h ↦ hs0_notL (h ▸ List.getElem_mem _), hj₀_min ⟨k, by have := j₀.2; omega⟩ (by dsimp; omega)⟩
      obtain ⟨Qa, hQa_hd, hQa_T, hQa_len, hQa_sub, hQa_int⟩ :=
        hbuild Pa hPa_ne hPa_nd (hPa_hd hPa_ne) (hPa_lt hPa_ne) hPa_ed
      obtain ⟨Ra, hRa_hd, hRa_T, hRa_len, hRa_sub, hRa_int⟩ :=
        hbuild Pb hPb_ne hPb_nd (hPb_hd hPb_ne) (hPb_lt hPb_ne) hPb_ed
      have hdisj_tail : ∀ u ∈ Qa.verts.tail, u ∉ Ra.verts.tail :=
        fun u h1 h2 ↦ hPaPb u (hQa_sub u h1) (hRa_sub u h2)
      have hne_last : Qa.last ≠ Ra.last := by
        have hQa_lt_tail : Qa.last ∈ Qa.verts.tail := by
          rw [DirPath.last, List.getLast_eq_getElem]
          rw [List.mem_iff_getElem]
          exact ⟨Qa.verts.length - 2, by rw [List.length_tail]; omega, by rw [List.getElem_tail]; congr 1; omega⟩
        have hRa_lt_tail : Ra.last ∈ Ra.verts.tail := by
          rw [DirPath.last, List.getLast_eq_getElem]
          rw [List.mem_iff_getElem]
          exact ⟨Ra.verts.length - 2, by rw [List.length_tail]; omega, by rw [List.getElem_tail]; congr 1; omega⟩
        intro h; exact hdisj_tail Qa.last hQa_lt_tail (h ▸ hRa_lt_tail)
      exact ⟨Qa, Ra, hQa_hd, hRa_hd, hQa_T, hRa_T, hne_last, hQa_len, hRa_len, hdisj_tail, hQa_int, hRa_int⟩
    · exfalso
      let K' := insert s₀ (K.erase s₀)
      have hKne : K'.Nonempty := ⟨s₀, Finset.mem_insert_self _ _⟩
      have hK'disj : Disjoint K' T := by
        rw [Finset.disjoint_left]; intro u hu hT
        rcases Finset.mem_insert.mp hu with rfl | h
        · exact hs0T hT
        · exact hKnoT u (Finset.mem_of_mem_erase h) hT
      have hK'_le : K'.card + 2 ≤ Fintype.card U := by
        have := Finset.card_le_univ (K' ∪ T)
        rw [Finset.card_union_of_disjoint hK'disj] at this; omega
      have hbrK : K'.card + 2 ≤ (nbrU H K').card := hbr.2 K' hKne hK'_le
      have hsub : nbrU H K' ⊆ K'.image pm := by
        intro w hw; rcases (Finset.mem_filter.mp hw).2 with ⟨u, hu, huw⟩
        refine Finset.mem_image.mpr ⟨pm.symm w, ?_, pm.apply_symm_apply w⟩
        by_cases h0 : pm.symm w = s₀
        · rw [h0]; exact Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem; apply Finset.mem_erase.mpr; refine ⟨h0, ?_⟩
          rcases Finset.mem_insert.mp hu with rfl | huK
          · exact hKS (pm.symm w) ⟨h0, by rwa [pm.apply_symm_apply]⟩
          · exact hKcl u (Finset.mem_of_mem_erase huK) (pm.symm w)
              ⟨(Finset.mem_erase.mp huK).1, h0, by rwa [pm.apply_symm_apply]⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ pm.injective] at hle; omega
    · exfalso
      let K' := insert s₀ (K.erase s₀)
      have hKne : K'.Nonempty := ⟨s₀, Finset.mem_insert_self _ _⟩
      have hK'disj : Disjoint K' T := by
        rw [Finset.disjoint_left]; intro u hu hT
        rcases Finset.mem_insert.mp hu with rfl | h
        · exact hs0T hT
        · exact hKnoT u (Finset.mem_of_mem_erase h) hT
      have hK'_le : K'.card + 2 ≤ Fintype.card U := by
        have := Finset.card_le_univ (K' ∪ T)
        rw [Finset.card_union_of_disjoint hK'disj] at this; omega
      have hbrK : K'.card + 2 ≤ (nbrU H K').card := hbr.2 K' hKne hK'_le
      have hsub : nbrU H K' ⊆ K'.image pm := by
        intro w hw; rcases (Finset.mem_filter.mp hw).2 with ⟨u, hu, huw⟩
        refine Finset.mem_image.mpr ⟨pm.symm w, ?_, pm.apply_symm_apply w⟩
        by_cases h0 : pm.symm w = s₀
        · rw [h0]; exact Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem; apply Finset.mem_erase.mpr; refine ⟨h0, ?_⟩
          rcases Finset.mem_insert.mp hu with rfl | huK
          · exact hKS (pm.symm w) ⟨h0, by rwa [pm.apply_symm_apply]⟩
          · exact hKcl u (Finset.mem_of_mem_erase huK) (pm.symm w)
              ⟨(Finset.mem_erase.mp huK).1, h0, by rwa [pm.apply_symm_apply]⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ pm.injective] at hle; omega
    · exfalso
      let K' := insert s₀ (K.erase s₀)
      have hKne : K'.Nonempty := ⟨s₀, Finset.mem_insert_self _ _⟩
      have hK'disj : Disjoint K' T := by
        rw [Finset.disjoint_left]; intro u hu hT
        rcases Finset.mem_insert.mp hu with rfl | h
        · exact hs0T hT
        · exact (hKnoT u (Finset.mem_of_mem_erase h)).1 hT
      have hK'_le : K'.card + 2 ≤ Fintype.card U := by
        have := Finset.card_le_univ (K' ∪ T)
        rw [Finset.card_union_of_disjoint hK'disj] at this; omega
      have hbrK : K'.card + 2 ≤ (nbrU H K').card := hbr.2 K' hKne hK'_le
      have hsub : nbrU H K' ⊆ (insert z K').image pm := by
        intro w hw; rcases (Finset.mem_filter.mp hw).2 with ⟨u, hu, huw⟩
        refine Finset.mem_image.mpr ⟨pm.symm w, ?_, pm.apply_symm_apply w⟩
        by_cases h0 : pm.symm w = s₀
        · rw [h0]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · by_cases hz : pm.symm w = z
          · rw [hz]; exact Finset.mem_insert_self _ _
          · apply Finset.mem_insert_of_mem; apply Finset.mem_insert_of_mem
            apply Finset.mem_erase.mpr; refine ⟨h0, ?_⟩
            rcases Finset.mem_insert.mp hu with rfl | huK
            · exact hKS (pm.symm w) ⟨h0, by rwa [pm.apply_symm_apply]⟩ hz
            · rcases hKcl u (Finset.mem_of_mem_erase huK) (pm.symm w)
                ⟨(Finset.mem_erase.mp huK).1, h0, by rwa [pm.apply_symm_apply]⟩ with h | h
              · exact h
              · exact absurd h hz
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ pm.injective] at hle
      have := Finset.card_insert_le z K'; omega
  -- Step 2: Now splice P into Qa / Ra so that one of the two paths ends at P.last!
  obtain ⟨Qa, Ra, hQa_hd, hRa_hd, hQa_T, hRa_T, hQaRa_ne, hQa_len, hRa_len, hQaRa_tail, hQa_int, hRa_int⟩ := hpair
  by_cases hQa_eq : Qa.last = P.last
  · exact ⟨Qa, Ra, hQa_hd, hRa_hd, hQa_eq, hRa_T, hQa_eq ▸ hQaRa_ne.symm, hQa_len, hRa_len, hQaRa_tail, hQa_int, hRa_int⟩
  · by_cases hRa_eq : Ra.last = P.last
    · exact ⟨Ra, Qa, hRa_hd, hQa_hd, hRa_eq, hQa_T, hRa_eq ▸ hQaRa_ne, hRa_len, hQa_len,
        fun u h1 h2 ↦ hQaRa_tail u h2 h1, hRa_int, hQa_int⟩
    · -- Neither Qa nor Ra ends at P.last. Check if P.verts.tail intersects Qa.verts.tail ∪ Ra.verts.tail
      by_cases hhit : ∃ k : Fin P.verts.tail.length,
          P.verts.tail[k.val] ∈ Qa.verts.tail ∨ P.verts.tail[k.val] ∈ Ra.verts.tail
      · -- Take the LAST index k in P.verts.tail that hits Qa.verts.tail ∪ Ra.verts.tail
        let idxHit : Finset (Fin P.verts.tail.length) :=
          Finset.univ.filter (fun k ↦ P.verts.tail[k.val] ∈ Qa.verts.tail ∨ P.verts.tail[k.val] ∈ Ra.verts.tail)
        have hidx_ne : idxHit.Nonempty := by
          rcases hhit with ⟨k, hk⟩; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
        let k₀ := idxHit.max' hidx_ne
        have hk₀_hit : P.verts.tail[k₀.val] ∈ Qa.verts.tail ∨ P.verts.tail[k₀.val] ∈ Ra.verts.tail :=
          (Finset.mem_filter.mp (Finset.max'_mem idxHit hidx_ne)).2
        have hk₀_max : ∀ j (hj : j < P.verts.tail.length), k₀.val < j →
            P.verts.tail[j] ∉ Qa.verts.tail ∧ P.verts.tail[j] ∉ Ra.verts.tail := by
          intro j hj hkj
          have hnot : ⟨j, hj⟩ ∉ idxHit := fun h ↦
            Nat.not_lt_of_ge (Finset.le_max' idxHit ⟨j, hj⟩ h) hkj
          simp only [idxHit, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
          exact hnot
        have htail_len : P.verts.tail.length = P.verts.length - 1 := List.length_tail
        have hk₀_lt_last : k₀.val + 1 < P.verts.length - 1 := by
          by_contra hge; push Not at hge
          have heq : k₀.val + 1 = P.verts.length - 1 := by have := k₀.2; omega
          have hlast : P.verts.tail[k₀.val] = P.last := by
            rw [List.getElem_tail, DirPath.last, List.getLast_eq_getElem P.hne]; congr 1
          rw [hlast] at hk₀_hit
          -- P.last ∈ T, so if P.last ∈ Qa.verts.tail it must be Qa.last (impossible since hQa_eq)
          have hmemT_last : ∀ (A : DirPath H pm), A.head = s₀ → A.last ∈ T →
              (∀ u ∈ A.verts.tail.dropLast, u ≠ s₀ ∧ u ∉ T) → P.last ∈ A.verts.tail → A.last = P.last := by
            intro A _ _ hAint hmem
            rcases List.mem_iff_getElem.mp hmem with ⟨r, hr, hreq⟩
            rw [List.length_tail] at hr
            by_cases hrl : r = A.verts.length - 2
            · rw [DirPath.last, List.getLast_eq_getElem A.hne, ← hreq, List.getElem_tail]
              congr 1; omega
            · exfalso
              have htd : A.verts.tail[r]'(by rw [List.length_tail]; exact hr) ∈ A.verts.tail.dropLast := by
                rw [List.mem_iff_getElem]
                exact ⟨r, by rw [List.length_dropLast, List.length_tail]; omega, by rw [List.getElem_dropLast]⟩
              exact (hAint _ htd).2 (hreq ▸ hP_lt)
          rcases hk₀_hit with hQ | hR
          · exact hQa_eq (hmemT_last Qa hQa_hd hQa_T hQa_int hQ)
          · exact hRa_eq (hmemT_last Ra hRa_hd hRa_T hRa_int hR)
        -- Splice helper
        have hsplice : ∀ (A B : DirPath H pm),
            A.head = s₀ → B.head = s₀ → A.last ∈ T → B.last ∈ T → B.last ≠ P.last →
            2 ≤ A.verts.length → 2 ≤ B.verts.length →
            (∀ u ∈ A.verts.tail, u ∉ B.verts.tail) →
            (∀ u ∈ A.verts.tail.dropLast, u ≠ s₀ ∧ u ∉ T) →
            (∀ u ∈ B.verts.tail.dropLast, u ≠ s₀ ∧ u ∉ T) →
            P.verts.tail[k₀.val] ∈ A.verts.tail →
            (∀ j (hj : j < P.verts.tail.length), k₀.val < j →
              P.verts.tail[j] ∉ A.verts.tail ∧ P.verts.tail[j] ∉ B.verts.tail) →
            ∃ (Q R : DirPath H pm),
              Q.head = s₀ ∧ R.head = s₀ ∧
              Q.last = P.last ∧ R.last ∈ T ∧ R.last ≠ P.last ∧
              2 ≤ Q.verts.length ∧ 2 ≤ R.verts.length ∧
              (∀ u ∈ Q.verts.tail, u ∉ R.verts.tail) ∧
              (∀ u ∈ Q.verts.tail.dropLast, u ≠ s₀ ∧ u ∉ T) ∧
              (∀ u ∈ R.verts.tail.dropLast, u ≠ s₀ ∧ u ∉ T) := by
          intro A B hAhd hBhd hAT hBT hBne hAlen hBlen hAB hAint hBint hhitA hmaxA
          obtain ⟨idxA, hidxA, hAeq⟩ := List.mem_iff_getElem.mp hhitA
          rw [List.length_tail] at hidxA
          -- Note: idxA + 1 < A.verts.length - 1 since P.verts[k₀ + 1] ∉ T
          have hPk0_notT : P.verts.tail[k₀.val] ∉ T := by
            have htd : P.verts.tail[k₀.val] ∈ P.verts.tail.dropLast := by
              rw [List.mem_iff_getElem]
              exact ⟨k₀.val, by rw [List.length_dropLast]; omega, by rw [List.getElem_dropLast]⟩
            exact (hP_int _ htd).2
          have hidxA_lt : idxA + 1 < A.verts.length - 1 := by
            by_contra hge; push Not at hge
            have heq : idxA + 1 = A.verts.length - 1 := by omega
            have : A.verts.tail[idxA]'(by omega) = A.last := by
              rw [List.getElem_tail, DirPath.last, List.getLast_eq_getElem A.hne]
              congr 1
            rw [hAeq] at this; exact hPk0_notT (this ▸ hAT)
          let Qvs := A.verts.take (idxA + 2) ++ P.verts.drop (k₀.val + 2)
          have hQvs_len : Qvs.length = (idxA + 2) + (P.verts.length - (k₀.val + 2)) := by
            simp [Qvs, List.length_take_of_le (by omega : idxA + 2 ≤ A.verts.length), List.length_drop]
          have hQvs_2 : 2 ≤ Qvs.length := by omega
          have hQvs_ne : Qvs ≠ [] := by intro h; rw [h] at hQvs_2; simp at hQvs_2
          have hQvs_get : ∀ i (hi : i < Qvs.length),
              Qvs[i] = if h : i < idxA + 2 then A.verts[i]'(by omega)
                       else P.verts[k₀.val + 2 + (i - (idxA + 2))]'(by omega) := by
            intro i hi; simp only [Qvs]
            split_ifs with h
            · rw [List.getElem_append_left (by rw [List.length_take_of_le (by omega)]; exact h), List.getElem_take]
            · rw [List.getElem_append_right (by rw [List.length_take_of_le (by omega)]; omega)]
              simp only [List.length_take_of_le (by omega : idxA + 2 ≤ A.verts.length), List.getElem_drop]
          have hQvs_nd : Qvs.Nodup := by
            rw [List.nodup_append]
            refine ⟨A.hnodup.sublist (List.take_sublist _ _), P.hnodup.sublist (List.drop_sublist _ _), ?_⟩
            intro u hu1 v hv2 huv; subst huv
            rw [List.mem_iff_getElem] at hv2
            rcases hv2 with ⟨r, hr, rfl⟩
            rw [List.length_drop] at hr; rw [List.getElem_drop] at hu1
            have hPmem : P.verts[k₀.val + 2 + r]'(by omega) = P.verts.tail[k₀.val + 1 + r]'(by omega) := by
              rw [List.getElem_tail]; congr 1; omega
            rw [List.mem_iff_getElem] at hu1
            rcases hu1 with ⟨i, hi, hi_eq⟩
            rw [List.length_take_of_le (by omega)] at hi; rw [List.getElem_take] at hi_eq
            by_cases hi0 : i = 0
            · subst hi0
              have hA0 : A.verts[0]'(by omega) = s₀ := by rw [← List.head_eq_getElem_zero A.hne]; exact hAhd
              rw [hA0] at hi_eq
              -- P[k₀ + 2 + r] = s₀ contradicts P.hnodup since P[0] = s₀!
              have hP0 : P.verts[0]'(by omega) = s₀ := by rw [← List.head_eq_getElem_zero P.hne]; exact hP_hd
              have := (List.nodup_iff_injective_getElem.mp P.hnodup) (a₁ := ⟨0, by omega⟩) (a₂ := ⟨k₀.val + 2 + r, by omega⟩)
                (by dsimp; rw [hP0, ← hi_eq])
              have hval : 0 = k₀.val + 2 + r := congrArg Fin.val this; omega
            · have hAtail : A.verts[i]'(by omega) ∈ A.verts.tail := by
                rw [List.mem_iff_getElem]
                exact ⟨i - 1, by omega, by rw [List.getElem_tail]; congr 1; omega⟩
              exact (hmaxA (k₀.val + 1 + r) (by omega) (by omega)).1
                (by rw [← hPmem, ← hi_eq]; exact hAtail)
          have hQvs_step : ∀ i (hi : i + 1 < Qvs.length), H.adj (Qvs[i]'(by omega)) (pm (Qvs[i + 1]'hi)) := by
            intro i hi
            rw [hQvs_get i (by omega), hQvs_get (i + 1) hi]
            split_ifs with h1 h2
            · exact A.hstep i (by omega)
            · have hi_eq : i = idxA + 1 := by omega
              have h1' : A.verts[i]'(by omega) = P.verts[k₀.val + 1]'(by omega) := by
                have := hAeq; rw [List.getElem_tail, List.getElem_tail] at this
                simpa [hi_eq] using this
              rw [h1']
              have hstep := P.hstep (k₀.val + 1) (by omega)
              have h2' : P.verts[k₀.val + 2 + (i + 1 - (idxA + 2))]'(by omega) = P.verts[k₀.val + 2]'(by omega) := by
                congr 1; omega
              rw [h2']; exact hstep
            · omega
            · have := P.hstep (k₀.val + 2 + (i - (idxA + 2))) (by omega)
              have hidx_eq : k₀.val + 2 + (i - (idxA + 2)) + 1 = k₀.val + 2 + (i + 1 - (idxA + 2)) := by omega
              simpa [hidx_eq] using this
          let Q : DirPath H pm := ⟨Qvs, hQvs_ne, hQvs_nd, hQvs_step⟩
          have hQ_hd : Q.head = s₀ := by
            change Qvs.head hQvs_ne = s₀
            rw [List.head_eq_getElem_zero, hQvs_get 0 (by omega)]; simp only [Nat.zero_lt_succ, ↓reduceDIte, ← List.head_eq_getElem_zero A.hne]; exact hAhd
          have hQ_lt : Q.last = P.last := by
            change Qvs.getLast hQvs_ne = P.verts.getLast P.hne
            rw [List.getLast_eq_getElem, List.getLast_eq_getElem, hQvs_get (Qvs.length - 1) (by omega)]
            have hge : ¬ (Qvs.length - 1 < idxA + 2) := by omega
            simp only [hge, ↓reduceDIte]; congr 1; omega
          have hQ_tail_B : ∀ u ∈ Q.verts.tail, u ∉ B.verts.tail := by
            intro u hu
            change u ∈ Qvs.tail at hu
            rw [List.mem_iff_getElem] at hu
            rcases hu with ⟨i, hi, rfl⟩
            rw [List.length_tail] at hi; rw [List.getElem_tail, hQvs_get (i + 1) (by omega)]
            split_ifs with h
            · have hAt : A.verts[i + 1]'(by omega) ∈ A.verts.tail := by
                rw [List.mem_iff_getElem]
                exact ⟨i, by omega, by rw [List.getElem_tail]⟩
              exact hAB _ hAt
            · have hPt : P.verts[k₀.val + 2 + (i + 1 - (idxA + 2))]'(by omega) =
                  P.verts.tail[k₀.val + 1 + (i + 1 - (idxA + 2))]'(by omega) := by
                rw [List.getElem_tail]; congr 1; omega
              rw [hPt]
              exact (hmaxA (k₀.val + 1 + (i + 1 - (idxA + 2))) (by omega) (by omega)).2
          have hQ_int : ∀ u ∈ Q.verts.tail.dropLast, u ≠ s₀ ∧ u ∉ T := by
            intro u hu
            change u ∈ Qvs.tail.dropLast at hu
            rw [List.mem_iff_getElem] at hu
            rcases hu with ⟨i, hi, rfl⟩
            have hlen_td : Qvs.tail.dropLast.length = Qvs.length - 2 := by
              simp [List.length_dropLast, List.length_tail]; omega
            rw [List.getElem_dropLast, List.getElem_tail, hQvs_get (i + 1) (by omega)]
            split_ifs with h
            · have hAtd : A.verts[i + 1]'(by omega) ∈ A.verts.tail.dropLast := by
                rw [List.mem_iff_getElem]
                exact ⟨i, by simp [List.length_dropLast, List.length_tail]; omega, by rw [List.getElem_dropLast, List.getElem_tail]⟩
              exact hAint _ hAtd
            · have hPtd : P.verts[k₀.val + 2 + (i + 1 - (idxA + 2))]'(by omega) ∈ P.verts.tail.dropLast := by
                rw [List.mem_iff_getElem]
                exact ⟨k₀.val + 1 + (i + 1 - (idxA + 2)), by simp [List.length_dropLast, List.length_tail]; omega,
                  by rw [List.getElem_dropLast, List.getElem_tail]; congr 1; omega⟩
              exact hP_int _ hPtd
          exact ⟨Q, B, hQ_hd, hBhd, hQ_lt, hBT, hBne, hQvs_2, hBlen, hQ_tail_B, hQ_int, hBint⟩
        rcases hk₀_hit with hQ | hR
        · exact hsplice Qa Ra hQa_hd hRa_hd hQa_T hRa_T hRa_eq hQa_len hRa_len hQaRa_tail hQa_int hRa_int hQ hk₀_max
        · exact hsplice Ra Qa hRa_hd hQa_hd hRa_T hQa_T hQa_eq hRa_len hQa_len
            (fun u h1 h2 ↦ hQaRa_tail u h2 h1) hRa_int hQa_int hR
            (fun j hj hkj ↦ ⟨(hk₀_max j hj hkj).2, (hk₀_max j hj hkj).1⟩)
      · -- P.verts.tail is completely disjoint from Qa.verts.tail! Just return (P, Qa)!
        push Not at hhit
        refine ⟨P, Qa, hP_hd, hQa_hd, rfl, hQa_T, hQa_eq, hP_len, hQa_len, ?_, hP_int, hQa_int⟩
        intro u hu
        rcases List.mem_iff_getElem.mp hu with ⟨k, hk, rfl⟩
        exact (hhit ⟨k, hk⟩).1

end Case5DirPathTools

end MathLean.Erdos151.D5.BicBoth

-- === Merged from hbicBoth_caseB_case5_part3.lean ===
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000

namespace MathLean.Erdos151.D5.BicBoth

open MathLean.Erdos151.C1 MathLean.Erdos151.C3 MathLean.Erdos151.C4
open MathLean.Erdos151.D1 MathLean.Erdos151.D2 MathLean.Erdos151.D3 MathLean.Erdos151.D4
open MathLean.Erdos151.D5 MathLean.Erdos151.D5.SphereMap MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.CaseB2 MathLean.Erdos151.D5.BicW MathLean.Erdos151.D5.BicWCaseB

section Case5FourFan

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- A well-fitted `(x, y)`-4-fan in `H` (with `¬ H.adj x y`):
a PM `pm` with 1 matched-ends path `P0` (given as `AltChain H pm (pm.symm y) (pm x) P0`)
and 3 unmatched-ends paths `P1, P2, P3` (`AltChain H pm x y`), all pairwise disjoint
and avoiding `{x, pm.symm y}`. -/
structure WellFittedFourFan (H : BipGraph U W) (x : U) (y : W) where
  pm : U ≃ W
  hpm : ∀ u, H.adj u (pm u)
  hxy : pm x ≠ y
  P0 : List U
  P1 : List U
  P2 : List U
  P3 : List U
  hP0 : AltChain H pm (pm.symm y) (pm x) P0
  hP1 : AltChain H pm x y P1
  hP2 : AltChain H pm x y P2
  hP3 : AltChain H pm x y P3
  hP1_ne : P1 ≠ []
  hP2_ne : P2 ≠ []
  hP3_ne : P3 ≠ []
  hP0_av : ∀ u ∈ P0, u ≠ x ∧ u ≠ pm.symm y
  hP1_av : ∀ u ∈ P1, u ≠ x ∧ u ≠ pm.symm y
  hP2_av : ∀ u ∈ P2, u ≠ x ∧ u ≠ pm.symm y
  hP3_av : ∀ u ∈ P3, u ≠ x ∧ u ≠ pm.symm y
  h01 : ∀ u ∈ P0, u ∉ P1
  h02 : ∀ u ∈ P0, u ∉ P2
  h03 : ∀ u ∈ P0, u ∉ P3
  h12 : ∀ u ∈ P1, u ∉ P2
  h13 : ∀ u ∈ P1, u ∉ P3
  h23 : ∀ u ∈ P2, u ∉ P3

/-- The 4 first W-neighbors of `x` on a `WellFittedFourFan`. -/
def WellFittedFourFan.firstW {H : BipGraph U W} {x : U} {y : W}
    (K : WellFittedFourFan H x y) : Fin 4 → W
  | ⟨0, _⟩ => K.pm x
  | ⟨1, _⟩ => K.pm (K.P1.head K.hP1_ne)
  | ⟨2, _⟩ => K.pm (K.P2.head K.hP2_ne)
  | ⟨3, _⟩ => K.pm (K.P3.head K.hP3_ne)

/-- The 4 last U-neighbors of `y` on a `WellFittedFourFan`. -/
def WellFittedFourFan.lastU {H : BipGraph U W} {x : U} {y : W}
    (K : WellFittedFourFan H x y) : Fin 4 → U
  | ⟨0, _⟩ => K.pm.symm y
  | ⟨1, _⟩ => K.P1.getLast K.hP1_ne
  | ⟨2, _⟩ => K.P2.getLast K.hP2_ne
  | ⟨3, _⟩ => K.P3.getLast K.hP3_ne

lemma WellFittedFourFan.firstW_adj {H : BipGraph U W} {x : U} {y : W}
    (K : WellFittedFourFan H x y) (i : Fin 4) : H.adj x (K.firstW i) := by
  fin_cases i
  · exact K.hpm x
  · rw [firstW, List.head_eq_getElem_zero]; exact K.hP1.head_adj (List.length_pos_of_ne_nil K.hP1_ne)
  · rw [firstW, List.head_eq_getElem_zero]; exact K.hP2.head_adj (List.length_pos_of_ne_nil K.hP2_ne)
  · rw [firstW, List.head_eq_getElem_zero]; exact K.hP3.head_adj (List.length_pos_of_ne_nil K.hP3_ne)

lemma WellFittedFourFan.lastU_adj {H : BipGraph U W} {x : U} {y : W}
    (K : WellFittedFourFan H x y) (i : Fin 4) : H.adj (K.lastU i) y := by
  fin_cases i
  · simpa [lastU] using K.hpm (K.pm.symm y)
  · rw [lastU, List.getLast_eq_getElem]; exact K.hP1.last_adj (List.length_pos_of_ne_nil K.hP1_ne)
  · rw [lastU, List.getLast_eq_getElem]; exact K.hP2.last_adj (List.length_pos_of_ne_nil K.hP2_ne)
  · rw [lastU, List.getLast_eq_getElem]; exact K.hP3.last_adj (List.length_pos_of_ne_nil K.hP3_ne)

lemma WellFittedFourFan.firstW_inj {H : BipGraph U W} {x : U} {y : W}
    (K : WellFittedFourFan H x y) : Function.Injective K.firstW := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    simp only [firstW] at hij
    have h := K.pm.injective hij
    exfalso
    first
    | exact (K.hP1_av _ (List.head_mem K.hP1_ne)).1 h.symm
    | exact (K.hP1_av _ (List.head_mem K.hP1_ne)).1 h
    | exact (K.hP2_av _ (List.head_mem K.hP2_ne)).1 h.symm
    | exact (K.hP2_av _ (List.head_mem K.hP2_ne)).1 h
    | exact (K.hP3_av _ (List.head_mem K.hP3_ne)).1 h.symm
    | exact (K.hP3_av _ (List.head_mem K.hP3_ne)).1 h
    | exact K.h12 _ (List.head_mem K.hP1_ne) (h ▸ List.head_mem K.hP2_ne)
    | exact K.h13 _ (List.head_mem K.hP1_ne) (h ▸ List.head_mem K.hP3_ne)
    | exact K.h23 _ (List.head_mem K.hP2_ne) (h ▸ List.head_mem K.hP3_ne)

lemma WellFittedFourFan.lastU_inj {H : BipGraph U W} {x : U} {y : W}
    (K : WellFittedFourFan H x y) : Function.Injective K.lastU := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    simp only [lastU] at hij
    exfalso
    first
    | exact (K.hP1_av _ (List.getLast_mem K.hP1_ne)).2 hij.symm
    | exact (K.hP1_av _ (List.getLast_mem K.hP1_ne)).2 hij
    | exact (K.hP2_av _ (List.getLast_mem K.hP2_ne)).2 hij.symm
    | exact (K.hP2_av _ (List.getLast_mem K.hP2_ne)).2 hij
    | exact (K.hP3_av _ (List.getLast_mem K.hP3_ne)).2 hij.symm
    | exact (K.hP3_av _ (List.getLast_mem K.hP3_ne)).2 hij
    | exact K.h12 _ (List.getLast_mem K.hP1_ne) (hij ▸ List.getLast_mem K.hP2_ne)
    | exact K.h13 _ (List.getLast_mem K.hP1_ne) (hij ▸ List.getLast_mem K.hP3_ne)
    | exact K.h23 _ (List.getLast_mem K.hP2_ne) (hij ▸ List.getLast_mem K.hP3_ne)

/-- Swap `P1` and `P2` in a `WellFittedFourFan`. -/
def WellFittedFourFan.swap12 {H : BipGraph U W} {x : U} {y : W}
    (K : WellFittedFourFan H x y) : WellFittedFourFan H x y where
  pm := K.pm; hpm := K.hpm; hxy := K.hxy
  P0 := K.P0; P1 := K.P2; P2 := K.P1; P3 := K.P3
  hP0 := K.hP0; hP1 := K.hP2; hP2 := K.hP1; hP3 := K.hP3
  hP1_ne := K.hP2_ne; hP2_ne := K.hP1_ne; hP3_ne := K.hP3_ne
  hP0_av := K.hP0_av; hP1_av := K.hP2_av; hP2_av := K.hP1_av; hP3_av := K.hP3_av
  h01 := K.h02; h02 := K.h01; h03 := K.h03
  h12 := fun u h2 h1 ↦ K.h12 u h1 h2; h13 := K.h23; h23 := K.h13

/-- Swap `P1` and `P3` in a `WellFittedFourFan`. -/
def WellFittedFourFan.swap13 {H : BipGraph U W} {x : U} {y : W}
    (K : WellFittedFourFan H x y) : WellFittedFourFan H x y where
  pm := K.pm; hpm := K.hpm; hxy := K.hxy
  P0 := K.P0; P1 := K.P3; P2 := K.P2; P3 := K.P1
  hP0 := K.hP0; hP1 := K.hP3; hP2 := K.hP2; hP3 := K.hP1
  hP1_ne := K.hP3_ne; hP2_ne := K.hP2_ne; hP3_ne := K.hP1_ne
  hP0_av := K.hP0_av; hP1_av := K.hP3_av; hP2_av := K.hP2_av; hP3_av := K.hP1_av
  h01 := K.h03; h02 := K.h02; h03 := K.h01
  h12 := fun u h3 h2 ↦ K.h23 u h2 h3; h13 := fun u h3 h1 ↦ K.h13 u h1 h3; h23 := fun u h2 h1 ↦ K.h12 u h1 h2

/-- Flip `pm` along the alternating cycle `P0 + P1` of a `WellFittedFourFan`, swapping
the roles of `P0` and `P1` while preserving all 4 first W-edges and 4 last U-edges! -/
def WellFittedFourFan.flip01 {H : BipGraph U W} {x : U} {y : W}
    (K : WellFittedFourFan H x y) : WellFittedFourFan H x y := by
  let C : List U := (x :: K.P1) ++ (K.pm.symm y :: K.P0)
  have hx_ne_py : x ≠ K.pm.symm y := fun h ↦ K.hxy ((congrArg K.pm h).trans (K.pm.apply_symm_apply y))
  have hC_ne : C ≠ [] := List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _
  have hC_nd : C.Nodup := by
    rw [List.nodup_append]
    refine ⟨List.nodup_cons.mpr ⟨fun h ↦ (K.hP1_av x h).1 rfl, K.hP1.nodup⟩,
            List.nodup_cons.mpr ⟨fun h ↦ (K.hP0_av _ h).2 rfl, K.hP0.nodup⟩, ?_⟩
    intro u hu1 v hv2 huv; subst huv
    rcases List.mem_cons.mp hu1 with rfl | h1
    · rcases List.mem_cons.mp hv2 with h | h
      · exact hx_ne_py h
      · exact (K.hP0_av u h).1 rfl
    · rcases List.mem_cons.mp hv2 with h | h
      · exact (K.hP1_av _ h1).2 h
      · exact K.h01 u h h1
  let σ : Equiv.Perm U := cycPermList C hC_nd hC_ne
  let pm' : U ≃ W := σ.trans K.pm
  have hC_len : C.length = 1 + K.P1.length + 1 + K.P0.length := by
    simp [C]; omega
  have hC_get : ∀ i (hi : i < C.length),
      C[i] = if h0 : i = 0 then x
             else if h1 : i < 1 + K.P1.length then K.P1[i - 1]'(by omega)
             else if h2 : i = 1 + K.P1.length then K.pm.symm y
             else K.P0[i - (2 + K.P1.length)]'(by omega) := by
    intro i hi
    simp only [C]
    split_ifs with h0 h1 h2
    · subst h0; simp
    · rw [List.getElem_append_left (by simp; omega)]
      cases i with
      | zero => omega
      | succ k => simp
    · rw [List.getElem_append_right (by simp; omega)]
      have : i - (K.P1.length + 1) = 0 := by omega
      simp [this]
    · rw [List.getElem_append_right (by simp; omega)]
      have : i - (K.P1.length + 1) = (i - (2 + K.P1.length)) + 1 := by omega
      simp [this]
  have hσ_get : ∀ i (hi : i < C.length),
      σ (C[i]'hi) = C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) :=
    fun i hi ↦ cycPermList_getElem C hC_nd hC_ne i hi
  have hpm'_adj : ∀ u, H.adj u (pm' u) := by
    intro u
    by_cases hu : u ∈ C
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
      change H.adj C[i] (K.pm (σ C[i]))
      rw [hσ_get i hi]
      have hP1_pos : 0 < K.P1.length := List.length_pos_of_ne_nil K.hP1_ne
      by_cases hi0 : i = 0
      · subst hi0
        rw [hC_get 0 hi, hC_get (1 % C.length) (Nat.mod_lt _ (by omega))]
        have h1m : 1 % C.length = 1 := Nat.mod_eq_of_lt (by omega)
        simp only [↓reduceDIte, h1m, Nat.one_ne_zero, show 1 < 1 + K.P1.length by omega, Nat.sub_self]
        exact K.hP1.head_adj hP1_pos
      · by_cases hi1 : i + 1 < 1 + K.P1.length
        · rw [hC_get i hi, hC_get ((i + 1) % C.length) (Nat.mod_lt _ (by omega))]
          have hm : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hi0, ↓reduceDIte, show i < 1 + K.P1.length by omega, hm, Nat.succ_ne_zero, hi1]
          have := K.hP1.mid_adj (i - 1) (by omega)
          have heq : i - 1 + 1 = i := by omega
          simpa [heq] using this
        · by_cases hi1e : i = K.P1.length
          · rw [hC_get i hi, hC_get ((i + 1) % C.length) (Nat.mod_lt _ (by omega))]
            have hm : (i + 1) % C.length = 1 + K.P1.length := by
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            simp only [hi0, ↓reduceDIte, show i < 1 + K.P1.length by omega, hm,
              show 1 + K.P1.length ≠ 0 by omega, show ¬ (1 + K.P1.length < 1 + K.P1.length) by omega,
              K.pm.apply_symm_apply]
            have := K.hP1.last_adj hP1_pos
            have heq : i - 1 = K.P1.length - 1 := by omega
            simpa [heq] using this
          · by_cases hi2 : i = 1 + K.P1.length
            · have hCi : C[i]'hi = K.pm.symm y := by
                rw [hC_get i hi]; simp only [hi2, show 1 + K.P1.length ≠ 0 by omega, ↓reduceDIte, show ¬ (1 + K.P1.length < 1 + K.P1.length) by omega]
              rw [hCi]
              by_cases hP0e : K.P0.length = 0
              · have hm : (i + 1) % C.length = 0 := by
                  have : i + 1 = C.length := by omega
                  rw [this, Nat.mod_self]
                have hCn : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = x := by
                  rw [hC_get]; simp only [hm, ↓reduceDIte]
                rw [hCn]; exact K.hP0.empty_adj hP0e
              · have hm : (i + 1) % C.length = 2 + K.P1.length := by
                  rw [Nat.mod_eq_of_lt (by omega)]; omega
                have hCn : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = K.P0[0]'(by omega) := by
                  rw [hC_get]; simp only [hm, show 2 + K.P1.length ≠ 0 by omega, ↓reduceDIte,
                    show ¬ (2 + K.P1.length < 1 + K.P1.length) by omega,
                    show 2 + K.P1.length ≠ 1 + K.P1.length by omega, Nat.sub_self]
                rw [hCn]; exact K.hP0.head_adj (by omega)
            · by_cases hil : i + 1 < C.length
              · rw [hC_get i hi, hC_get ((i + 1) % C.length) (Nat.mod_lt _ (by omega))]
                have hm : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt hil
                simp only [hi0, ↓reduceDIte, show ¬ (i < 1 + K.P1.length) by omega, hi2, hm,
                  Nat.succ_ne_zero, show ¬ (i + 1 < 1 + K.P1.length) by omega,
                  show i + 1 ≠ 1 + K.P1.length by omega]
                have := K.hP0.mid_adj (i - (2 + K.P1.length)) (by omega)
                have heq : i - (2 + K.P1.length) + 1 = i + 1 - (2 + K.P1.length) := by omega
                simpa [heq] using this
              · rw [hC_get i hi, hC_get ((i + 1) % C.length) (Nat.mod_lt _ (by omega))]
                have hm : (i + 1) % C.length = 0 := by
                  have : i + 1 = C.length := by omega
                  rw [this, Nat.mod_self]
                simp only [hi0, ↓reduceDIte, show ¬ (i < 1 + K.P1.length) by omega, hi2, hm]
                have := K.hP0.last_adj (by omega)
                have heq : i - (2 + K.P1.length) = K.P0.length - 1 := by omega
                simpa [heq] using this
    · change H.adj u (K.pm (σ u))
      rw [cycPermList_notMem C hC_nd hC_ne u hu]
      exact K.hpm u
  have hpm'_x : pm' x = K.pm (K.P1.head K.hP1_ne) := by
    have h0 : C[0]'(by omega) = x := by rw [hC_get 0 (by omega)]; simp
    change K.pm (σ x) = _
    have h1 := hσ_get 0 (by omega); rw [h0] at h1; rw [h1, hC_get (1 % C.length) (Nat.mod_lt _ (by omega))]
    have h1m : 1 % C.length = 1 := Nat.mod_eq_of_lt (by omega)
    have hP1_pos : 0 < K.P1.length := List.length_pos_of_ne_nil K.hP1_ne
    simp only [h1m, Nat.one_ne_zero, ↓reduceDIte, show 1 < 1 + K.P1.length by omega, Nat.sub_self,
      ← List.head_eq_getElem_zero K.hP1_ne]
  have hpm'_lastP1 : pm' (K.P1.getLast K.hP1_ne) = y := by
    have hP1_pos : 0 < K.P1.length := List.length_pos_of_ne_nil K.hP1_ne
    have hi : C[K.P1.length]'(by omega) = K.P1.getLast K.hP1_ne := by
      rw [hC_get K.P1.length (by omega), List.getLast_eq_getElem]
      simp only [show K.P1.length ≠ 0 by omega, ↓reduceDIte, show K.P1.length < 1 + K.P1.length by omega]
    change K.pm (σ (K.P1.getLast K.hP1_ne)) = y
    rw [← hi, hσ_get K.P1.length (by omega), hC_get ((K.P1.length + 1) % C.length) (Nat.mod_lt _ (by omega))]
    have hm : (K.P1.length + 1) % C.length = 1 + K.P1.length := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp only [hm, show 1 + K.P1.length ≠ 0 by omega, ↓reduceDIte,
      show ¬ (1 + K.P1.length < 1 + K.P1.length) by omega, K.pm.apply_symm_apply]
  have hpm'_symm_y : pm'.symm y = K.P1.getLast K.hP1_ne :=
    pm'.injective (by rw [pm'.apply_symm_apply, hpm'_lastP1])
  have hxy' : pm' x ≠ y := by
    rw [hpm'_x]; intro h
    exact (K.hP1_av _ (List.head_mem K.hP1_ne)).2 (K.pm.injective (by rwa [K.pm.apply_symm_apply]))
  have hpm'_notC : ∀ u, u ∉ C → pm' u = K.pm u := fun u hu ↦ by
    change K.pm (σ u) = K.pm u; rw [cycPermList_notMem C hC_nd hC_ne u hu]
  have hP2_notC : ∀ u ∈ K.P2, u ∉ C := by
    intro u hu2 huC
    rcases List.mem_append.mp huC with h1 | h0
    · rcases List.mem_cons.mp h1 with rfl | h1'
      · exact (K.hP2_av _ hu2).1 rfl
      · exact K.h12 u h1' hu2
    · rcases List.mem_cons.mp h0 with rfl | h0'
      · exact (K.hP2_av _ hu2).2 rfl
      · exact K.h02 u h0' hu2
  have hP3_notC : ∀ u ∈ K.P3, u ∉ C := by
    intro u hu3 huC
    rcases List.mem_append.mp huC with h1 | h0
    · rcases List.mem_cons.mp h1 with rfl | h1'
      · exact (K.hP3_av _ hu3).1 rfl
      · exact K.h13 u h1' hu3
    · rcases List.mem_cons.mp h0 with rfl | h0'
      · exact (K.hP3_av _ hu3).2 rfl
      · exact K.h03 u h0' hu3
  -- New P0' = K.P1.dropLast.reverse, New P1' = (K.pm.symm y :: K.P0).reverse
  let P0' : List U := K.P1.dropLast.reverse
  let P1' : List U := (K.pm.symm y :: K.P0).reverse
  have hP1'_ne : P1' ≠ [] := by simp [P1']
  have hP0'_len : P0'.length = K.P1.length - 1 := by simp [P0']
  have hP0'_get : ∀ k (hk : k < P0'.length),
      P0'[k] = K.P1[K.P1.length - 2 - k]'(by omega) := by
    intro k hk
    simp only [P0', List.getElem_reverse, List.getElem_dropLast, List.length_dropLast]; congr 1
  have hpm'_P1 : ∀ r (hr : r + 1 < K.P1.length), pm' (K.P1[r]'(by omega)) = K.pm (K.P1[r + 1]'hr) := by
    intro r hr
    have hC_r : C[r + 1]'(by omega) = K.P1[r]'(by omega) := by
      rw [hC_get (r + 1) (by omega)]
      simp only [Nat.succ_ne_zero, ↓reduceDIte, show r + 1 < 1 + K.P1.length by omega, Nat.add_sub_cancel]
    change K.pm (σ (K.P1[r]'(by omega))) = _
    rw [← hC_r, hσ_get (r + 1) (by omega), hC_get ((r + 2) % C.length) (Nat.mod_lt _ (by omega))]
    have hm : (r + 2) % C.length = r + 2 := Nat.mod_eq_of_lt (by omega)
    simp only [hm, Nat.succ_ne_zero, ↓reduceDIte, show r + 2 < 1 + K.P1.length by omega]; congr 1
  have hP0'_chain : AltChain H pm' (pm'.symm y) (pm' x) P0' := by
    refine ⟨List.nodup_reverse.mpr (K.hP1.nodup.sublist (List.dropLast_sublist _)), ?_, ?_, ?_, ?_⟩
    · intro hlen
      rw [hP0'_len] at hlen
      have hP1_len1 : K.P1.length = 1 := by have := List.length_pos_of_ne_nil K.hP1_ne; omega
      rw [hpm'_symm_y, hpm'_x, List.getLast_eq_getElem, List.head_eq_getElem_zero]
      have : K.P1.length - 1 = 0 := by omega
      simp only [this]; exact K.hpm _
    · intro hpos
      rw [hpm'_symm_y, hP0'_get 0 hpos]
      have h1 : K.P1[K.P1.length - 2 - 0]'(by omega) = K.P1[K.P1.length - 2]'(by omega) := by congr 1
      rw [h1, hpm'_P1 (K.P1.length - 2) (by omega), List.getLast_eq_getElem]
      have : K.P1.length - 2 + 1 = K.P1.length - 1 := by omega
      simp only [this]; exact K.hpm _
    · intro k hk
      rw [hP0'_get k (by omega), hP0'_get (k + 1) hk, hpm'_P1 (K.P1.length - 2 - (k + 1)) (by omega)]
      have : K.P1.length - 2 - (k + 1) + 1 = K.P1.length - 2 - k := by omega
      simp only [this]; exact K.hpm _
    · intro hpos
      rw [hP0'_get (P0'.length - 1) (by omega), hpm'_x, List.head_eq_getElem_zero]
      have : K.P1.length - 2 - (P0'.length - 1) = 0 := by omega
      simp only [this]; exact K.hpm _
  have hP1'_len : P1'.length = K.P0.length + 1 := by simp [P1']
  have hP1'_get : ∀ k (hk : k < P1'.length),
      P1'[k] = if h : k = K.P0.length then K.pm.symm y else K.P0[K.P0.length - 1 - k]'(by omega) := by
    intro k hk
    simp only [P1', List.getElem_reverse, List.length_cons]
    split_ifs with h
    · have : K.P0.length - k = 0 := by omega
      simp [this]
    · have : K.P0.length - k = (K.P0.length - 1 - k) + 1 := by omega
      simp [this]
  have hpm'_P0_last : ∀ (h : 0 < K.P0.length), pm' (K.P0[K.P0.length - 1]'(by omega)) = K.pm x := by
    intro h
    have hC_l : C[C.length - 1]'(by omega) = K.P0[K.P0.length - 1]'(by omega) := by
      rw [hC_get (C.length - 1) (by omega)]
      simp only [show C.length - 1 ≠ 0 by omega, ↓reduceDIte, show ¬ (C.length - 1 < 1 + K.P1.length) by omega,
        show C.length - 1 ≠ 1 + K.P1.length by omega]
      congr 1; omega
    change K.pm (σ _) = _
    rw [← hC_l, hσ_get (C.length - 1) (by omega), hC_get ((C.length - 1 + 1) % C.length) (Nat.mod_lt _ (by omega))]
    have hm : (C.length - 1 + 1) % C.length = 0 := by
      rw [show C.length - 1 + 1 = C.length by omega, Nat.mod_self]
    simp [hm]
  have hpm'_py_empty : K.P0.length = 0 → pm' (K.pm.symm y) = K.pm x := by
    intro h0
    have hC_py : C[1 + K.P1.length]'(by omega) = K.pm.symm y := by
      rw [hC_get (1 + K.P1.length) (by omega)]
      simp only [show 1 + K.P1.length ≠ 0 by omega, ↓reduceDIte, show ¬ (1 + K.P1.length < 1 + K.P1.length) by omega]
    change K.pm (σ _) = _
    rw [← hC_py, hσ_get (1 + K.P1.length) (by omega), hC_get ((1 + K.P1.length + 1) % C.length) (Nat.mod_lt _ (by omega))]
    have hm : (1 + K.P1.length + 1) % C.length = 0 := by
      rw [show 1 + K.P1.length + 1 = C.length by omega, Nat.mod_self]
    simp [hm]
  have hpm'_py_nonempty : ∀ (h : 0 < K.P0.length), pm' (K.pm.symm y) = K.pm (K.P0[0]'h) := by
    intro h
    have hC_py : C[1 + K.P1.length]'(by omega) = K.pm.symm y := by
      rw [hC_get (1 + K.P1.length) (by omega)]
      simp only [show 1 + K.P1.length ≠ 0 by omega, ↓reduceDIte, show ¬ (1 + K.P1.length < 1 + K.P1.length) by omega]
    change K.pm (σ _) = _
    rw [← hC_py, hσ_get (1 + K.P1.length) (by omega), hC_get ((1 + K.P1.length + 1) % C.length) (Nat.mod_lt _ (by omega))]
    have hm : (1 + K.P1.length + 1) % C.length = 2 + K.P1.length := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp only [hm, show 2 + K.P1.length ≠ 0 by omega, ↓reduceDIte,
      show ¬ (2 + K.P1.length < 1 + K.P1.length) by omega,
      show 2 + K.P1.length ≠ 1 + K.P1.length by omega, Nat.sub_self]
  have hpm'_P0_mid : ∀ r (hr : r + 1 < K.P0.length), pm' (K.P0[r]'(by omega)) = K.pm (K.P0[r + 1]'hr) := by
    intro r hr
    have hC_r : C[2 + K.P1.length + r]'(by omega) = K.P0[r]'(by omega) := by
      rw [hC_get (2 + K.P1.length + r) (by omega)]
      simp only [show 2 + K.P1.length + r ≠ 0 by omega, ↓reduceDIte,
        show ¬ (2 + K.P1.length + r < 1 + K.P1.length) by omega,
        show 2 + K.P1.length + r ≠ 1 + K.P1.length by omega, Nat.add_sub_cancel_left]
    change K.pm (σ _) = _
    rw [← hC_r, hσ_get (2 + K.P1.length + r) (by omega), hC_get ((2 + K.P1.length + r + 1) % C.length) (Nat.mod_lt _ (by omega))]
    have hm : (2 + K.P1.length + r + 1) % C.length = 2 + K.P1.length + (r + 1) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp only [hm, show 2 + K.P1.length + (r + 1) ≠ 0 by omega, ↓reduceDIte,
      show ¬ (2 + K.P1.length + (r + 1) < 1 + K.P1.length) by omega,
      show 2 + K.P1.length + (r + 1) ≠ 1 + K.P1.length by omega, Nat.add_sub_cancel_left]
  have hP1'_chain : AltChain H pm' x y P1' := by
    refine ⟨List.nodup_reverse.mpr (List.nodup_cons.mpr ⟨fun h ↦ (K.hP0_av _ h).2 rfl, K.hP0.nodup⟩),
      fun h ↦ absurd (List.eq_nil_of_length_eq_zero h) hP1'_ne, ?_, ?_, ?_⟩
    · intro hpos
      rw [hP1'_get 0 hpos]
      split_ifs with h0
      · have h0' : K.P0.length = 0 := h0.symm; rw [hpm'_py_empty h0']; exact K.hpm x
      · have h1 : K.P0[K.P0.length - 1 - 0]'(by omega) = K.P0[K.P0.length - 1]'(by omega) := by congr 1
        rw [h1, hpm'_P0_last (by omega)]; exact K.hpm x
    · intro k hk
      rw [hP1'_get k (by omega), hP1'_get (k + 1) hk]
      split_ifs with h1 h2
      · omega
      · omega
      · have hk_eq : K.P0.length - 1 - k = 0 := by omega
        rw [hpm'_py_nonempty (by omega)]
        simp only [hk_eq]; exact K.hpm _
      · rw [hpm'_P0_mid (K.P0.length - 1 - (k + 1)) (by omega)]
        have : K.P0.length - 1 - (k + 1) + 1 = K.P0.length - 1 - k := by omega
        simp only [this]; exact K.hpm _
    · intro hpos
      rw [hP1'_get (P1'.length - 1) (by omega)]
      have heq : P1'.length - 1 = K.P0.length := by omega
      simp only [heq, ↓reduceDIte]
      simpa using K.hpm (K.pm.symm y)
  have hP2_chain : AltChain H pm' x y K.P2 :=
    ⟨K.hP2.nodup, K.hP2.empty_adj,
     fun h ↦ by rw [hpm'_notC _ (hP2_notC _ (List.getElem_mem h))]; exact K.hP2.head_adj h,
     fun k hk ↦ by rw [hpm'_notC _ (hP2_notC _ (List.getElem_mem hk))]; exact K.hP2.mid_adj k hk,
     K.hP2.last_adj⟩
  have hP3_chain : AltChain H pm' x y K.P3 :=
    ⟨K.hP3.nodup, K.hP3.empty_adj,
     fun h ↦ by rw [hpm'_notC _ (hP3_notC _ (List.getElem_mem h))]; exact K.hP3.head_adj h,
     fun k hk ↦ by rw [hpm'_notC _ (hP3_notC _ (List.getElem_mem hk))]; exact K.hP3.mid_adj k hk,
     K.hP3.last_adj⟩
  have hP0'_sub : ∀ u ∈ P0', u ∈ K.P1 ∧ u ≠ K.P1.getLast K.hP1_ne := by
    intro u hu
    rw [List.mem_reverse] at hu
    refine ⟨List.dropLast_subset _ hu, fun heq ↦ ?_⟩
    rw [List.mem_iff_getElem] at hu
    rcases hu with ⟨i, hi, hi_eq⟩
    rw [List.length_dropLast] at hi; rw [List.getElem_dropLast] at hi_eq
    rw [List.getLast_eq_getElem] at heq
    have := (List.nodup_iff_injective_getElem.mp K.hP1.nodup) (a₁ := ⟨i, by omega⟩) (a₂ := ⟨K.P1.length - 1, by omega⟩)
      (by dsimp; exact hi_eq.trans heq)
    have hval := congrArg Fin.val this; dsimp at hval; omega
  have hP1'_mem : ∀ u ∈ P1', u = K.pm.symm y ∨ u ∈ K.P0 := by
    intro u hu; rw [List.mem_reverse, List.mem_cons] at hu; exact hu
  exact
    { pm := pm', hpm := hpm'_adj, hxy := hxy'
      P0 := P0', P1 := P1', P2 := K.P2, P3 := K.P3
      hP0 := hP0'_chain, hP1 := hP1'_chain, hP2 := hP2_chain, hP3 := hP3_chain
      hP1_ne := hP1'_ne, hP2_ne := K.hP2_ne, hP3_ne := K.hP3_ne
      hP0_av := fun u hu ↦ ⟨(K.hP1_av u (hP0'_sub u hu).1).1, by rw [hpm'_symm_y]; exact (hP0'_sub u hu).2⟩
      hP1_av := fun u hu ↦ by
        rcases hP1'_mem u hu with rfl | h0
        · exact ⟨hx_ne_py.symm, by rw [hpm'_symm_y]; exact (K.hP1_av _ (List.getLast_mem K.hP1_ne)).2.symm⟩
        · exact ⟨(K.hP0_av u h0).1, by rw [hpm'_symm_y]; exact fun h ↦ K.h01 u h0 (h ▸ List.getLast_mem K.hP1_ne)⟩
      hP2_av := fun u hu ↦ ⟨(K.hP2_av u hu).1, by rw [hpm'_symm_y]; exact fun h ↦ K.h12 _ (List.getLast_mem K.hP1_ne) (h ▸ hu)⟩
      hP3_av := fun u hu ↦ ⟨(K.hP3_av u hu).1, by rw [hpm'_symm_y]; exact fun h ↦ K.h13 _ (List.getLast_mem K.hP1_ne) (h ▸ hu)⟩
      h01 := fun u hu0 hu1 ↦ by
        rcases hP1'_mem u hu1 with rfl | h0
        · exact (K.hP1_av _ (hP0'_sub _ hu0).1).2 rfl
        · exact K.h01 u h0 (hP0'_sub u hu0).1
      h02 := fun u hu0 hu2 ↦ K.h12 u (hP0'_sub u hu0).1 hu2
      h03 := fun u hu0 hu3 ↦ K.h13 u (hP0'_sub u hu0).1 hu3
      h12 := fun u hu1 hu2 ↦ by
        rcases hP1'_mem u hu1 with rfl | h0
        · exact (K.hP2_av _ hu2).2 rfl
        · exact K.h02 u h0 hu2
      h13 := fun u hu1 hu3 ↦ by
        rcases hP1'_mem u hu1 with rfl | h0
        · exact (K.hP3_av _ hu3).2 rfl
        · exact K.h03 u h0 hu3
      h23 := K.h23 }

end Case5FourFan

end MathLean.Erdos151.D5.BicBoth

-- === Merged from hbicBoth_caseB_case5_part4.lean ===
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000

namespace MathLean.Erdos151.D5.BicBoth

open MathLean.Erdos151.C1 MathLean.Erdos151.C3 MathLean.Erdos151.C4
open MathLean.Erdos151.D1 MathLean.Erdos151.D2 MathLean.Erdos151.D3 MathLean.Erdos151.D4
open MathLean.Erdos151.D5 MathLean.Erdos151.D5.SphereMap MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.CaseB2 MathLean.Erdos151.D5.BicW MathLean.Erdos151.D5.BicWCaseB

section Case5Lemma49

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

lemma WellFittedFourFan.flip01_firstW {H : BipGraph U W} {x : U} {y : W}
    (K : WellFittedFourFan H x y) :
    K.flip01.firstW 0 = K.firstW 1 ∧
    K.flip01.firstW 1 = K.firstW 0 ∧
    K.flip01.firstW 2 = K.firstW 2 ∧
    K.flip01.firstW 3 = K.firstW 3 := by
  have hx_ne_py : x ≠ K.pm.symm y := fun h ↦ K.hxy ((congrArg K.pm h).trans (K.pm.apply_symm_apply y))
  let C : List U := (x :: K.P1) ++ (K.pm.symm y :: K.P0)
  have hC_ne : C ≠ [] := List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _
  have hC_nd : C.Nodup := by
    rw [List.nodup_append]
    refine ⟨List.nodup_cons.mpr ⟨fun h ↦ (K.hP1_av x h).1 rfl, K.hP1.nodup⟩,
            List.nodup_cons.mpr ⟨fun h ↦ (K.hP0_av _ h).2 rfl, K.hP0.nodup⟩, ?_⟩
    intro u hu1 v hv2 huv; subst huv
    rcases List.mem_cons.mp hu1 with rfl | h1
    · rcases List.mem_cons.mp hv2 with h | h
      · exact hx_ne_py h
      · exact (K.hP0_av _ h).1 rfl
    · rcases List.mem_cons.mp hv2 with h | h
      · exact (K.hP1_av _ h1).2 h
      · exact K.h01 u h h1
  have hC_len : C.length = 1 + K.P1.length + 1 + K.P0.length := by simp [C]; omega
  have hP1_pos : 0 < K.P1.length := List.length_pos_of_ne_nil K.hP1_ne
  have hpm'_eq : ∀ u, K.flip01.pm u = K.pm (cycPermList C hC_nd hC_ne u) := fun _ ↦ rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · change K.flip01.pm x = K.pm (K.P1.head K.hP1_ne)
    rw [hpm'_eq]
    have h0 : C[0]'(by omega) = x := by simp [C]
    have h1 : C[1]'(by omega) = K.P1.head K.hP1_ne := by
      simp only [C, List.cons_append, List.getElem_cons_succ, List.getElem_append_left hP1_pos,
        List.head_eq_getElem_zero]
    have hstep := cycPermList_getElem C hC_nd hC_ne 0 (by omega)
    rw [h0] at hstep; rw [hstep]
    have hm : (0 + 1) % C.length = 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hm, h1]
  · change K.flip01.pm ((K.pm.symm y :: K.P0).reverse.head _) = K.pm x
    rw [hpm'_eq]
    have hhd : (K.pm.symm y :: K.P0).reverse.head (by simp) = C[C.length - 1]'(by omega) := by
      rw [List.head_reverse, List.getLast_eq_getElem]
      have h1 : C[C.length - 1]'(by omega) = (K.pm.symm y :: K.P0)[(K.pm.symm y :: K.P0).length - 1]'(by simp) := by
        simp only [C]; rw [List.getElem_append_right (by simp)]; congr 1; simp; omega
      exact h1.symm
    rw [hhd, cycPermList_getElem C hC_nd hC_ne (C.length - 1) (by omega)]
    have hm : (C.length - 1 + 1) % C.length = 0 := by
      rw [show C.length - 1 + 1 = C.length by omega, Nat.mod_self]
    have h0 : C[0]'(by omega) = x := by simp [C]
    simp only [hm, h0]
  · change K.flip01.pm (K.P2.head K.hP2_ne) = K.pm (K.P2.head K.hP2_ne)
    rw [hpm'_eq, cycPermList_notMem C hC_nd hC_ne]
    intro hmem
    rcases List.mem_append.mp hmem with h1 | h0
    · rcases List.mem_cons.mp h1 with h | h
      · exact (K.hP2_av _ (List.head_mem K.hP2_ne)).1 h
      · exact K.h12 _ h (List.head_mem K.hP2_ne)
    · rcases List.mem_cons.mp h0 with h | h
      · exact (K.hP2_av _ (List.head_mem K.hP2_ne)).2 h
      · exact K.h02 _ h (List.head_mem K.hP2_ne)
  · change K.flip01.pm (K.P3.head K.hP3_ne) = K.pm (K.P3.head K.hP3_ne)
    rw [hpm'_eq, cycPermList_notMem C hC_nd hC_ne]
    intro hmem
    rcases List.mem_append.mp hmem with h1 | h0
    · rcases List.mem_cons.mp h1 with h | h
      · exact (K.hP3_av _ (List.head_mem K.hP3_ne)).1 h
      · exact K.h13 _ h (List.head_mem K.hP3_ne)
    · rcases List.mem_cons.mp h0 with h | h
      · exact (K.hP3_av _ (List.head_mem K.hP3_ne)).2 h
      · exact K.h03 _ h (List.head_mem K.hP3_ne)

lemma WellFittedFourFan.flip01_lastU {H : BipGraph U W} {x : U} {y : W}
    (K : WellFittedFourFan H x y) :
    K.flip01.lastU 0 = K.lastU 1 ∧
    K.flip01.lastU 1 = K.lastU 0 ∧
    K.flip01.lastU 2 = K.lastU 2 ∧
    K.flip01.lastU 3 = K.lastU 3 := by
  have hx_ne_py : x ≠ K.pm.symm y := fun h ↦ K.hxy ((congrArg K.pm h).trans (K.pm.apply_symm_apply y))
  let C : List U := (x :: K.P1) ++ (K.pm.symm y :: K.P0)
  have hC_ne : C ≠ [] := List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _
  have hC_nd : C.Nodup := by
    rw [List.nodup_append]
    refine ⟨List.nodup_cons.mpr ⟨fun h ↦ (K.hP1_av x h).1 rfl, K.hP1.nodup⟩,
            List.nodup_cons.mpr ⟨fun h ↦ (K.hP0_av _ h).2 rfl, K.hP0.nodup⟩, ?_⟩
    intro u hu1 v hv2 huv; subst huv
    rcases List.mem_cons.mp hu1 with rfl | h1
    · rcases List.mem_cons.mp hv2 with h | h
      · exact hx_ne_py h
      · exact (K.hP0_av _ h).1 rfl
    · rcases List.mem_cons.mp hv2 with h | h
      · exact (K.hP1_av _ h1).2 h
      · exact K.h01 u h h1
  have hC_len : C.length = 1 + K.P1.length + 1 + K.P0.length := by simp [C]; omega
  have hP1_pos : 0 < K.P1.length := List.length_pos_of_ne_nil K.hP1_ne
  refine ⟨?_, ?_, rfl, rfl⟩
  · change K.flip01.pm.symm y = K.P1.getLast K.hP1_ne
    apply K.flip01.pm.injective
    rw [K.flip01.pm.apply_symm_apply]
    change y = K.pm (cycPermList C hC_nd hC_ne (K.P1.getLast K.hP1_ne))
    have hi : C[K.P1.length]'(by omega) = K.P1.getLast K.hP1_ne := by
      simp only [C, List.getElem_append_left (by simp : K.P1.length < (x :: K.P1).length)]
      have hlen : K.P1.length = (K.P1.length - 1) + 1 := by omega
      simp only [List.getLast_eq_getElem]
      have h1 : (x :: K.P1)[K.P1.length]'(by simp) = (x :: K.P1)[(K.P1.length - 1) + 1]'(by simp; omega) := by congr 1
      rw [h1, List.getElem_cons_succ]
    have hstep := cycPermList_getElem C hC_nd hC_ne K.P1.length (by omega)
    rw [hi] at hstep; rw [hstep]
    have hm : (K.P1.length + 1) % C.length = K.P1.length + 1 := Nat.mod_eq_of_lt (by omega)
    have hpy : C[K.P1.length + 1]'(by omega) = K.pm.symm y := by
      simp only [C]; rw [List.getElem_append_right (by simp)]
      simp [List.length_cons]
    simp only [hm, hpy, K.pm.apply_symm_apply]
  · change (K.pm.symm y :: K.P0).reverse.getLast _ = K.pm.symm y
    simp

/-- Dualize a `WellFittedFourFan H x y` to `WellFittedFourFan H.dual y x`. -/
def WellFittedFourFan.dual {H : BipGraph U W} {x : U} {y : W}
    (K : WellFittedFourFan H x y) : WellFittedFourFan H.dual y x := by
  let revMap : List U → List W := fun L ↦ (L.map K.pm).reverse
  have hrev_len : ∀ L : List U, (revMap L).length = L.length := fun L ↦ by simp [revMap]
  have hrev_get : ∀ (L : List U) (i : ℕ) (hi : i < (revMap L).length),
      (revMap L)[i]'hi = K.pm (L[L.length - 1 - i]'(by rw [hrev_len] at hi; omega)) := fun L i hi ↦ by
    simp [revMap]
  have hrev_nd : ∀ L : List U, L.Nodup → (revMap L).Nodup := fun L hnd ↦
    List.nodup_reverse.mpr (hnd.map K.pm.injective)
  have hrev_mem : ∀ (L : List U) (w : W), w ∈ revMap L ↔ K.pm.symm w ∈ L := fun L w ↦ by
    simp only [revMap, List.mem_reverse, List.mem_map]
    exact ⟨fun ⟨u, hu, heq⟩ ↦ by rwa [← heq, K.pm.symm_apply_apply],
           fun h ↦ ⟨K.pm.symm w, h, K.pm.apply_symm_apply w⟩⟩
  have hrev_alt : ∀ (s : U) (t : W) (L : List U),
      AltChain H K.pm s t L → AltChain H.dual K.pm.symm t s (revMap L) := by
    intro s t L hL
    refine ⟨hrev_nd L hL.nodup, ?_, ?_, ?_, ?_⟩
    · intro h0; rw [hrev_len] at h0; exact hL.empty_adj h0
    · intro hpos; rw [hrev_get L 0 hpos, K.pm.symm_apply_apply]
      have h1 : L[L.length - 1 - 0]'(by rw [hrev_len] at hpos; omega) = L[L.length - 1]'(by rw [hrev_len] at hpos; omega) := by congr 1
      rw [h1]; exact hL.last_adj (by rw [hrev_len] at hpos; exact hpos)
    · intro k hk; rw [hrev_get L k (by omega), hrev_get L (k + 1) hk, K.pm.symm_apply_apply]
      rw [hrev_len] at hk
      have h1 := hL.mid_adj (L.length - 1 - (k + 1)) (by omega)
      have heq : L.length - 1 - (k + 1) + 1 = L.length - 1 - k := by omega
      change H.adj _ _; simpa [heq] using h1
    · intro hpos; rw [hrev_get L ((revMap L).length - 1) (by omega)]
      have h1 : L[L.length - 1 - ((revMap L).length - 1)]'(by rw [hrev_len] at hpos ⊢; omega) = L[0]'(by rw [hrev_len] at hpos; exact hpos) := by
        congr 1; rw [hrev_len]; omega
      rw [h1]; exact hL.head_adj (by rw [hrev_len] at hpos; exact hpos)
  exact
    { pm := K.pm.symm
      hpm := fun w ↦ by simpa [BipGraph.dual] using K.hpm (K.pm.symm w)
      hxy := fun h ↦ K.hxy ((congrArg K.pm h.symm).trans (K.pm.apply_symm_apply y))
      P0 := revMap K.P0, P1 := revMap K.P1, P2 := revMap K.P2, P3 := revMap K.P3
      hP0 := by
        have := hrev_alt (K.pm.symm y) (K.pm x) K.P0 K.hP0
        simpa [Equiv.symm_symm] using this
      hP1 := hrev_alt x y K.P1 K.hP1
      hP2 := hrev_alt x y K.P2 K.hP2
      hP3 := hrev_alt x y K.P3 K.hP3
      hP1_ne := by simp [revMap, K.hP1_ne]
      hP2_ne := by simp [revMap, K.hP2_ne]
      hP3_ne := by simp [revMap, K.hP3_ne]
      hP0_av := fun w hw ↦ by
        have h := K.hP0_av (K.pm.symm w) ((hrev_mem K.P0 w).mp hw)
        exact ⟨fun heq ↦ h.2 (congrArg K.pm.symm heq), fun heq ↦ h.1 (by simpa [Equiv.symm_symm] using congrArg K.pm.symm heq)⟩
      hP1_av := fun w hw ↦ by
        have h := K.hP1_av (K.pm.symm w) ((hrev_mem K.P1 w).mp hw)
        exact ⟨fun heq ↦ h.2 (congrArg K.pm.symm heq), fun heq ↦ h.1 (by simpa [Equiv.symm_symm] using congrArg K.pm.symm heq)⟩
      hP2_av := fun w hw ↦ by
        have h := K.hP2_av (K.pm.symm w) ((hrev_mem K.P2 w).mp hw)
        exact ⟨fun heq ↦ h.2 (congrArg K.pm.symm heq), fun heq ↦ h.1 (by simpa [Equiv.symm_symm] using congrArg K.pm.symm heq)⟩
      hP3_av := fun w hw ↦ by
        have h := K.hP3_av (K.pm.symm w) ((hrev_mem K.P3 w).mp hw)
        exact ⟨fun heq ↦ h.2 (congrArg K.pm.symm heq), fun heq ↦ h.1 (by simpa [Equiv.symm_symm] using congrArg K.pm.symm heq)⟩
      h01 := fun w h0 h1 ↦ K.h01 _ ((hrev_mem K.P0 w).mp h0) ((hrev_mem K.P1 w).mp h1)
      h02 := fun w h0 h2 ↦ K.h02 _ ((hrev_mem K.P0 w).mp h0) ((hrev_mem K.P2 w).mp h2)
      h03 := fun w h0 h3 ↦ K.h03 _ ((hrev_mem K.P0 w).mp h0) ((hrev_mem K.P3 w).mp h3)
      h12 := fun w h1 h2 ↦ K.h12 _ ((hrev_mem K.P1 w).mp h1) ((hrev_mem K.P2 w).mp h2)
      h13 := fun w h1 h3 ↦ K.h13 _ ((hrev_mem K.P1 w).mp h1) ((hrev_mem K.P3 w).mp h3)
      h23 := fun w h2 h3 ↦ K.h23 _ ((hrev_mem K.P2 w).mp h2) ((hrev_mem K.P3 w).mp h3) }

lemma WellFittedFourFan.dual_firstW {H : BipGraph U W} {x : U} {y : W}
    (K : WellFittedFourFan H x y) (i : Fin 4) :
    K.dual.firstW i = K.lastU i := by
  fin_cases i
  · rfl
  · simp [dual, firstW, lastU, List.head_reverse]
  · simp [dual, firstW, lastU, List.head_reverse]
  · simp [dual, firstW, lastU, List.head_reverse]

lemma WellFittedFourFan.dual_lastU {H : BipGraph U W} {x : U} {y : W}
    (K : WellFittedFourFan H x y) (i : Fin 4) :
    K.dual.lastU i = K.firstW i := by
  fin_cases i
  · rfl
  · simp [dual, firstW, lastU, List.getLast_reverse]
  · simp [dual, firstW, lastU, List.getLast_reverse]
  · simp [dual, firstW, lastU, List.getLast_reverse]

/-- Splice a `DirPath` `D` (from `u'` with `H.adj x (K.pm u')` to `t ∈ K.P2`, internally disjoint
from `K`) into `K.P2`, replacing `K.firstW 2` with `K.pm u'` while keeping `P0, P1, P3`
and all 4 `lastU` unchanged! (Also handles `D.verts = [u']` when `u' ∈ K.P2` directly.) -/
lemma fourFan_splice_P2 {H : BipGraph U W} {x : U} {y : W}
    (K : WellFittedFourFan H x y)
    (D : List U) (hD_ne : D ≠ []) (hD_nd : D.Nodup)
    (hD_hd : H.adj x (K.pm (D.head hD_ne)))
    (hD_step : ∀ i (hi : i + 1 < D.length), H.adj D[i] (K.pm D[i + 1]))
    (hD_last : D.getLast hD_ne ∈ K.P2)
    (hD_int : ∀ u ∈ D.dropLast, u ≠ x ∧ u ≠ K.pm.symm y ∧ u ∉ K.P0 ∧ u ∉ K.P1 ∧ u ∉ K.P2 ∧ u ∉ K.P3) :
    ∃ K' : WellFittedFourFan H x y,
      K'.firstW 0 = K.firstW 0 ∧ K'.firstW 1 = K.firstW 1 ∧
      K'.firstW 2 = K.pm (D.head hD_ne) ∧ K'.firstW 3 = K.firstW 3 ∧
      (∀ i, K'.lastU i = K.lastU i) := by
  obtain ⟨r, hr, hreq⟩ := List.mem_iff_getElem.mp hD_last
  let P2' := D.dropLast ++ K.P2.drop r
  have hP2'_ne : P2' ≠ [] := by
    intro h; have := List.append_eq_nil_iff.mp h
    have hdrop : (K.P2.drop r).length = K.P2.length - r := List.length_drop
    rw [this.2] at hdrop; simp at hdrop; omega
  have hP2'_nd : P2'.Nodup := by
    rw [List.nodup_append]
    refine ⟨hD_nd.sublist (List.dropLast_sublist _), K.hP2.nodup.sublist (List.drop_sublist _ _), ?_⟩
    intro u hu1 v hv2 huv; subst huv
    exact (hD_int u hu1).2.2.2.2.1 (List.drop_subset _ _ hv2)
  have hP2'_len : P2'.length = (D.length - 1) + (K.P2.length - r) := by
    simp [P2', List.length_dropLast, List.length_drop]
  have hP2'_get : ∀ i (hi : i < P2'.length),
      P2'[i] = if h : i < D.length - 1 then D[i]'(by omega) else K.P2[r + (i - (D.length - 1))]'(by omega) := by
    intro i hi; simp only [P2']
    split_ifs with h
    · rw [List.getElem_append_left (by rw [List.length_dropLast]; exact h), List.getElem_dropLast]
    · rw [List.getElem_append_right (by rw [List.length_dropLast]; omega)]
      simp only [List.length_dropLast, List.getElem_drop]
  have hP2'_hd : P2'.head hP2'_ne = D.head hD_ne := by
    rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero, hP2'_get 0 (by omega)]
    split_ifs with h
    · rfl
    · have hD1 : D.length = 1 := by have := List.length_pos_of_ne_nil hD_ne; omega
      have h0 : D[0]'(by omega) = D.getLast hD_ne := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      simp only [Nat.zero_sub, Nat.add_zero, hreq, ← h0]
  have hP2'_lt : P2'.getLast hP2'_ne = K.P2.getLast K.hP2_ne := by
    rw [List.getLast_eq_getElem, List.getLast_eq_getElem, hP2'_get (P2'.length - 1) (by omega)]
    have hge : ¬ (P2'.length - 1 < D.length - 1) := by omega
    simp only [hge, ↓reduceDIte]; congr 1; omega
  have hP2'_chain : AltChain H K.pm x y P2' := by
    refine ⟨hP2'_nd, fun h ↦ absurd (List.eq_nil_of_length_eq_zero h) hP2'_ne, ?_, ?_, ?_⟩
    · intro hpos; rw [← List.head_eq_getElem_zero hP2'_ne, hP2'_hd]; exact hD_hd
    · intro k hk
      rw [hP2'_get k (by omega), hP2'_get (k + 1) hk]
      split_ifs with h1 h2
      · exact hD_step k (by omega)
      · have hk_eq : k = D.length - 2 := by omega
        have hstep := hD_step k (by omega)
        have hlast_eq : D[k + 1]'(by omega) = K.P2[r]'hr := by
          rw [hreq, List.getLast_eq_getElem]; congr 1; omega
        have h2' : r + (k + 1 - (D.length - 1)) = r := by omega
        simpa [h2', ← hlast_eq] using hstep
      · omega
      · have := K.hP2.mid_adj (r + (k - (D.length - 1))) (by omega)
        have heq : r + (k - (D.length - 1)) + 1 = r + (k + 1 - (D.length - 1)) := by omega
        simpa [heq] using this
    · intro hpos; rw [← List.getLast_eq_getElem hP2'_ne, hP2'_lt, List.getLast_eq_getElem K.hP2_ne]
      exact K.hP2.last_adj (List.length_pos_of_ne_nil K.hP2_ne)
  have hP2'_mem : ∀ u ∈ P2', u ∈ D.dropLast ∨ u ∈ K.P2 := fun u hu ↦
    (List.mem_append.mp hu).imp id (fun h ↦ List.drop_subset _ _ h)
  let K' : WellFittedFourFan H x y :=
    { pm := K.pm, hpm := K.hpm, hxy := K.hxy
      P0 := K.P0, P1 := K.P1, P2 := P2', P3 := K.P3
      hP0 := K.hP0, hP1 := K.hP1, hP2 := hP2'_chain, hP3 := K.hP3
      hP1_ne := K.hP1_ne, hP2_ne := hP2'_ne, hP3_ne := K.hP3_ne
      hP0_av := K.hP0_av, hP1_av := K.hP1_av
      hP2_av := fun u hu ↦ (hP2'_mem u hu).elim (fun h ↦ ⟨(hD_int u h).1, (hD_int u h).2.1⟩) (K.hP2_av u)
      hP3_av := K.hP3_av
      h01 := K.h01
      h02 := fun u h0 h2 ↦ (hP2'_mem u h2).elim (fun h ↦ (hD_int u h).2.2.1 h0) (K.h02 u h0)
      h03 := K.h03
      h12 := fun u h1 h2 ↦ (hP2'_mem u h2).elim (fun h ↦ (hD_int u h).2.2.2.1 h1) (K.h12 u h1)
      h13 := K.h13
      h23 := fun u h2 h3 ↦ (hP2'_mem u h2).elim (fun h ↦ (hD_int u h).2.2.2.2.2 h3) (fun h ↦ K.h23 u h h3) }
  refine ⟨K', rfl, rfl, ?_, rfl, ?_⟩
  · change K.pm (P2'.head hP2'_ne) = _; rw [hP2'_hd]
  · intro i; fin_cases i
    · rfl
    · rfl
    · exact hP2'_lt
    · rfl

/-- Splice a `DirPath` `D` (from `u'` with `H.adj x (K.pm u')` to `t ∈ K.P0 ∪ {x}`,
internally disjoint from `K`) into `K.P0`, replacing `K.firstW 0` with `K.pm u'` while keeping
`K.firstW 1, 2, 3` and ALL 4 `lastU` unchanged! Works for both `D.length = 1` (`u' ∈ K.P0`)
and `D.length ≥ 2` (`t ∈ K.P0 ∪ {x}`). -/
lemma fourFan_splice_P0 {H : BipGraph U W} {x : U} {y : W}
    (K : WellFittedFourFan H x y)
    (D : List U) (hD_ne : D ≠ []) (hD_nd : D.Nodup)
    (hD_hd : H.adj x (K.pm (D.head hD_ne)))
    (hD_step : ∀ i (hi : i + 1 < D.length), H.adj D[i] (K.pm D[i + 1]))
    (hD_last : D.getLast hD_ne = x ∨ D.getLast hD_ne ∈ K.P0)
    (hD_ne_x : D.head hD_ne ≠ x)
    (hD_int : ∀ u ∈ D.dropLast, u ≠ x ∧ u ≠ K.pm.symm y ∧ u ∉ K.P0 ∧ u ∉ K.P1 ∧ u ∉ K.P2 ∧ u ∉ K.P3) :
    ∃ K' : WellFittedFourFan H x y,
      K'.firstW 0 = K.pm (D.head hD_ne) ∧ K'.firstW 1 = K.firstW 1 ∧
      K'.firstW 2 = K.firstW 2 ∧ K'.firstW 3 = K.firstW 3 ∧
      (∀ i, K'.lastU i = K.lastU i) := by
  have hex_r : ∃ r ≤ K.P0.length,
      (r = K.P0.length → D.getLast hD_ne = x) ∧
      (∀ hr : r < K.P0.length, D.getLast hD_ne = K.P0[r]'hr) := by
    rcases hD_last with hx | hmem
    · exact ⟨K.P0.length, le_refl _, fun _ ↦ hx, fun hr ↦ absurd hr (lt_irrefl _)⟩
    · obtain ⟨r, hr, hreq⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨r, le_of_lt hr, fun h ↦ absurd h (ne_of_lt hr), fun _ ↦ hreq.symm⟩
  rcases hex_r with ⟨r, hr_le, hr_eq, hr_lt⟩
  have hD_pos : 0 < D.length := List.length_pos_of_ne_nil hD_ne
  let C : List U := x :: (D.dropLast ++ K.P0.drop r)
  have hC_ne : C ≠ [] := List.cons_ne_nil _ _
  have hC_len : C.length = 1 + (D.length - 1) + (K.P0.length - r) := by
    simp [C, List.length_dropLast, List.length_drop]; omega
  have hC_ge2 : 2 ≤ C.length := by
    by_cases hD1 : D.length = 1
    · have hhl : D.head hD_ne = D.getLast hD_ne := by
        rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]; congr 1; omega
      have hne_r : r ≠ K.P0.length := fun h ↦ hD_ne_x (hhl.trans (hr_eq h))
      omega
    · have := List.length_pos_of_ne_nil hD_ne; omega
  have hC_nd : C.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro hmem; rcases List.mem_append.mp hmem with h1 | h2
      · exact (hD_int x h1).1 rfl
      · exact (K.hP0_av x (List.drop_subset _ _ h2)).1 rfl
    · rw [List.nodup_append]
      refine ⟨hD_nd.sublist (List.dropLast_sublist _), K.hP0.nodup.sublist (List.drop_sublist _ _), ?_⟩
      intro u hu1 v hv2 huv; subst huv
      exact (hD_int u hu1).2.2.1 (List.drop_subset _ _ hv2)
  have hC_get : ∀ i (hi : i < C.length),
      C[i] = if h0 : i = 0 then x
             else if h1 : i < D.length then D[i - 1]'(by omega)
             else K.P0[r + (i - D.length)]'(by omega) := by
    intro i hi; simp only [C]
    cases i with
    | zero => simp
    | succ k =>
      simp only [List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
      by_cases h1 : k + 1 < D.length
      · simp only [h1, ↓reduceDIte]; rw [List.getElem_append_left (by rw [List.length_dropLast]; omega), List.getElem_dropLast]
      · simp only [h1, ↓reduceDIte]; rw [List.getElem_append_right (by rw [List.length_dropLast]; omega)]
        simp only [List.length_dropLast, List.getElem_drop]
        congr 1; omega
  let σ : Equiv.Perm U := cycPermList C hC_nd hC_ne
  let pm' : U ≃ W := σ.trans K.pm
  have hσ_get : ∀ i (hi : i < C.length),
      σ (C[i]'hi) = C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) :=
    fun i hi ↦ cycPermList_getElem C hC_nd hC_ne i hi
  have hC_1 : C[1]'(by omega) = D.head hD_ne := by
    rw [hC_get 1 (by omega)]
    by_cases hD1 : 1 < D.length
    · simp only [Nat.one_ne_zero, ↓reduceDIte, hD1, Nat.sub_self, List.head_eq_getElem_zero]
    · have hD_eq1 : D.length = 1 := by omega
      have hhl : D.head hD_ne = D.getLast hD_ne := by
        rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]; congr 1; omega
      have hne_r : r < K.P0.length := by
        by_contra hge; exact hD_ne_x (hhl.trans (hr_eq (by omega)))
      simp only [Nat.one_ne_zero, ↓reduceDIte, hD1]
      have h1 : K.P0[r + (1 - D.length)]'(by omega) = K.P0[r]'hne_r := by congr 1; omega
      rw [h1, hhl, hr_lt hne_r]
  have hpm'_adj : ∀ u, H.adj u (pm' u) := by
    intro u
    by_cases hu : u ∈ C
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
      change H.adj C[i] (K.pm (σ C[i]))
      rw [hσ_get i hi]
      by_cases hi0 : i = 0
      · subst hi0
        have h0 : C[0]'hi = x := by simp [C]
        have hm : (0 + 1) % C.length = 1 := Nat.mod_eq_of_lt (by omega)
        rw [h0]; simp only [hm, hC_1]; exact hD_hd
      · by_cases hi1 : i + 1 < D.length
        · have h1 : C[i]'hi = D[i - 1]'(by omega) := by
            rw [hC_get i hi]; simp only [hi0, ↓reduceDIte, show i < D.length by omega]
          have hm : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt (by omega)
          have h2 : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = D[i]'(by omega) := by
            rw [hC_get]; simp only [hm, Nat.succ_ne_zero, ↓reduceDIte, hi1, Nat.add_sub_cancel]
          rw [h1, h2]
          have := hD_step (i - 1) (by omega)
          have heq : i - 1 + 1 = i := by omega
          simpa [heq] using this
        · by_cases hi1e : i + 1 = D.length
          · have h1 : C[i]'hi = D[D.length - 2]'(by omega) := by
              rw [hC_get i hi]; simp only [hi0, ↓reduceDIte, show i < D.length by omega]; congr 1; omega
            rw [h1]
            have hstep := hD_step (D.length - 2) (by omega)
            have hlast : D[D.length - 2 + 1]'(by omega) = D.getLast hD_ne := by
              rw [List.getLast_eq_getElem]; congr 1; omega
            rw [hlast] at hstep
            by_cases hr_full : r = K.P0.length
            · have hm : (i + 1) % C.length = 0 := by
                have : i + 1 = C.length := by omega
                rw [this, Nat.mod_self]
              have h2 : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = x := by
                rw [hC_get]; simp only [hm, ↓reduceDIte]
              rw [h2]; rwa [hr_eq hr_full] at hstep
            · have hm : (i + 1) % C.length = D.length := by
                rw [hi1e, Nat.mod_eq_of_lt (by omega)]
              have h2 : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = K.P0[r]'(by omega) := by
                rw [hC_get]; simp only [hm, show D.length ≠ 0 by omega, ↓reduceDIte, lt_irrefl, Nat.sub_self, Nat.add_zero]
              rw [h2, ← hr_lt (by omega)]; exact hstep
          · -- i ≥ D.length, so C[i] = K.P0[r + (i - D.length)]
            have h1 : C[i]'hi = K.P0[r + (i - D.length)]'(by omega) := by
              rw [hC_get i hi]; simp only [hi0, ↓reduceDIte, show ¬ (i < D.length) by omega]
            rw [h1]
            by_cases hil : i + 1 < C.length
            · have hm : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt hil
              have h2 : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = K.P0[r + (i + 1 - D.length)]'(by omega) := by
                rw [hC_get]; simp only [hm, Nat.succ_ne_zero, ↓reduceDIte, show ¬ (i + 1 < D.length) by omega]
              rw [h2]
              have := K.hP0.mid_adj (r + (i - D.length)) (by omega)
              have heq : r + (i - D.length) + 1 = r + (i + 1 - D.length) := by omega
              simpa [heq] using this
            · have hm : (i + 1) % C.length = 0 := by
                have : i + 1 = C.length := by omega
                rw [this, Nat.mod_self]
              have h2 : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = x := by
                rw [hC_get]; simp only [hm, ↓reduceDIte]
              rw [h2]
              have := K.hP0.last_adj (by omega)
              have heq : r + (i - D.length) = K.P0.length - 1 := by omega
              simpa [heq] using this
    · change H.adj u (K.pm (σ u)); rw [cycPermList_notMem C hC_nd hC_ne u hu]; exact K.hpm u
  have hnotC : ∀ u, u ≠ x → u ∉ D.dropLast → u ∉ K.P0.drop r → u ∉ C := by
    intro u hx hd hp hmem
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact hx rfl
    · rcases List.mem_append.mp hmem' with h1 | h2
      · exact hd h1
      · exact hp h2
  have hpm'_notC : ∀ u, u ∉ C → pm' u = K.pm u := fun u hu ↦ by
    change K.pm (σ u) = K.pm u; rw [cycPermList_notMem C hC_nd hC_ne u hu]
  have hpm'_x : pm' x = K.pm (D.head hD_ne) := by
    have h0 : C[0]'(by omega) = x := by simp [C]
    change K.pm (σ x) = _
    have hstep := hσ_get 0 (by omega); rw [h0] at hstep; rw [hstep]
    have hm : (0 + 1) % C.length = 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hm, hC_1]
  have hpy_notC : K.pm.symm y ∉ C := by
    apply hnotC
    · exact fun h ↦ K.hxy ((congrArg K.pm h.symm).trans (K.pm.apply_symm_apply y))
    · exact fun h ↦ (hD_int _ h).2.1 rfl
    · exact fun h ↦ (K.hP0_av _ (List.drop_subset _ _ h)).2 rfl
  have hpm'_symm_y : pm'.symm y = K.pm.symm y := by
    apply pm'.injective; rw [pm'.apply_symm_apply, hpm'_notC _ hpy_notC, K.pm.apply_symm_apply]
  have hxy' : pm' x ≠ y := by
    rw [hpm'_x]; intro h
    have h1 : D.head hD_ne = K.pm.symm y := K.pm.injective (by rwa [K.pm.apply_symm_apply])
    by_cases hD1 : D.length = 1
    · have hhl : D.head hD_ne = D.getLast hD_ne := by
        rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]; congr 1; omega
      rcases hD_last with hx | hmem
      · exact hD_ne_x (hhl.trans hx)
      · exact (K.hP0_av _ hmem).2 (hhl.symm.trans h1)
    · have hhd_dl : D.head hD_ne ∈ D.dropLast := by
        rw [List.mem_iff_getElem]
        exact ⟨0, by rw [List.length_dropLast]; omega, by rw [List.getElem_dropLast, ← List.head_eq_getElem_zero hD_ne]⟩
      exact (hD_int _ hhd_dl).2.1 h1
  -- New P0' := K.P0.take r ++ D.dropLast.reverse!
  let P0' : List U := K.P0.take r ++ D.dropLast.reverse
  have hP0'_len : P0'.length = r + (D.length - 1) := by
    simp [P0', List.length_take_of_le hr_le, List.length_dropLast]
  have hP0'_get : ∀ k (hk : k < P0'.length),
      P0'[k] = if h : k < r then K.P0[k]'(by omega) else D[D.length - 2 - (k - r)]'(by omega) := by
    intro k hk; simp only [P0']
    split_ifs with h
    · rw [List.getElem_append_left (by rw [List.length_take_of_le hr_le]; exact h), List.getElem_take]
    · rw [List.getElem_append_right (by rw [List.length_take_of_le hr_le]; omega)]
      simp only [List.length_take_of_le hr_le, List.getElem_reverse, List.getElem_dropLast, List.length_dropLast]
      congr 1
  have htake_notC : ∀ j (hj : j < r), K.P0[j]'(by omega) ∉ C := by
    intro j hj
    apply hnotC
    · exact (K.hP0_av _ (List.getElem_mem _)).1
    · exact fun h ↦ (hD_int _ h).2.2.1 (List.getElem_mem _)
    · intro hmem; rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hkeq⟩
      rw [List.length_drop] at hk; rw [List.getElem_drop] at hkeq
      have := (List.nodup_iff_injective_getElem.mp K.hP0.nodup) (a₁ := ⟨r + k, by omega⟩) (a₂ := ⟨j, by omega⟩)
        (by dsimp; exact hkeq)
      have hval := congrArg Fin.val this; dsimp at hval; omega
  have hpm'_D : ∀ j (hj : j + 1 < D.length),
      pm' (D[j]'(by omega)) = if h : j + 1 < D.length - 1 then K.pm (D[j + 1]'(by omega))
                             else K.pm (D.getLast hD_ne) := by
    intro j hj
    have hC_j : C[j + 1]'(by omega) = D[j]'(by omega) := by
      rw [hC_get (j + 1) (by omega)]
      simp only [Nat.succ_ne_zero, ↓reduceDIte, hj, Nat.add_sub_cancel]
    change K.pm (σ (D[j]'(by omega))) = _
    have hstep := hσ_get (j + 1) (by omega); rw [hC_j] at hstep; rw [hstep]
    split_ifs with h
    · have hm : (j + 1 + 1) % C.length = j + 2 := Nat.mod_eq_of_lt (by omega)
      have h2 : C[(j + 1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = D[j + 1]'(by omega) := by
        rw [hC_get]; simp only [hm, Nat.succ_ne_zero, ↓reduceDIte, show j + 2 < D.length by omega]; congr 1
      rw [h2]
    · have hj_eq : j + 2 = D.length := by omega
      by_cases hr_full : r = K.P0.length
      · have hm : (j + 1 + 1) % C.length = 0 := by
          have : j + 1 + 1 = C.length := by omega
          rw [this, Nat.mod_self]
        have h2 : C[(j + 1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = x := by
          rw [hC_get]; simp only [hm, ↓reduceDIte]
        rw [h2, hr_eq hr_full]
      · have hm : (j + 1 + 1) % C.length = D.length := by
          rw [show j + 1 + 1 = D.length by omega, Nat.mod_eq_of_lt (by omega)]
        have h2 : C[(j + 1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = K.P0[r]'(by omega) := by
          rw [hC_get]; simp only [hm, show D.length ≠ 0 by omega, ↓reduceDIte, lt_irrefl, Nat.sub_self, Nat.add_zero]
        rw [h2, hr_lt (by omega)]
  have hP0'_chain : AltChain H pm' (pm'.symm y) (pm' x) P0' := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨K.hP0.nodup.sublist (List.take_sublist _ _),
              List.nodup_reverse.mpr (hD_nd.sublist (List.dropLast_sublist _)), ?_⟩
      intro u hu1 v hv2 huv; subst huv
      exact (hD_int u (List.mem_reverse.mp hv2)).2.2.1 (List.take_subset _ _ hu1)
    · intro hlen; rw [hP0'_len] at hlen
      have hr0 : r = 0 := by omega
      have hD1 : D.length = 1 := by have := List.length_pos_of_ne_nil hD_ne; omega
      have hhl : D.head hD_ne = D.getLast hD_ne := by
        rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]; congr 1; omega
      rw [hpm'_symm_y, hpm'_x, hhl]
      by_cases hP0e : K.P0.length = 0
      · rw [hr_eq (by omega)]; exact K.hP0.empty_adj hP0e
      · rw [hr_lt (by omega)]; simp only [hr0]; exact K.hP0.head_adj (by omega)
    · intro hpos
      rw [hpm'_symm_y, hP0'_get 0 hpos]
      split_ifs with h0
      · rw [hpm'_notC _ (htake_notC 0 h0)]; exact K.hP0.head_adj (by omega)
      · have hr0 : r = 0 := by omega
        have hD2 : 2 ≤ D.length := by omega
        have h1 : D[D.length - 2 - (0 - r)]'(by omega) = D[D.length - 2]'(by omega) := by congr 1; omega
        rw [h1, hpm'_D (D.length - 2) (by omega)]
        simp only [show ¬ (D.length - 2 + 1 < D.length - 1) by omega, ↓reduceDIte]
        by_cases hP0e : K.P0.length = 0
        · rw [hr_eq (by omega)]; exact K.hP0.empty_adj hP0e
        · rw [hr_lt (by omega)]; simp only [hr0]; exact K.hP0.head_adj (by omega)
    · intro k hk
      rw [hP0'_get k (by omega), hP0'_get (k + 1) hk]
      split_ifs with h1 h2
      · rw [hpm'_notC _ (htake_notC (k + 1) h2)]; exact K.hP0.mid_adj k (by omega)
      · have hk_eq : k + 1 = r := by omega
        have hD2 : 2 ≤ D.length := by omega
        have h2' : D[D.length - 2 - (k + 1 - r)]'(by omega) = D[D.length - 2]'(by omega) := by congr 1; omega
        rw [h2', hpm'_D (D.length - 2) (by omega)]
        simp only [show ¬ (D.length - 2 + 1 < D.length - 1) by omega, ↓reduceDIte]
        by_cases hr_full : r = K.P0.length
        · rw [hr_eq hr_full]
          have := K.hP0.last_adj (by omega)
          have heq : k = K.P0.length - 1 := by omega
          simpa [heq] using this
        · rw [hr_lt (by omega)]
          have := K.hP0.mid_adj k (by omega)
          simpa [hk_eq] using this
      · omega
      · rw [hpm'_D (D.length - 2 - (k + 1 - r)) (by omega)]
        have hlt : D.length - 2 - (k + 1 - r) + 1 < D.length - 1 := by omega
        simp only [hlt, ↓reduceDIte]
        have heq : D.length - 2 - (k + 1 - r) + 1 = D.length - 2 - (k - r) := by omega
        simpa [heq] using K.hpm (D[D.length - 2 - (k - r)]'(by omega))
    · intro hpos
      rw [hP0'_get (P0'.length - 1) (by omega), hpm'_x]
      split_ifs with h1
      · have hD1 : D.length = 1 := by have := List.length_pos_of_ne_nil hD_ne; omega
        have hhl : D.head hD_ne = D.getLast hD_ne := by
          rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]; congr 1; omega
        have hk_eq : P0'.length - 1 = r - 1 := by omega
        rw [hhl]
        by_cases hr_full : r = K.P0.length
        · rw [hr_eq hr_full]
          have := K.hP0.last_adj (by omega)
          have heq : P0'.length - 1 = K.P0.length - 1 := by omega
          simpa [heq] using this
        · rw [hr_lt (by omega)]
          have := K.hP0.mid_adj (r - 1) (by omega)
          have heq : r - 1 + 1 = r := by omega
          simpa [hk_eq, heq] using this
      · have heq : D.length - 2 - (P0'.length - 1 - r) = 0 := by omega
        simp only [heq, ← List.head_eq_getElem_zero hD_ne]; exact K.hpm _
  have hP1_notC : ∀ u ∈ K.P1, u ∉ C := fun u hu ↦
    hnotC u (K.hP1_av u hu).1 (fun h ↦ (hD_int u h).2.2.2.1 hu) (fun h ↦ K.h01 u (List.drop_subset _ _ h) hu)
  have hP2_notC : ∀ u ∈ K.P2, u ∉ C := fun u hu ↦
    hnotC u (K.hP2_av u hu).1 (fun h ↦ (hD_int u h).2.2.2.2.1 hu) (fun h ↦ K.h02 u (List.drop_subset _ _ h) hu)
  have hP3_notC : ∀ u ∈ K.P3, u ∉ C := fun u hu ↦
    hnotC u (K.hP3_av u hu).1 (fun h ↦ (hD_int u h).2.2.2.2.2 hu) (fun h ↦ K.h03 u (List.drop_subset _ _ h) hu)
  have hP0'_mem : ∀ u ∈ P0', u ∈ K.P0 ∨ u ∈ D.dropLast := fun u hu ↦
    (List.mem_append.mp hu).imp (fun h ↦ List.take_subset _ _ h) (fun h ↦ List.mem_reverse.mp h)
  let K' : WellFittedFourFan H x y :=
    { pm := pm', hpm := hpm'_adj, hxy := hxy'
      P0 := P0', P1 := K.P1, P2 := K.P2, P3 := K.P3
      hP0 := hP0'_chain
      hP1 := ⟨K.hP1.nodup, K.hP1.empty_adj,
        fun h ↦ by rw [hpm'_notC _ (hP1_notC _ (List.getElem_mem h))]; exact K.hP1.head_adj h,
        fun k hk ↦ by rw [hpm'_notC _ (hP1_notC _ (List.getElem_mem hk))]; exact K.hP1.mid_adj k hk,
        K.hP1.last_adj⟩
      hP2 := ⟨K.hP2.nodup, K.hP2.empty_adj,
        fun h ↦ by rw [hpm'_notC _ (hP2_notC _ (List.getElem_mem h))]; exact K.hP2.head_adj h,
        fun k hk ↦ by rw [hpm'_notC _ (hP2_notC _ (List.getElem_mem hk))]; exact K.hP2.mid_adj k hk,
        K.hP2.last_adj⟩
      hP3 := ⟨K.hP3.nodup, K.hP3.empty_adj,
        fun h ↦ by rw [hpm'_notC _ (hP3_notC _ (List.getElem_mem h))]; exact K.hP3.head_adj h,
        fun k hk ↦ by rw [hpm'_notC _ (hP3_notC _ (List.getElem_mem hk))]; exact K.hP3.mid_adj k hk,
        K.hP3.last_adj⟩
      hP1_ne := K.hP1_ne, hP2_ne := K.hP2_ne, hP3_ne := K.hP3_ne
      hP0_av := fun u hu ↦ by
        rw [hpm'_symm_y]
        exact (hP0'_mem u hu).elim (K.hP0_av u) (fun h ↦ ⟨(hD_int u h).1, (hD_int u h).2.1⟩)
      hP1_av := fun u hu ↦ by rw [hpm'_symm_y]; exact K.hP1_av u hu
      hP2_av := fun u hu ↦ by rw [hpm'_symm_y]; exact K.hP2_av u hu
      hP3_av := fun u hu ↦ by rw [hpm'_symm_y]; exact K.hP3_av u hu
      h01 := fun u h0 h1 ↦ (hP0'_mem u h0).elim (fun h ↦ K.h01 u h h1) (fun h ↦ (hD_int u h).2.2.2.1 h1)
      h02 := fun u h0 h2 ↦ (hP0'_mem u h0).elim (fun h ↦ K.h02 u h h2) (fun h ↦ (hD_int u h).2.2.2.2.1 h2)
      h03 := fun u h0 h3 ↦ (hP0'_mem u h0).elim (fun h ↦ K.h03 u h h3) (fun h ↦ (hD_int u h).2.2.2.2.2 h3)
      h12 := K.h12, h13 := K.h13, h23 := K.h23 }
  refine ⟨K', hpm'_x, ?_, ?_, ?_, ?_⟩
  · change pm' (K.P1.head K.hP1_ne) = _; exact hpm'_notC _ (hP1_notC _ (List.head_mem K.hP1_ne))
  · change pm' (K.P2.head K.hP2_ne) = _; exact hpm'_notC _ (hP2_notC _ (List.head_mem K.hP2_ne))
  · change pm' (K.P3.head K.hP3_ne) = _; exact hpm'_notC _ (hP3_notC _ (List.head_mem K.hP3_ne))
  · intro i; fin_cases i
    · exact hpm'_symm_y
    · rfl
    · rfl
    · rfl

end Case5Lemma49

end MathLean.Erdos151.D5.BicBoth

-- === Merged from hbicBoth_caseB_case5_part5.lean ===
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000

namespace MathLean.Erdos151.D5.BicBoth

open MathLean.Erdos151.C1 MathLean.Erdos151.C3 MathLean.Erdos151.C4
open MathLean.Erdos151.D1 MathLean.Erdos151.D2 MathLean.Erdos151.D3 MathLean.Erdos151.D4
open MathLean.Erdos151.D5 MathLean.Erdos151.D5.SphereMap MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.CaseB2 MathLean.Erdos151.D5.BicW MathLean.Erdos151.D5.BicWCaseB

section Case5Lemma49Proof

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- Swap `P2` and `P3` in a `WellFittedFourFan`. -/
def WellFittedFourFan.swap23 {H : BipGraph U W} {x : U} {y : W}
    (K : WellFittedFourFan H x y) : WellFittedFourFan H x y where
  pm := K.pm; hpm := K.hpm; hxy := K.hxy
  P0 := K.P0; P1 := K.P1; P2 := K.P3; P3 := K.P2
  hP0 := K.hP0; hP1 := K.hP1; hP2 := K.hP3; hP3 := K.hP2
  hP1_ne := K.hP1_ne; hP2_ne := K.hP3_ne; hP3_ne := K.hP2_ne
  hP0_av := K.hP0_av; hP1_av := K.hP1_av; hP2_av := K.hP3_av; hP3_av := K.hP2_av
  h01 := K.h01; h02 := K.h03; h03 := K.h02
  h12 := K.h13; h13 := K.h12; h23 := fun u h3 h2 ↦ K.h23 u h2 h3

/-- Add any new `x`-neighbor `w'` to a `WellFittedFourFan`, replacing exactly one `firstW j`
and preserving ALL 4 `lastU`! -/
lemma fourFan_add_x_from_zero {H : BipGraph U W} (hbr : H.IsBrace)
    {x : U} {y : W} (hnotadj : ¬ H.adj x y)
    (K : WellFittedFourFan H x y) (w' : W) (hw' : H.adj x w')
    (hnew : ∀ i : Fin 4, K.firstW i ≠ w') :
    ∃ (K' : WellFittedFourFan H x y) (j : Fin 4),
      K'.firstW j = w' ∧ (∀ i ≠ j, K'.firstW i = K.firstW i) ∧ (∀ i, K'.lastU i = K.lastU i) := by
  classical
  let u' := K.pm.symm w'
  have hu'_adj : H.adj x (K.pm u') := by rwa [K.pm.apply_symm_apply]
  have hu'_ne_x : u' ≠ x := fun h ↦ hnew 0 ((congrArg K.pm h.symm).trans (K.pm.apply_symm_apply w'))
  have hu'_ne_py : u' ≠ K.pm.symm y := fun h ↦ hnotadj (by
    have : w' = y := (K.pm.apply_symm_apply w').symm.trans ((congrArg K.pm h).trans (K.pm.apply_symm_apply y))
    rwa [← this])
  -- Helper to dispatch any valid D from u' to {x} ∪ P0 ∪ P1 ∪ P2 ∪ P3
  have hdisp : ∀ (D : List U) (hD_ne : D ≠ []), D.Nodup → D.head hD_ne = u' →
      (∀ i (hi : i + 1 < D.length), H.adj D[i] (K.pm D[i + 1])) →
      (D.getLast hD_ne = x ∨ D.getLast hD_ne ∈ K.P0 ∨ D.getLast hD_ne ∈ K.P1 ∨ D.getLast hD_ne ∈ K.P2 ∨ D.getLast hD_ne ∈ K.P3) →
      (∀ u ∈ D.dropLast, u ≠ x ∧ u ≠ K.pm.symm y ∧ u ∉ K.P0 ∧ u ∉ K.P1 ∧ u ∉ K.P2 ∧ u ∉ K.P3) →
      ∃ (K' : WellFittedFourFan H x y) (j : Fin 4),
        K'.firstW j = w' ∧ (∀ i ≠ j, K'.firstW i = K.firstW i) ∧ (∀ i, K'.lastU i = K.lastU i) := by
    intro D hD_ne hD_nd hD_hd hD_step hD_lt hD_int
    have hD_adj : H.adj x (K.pm (D.head hD_ne)) := by rw [hD_hd]; exact hu'_adj
    have hD_w' : K.pm (D.head hD_ne) = w' := by rw [hD_hd, K.pm.apply_symm_apply]
    rcases hD_lt with hx | h0 | h1 | h2 | h3
    · obtain ⟨K', h0', h1', h2', h3', hlu⟩ :=
        fourFan_splice_P0 K D hD_ne hD_nd hD_adj hD_step (Or.inl hx) (by rw [hD_hd]; exact hu'_ne_x) hD_int
      exact ⟨K', 0, h0'.trans hD_w', fun i hi ↦ by fin_cases i <;> first | exact absurd rfl hi | assumption, hlu⟩
    · obtain ⟨K', h0', h1', h2', h3', hlu⟩ :=
        fourFan_splice_P0 K D hD_ne hD_nd hD_adj hD_step (Or.inr h0) (by rw [hD_hd]; exact hu'_ne_x) hD_int
      exact ⟨K', 0, h0'.trans hD_w', fun i hi ↦ by fin_cases i <;> first | exact absurd rfl hi | assumption, hlu⟩
    · obtain ⟨K', h0', h1', h2', h3', hlu⟩ :=
        fourFan_splice_P2 K.swap12 D hD_ne hD_nd hD_adj hD_step h1
          (fun u hu ↦ let h := hD_int u hu; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩)
      refine ⟨K'.swap12, 1, h2'.trans hD_w', fun i hi ↦ ?_, fun i ↦ ?_⟩
      · fin_cases i
        · exact h0'
        · exact absurd rfl hi
        · exact h1'
        · exact h3'
      · fin_cases i
        · exact hlu 0
        · exact hlu 2
        · exact hlu 1
        · exact hlu 3
    · obtain ⟨K', h0', h1', h2', h3', hlu⟩ :=
        fourFan_splice_P2 K D hD_ne hD_nd hD_adj hD_step h2 hD_int
      exact ⟨K', 2, h2'.trans hD_w', fun i hi ↦ by fin_cases i <;> first | exact absurd rfl hi | assumption, hlu⟩
    · obtain ⟨K', h0', h1', h2', h3', hlu⟩ :=
        fourFan_splice_P2 K.swap23 D hD_ne hD_nd hD_adj hD_step h3
          (fun u hu ↦ let h := hD_int u hu; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩)
      refine ⟨K'.swap23, 3, h2'.trans hD_w', fun i hi ↦ ?_, fun i ↦ ?_⟩
      · fin_cases i
        · exact h0'
        · exact h1'
        · exact h3'
        · exact absurd rfl hi
      · fin_cases i
        · exact hlu 0
        · exact hlu 1
        · exact hlu 3
        · exact hlu 2
  by_cases hu_mem : u' ∈ K.P0 ∨ u' ∈ K.P1 ∨ u' ∈ K.P2 ∨ u' ∈ K.P3
  · exact hdisp [u'] (by simp) (List.nodup_singleton _) rfl (fun i hi ↦ by simp at hi)
      (Or.inr hu_mem) (fun u hu ↦ by simp at hu)
  · push Not at hu_mem
    let target : Finset U := {x} ∪ K.P0.toFinset ∪ K.P1.toFinset ∪ K.P2.toFinset ∪ K.P3.toFinset
    have hu'_notT : u' ∉ target := by
      simp only [target, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset, not_or]
      exact ⟨⟨⟨⟨hu'_ne_x, hu_mem.1⟩, hu_mem.2.1⟩, hu_mem.2.2.1⟩, hu_mem.2.2.2⟩
    have hpy_notT : K.pm.symm y ∉ target := by
      simp only [target, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset, not_or]
      exact ⟨⟨⟨⟨fun h ↦ K.hxy ((congrArg K.pm h.symm).trans (K.pm.apply_symm_apply y)),
                fun h ↦ (K.hP0_av _ h).2 rfl⟩,
              fun h ↦ (K.hP1_av _ h).2 rfl⟩,
            fun h ↦ (K.hP2_av _ h).2 rfl⟩,
          fun h ↦ (K.hP3_av _ h).2 rfl⟩
    obtain ⟨D, hD_hd, hD_lt, hD_len, hD_int⟩ :=
      exists_dirPath_to_target_of_isBrace hbr K.pm K.hpm {u'} target (K.pm.symm y)
        (Finset.singleton_nonempty u') (Finset.disjoint_singleton_left.mpr hu'_notT)
        (Finset.notMem_singleton.mpr hu'_ne_py.symm) hpy_notT
        ⟨x, by simp [target]⟩
    have hD_hd' : D.head = u' := Finset.mem_singleton.mp hD_hd
    refine hdisp D.verts D.hne D.hnodup hD_hd' D.hstep ?_ ?_
    · simp only [target, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at hD_lt
      rcases hD_lt with (((h | h) | h) | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · intro u hu
      by_cases h0 : u = u'
      · subst h0; exact ⟨hu'_ne_x, hu'_ne_py, hu_mem.1, hu_mem.2.1, hu_mem.2.2.1, hu_mem.2.2.2⟩
      · have htd : u ∈ D.verts.tail.dropLast := by
          rcases List.mem_iff_getElem.mp hu with ⟨i, hi, rfl⟩
          rw [List.length_dropLast] at hi; rw [List.getElem_dropLast] at h0 ⊢
          have hi0 : i ≠ 0 := fun h ↦ by
            subst h; exact h0 ((List.head_eq_getElem_zero D.hne).symm.trans hD_hd')
          rw [List.mem_iff_getElem]
          exact ⟨i - 1, by simp [List.length_dropLast, List.length_tail]; omega,
            by rw [List.getElem_dropLast, List.getElem_tail]; congr 1; omega⟩
        have ⟨_, hnT, hnpy⟩ := hD_int u htd
        simp only [target, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset, not_or] at hnT
        exact ⟨hnT.1.1.1.1, hnpy, hnT.1.1.1.2, hnT.1.1.2, hnT.1.2, hnT.2⟩

/-- **Lemma 49 step when `K` has a unique `x₁`-edge on `P1`:**
Given `w'` (`H.adj x w'`, not on `K`), we get EITHER:
- (a) a 4-fan `K'` replacing one of `{0, 2, 3}` with `w'` (or swapping `firstW 1` and `w'`)
  while preserving ALL 4 `lastU` (so `K'.firstW 1` and `K'.firstW j` are `{K.firstW 1, w'}`), OR
- (b) a 5-fan outcome: a new `y`-neighbor `u_new` such that for EVERY `j ∈ {0, 2, 3}`,
  there is a 4-fan `K'` whose `firstW` replaces `K.firstW j` with `w'` (up to swapping `1 ↔ j`)
  and whose `lastU` replaces `K.lastU j` with `u_new`! -/
lemma fourFan_add_x_avoid_P1 {H : BipGraph U W} (hbr : H.IsBrace)
    {x : U} {y : W} (hnotadj : ¬ H.adj x y)
    (K : WellFittedFourFan H x y) (w' : W) (hw' : H.adj x w')
    (hnew : ∀ i : Fin 4, K.firstW i ≠ w') :
    (∃ (K' : WellFittedFourFan H x y) (j : Fin 4), j ≠ 1 ∧
      ((K'.firstW 1 = K.firstW 1 ∧ K'.firstW j = w') ∨ (K'.firstW 1 = w' ∧ K'.firstW j = K.firstW 1)) ∧
      (∀ i, i ≠ 1 → i ≠ j → K'.firstW i = K.firstW i) ∧
      (∀ i, K'.lastU i = K.lastU i)) ∨
    (∃ u_new : U, ∀ j : Fin 4, j ≠ 1 →
      ∃ K' : WellFittedFourFan H x y,
        ((K'.firstW 1 = K.firstW 1 ∧ K'.firstW j = w') ∨ (K'.firstW 1 = w' ∧ K'.firstW j = K.firstW 1)) ∧
        (∀ i, i ≠ 1 → i ≠ j → K'.firstW i = K.firstW i) ∧
        K'.lastU j = u_new ∧ (∀ i ≠ j, K'.lastU i = K.lastU i)) := by
  classical
  -- Strong induction on K.P1.length!
  suffices h : ∀ (N : ℕ) (K : WellFittedFourFan H x y) (w' : W),
      K.P1.length ≤ N → H.adj x w' → (∀ i : Fin 4, K.firstW i ≠ w') →
      (∃ (K' : WellFittedFourFan H x y) (j : Fin 4), j ≠ 1 ∧
        ((K'.firstW 1 = K.firstW 1 ∧ K'.firstW j = w') ∨ (K'.firstW 1 = w' ∧ K'.firstW j = K.firstW 1)) ∧
        (∀ i, i ≠ 1 → i ≠ j → K'.firstW i = K.firstW i) ∧
        (∀ i, K'.lastU i = K.lastU i)) ∨
      (∃ u_new : U, ∀ j : Fin 4, j ≠ 1 →
        ∃ K' : WellFittedFourFan H x y,
          ((K'.firstW 1 = K.firstW 1 ∧ K'.firstW j = w') ∨ (K'.firstW 1 = w' ∧ K'.firstW j = K.firstW 1)) ∧
          (∀ i, i ≠ 1 → i ≠ j → K'.firstW i = K.firstW i) ∧
          K'.lastU j = u_new ∧ (∀ i ≠ j, K'.lastU i = K.lastU i)) from
    h K.P1.length K w' (le_refl _) hw' hnew
  intro N
  induction N with
  | zero =>
    intro K _ hle; exfalso; have := List.length_pos_of_ne_nil K.hP1_ne; omega
  | succ N ih =>
    intro K w' hle hw' hnew
    let u' := K.pm.symm w'
    have hu'_adj : H.adj x (K.pm u') := by rwa [K.pm.apply_symm_apply]
    have hu'_ne_x : u' ≠ x := fun h ↦ hnew 0 ((congrArg K.pm h.symm).trans (K.pm.apply_symm_apply w'))
    have hu'_ne_py : u' ≠ K.pm.symm y := fun h ↦ hnotadj (by
      have : w' = y := (K.pm.apply_symm_apply w').symm.trans ((congrArg K.pm h).trans (K.pm.apply_symm_apply y))
      rwa [← this])
    have hu'_ne_hd : u' ≠ K.P1.head K.hP1_ne := fun h ↦ hnew 1 (by change K.pm (K.P1.head K.hP1_ne) = w'; rw [← h, K.pm.apply_symm_apply])
    -- Case 1: u' ∈ K.P1! Shorten K.P1 to K.P1.drop r (strictly shorter) and swap w' with K.firstW 1!
    by_cases hu_P1 : u' ∈ K.P1
    · obtain ⟨r, hr, hreq⟩ := List.mem_iff_getElem.mp hu_P1
      have hr_pos : 0 < r := by
        by_contra h0; have hr0 : r = 0 := by omega
        subst hr0; rw [← List.head_eq_getElem_zero K.hP1_ne] at hreq; exact hu'_ne_hd hreq.symm
      let P1' := K.P1.drop r
      have hP1'_ne : P1' ≠ [] := by
        intro h; have hlen : P1'.length = K.P1.length - r := List.length_drop
        rw [h] at hlen; simp at hlen; omega
      have hP1'_len : P1'.length ≤ N := by simp only [P1', List.length_drop]; omega
      have hP1'_hd : P1'.head hP1'_ne = u' := by
        rw [List.head_eq_getElem_zero]; simp [P1', hreq]
      have hP1'_lt : P1'.getLast hP1'_ne = K.P1.getLast K.hP1_ne := by
        rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
        simp only [P1', List.getElem_drop, List.length_drop]; congr 1; omega
      have hP1'_chain : AltChain H K.pm x y P1' :=
        ⟨K.hP1.nodup.sublist (List.drop_sublist _ _),
         fun h ↦ absurd (List.eq_nil_of_length_eq_zero h) hP1'_ne,
         fun h ↦ by rw [← List.head_eq_getElem_zero hP1'_ne, hP1'_hd]; exact hu'_adj,
         fun k hk ↦ by
           simp only [P1', List.getElem_drop]
           have := K.hP1.mid_adj (r + k) (by simp only [P1', List.length_drop] at hk; omega)
           simpa [Nat.add_assoc] using this,
         fun h ↦ by rw [← List.getLast_eq_getElem hP1'_ne, hP1'_lt, List.getLast_eq_getElem]; exact K.hP1.last_adj (List.length_pos_of_ne_nil K.hP1_ne)⟩
      let K₁ : WellFittedFourFan H x y :=
        { pm := K.pm, hpm := K.hpm, hxy := K.hxy
          P0 := K.P0, P1 := P1', P2 := K.P2, P3 := K.P3
          hP0 := K.hP0, hP1 := hP1'_chain, hP2 := K.hP2, hP3 := K.hP3
          hP1_ne := hP1'_ne, hP2_ne := K.hP2_ne, hP3_ne := K.hP3_ne
          hP0_av := K.hP0_av, hP1_av := fun u hu ↦ K.hP1_av u (List.drop_subset _ _ hu)
          hP2_av := K.hP2_av, hP3_av := K.hP3_av
          h01 := fun u h0 h1 ↦ K.h01 u h0 (List.drop_subset _ _ h1)
          h02 := K.h02, h03 := K.h03
          h12 := fun u h1 h2 ↦ K.h12 u (List.drop_subset _ _ h1) h2
          h13 := fun u h1 h3 ↦ K.h13 u (List.drop_subset _ _ h1) h3
          h23 := K.h23 }
      have hK1_fw1 : K₁.firstW 1 = w' := by
        change K.pm (P1'.head hP1'_ne) = w'; rw [hP1'_hd, K.pm.apply_symm_apply]
      have hK1_fw_other : ∀ i : Fin 4, i ≠ 1 → K₁.firstW i = K.firstW i := fun i hi ↦ by
        fin_cases i <;> first | exact absurd rfl hi | rfl
      have hK1_lu : ∀ i : Fin 4, K₁.lastU i = K.lastU i := fun i ↦ by
        fin_cases i <;> first | exact hP1'_lt | rfl
      have hnew1 : ∀ i : Fin 4, K₁.firstW i ≠ K.firstW 1 := fun i ↦ by
        by_cases hi : i = 1
        · subst hi; rw [hK1_fw1]; exact (hnew 1).symm
        · rw [hK1_fw_other i hi]; exact fun h ↦ hi (K.firstW_inj h)
      rcases ih K₁ (K.firstW 1) hP1'_len (K.firstW_adj 1) hnew1 with ⟨K', j, hj1, hfw, hfw_o, hlu⟩ | ⟨u_new, h5⟩
      · left; refine ⟨K', j, hj1, ?_, fun i hi1 hij ↦ (hfw_o i hi1 hij).trans (hK1_fw_other i hi1), fun i ↦ (hlu i).trans (hK1_lu i)⟩
        rw [hK1_fw1] at hfw; exact hfw.symm
      · right; refine ⟨u_new, fun j hj1 ↦ ?_⟩
        obtain ⟨K', hfw, hfw_o, hlu_j, hlu_o⟩ := h5 j hj1
        refine ⟨K', ?_, fun i hi1 hij ↦ (hfw_o i hi1 hij).trans (hK1_fw_other i hi1), hlu_j, fun i hij ↦ (hlu_o i hij).trans (hK1_lu i)⟩
        rw [hK1_fw1] at hfw; exact hfw.symm
    -- Case 2: u' ∈ K.P0 ∪ K.P2 ∪ K.P3! Direct splice without touching P1!
    · by_cases hu_other : u' ∈ K.P0 ∨ u' ∈ K.P2 ∨ u' ∈ K.P3
      · left
        rcases hu_other with h0 | h2 | h3
        · obtain ⟨K', h0', h1', h2', h3', hlu⟩ :=
            fourFan_splice_P0 K [u'] (by simp) (List.nodup_singleton _) hu'_adj (fun i hi ↦ by simp at hi)
              (Or.inr h0) hu'_ne_x (fun u hu ↦ by simp at hu)
          refine ⟨K', 0, by decide, Or.inl ⟨h1', h0'.trans (K.pm.apply_symm_apply w')⟩,
            fun i hi1 hi0 ↦ by fin_cases i <;> first | exact absurd rfl hi1 | exact absurd rfl hi0 | assumption, hlu⟩
        · obtain ⟨K', h0', h1', h2', h3', hlu⟩ :=
            fourFan_splice_P2 K [u'] (by simp) (List.nodup_singleton _) hu'_adj (fun i hi ↦ by simp at hi)
              h2 (fun u hu ↦ by simp at hu)
          refine ⟨K', 2, by decide, Or.inl ⟨h1', h2'.trans (K.pm.apply_symm_apply w')⟩,
            fun i hi1 hi2 ↦ by fin_cases i <;> first | exact absurd rfl hi1 | exact absurd rfl hi2 | assumption, hlu⟩
        · obtain ⟨K', h0', h1', h2', h3', hlu⟩ :=
            fourFan_splice_P2 K.swap23 [u'] (by simp) (List.nodup_singleton _) hu'_adj (fun i hi ↦ by simp at hi)
              h3 (fun u hu ↦ by simp at hu)
          refine ⟨K'.swap23, 3, by decide, Or.inl ⟨h1', h2'.trans (K.pm.apply_symm_apply w')⟩,
            fun i hi1 hi3 ↦ by fin_cases i <;> first | exact absurd rfl hi1 | exact absurd rfl hi3 | exact h0' | exact h3',
            fun i ↦ by fin_cases i <;> first | exact hlu 0 | exact hlu 1 | exact hlu 3 | exact hlu 2⟩
      · -- Case 3: u' ∉ V(K)! Apply mccuaig_lemma30a with s₀ = K.P1.head, s₁ = u', T = {x, pm.symm y} ∪ P0 ∪ P2 ∪ P3!
        push Not at hu_other
        let s₀ := K.P1.head K.hP1_ne
        let T : Finset U := {x, K.pm.symm y} ∪ K.P0.toFinset ∪ K.P2.toFinset ∪ K.P3.toFinset
        have hx_ne_py : x ≠ K.pm.symm y := fun h ↦ K.hxy ((congrArg K.pm h).trans (K.pm.apply_symm_apply y))
        have hT2 : 2 ≤ T.card := by
          have hsub : ({x, K.pm.symm y} : Finset U) ⊆ T := fun u hu ↦ by simp only [T, Finset.mem_union]; left; left; left; exact hu
          have := Finset.card_le_card hsub; rwa [Finset.card_pair hx_ne_py] at this
        have hs0T : s₀ ∉ T := by
          simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset, not_or]
          have hmem := List.head_mem K.hP1_ne
          exact ⟨⟨⟨⟨(K.hP1_av _ hmem).1, (K.hP1_av _ hmem).2⟩, fun h ↦ K.h01 _ h hmem⟩, K.h12 _ hmem⟩, K.h13 _ hmem⟩
        have hu'T : u' ∉ T := by
          simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset, not_or]
          exact ⟨⟨⟨⟨hu'_ne_x, hu'_ne_py⟩, hu_other.1⟩, hu_other.2.1⟩, hu_other.2.2⟩
        -- Build P : DirPath H K.pm from s₀ to K.pm.symm y with P.verts = K.P1 ++ [K.pm.symm y]
        let Pvs := K.P1 ++ [K.pm.symm y]
        have hPvs_ne : Pvs ≠ [] := by simp [Pvs]
        have hPvs_len : Pvs.length = K.P1.length + 1 := by simp [Pvs]
        have hPvs_2 : 2 ≤ Pvs.length := by have := List.length_pos_of_ne_nil K.hP1_ne; omega
        have hPvs_nd : Pvs.Nodup := by
          rw [List.nodup_append]
          refine ⟨K.hP1.nodup, List.nodup_singleton _, fun u hu v hv huv ↦ ?_⟩
          rw [List.mem_singleton.mp hv] at huv; subst huv; exact (K.hP1_av _ hu).2 rfl
        have hPvs_step : ∀ i (hi : i + 1 < Pvs.length), H.adj Pvs[i] (K.pm Pvs[i + 1]) := by
          intro i hi; simp only [Pvs]
          by_cases h1 : i + 1 < K.P1.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
            exact K.hP1.mid_adj i h1
          · have hi_eq : i = K.P1.length - 1 := by omega
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            have h0 : i + 1 - K.P1.length = 0 := by omega
            simp only [h0, List.getElem_singleton, K.pm.apply_symm_apply]
            have := K.hP1.last_adj (List.length_pos_of_ne_nil K.hP1_ne)
            simpa [hi_eq] using this
        let P : DirPath H K.pm := ⟨Pvs, hPvs_ne, hPvs_nd, hPvs_step⟩
        have hP_hd : P.head = s₀ := by
          change Pvs.head hPvs_ne = K.P1.head K.hP1_ne
          simp [Pvs, List.head_append_of_ne_nil K.hP1_ne]
        have hP_lt : P.last = K.pm.symm y := by
          change Pvs.getLast hPvs_ne = K.pm.symm y; simp [Pvs]
        have hP_pen : P.verts[P.verts.length - 2]'(by change Pvs.length - 2 < Pvs.length; omega) = K.P1.getLast K.hP1_ne := by
          change Pvs[Pvs.length - 2]'(by omega) = K.P1.getLast K.hP1_ne
          simp only [List.getLast_eq_getElem]
          have h1 : Pvs[Pvs.length - 2]'(by omega) = K.P1[Pvs.length - 2]'(by omega) := by
            simp only [Pvs]; rw [List.getElem_append_left (by simp; omega)]
          rw [h1]; congr 1; omega
        have hP_int : ∀ u ∈ P.verts.tail.dropLast, u ≠ s₀ ∧ u ≠ u' ∧ u ∉ T := by
          intro u hu
          have hu_P1' : u ∈ K.P1 := by
            have := List.dropLast_subset _ hu
            have hsub := List.mem_of_mem_tail this
            rcases List.mem_append.mp hsub with h | h
            · exact h
            · exfalso
              -- u ∈ P.verts.tail.dropLast implies u ≠ P.last = pm.symm y
              rcases List.mem_iff_getElem.mp hu with ⟨i, hi, rfl⟩
              have hlt : i + 1 < Pvs.length - 1 := by change i < Pvs.tail.dropLast.length at hi; simp [List.length_dropLast, List.length_tail] at hi; omega
              rw [List.getElem_dropLast, List.getElem_tail] at h
              have hmem1 : Pvs[i + 1]'(by omega) ∈ K.P1 := by
                simp only [Pvs]; rw [List.getElem_append_left (by omega)]; exact List.getElem_mem _
              rw [List.mem_singleton.mp h] at hmem1; exact (K.hP1_av _ hmem1).2 rfl
          refine ⟨?_, fun h ↦ hu_P1 (h ▸ hu_P1'), ?_⟩
          · intro hs
            rcases List.mem_iff_getElem.mp hu with ⟨i, hi, heq⟩
            rw [List.getElem_dropLast, List.getElem_tail] at heq
            have h0 : Pvs[0]'(by omega) = s₀ := by rw [← List.head_eq_getElem_zero hPvs_ne]; exact hP_hd
            have hi' : i + 1 < Pvs.length := by change i < Pvs.tail.dropLast.length at hi; simp [List.length_dropLast, List.length_tail] at hi; omega
            have := (List.nodup_iff_injective_getElem.mp hPvs_nd) (a₁ := ⟨i + 1, hi'⟩) (a₂ := ⟨0, by omega⟩)
              (by dsimp; rw [heq, hs, h0])
            have hval := congrArg Fin.val this; dsimp at hval; omega
          · simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset, not_or]
            exact ⟨⟨⟨⟨(K.hP1_av _ hu_P1').1, (K.hP1_av _ hu_P1').2⟩, fun h ↦ K.h01 _ h hu_P1'⟩, K.h12 _ hu_P1'⟩, K.h13 _ hu_P1'⟩
        obtain ⟨Q, R, hQ_len, hQ_hd, hR_hd, hQR_hd_ne, hQ_lt, hQ_pen, hR_T, hR_len, hQ_drop_R, hR_drop_Q, hQ_int, hR_int⟩ :=
          mccuaig_lemma30a hbr K.pm K.hpm s₀ u' hu'_ne_hd.symm T hT2 hs0T hu'T P hP_hd (by rw [hP_lt]; simp [T]) hPvs_2 hP_int
        -- Q.verts.dropLast is a valid replacement for K.P1 (same lastU 1 = K.lastU 1, head ∈ {s₀, u'})!
        let Q1 := Q.verts.dropLast
        have hQ1_ne : Q1 ≠ [] := by
          intro h; have hlen : Q1.length = Q.verts.length - 1 := List.length_dropLast
          rw [h] at hlen; simp at hlen; omega
        have hQ1_hd : Q1.head hQ1_ne = Q.head := by
          rw [List.head_eq_getElem_zero, DirPath.head, List.head_eq_getElem_zero]
          simp [Q1, List.getElem_dropLast]
        have hQ1_lt : Q1.getLast hQ1_ne = K.P1.getLast K.hP1_ne := by
          rw [List.getLast_eq_getElem]; simp only [Q1, List.length_dropLast, List.getElem_dropLast]
          have : Q.verts.length - 1 - 1 = Q.verts.length - 2 := by omega
          simpa [this, hP_pen] using hQ_pen
        have hQ_adj : H.adj x (K.pm Q.head) := hQ_hd.elim (fun h ↦ by rw [h]; dsimp only [s₀]; rw [List.head_eq_getElem_zero]; exact K.hP1.head_adj (List.length_pos_of_ne_nil K.hP1_ne)) (fun h ↦ by rw [h]; exact hu'_adj)
        have hR_adj : H.adj x (K.pm R.head) := hR_hd.elim (fun h ↦ by rw [h]; dsimp only [s₀]; rw [List.head_eq_getElem_zero]; exact K.hP1.head_adj (List.length_pos_of_ne_nil K.hP1_ne)) (fun h ↦ by rw [h]; exact hu'_adj)
        have hQ1_notT : ∀ u ∈ Q1, u ∉ T := by
          intro u hu
          rcases List.mem_iff_getElem.mp hu with ⟨i, hi, rfl⟩
          rw [List.length_dropLast] at hi; rw [List.getElem_dropLast]
          by_cases hi0 : i = 0
          · subst hi0; have : Q.verts[0]'(by omega) = Q.head := (List.head_eq_getElem_zero Q.hne).symm
            rw [this]; exact hQ_hd.elim (fun h ↦ h ▸ hs0T) (fun h ↦ h ▸ hu'T)
          · have htd : Q.verts[i]'(by omega) ∈ Q.verts.tail.dropLast := by
              rw [List.mem_iff_getElem]
              exact ⟨i - 1, by simp [List.length_dropLast, List.length_tail]; omega,
                by rw [List.getElem_dropLast, List.getElem_tail]; congr 1; omega⟩
            exact (hQ_int _ htd).2.2
        have hQ1_chain : AltChain H K.pm x y Q1 :=
          ⟨Q.hnodup.sublist (List.dropLast_sublist _),
           fun h ↦ absurd (List.eq_nil_of_length_eq_zero h) hQ1_ne,
           fun h ↦ by rw [← List.head_eq_getElem_zero hQ1_ne, hQ1_hd]; exact hQ_adj,
           fun k hk ↦ by simp only [Q1, List.getElem_dropLast]; exact Q.hstep k (by simp only [Q1, List.length_dropLast] at hk; omega),
           fun h ↦ by
             rw [← List.getLast_eq_getElem hQ1_ne, hQ1_lt, List.getLast_eq_getElem]
             exact K.hP1.last_adj (List.length_pos_of_ne_nil K.hP1_ne)⟩
        let KQ : WellFittedFourFan H x y :=
          { pm := K.pm, hpm := K.hpm, hxy := K.hxy
            P0 := K.P0, P1 := Q1, P2 := K.P2, P3 := K.P3
            hP0 := K.hP0, hP1 := hQ1_chain, hP2 := K.hP2, hP3 := K.hP3
            hP1_ne := hQ1_ne, hP2_ne := K.hP2_ne, hP3_ne := K.hP3_ne
            hP0_av := K.hP0_av
            hP1_av := fun u hu ↦ ⟨fun h ↦ hQ1_notT u hu (by simp [T, h]), fun h ↦ hQ1_notT u hu (by simp [T, h])⟩
            hP2_av := K.hP2_av, hP3_av := K.hP3_av
            h01 := fun u h0 h1 ↦ hQ1_notT u h1 (by simp [T, h0])
            h02 := K.h02, h03 := K.h03
            h12 := fun u h1 h2 ↦ hQ1_notT u h1 (by simp [T, h2])
            h13 := fun u h1 h3 ↦ hQ1_notT u h1 (by simp [T, h3])
            h23 := K.h23 }
        have hQR_fw_pair : (K.pm Q.head = K.firstW 1 ∧ K.pm R.head = w') ∨ (K.pm Q.head = w' ∧ K.pm R.head = K.firstW 1) := by
          rcases hQ_hd with hQ | hQ <;> rcases hR_hd with hR | hR
          · exact absurd (hQ.trans hR.symm) hQR_hd_ne
          · exact Or.inl ⟨by rw [hQ]; rfl, by rw [hR, K.pm.apply_symm_apply]⟩
          · exact Or.inr ⟨by rw [hQ, K.pm.apply_symm_apply], by rw [hR]; rfl⟩
          · exact absurd (hQ.trans hR.symm) hQR_hd_ne
        have hR_notKQ : ∀ u ∈ R.verts.dropLast, u ≠ x ∧ u ≠ K.pm.symm y ∧ u ∉ K.P0 ∧ u ∉ Q1 ∧ u ∉ K.P2 ∧ u ∉ K.P3 := by
          intro u hu
          have hnQ : u ∉ Q1 := fun h ↦ hR_drop_Q u hu (List.dropLast_subset _ h)
          have hnT : u ∉ T := by
            rcases List.mem_iff_getElem.mp hu with ⟨i, hi, rfl⟩
            rw [List.length_dropLast] at hi; rw [List.getElem_dropLast]
            by_cases hi0 : i = 0
            · subst hi0; have : R.verts[0]'(by omega) = R.head := (List.head_eq_getElem_zero R.hne).symm
              rw [this]; exact hR_hd.elim (fun h ↦ h ▸ hs0T) (fun h ↦ h ▸ hu'T)
            · have htd : R.verts[i]'(by omega) ∈ R.verts.tail.dropLast := by
                rw [List.mem_iff_getElem]
                exact ⟨i - 1, by simp [List.length_dropLast, List.length_tail]; omega,
                  by rw [List.getElem_dropLast, List.getElem_tail]; congr 1; omega⟩
              exact (hR_int _ htd).2.2
          simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset, not_or] at hnT
          exact ⟨hnT.1.1.1.1, hnT.1.1.1.2, hnT.1.1.2, hnQ, hnT.1.2, hnT.2⟩
        have hKQ_fw1 : KQ.firstW 1 = K.pm Q.head := by change K.pm (Q1.head hQ1_ne) = _; rw [hQ1_hd]
        have hKQ_lu : ∀ i : Fin 4, KQ.lastU i = K.lastU i := fun i ↦ by
          fin_cases i <;> first | exact hQ1_lt | rfl
        -- Now case-split on R.last ∈ T = {x, pm.symm y} ∪ P0 ∪ P2 ∪ P3!
        simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset] at hR_T
        rcases hR_T with (((hRx | hRpy) | hR0) | hR2) | hR3
        · -- R.last = x → splice into KQ.P0!
          left
          have hR_ne_x : R.head ≠ x := hR_hd.elim (fun h ↦ h ▸ (K.hP1_av _ (List.head_mem K.hP1_ne)).1) (fun h ↦ h ▸ hu'_ne_x)
          obtain ⟨K', h0', h1', h2', h3', hlu⟩ :=
            fourFan_splice_P0 KQ R.verts R.hne R.hnodup hR_adj R.hstep (Or.inl hRx) hR_ne_x hR_notKQ
          refine ⟨K', 0, by decide, ?_, fun i hi1 hi0 ↦ by fin_cases i <;> first | exact absurd rfl hi1 | exact absurd rfl hi0 | assumption,
            fun i ↦ (hlu i).trans (hKQ_lu i)⟩
          rw [h1', hKQ_fw1, h0']; exact hQR_fw_pair
        · -- R.last = pm.symm y → 5-fan! R1 = R.verts.dropLast is an AltChain H K.pm x y!
          right
          let R1 := R.verts.dropLast
          have hR1_ne : R1 ≠ [] := by
            intro h; have hlen : R1.length = R.verts.length - 1 := List.length_dropLast
            rw [h] at hlen; simp at hlen; omega
          have hR1_hd : R1.head hR1_ne = R.head := by
            rw [List.head_eq_getElem_zero, DirPath.head, List.head_eq_getElem_zero]
            simp [R1, List.getElem_dropLast]
          have hR1_chain : AltChain H K.pm x y R1 :=
            ⟨R.hnodup.sublist (List.dropLast_sublist _),
             fun h ↦ absurd (List.eq_nil_of_length_eq_zero h) hR1_ne,
             fun h ↦ by rw [← List.head_eq_getElem_zero hR1_ne, hR1_hd]; exact hR_adj,
             fun k hk ↦ by simp only [R1, List.getElem_dropLast]; exact R.hstep k (by simp only [R1, List.length_dropLast] at hk; omega),
             fun h ↦ by
               have hstep := R.hstep (R.verts.length - 2) (by omega)
               have hlast : R.verts[R.verts.length - 2 + 1]'(by omega) = K.pm.symm y := by
                 rw [← hRpy, DirPath.last, List.getLast_eq_getElem]; congr 1; omega
               rw [hlast, K.pm.apply_symm_apply] at hstep
               simpa [R1, List.length_dropLast, List.getElem_dropLast, show R.verts.length - 1 - 1 = R.verts.length - 2 by omega] using hstep⟩
          refine ⟨R1.getLast hR1_ne, fun j hj1 ↦ ?_⟩
          fin_cases j
          · -- Drop P0! Replace P0 by R1 via flipping KQ's P1/P0? Even simpler: build a 4-fan with P0 = Q1 (flipped!) or just build (P2, Q1, R1, P3) with KQ.swap12.flip01!
            -- Wait: KQ has (P0, Q1, P2, P3). If we drop P0 and add R1, we need ONE matched-ends path!
            -- Flip KQ.flip01 first? No, KQ.flip01 swaps P0 ↔ Q1, so P0 becomes P1_new, and we can simply REPLACE P1_new with R1?
            -- Wait: R1 is an AltChain for K.pm, NOT KQ.flip01.pm!
            -- Instead: build K_tmp := {KQ with P2 := R1} (dropping P2), OR for j = 0: build a 4-fan from (P0, Q1, R1, P2) → wait we want P2 and P3 kept, P0 dropped!
            -- Look: flip KQ.swap12.flip01? No, P0 is on the cycle P0 + P2, and R1 is disjoint from P0 + P2!
            -- SO IN KQ.swap12.flip01, pm' AGREES WITH K.pm ON R1 (and on Q1 and P3)!!
            -- AND P0 BECOMES THE UNMATCHED-ENDS PATH P1 OF KQ.swap12.flip01!!
            -- SO WE LITERALLY JUST REPLACE P1 OF KQ.swap12.flip01 WITH R1!!
            let KF := KQ.swap12.flip01
            -- KF has: path 0 = old P2, path 1 = old P0, path 2 = old Q1, path 3 = old P3!
            -- And KF.pm agrees with K.pm on R1 because R1 is disjoint from x :: P2 ++ pm.symm y :: P0!
            have hR1_notC : ∀ u ∈ R1, u ∉ (x :: K.P2) ++ (K.pm.symm y :: K.P0) := by
              intro u hu hmem
              have h := hR_notKQ u hu
              rcases List.mem_append.mp hmem with h1 | h0
              · rcases List.mem_cons.mp h1 with rfl | h1'
                · exact h.1 rfl
                · exact h.2.2.2.2.1 h1'
              · rcases List.mem_cons.mp h0 with rfl | h0'
                · exact h.2.1 rfl
                · exact h.2.2.1 h0'
            have hKF_pm_R1 : ∀ u ∈ R1, KF.pm u = K.pm u := fun u hu ↦ by
              change K.pm (cycPermList (x :: K.P2 ++ K.pm.symm y :: K.P0) _ _ u) = K.pm u
              congr 1; exact cycPermList_notMem _ _ _ u (hR1_notC u hu)
            have hR1_KF : AltChain H KF.pm x y R1 :=
              ⟨hR1_chain.nodup, hR1_chain.empty_adj,
               fun h ↦ by rw [hKF_pm_R1 _ (List.getElem_mem h)]; exact hR1_chain.head_adj h,
               fun k hk ↦ by rw [hKF_pm_R1 _ (List.getElem_mem hk)]; exact hR1_chain.mid_adj k hk,
               hR1_chain.last_adj⟩
            have hKF_py : KF.pm.symm y = K.P2.getLast K.hP2_ne := KQ.swap12.flip01_lastU.1
            have hKF_P0_sub : ∀ u ∈ KF.P0, u ∈ K.P2 := fun u hu ↦ List.dropLast_subset _ (List.mem_reverse.mp hu)
            let K_drop0 : WellFittedFourFan H x y :=
              { pm := KF.pm, hpm := KF.hpm, hxy := KF.hxy
                P0 := KF.P0, P1 := Q1, P2 := R1, P3 := K.P3
                hP0 := KF.hP0, hP1 := KF.hP2, hP2 := hR1_KF, hP3 := KF.hP3
                hP1_ne := hQ1_ne, hP2_ne := hR1_ne, hP3_ne := K.hP3_ne
                hP0_av := KF.hP0_av, hP1_av := KF.hP2_av
                hP2_av := fun u hu ↦ ⟨(hR_notKQ u hu).1, by rw [hKF_py]; exact fun h ↦ (hR_notKQ u hu).2.2.2.2.1 (h ▸ List.getLast_mem K.hP2_ne)⟩
                hP3_av := KF.hP3_av
                h01 := KF.h02
                h02 := fun u h0 h2 ↦ (hR_notKQ u h2).2.2.2.2.1 (hKF_P0_sub u h0)
                h03 := KF.h03
                h12 := fun u h1 h2 ↦ (hR_notKQ u h2).2.2.2.1 h1
                h13 := KF.h23
                h23 := fun u h2 h3 ↦ (hR_notKQ u h2).2.2.2.2.2 h3 }
            -- Now swap02 on K_drop0? We want index 0 to be R1, index 1 to be Q1, index 2 to be P2, index 3 to be P3!
            -- Just apply K_drop0.swap12.flip01.swap12!
            -- Wait: K_drop0 has (0=P2, 1=Q1, 2=R1, 3=P3).
            -- K_drop0.swap12 has (0=P2, 1=R1, 2=Q1, 3=P3).
            -- K_drop0.swap12.flip01 has (0=R1, 1=P2, 2=Q1, 3=P3).
            -- K_drop0.swap12.flip01.swap12 has (0=R1, 1=Q1, 2=P2, 3=P3)!!
            let K' := K_drop0.swap12.flip01.swap12
            have hK'_fw0 : K'.firstW 0 = K.pm R.head := by
              change K_drop0.swap12.flip01.firstW 0 = _
              rw [K_drop0.swap12.flip01_firstW.1]
              change KF.pm (R1.head hR1_ne) = _
              rw [hKF_pm_R1 _ (List.head_mem hR1_ne), hR1_hd]
            have hK'_fw1 : K'.firstW 1 = K.pm Q.head := by
              change K_drop0.swap12.flip01.firstW 2 = _
              rw [K_drop0.swap12.flip01_firstW.2.2.1]
              have := KQ.swap12.flip01_firstW.2.2.1
              exact this.trans hKQ_fw1
            have hK'_fw2 : K'.firstW 2 = K.firstW 2 := by
              change K_drop0.swap12.flip01.firstW 1 = _
              rw [K_drop0.swap12.flip01_firstW.2.1]
              exact KQ.swap12.flip01_firstW.1
            have hK'_fw3 : K'.firstW 3 = K.firstW 3 := by
              change K_drop0.swap12.flip01.firstW 3 = _
              rw [K_drop0.swap12.flip01_firstW.2.2.2]
              exact KQ.swap12.flip01_firstW.2.2.2
            have hK'_lu0 : K'.lastU 0 = R1.getLast hR1_ne := by
              change K_drop0.swap12.flip01.lastU 0 = _
              rw [K_drop0.swap12.flip01_lastU.1]; rfl
            have hK'_lu1 : K'.lastU 1 = K.lastU 1 := by
              change K_drop0.swap12.flip01.lastU 2 = _
              rw [K_drop0.swap12.flip01_lastU.2.2.1]; exact hQ1_lt
            have hK'_lu2 : K'.lastU 2 = K.lastU 2 := by
              change K_drop0.swap12.flip01.lastU 1 = _
              rw [K_drop0.swap12.flip01_lastU.2.1]; exact hKF_py
            have hK'_lu3 : K'.lastU 3 = K.lastU 3 := by
              change K_drop0.swap12.flip01.lastU 3 = _
              rw [K_drop0.swap12.flip01_lastU.2.2.2]; rfl
            refine ⟨K', ?_, fun i hi1 hi0 ↦ by fin_cases i <;> first | exact absurd rfl hi1 | exact absurd rfl hi0 | exact hK'_fw2 | exact hK'_fw3,
              hK'_lu0, fun i hi0 ↦ by fin_cases i <;> first | exact absurd rfl hi0 | exact hK'_lu1 | exact hK'_lu2 | exact hK'_lu3⟩
            change (K'.firstW 1 = K.firstW 1 ∧ K'.firstW 0 = w') ∨ (K'.firstW 1 = w' ∧ K'.firstW 0 = K.firstW 1)
            rw [hK'_fw1, hK'_fw0]; exact hQR_fw_pair
          · exact absurd rfl hj1
          · -- Drop P2! Replace P2 by R1 directly in KQ!
            let K' : WellFittedFourFan H x y :=
              { pm := K.pm, hpm := K.hpm, hxy := K.hxy
                P0 := K.P0, P1 := Q1, P2 := R1, P3 := K.P3
                hP0 := K.hP0, hP1 := hQ1_chain, hP2 := hR1_chain, hP3 := K.hP3
                hP1_ne := hQ1_ne, hP2_ne := hR1_ne, hP3_ne := K.hP3_ne
                hP0_av := K.hP0_av, hP1_av := KQ.hP1_av
                hP2_av := fun u hu ↦ ⟨(hR_notKQ u hu).1, (hR_notKQ u hu).2.1⟩
                hP3_av := K.hP3_av
                h01 := KQ.h01, h02 := fun u h0 h2 ↦ (hR_notKQ u h2).2.2.1 h0, h03 := K.h03
                h12 := fun u h1 h2 ↦ (hR_notKQ u h2).2.2.2.1 h1, h13 := KQ.h13
                h23 := fun u h2 h3 ↦ (hR_notKQ u h2).2.2.2.2.2 h3 }
            refine ⟨K', ?_, fun i hi1 hi2 ↦ by fin_cases i <;> first | exact absurd rfl hi1 | exact absurd rfl hi2 | rfl,
              rfl, fun i hi2 ↦ by fin_cases i <;> first | exact absurd rfl hi2 | exact hQ1_lt | rfl⟩
            change (K.pm (Q1.head hQ1_ne) = K.firstW 1 ∧ K.pm (R1.head hR1_ne) = w') ∨ (K.pm (Q1.head hQ1_ne) = w' ∧ K.pm (R1.head hR1_ne) = K.firstW 1)
            rw [hQ1_hd, hR1_hd]; exact hQR_fw_pair
          · -- Drop P3! Replace P3 by R1 directly in KQ!
            let K' : WellFittedFourFan H x y :=
              { pm := K.pm, hpm := K.hpm, hxy := K.hxy
                P0 := K.P0, P1 := Q1, P2 := K.P2, P3 := R1
                hP0 := K.hP0, hP1 := hQ1_chain, hP2 := K.hP2, hP3 := hR1_chain
                hP1_ne := hQ1_ne, hP2_ne := K.hP2_ne, hP3_ne := hR1_ne
                hP0_av := K.hP0_av, hP1_av := KQ.hP1_av, hP2_av := K.hP2_av
                hP3_av := fun u hu ↦ ⟨(hR_notKQ u hu).1, (hR_notKQ u hu).2.1⟩
                h01 := KQ.h01, h02 := K.h02, h03 := fun u h0 h3 ↦ (hR_notKQ u h3).2.2.1 h0
                h12 := KQ.h12, h13 := fun u h1 h3 ↦ (hR_notKQ u h3).2.2.2.1 h1
                h23 := fun u h2 h3 ↦ (hR_notKQ u h3).2.2.2.2.1 h2 }
            refine ⟨K', ?_, fun i hi1 hi3 ↦ by fin_cases i <;> first | exact absurd rfl hi1 | exact absurd rfl hi3 | rfl,
              rfl, fun i hi3 ↦ by fin_cases i <;> first | exact absurd rfl hi3 | exact hQ1_lt | rfl⟩
            change (K.pm (Q1.head hQ1_ne) = K.firstW 1 ∧ K.pm (R1.head hR1_ne) = w') ∨ (K.pm (Q1.head hQ1_ne) = w' ∧ K.pm (R1.head hR1_ne) = K.firstW 1)
            rw [hQ1_hd, hR1_hd]; exact hQR_fw_pair
        · -- R.last ∈ K.P0 → splice into KQ.P0!
          left
          have hR_ne_x : R.head ≠ x := hR_hd.elim (fun h ↦ h ▸ (K.hP1_av _ (List.head_mem K.hP1_ne)).1) (fun h ↦ h ▸ hu'_ne_x)
          obtain ⟨K', h0', h1', h2', h3', hlu⟩ :=
            fourFan_splice_P0 KQ R.verts R.hne R.hnodup hR_adj R.hstep (Or.inr hR0) hR_ne_x hR_notKQ
          refine ⟨K', 0, by decide, ?_, fun i hi1 hi0 ↦ by fin_cases i <;> first | exact absurd rfl hi1 | exact absurd rfl hi0 | assumption,
            fun i ↦ (hlu i).trans (hKQ_lu i)⟩
          rw [h1', hKQ_fw1, h0']; exact hQR_fw_pair
        · -- R.last ∈ K.P2 → splice into KQ.P2!
          left
          obtain ⟨K', h0', h1', h2', h3', hlu⟩ :=
            fourFan_splice_P2 KQ R.verts R.hne R.hnodup hR_adj R.hstep hR2 hR_notKQ
          refine ⟨K', 2, by decide, ?_, fun i hi1 hi2 ↦ by fin_cases i <;> first | exact absurd rfl hi1 | exact absurd rfl hi2 | assumption,
            fun i ↦ (hlu i).trans (hKQ_lu i)⟩
          rw [h1', hKQ_fw1, h2']; exact hQR_fw_pair
        · -- R.last ∈ K.P3 → splice into KQ.P3!
          left
          obtain ⟨K', h0', h1', h2', h3', hlu⟩ :=
            fourFan_splice_P2 KQ.swap23 R.verts R.hne R.hnodup hR_adj R.hstep hR3
              (fun u hu ↦ let h := hR_notKQ u hu; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩)
          refine ⟨K'.swap23, 3, by decide, ?_, fun i hi1 hi3 ↦ by fin_cases i <;> first | exact absurd rfl hi1 | exact absurd rfl hi3 | exact h0' | exact h3',
            fun i ↦ by fin_cases i <;> first | exact (hlu 0).trans (hKQ_lu 0) | exact (hlu 1).trans (hKQ_lu 1) | exact (hlu 3).trans (hKQ_lu 2) | exact (hlu 2).trans (hKQ_lu 3)⟩
          change (K'.firstW 1 = K.firstW 1 ∧ K'.firstW 2 = w') ∨ (K'.firstW 1 = w' ∧ K'.firstW 2 = K.firstW 1)
          have h1'' : K'.firstW 1 = K.pm Q.head := h1'.trans hKQ_fw1
          rw [h1'', h2']; exact hQR_fw_pair

/-- Helper: counting how many of 4 Booleans are `true`, and picking a slot in `{0, 2, 3}`
so replacing it with `b_new` does not increase `|count - 2|`. -/
private lemma exists_drop_slot_fin4 (b : Fin 4 → Bool) (b_new : Bool) :
    ∃ j : Fin 4, j ≠ 1 ∧
      let c_old := (Finset.univ.filter (fun i : Fin 4 ↦ b i = true)).card
      let b' : Fin 4 → Bool := Function.update b j b_new
      let c_new := (Finset.univ.filter (fun i : Fin 4 ↦ b' i = true)).card
      Int.natAbs ((c_new : ℤ) - 2) ≤ Int.natAbs ((c_old : ℤ) - 2) := by
  have hb0 := Bool.eq_false_or_eq_true (b 0)
  have hb1 := Bool.eq_false_or_eq_true (b 1)
  have hb2 := Bool.eq_false_or_eq_true (b 2)
  have hb3 := Bool.eq_false_or_eq_true (b 3)
  have hbn := Bool.eq_false_or_eq_true b_new
  -- Check by decidability on Fin 4 → Bool!
  suffices h : ∀ (b0 b1 b2 b3 bn : Bool),
      let b : Fin 4 → Bool := ![b0, b1, b2, b3]
      ∃ j : Fin 4, j ≠ 1 ∧
        Int.natAbs (((Finset.univ.filter (fun i : Fin 4 ↦ Function.update b j bn i = true)).card : ℤ) - 2) ≤
        Int.natAbs (((Finset.univ.filter (fun i : Fin 4 ↦ b i = true)).card : ℤ) - 2) by
    have heq : b = ![b 0, b 1, b 2, b 3] := by
      funext i; fin_cases i <;> rfl
    rw [heq]; exact h (b 0) (b 1) (b 2) (b 3) b_new
  decide

/-- **McCuaig Lemma 49:** Given a brace `H`, nonadjacent `x : U, y : W`, a `WellFittedFourFan H x y`,
and colorings `cX₁, cX₂ : W → Prop` (covering all `x`-neighbors, each with ≥ 2 `x`-neighbors) and
`cY₁, cY₂ : U → Prop` (covering all `y`-neighbors, each with ≥ 2 `y`-neighbors), there exists a
`WellFittedFourFan H x y` `K'` and color assignments `fx, fy : Fin 4 → Bool` such that
`K'` uses two `cX₁`, two `cX₂`, two `cY₁`, and two `cY₂` edges! -/
theorem mccuaig_lemma49 {H : BipGraph U W} (hbr : H.IsBrace)
    {x : U} {y : W} (hnotadj : ¬ H.adj x y)
    (cX₁ cX₂ : W → Prop) (hcX_cov : ∀ w, H.adj x w → cX₁ w ∨ cX₂ w)
    (hcX1_2 : ∃ w₁ w₂, w₁ ≠ w₂ ∧ H.adj x w₁ ∧ cX₁ w₁ ∧ H.adj x w₂ ∧ cX₁ w₂)
    (hcX2_2 : ∃ w₁ w₂, w₁ ≠ w₂ ∧ H.adj x w₁ ∧ cX₂ w₁ ∧ H.adj x w₂ ∧ cX₂ w₂)
    (cY₁ cY₂ : U → Prop) (hcY_cov : ∀ u, H.adj u y → cY₁ u ∨ cY₂ u)
    (hcY1_2 : ∃ u₁ u₂, u₁ ≠ u₂ ∧ H.adj u₁ y ∧ cY₁ u₁ ∧ H.adj u₂ y ∧ cY₁ u₂)
    (hcY2_2 : ∃ u₁ u₂, u₁ ≠ u₂ ∧ H.adj u₁ y ∧ cY₂ u₁ ∧ H.adj u₂ y ∧ cY₂ u₂)
    (K₀ : WellFittedFourFan H x y) :
    ∃ (K : WellFittedFourFan H x y) (fx fy : Fin 4 → Bool),
      (∀ i, if fx i then cX₁ (K.firstW i) else cX₂ (K.firstW i)) ∧
      (∀ i, if fy i then cY₁ (K.lastU i) else cY₂ (K.lastU i)) ∧
      (Finset.univ.filter (fun i : Fin 4 ↦ fx i = true)).card = 2 ∧
      (Finset.univ.filter (fun i : Fin 4 ↦ fy i = true)).card = 2 := by
  classical
  -- Helper: improve x-balance by at least 1 while not worsening y-balance, for ANY H, x, y!
  have himprove_x : ∀ {U' W' : Type} [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
      {H' : BipGraph U' W'} (hbr' : H'.IsBrace) {x' : U'} {y' : W'} (hna' : ¬ H'.adj x' y')
      (c1 c2 : W' → Prop) (hcov : ∀ w, H'.adj x' w → c1 w ∨ c2 w)
      (h1_2 : ∃ w₁ w₂, w₁ ≠ w₂ ∧ H'.adj x' w₁ ∧ c1 w₁ ∧ H'.adj x' w₂ ∧ c1 w₂)
      (h2_2 : ∃ w₁ w₂, w₁ ≠ w₂ ∧ H'.adj x' w₁ ∧ c2 w₁ ∧ H'.adj x' w₂ ∧ c2 w₂)
      (d1 d2 : U' → Prop) (hcovY : ∀ u, H'.adj u y' → d1 u ∨ d2 u)
      (K : WellFittedFourFan H' x' y') (fx fy : Fin 4 → Bool),
      (∀ i, if fx i then c1 (K.firstW i) else c2 (K.firstW i)) →
      (∀ i, if fy i then d1 (K.lastU i) else d2 (K.lastU i)) →
      (Finset.univ.filter (fun i : Fin 4 ↦ fx i = true)).card < 2 →
      ∃ (K' : WellFittedFourFan H' x' y') (fx' fy' : Fin 4 → Bool),
        (∀ i, if fx' i then c1 (K'.firstW i) else c2 (K'.firstW i)) ∧
        (∀ i, if fy' i then d1 (K'.lastU i) else d2 (K'.lastU i)) ∧
        Int.natAbs (((Finset.univ.filter (fun i : Fin 4 ↦ fx' i = true)).card : ℤ) - 2) <
        Int.natAbs (((Finset.univ.filter (fun i : Fin 4 ↦ fx i = true)).card : ℤ) - 2) ∧
        Int.natAbs (((Finset.univ.filter (fun i : Fin 4 ↦ fy' i = true)).card : ℤ) - 2) ≤
        Int.natAbs (((Finset.univ.filter (fun i : Fin 4 ↦ fy i = true)).card : ℤ) - 2) := by
    intro U' W' _ _ _ _ H' hbr' x' y' hna' c1 c2 hcov h1_2 h2_2 d1 d2 hcovY K fx fy hfx hfy hlt
    let Sx := Finset.univ.filter (fun i : Fin 4 ↦ fx i = true)
    by_cases h0 : Sx.card = 0
    · -- No c1-edge on K (under fx): pick w' with H'.adj x' w' ∧ c1 w'
      rcases h1_2 with ⟨w₁, w₂, hne, hw1, hc1, hw2, hc2⟩
      by_cases hw1_on : ∃ i : Fin 4, K.firstW i = w₁
      · -- w₁ is ALREADY K.firstW i! Just flip fx i to true!
        rcases hw1_on with ⟨i₀, hi0⟩
        let fx' := Function.update fx i₀ true
        have hfx_i0 : fx i₀ = false := by
          by_contra hf; have ht : fx i₀ = true := by cases h : fx i₀ <;> simp_all
          have : i₀ ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
          have := Finset.card_pos.mpr ⟨i₀, this⟩; omega
        have hcard1 : (Finset.univ.filter (fun i : Fin 4 ↦ fx' i = true)).card = 1 := by
          have heq : Finset.univ.filter (fun i : Fin 4 ↦ fx' i = true) = {i₀} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, fx']
            by_cases hi : i = i₀
            · subst hi; simp
            · simp only [Function.update_of_ne hi, hi, iff_false]
              intro ht; have : i ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
              have := Finset.card_pos.mpr ⟨i, this⟩; omega
          rw [heq, Finset.card_singleton]
        refine ⟨K, fx', fy, fun i ↦ ?_, hfy, by rw [hcard1]; change Int.natAbs ((1 : ℤ) - 2) < Int.natAbs ((Sx.card : ℤ) - 2); omega, le_refl _⟩
        by_cases hi : i = i₀
        · subst hi; simp [fx', hi0, hc1]
        · simp [fx', Function.update_of_ne hi]; exact hfx i
      · push Not at hw1_on
        obtain ⟨K', j, hj_fw, hfw_o, hlu⟩ := fourFan_add_x_from_zero hbr' hna' K w₁ hw1 hw1_on
        let fx' := Function.update fx j true
        have hcard1 : (Finset.univ.filter (fun i : Fin 4 ↦ fx' i = true)).card = 1 := by
          have heq : Finset.univ.filter (fun i : Fin 4 ↦ fx' i = true) = {j} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, fx']
            by_cases hi : i = j
            · subst hi; simp
            · simp only [Function.update_of_ne hi, hi, iff_false]
              intro ht; have : i ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
              have := Finset.card_pos.mpr ⟨i, this⟩; omega
          rw [heq, Finset.card_singleton]
        refine ⟨K', fx', fy, fun i ↦ ?_, fun i ↦ by rw [hlu i]; exact hfy i,
          by rw [hcard1]; change Int.natAbs ((1 : ℤ) - 2) < Int.natAbs ((Sx.card : ℤ) - 2); omega, le_refl _⟩
        by_cases hi : i = j
        · subst hi; simp [fx', hj_fw, hc1]
        · simp [fx', Function.update_of_ne hi, hfw_o i hi]; exact hfx i
    · -- Sx.card = 1!
      have h1 : Sx.card = 1 := by have hlt' : Sx.card < 2 := hlt; omega
      obtain ⟨i₁, hi1_eq⟩ := Finset.card_eq_one.mp h1
      have hfx_i1 : fx i₁ = true := (Finset.mem_filter.mp (by rw [hi1_eq]; exact Finset.mem_singleton_self i₁ : i₁ ∈ Sx)).2
      have hfx_other : ∀ i ≠ i₁, fx i = false := fun i hi ↦ by
        by_contra hf; have ht : fx i = true := by cases h : fx i <;> simp_all
        have : i ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
        rw [hi1_eq, Finset.mem_singleton] at this; exact hi this
      -- Pick w' ∈ {w₁, w₂} with w' ≠ K.firstW i₁
      rcases h1_2 with ⟨w₁, w₂, hne, hw1, hc1, hw2, hc2⟩
      obtain ⟨w', hw'_adj, hw'_c1, hw'_ne⟩ : ∃ w', H'.adj x' w' ∧ c1 w' ∧ w' ≠ K.firstW i₁ := by
        by_cases h : w₁ = K.firstW i₁
        · exact ⟨w₂, hw2, hc2, fun h2 ↦ hne (h.trans h2.symm)⟩
        · exact ⟨w₁, hw1, hc1, h⟩
      -- If w' = K.firstW j for some j ≠ i₁, just flip fx j to true!
      by_cases hw'_on : ∃ j : Fin 4, K.firstW j = w'
      · rcases hw'_on with ⟨j, hj⟩
        have hji1 : j ≠ i₁ := fun h ↦ hw'_ne (hj.symm.trans (congrArg K.firstW h))
        let fx' := Function.update fx j true
        have hcard2 : (Finset.univ.filter (fun i : Fin 4 ↦ fx' i = true)).card = 2 := by
          have heq : Finset.univ.filter (fun i : Fin 4 ↦ fx' i = true) = {j, i₁} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, fx']
            by_cases hi : i = j
            · subst hi; simp
            · simp only [Function.update_of_ne hi, hi, false_or]
              constructor
              · intro ht; have : i ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
                rwa [hi1_eq, Finset.mem_singleton] at this
              · intro h; rw [h, hfx_i1]
          rw [heq, Finset.card_pair hji1]
        refine ⟨K, fx', fy, fun i ↦ ?_, hfy, by rw [hcard2]; change Int.natAbs ((2 : ℤ) - 2) < Int.natAbs ((Sx.card : ℤ) - 2); omega, le_refl _⟩
        by_cases hi : i = j
        · subst hi; simp [fx', hj, hw'_c1]
        · simp [fx', Function.update_of_ne hi]; exact hfx i
      · push Not at hw'_on
        -- Permute K so that i₁ is at slot 1!
        obtain ⟨K1, fx1, fy1, hK1_fw1, hfx1, hfy1, hfx1_t, hfx1_f, hfy1_card, hnew1⟩ :
            ∃ (K1 : WellFittedFourFan H' x' y') (fx1 fy1 : Fin 4 → Bool),
              c1 (K1.firstW 1) ∧
              (∀ i, if fx1 i then c1 (K1.firstW i) else c2 (K1.firstW i)) ∧
              (∀ i, if fy1 i then d1 (K1.lastU i) else d2 (K1.lastU i)) ∧
              fx1 1 = true ∧ (∀ i ≠ 1, fx1 i = false) ∧
              (Finset.univ.filter (fun i : Fin 4 ↦ fy1 i = true)).card = (Finset.univ.filter (fun i : Fin 4 ↦ fy i = true)).card ∧
              (∀ i : Fin 4, K1.firstW i ≠ w') := by
          have hc1_i1 : c1 (K.firstW i₁) := by simpa [hfx_i1] using hfx i₁
          fin_cases i₁
          · -- i₁ = 0: use K.flip01!
            let p : Fin 4 → Fin 4 := ![1, 0, 2, 3]
            have hp_bij : Function.Bijective p := by decide
            have hp_fw : ∀ i, K.flip01.firstW i = K.firstW (p i) := fun i ↦ by
              fin_cases i
              · exact K.flip01_firstW.1
              · exact K.flip01_firstW.2.1
              · exact K.flip01_firstW.2.2.1
              · exact K.flip01_firstW.2.2.2
            have hp_lu : ∀ i, K.flip01.lastU i = K.lastU (p i) := fun i ↦ by
              fin_cases i
              · exact K.flip01_lastU.1
              · exact K.flip01_lastU.2.1
              · exact K.flip01_lastU.2.2.1
              · exact K.flip01_lastU.2.2.2
            refine ⟨K.flip01, fx ∘ p, fy ∘ p, by rw [hp_fw 1]; exact hc1_i1,
              fun i ↦ by simp only [Function.comp_apply, hp_fw i]; exact hfx (p i),
              fun i ↦ by simp only [Function.comp_apply, hp_lu i]; exact hfy (p i),
              hfx_i1, fun i hi ↦ hfx_other (p i) (by fin_cases i <;> first | exact absurd rfl hi | decide),
              ?_, fun i ↦ by rw [hp_fw i]; exact hw'_on (p i)⟩
            exact Finset.card_bij (fun i _ ↦ p i) (fun i hi ↦ by simp_all) (fun a _ b _ h ↦ hp_bij.1 h)
              (fun b hb ↦ by rcases hp_bij.2 b with ⟨a, rfl⟩; exact ⟨a, by simp_all, rfl⟩)
          · -- i₁ = 1: K itself!
            exact ⟨K, fx, fy, hc1_i1, hfx, hfy, hfx_i1, hfx_other, rfl, hw'_on⟩
          · -- i₁ = 2: K.swap12!
            let p : Fin 4 → Fin 4 := ![0, 2, 1, 3]
            have hp_bij : Function.Bijective p := by decide
            have hp_fw : ∀ i, K.swap12.firstW i = K.firstW (p i) := fun i ↦ by fin_cases i <;> rfl
            have hp_lu : ∀ i, K.swap12.lastU i = K.lastU (p i) := fun i ↦ by fin_cases i <;> rfl
            refine ⟨K.swap12, fx ∘ p, fy ∘ p, hc1_i1,
              fun i ↦ by simp only [Function.comp_apply, hp_fw i]; exact hfx (p i),
              fun i ↦ by simp only [Function.comp_apply, hp_lu i]; exact hfy (p i),
              hfx_i1, fun i hi ↦ hfx_other (p i) (by fin_cases i <;> first | exact absurd rfl hi | decide),
              ?_, fun i ↦ by rw [hp_fw i]; exact hw'_on (p i)⟩
            exact Finset.card_bij (fun i _ ↦ p i) (fun i hi ↦ by simp_all) (fun a _ b _ h ↦ hp_bij.1 h)
              (fun b hb ↦ by rcases hp_bij.2 b with ⟨a, rfl⟩; exact ⟨a, by simp_all, rfl⟩)
          · -- i₁ = 3: K.swap13!
            let p : Fin 4 → Fin 4 := ![0, 3, 2, 1]
            have hp_bij : Function.Bijective p := by decide
            have hp_fw : ∀ i, K.swap13.firstW i = K.firstW (p i) := fun i ↦ by fin_cases i <;> rfl
            have hp_lu : ∀ i, K.swap13.lastU i = K.lastU (p i) := fun i ↦ by fin_cases i <;> rfl
            refine ⟨K.swap13, fx ∘ p, fy ∘ p, hc1_i1,
              fun i ↦ by simp only [Function.comp_apply, hp_fw i]; exact hfx (p i),
              fun i ↦ by simp only [Function.comp_apply, hp_lu i]; exact hfy (p i),
              hfx_i1, fun i hi ↦ hfx_other (p i) (by fin_cases i <;> first | exact absurd rfl hi | decide),
              ?_, fun i ↦ by rw [hp_fw i]; exact hw'_on (p i)⟩
            exact Finset.card_bij (fun i _ ↦ p i) (fun i hi ↦ by simp_all) (fun a _ b _ h ↦ hp_bij.1 h)
              (fun b hb ↦ by rcases hp_bij.2 b with ⟨a, rfl⟩; exact ⟨a, by simp_all, rfl⟩)
        -- Now apply fourFan_add_x_avoid_P1 to K1 and w'!
        rcases fourFan_add_x_avoid_P1 hbr' hna' K1 w' hw'_adj hnew1 with
          ⟨K', j, hj1, hfw_pair, hfw_o, hlu⟩ | ⟨u_new, h5⟩
        · let fx' := Function.update fx1 j true
          have hcard2 : (Finset.univ.filter (fun i : Fin 4 ↦ fx' i = true)).card = 2 := by
            have heq : Finset.univ.filter (fun i : Fin 4 ↦ fx' i = true) = {j, 1} := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, fx']
              by_cases hi : i = j
              · subst hi; simp
              · simp only [Function.update_of_ne hi, hi, false_or]
                by_cases h1' : i = 1
                · subst h1'; simp [hfx1_t]
                · simp [hfx1_f i h1', h1']
            rw [heq, Finset.card_pair hj1]
          refine ⟨K', fx', fy1, fun i ↦ ?_, fun i ↦ by rw [hlu i]; exact hfy1 i,
            by rw [hcard2]; change Int.natAbs ((2 : ℤ) - 2) < Int.natAbs ((Sx.card : ℤ) - 2); omega,
            by rw [hfy1_card]⟩
          by_cases hij : i = j
          · subst hij; simp only [fx', Function.update_self, ↓reduceIte]
            rcases hfw_pair with ⟨_, h⟩ | ⟨_, h⟩
            · rw [h]; exact hw'_c1
            · rw [h]; exact hK1_fw1
          · simp only [fx', Function.update_of_ne hij]
            by_cases hi1 : i = 1
            · subst hi1; simp only [hfx1_t, ↓reduceIte]
              rcases hfw_pair with ⟨h, _⟩ | ⟨h, _⟩
              · rw [h]; exact hK1_fw1
              · rw [h]; exact hw'_c1
            · rw [hfw_o i hi1 hij]; exact hfx1 i
        · -- 5-fan outcome! Pick b_new for u_new, then use exists_drop_slot_fin4 to pick j ≠ 1!
          -- First get H'.adj u_new y' from h5 0!
          obtain ⟨K_tmp, _, _, hlu_tmp, _⟩ := h5 0 (by decide)
          have hu_new_adj : H'.adj u_new y' := hlu_tmp ▸ K_tmp.lastU_adj 0
          let b_new : Bool := decide (d1 u_new)
          have hb_new : if b_new then d1 u_new else d2 u_new := by
            by_cases hd : d1 u_new
            · simp [b_new, hd]
            · simp only [b_new, hd, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact (hcovY u_new hu_new_adj).resolve_left hd
          obtain ⟨j, hj1, hj_le⟩ := exists_drop_slot_fin4 fy1 b_new
          obtain ⟨K', hfw_pair, hfw_o, hlu_j, hlu_o⟩ := h5 j hj1
          let fx' := Function.update fx1 j true
          let fy' := Function.update fy1 j b_new
          have hcard2 : (Finset.univ.filter (fun i : Fin 4 ↦ fx' i = true)).card = 2 := by
            have heq : Finset.univ.filter (fun i : Fin 4 ↦ fx' i = true) = {j, 1} := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, fx']
              by_cases hi : i = j
              · subst hi; simp
              · simp only [Function.update_of_ne hi, hi, false_or]
                by_cases h1' : i = 1
                · subst h1'; simp [hfx1_t]
                · simp [hfx1_f i h1', h1']
            rw [heq, Finset.card_pair hj1]
          refine ⟨K', fx', fy', fun i ↦ ?_, fun i ↦ ?_,
            by rw [hcard2]; change Int.natAbs ((2 : ℤ) - 2) < Int.natAbs ((Sx.card : ℤ) - 2); omega,
            by rw [← hfy1_card]; exact hj_le⟩
          · by_cases hij : i = j
            · subst hij; simp only [fx', Function.update_self, ↓reduceIte]
              rcases hfw_pair with ⟨_, h⟩ | ⟨_, h⟩
              · rw [h]; exact hw'_c1
              · rw [h]; exact hK1_fw1
            · simp only [fx', Function.update_of_ne hij]
              by_cases hi1 : i = 1
              · subst hi1; simp only [hfx1_t, ↓reduceIte]
                rcases hfw_pair with ⟨h, _⟩ | ⟨h, _⟩
                · rw [h]; exact hK1_fw1
                · rw [h]; exact hw'_c1
              · rw [hfw_o i hi1 hij]; exact hfx1 i
          · by_cases hij : i = j
            · subst hij; simp only [fy', Function.update_self, hlu_j]; exact hb_new
            · simp only [fy', Function.update_of_ne hij, hlu_o i hij]; exact hfy1 i
  -- Now run strong induction on nx + ny!
  suffices hmain : ∀ (M : ℕ) (K : WellFittedFourFan H x y) (fx fy : Fin 4 → Bool),
      (∀ i, if fx i then cX₁ (K.firstW i) else cX₂ (K.firstW i)) →
      (∀ i, if fy i then cY₁ (K.lastU i) else cY₂ (K.lastU i)) →
      Int.natAbs (((Finset.univ.filter (fun i : Fin 4 ↦ fx i = true)).card : ℤ) - 2) +
      Int.natAbs (((Finset.univ.filter (fun i : Fin 4 ↦ fy i = true)).card : ℤ) - 2) ≤ M →
      ∃ (K' : WellFittedFourFan H x y) (fx' fy' : Fin 4 → Bool),
        (∀ i, if fx' i then cX₁ (K'.firstW i) else cX₂ (K'.firstW i)) ∧
        (∀ i, if fy' i then cY₁ (K'.lastU i) else cY₂ (K'.lastU i)) ∧
        (Finset.univ.filter (fun i : Fin 4 ↦ fx' i = true)).card = 2 ∧
        (Finset.univ.filter (fun i : Fin 4 ↦ fy' i = true)).card = 2 by
    let fx0 : Fin 4 → Bool := fun i ↦ decide (cX₁ (K₀.firstW i))
    let fy0 : Fin 4 → Bool := fun i ↦ decide (cY₁ (K₀.lastU i))
    exact hmain _ K₀ fx0 fy0
      (fun i ↦ by
        by_cases h : cX₁ (K₀.firstW i)
        · simp [fx0, h]
        · simp only [fx0, h, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact (hcX_cov _ (K₀.firstW_adj i)).resolve_left h)
      (fun i ↦ by
        by_cases h : cY₁ (K₀.lastU i)
        · simp [fy0, h]
        · simp only [fy0, h, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact (hcY_cov _ (K₀.lastU_adj i)).resolve_left h)
      (le_refl _)
  intro M
  induction M with
  | zero =>
    intro K fx fy hfx hfy hle
    exact ⟨K, fx, fy, hfx, hfy, by omega, by omega⟩
  | succ M ih =>
    intro K fx fy hfx hfy hle
    let cx := (Finset.univ.filter (fun i : Fin 4 ↦ fx i = true)).card
    let cy := (Finset.univ.filter (fun i : Fin 4 ↦ fy i = true)).card
    have hcx_le4 : cx ≤ 4 := (Finset.card_le_univ _).trans (by simp)
    have hcy_le4 : cy ≤ 4 := (Finset.card_le_univ _).trans (by simp)
    have hnot_card : ∀ (f : Fin 4 → Bool),
        (Finset.univ.filter (fun i : Fin 4 ↦ (!f i) = true)).card = 4 - (Finset.univ.filter (fun i : Fin 4 ↦ f i = true)).card := by
      intro f
      have hdisj : Disjoint (Finset.univ.filter (fun i : Fin 4 ↦ (!f i) = true)) (Finset.univ.filter (fun i : Fin 4 ↦ f i = true)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; rw [h2] at h1; simp at h1
      have hunion : Finset.univ.filter (fun i : Fin 4 ↦ (!f i) = true) ∪ Finset.univ.filter (fun i : Fin 4 ↦ f i = true) = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases f i <;> simp
      have := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at this; omega
    by_cases hcx_lt : cx < 2
    · obtain ⟨K', fx', fy', hfx', hfy', hlt', hle'⟩ :=
        himprove_x hbr hnotadj cX₁ cX₂ hcX_cov hcX1_2 hcX2_2 cY₁ cY₂ hcY_cov K fx fy hfx hfy hcx_lt
      exact ih K' fx' fy' hfx' hfy' (by omega)
    · by_cases hcx_gt : 2 < cx
      · let fx_neg : Fin 4 → Bool := fun i ↦ !fx i
        have hlt_neg : (Finset.univ.filter (fun i : Fin 4 ↦ fx_neg i = true)).card < 2 := by
          rw [hnot_card fx]; omega
        obtain ⟨K', fx', fy', hfx', hfy', hlt', hle'⟩ :=
          himprove_x hbr hnotadj cX₂ cX₁ (fun w hw ↦ (hcX_cov w hw).symm) hcX2_2 hcX1_2 cY₁ cY₂ hcY_cov
            K fx_neg fy (fun i ↦ by cases h : fx i <;> simpa [fx_neg, h] using hfx i) hfy hlt_neg
        have hcard_eq : (Finset.univ.filter (fun i : Fin 4 ↦ (!fx' i) = true)).card =
            4 - (Finset.univ.filter (fun i : Fin 4 ↦ fx' i = true)).card := hnot_card fx'
        have hle4' : (Finset.univ.filter (fun i : Fin 4 ↦ fx' i = true)).card ≤ 4 := (Finset.card_le_univ _).trans (by simp)
        have hnat_eq : Int.natAbs (((Finset.univ.filter (fun i : Fin 4 ↦ (!fx' i) = true)).card : ℤ) - 2) =
            Int.natAbs (((Finset.univ.filter (fun i : Fin 4 ↦ fx' i = true)).card : ℤ) - 2) := by
          rw [hcard_eq]; omega
        have hnat_old : Int.natAbs (((Finset.univ.filter (fun i : Fin 4 ↦ fx_neg i = true)).card : ℤ) - 2) =
            Int.natAbs ((cx : ℤ) - 2) := by
          change Int.natAbs (((Finset.univ.filter (fun i : Fin 4 ↦ (!fx i) = true)).card : ℤ) - 2) = _
          rw [hnot_card fx]; omega
        exact ih K' (fun i ↦ !fx' i) fy'
          (fun i ↦ by cases h : fx' i <;> simpa [h] using hfx' i) hfy' (by omega)
      · by_cases hcy_lt : cy < 2
        · -- Improve y-balance via H.dual!
          have hbr_d : H.dual.IsBrace := isBrace_dual hbr
          have hna_d : ¬ H.dual.adj y x := hnotadj
          obtain ⟨Kd', fy', fx', hfy', hfx', hlt', hle'⟩ :=
            himprove_x hbr_d hna_d cY₁ cY₂ hcY_cov hcY1_2 hcY2_2 cX₁ cX₂ hcX_cov
              K.dual fy fx
              (fun i ↦ by rw [K.dual_firstW]; exact hfy i)
              (fun i ↦ by rw [K.dual_lastU]; exact hfx i) hcy_lt
          let K'' : WellFittedFourFan H x y := Kd'.dual
          have hfw'' : ∀ i, K''.firstW i = Kd'.lastU i := Kd'.dual_firstW
          have hlu'' : ∀ i, K''.lastU i = Kd'.firstW i := Kd'.dual_lastU
          exact ih K'' fx' fy'
            (fun i ↦ by rw [hfw'' i]; exact hfx' i)
            (fun i ↦ by rw [hlu'' i]; exact hfy' i) (by omega)
        · by_cases hcy_gt : 2 < cy
          · have hbr_d : H.dual.IsBrace := isBrace_dual hbr
            have hna_d : ¬ H.dual.adj y x := hnotadj
            let fy_neg : Fin 4 → Bool := fun i ↦ !fy i
            have hlt_neg : (Finset.univ.filter (fun i : Fin 4 ↦ fy_neg i = true)).card < 2 := by
              rw [hnot_card fy]; omega
            obtain ⟨Kd', fy', fx', hfy', hfx', hlt', hle'⟩ :=
              himprove_x hbr_d hna_d cY₂ cY₁ (fun u hu ↦ (hcY_cov u hu).symm) hcY2_2 hcY1_2 cX₁ cX₂ hcX_cov
                K.dual fy_neg fx
                (fun i ↦ by rw [K.dual_firstW]; cases h : fy i <;> simpa [fy_neg, h] using hfy i)
                (fun i ↦ by rw [K.dual_lastU]; exact hfx i) hlt_neg
            have hcard_eq := hnot_card fy'
            have hle4' : (Finset.univ.filter (fun i : Fin 4 ↦ fy' i = true)).card ≤ 4 := (Finset.card_le_univ _).trans (by simp)
            have hnat_eq : Int.natAbs (((Finset.univ.filter (fun i : Fin 4 ↦ (!fy' i) = true)).card : ℤ) - 2) =
                Int.natAbs (((Finset.univ.filter (fun i : Fin 4 ↦ fy' i = true)).card : ℤ) - 2) := by
              rw [hcard_eq]; omega
            have hnat_old : Int.natAbs (((Finset.univ.filter (fun i : Fin 4 ↦ fy_neg i = true)).card : ℤ) - 2) =
                Int.natAbs ((cy : ℤ) - 2) := by
              change Int.natAbs (((Finset.univ.filter (fun i : Fin 4 ↦ (!fy i) = true)).card : ℤ) - 2) = _
              rw [hnot_card fy]; omega
            let K'' : WellFittedFourFan H x y := Kd'.dual
            have hfw'' : ∀ i, K''.firstW i = Kd'.lastU i := Kd'.dual_firstW
            have hlu'' : ∀ i, K''.lastU i = Kd'.firstW i := Kd'.dual_lastU
            exact ih K'' fx' (fun i ↦ !fy' i)
              (fun i ↦ by rw [hfw'' i]; exact hfx' i)
              (fun i ↦ by rw [hlu'' i]; cases h : fy' i <;> simpa [h] using hfy' i) (by omega)
          · exact ⟨K, fx, fy, hfx, hfy, by omega, by omega⟩

end Case5Lemma49Proof

end MathLean.Erdos151.D5.BicBoth

-- === Merged from hbicBoth_caseB_case5_part6.lean ===
namespace MathLean.Erdos151.D5.BicBoth

open MathLean.Erdos151.C1 MathLean.Erdos151.C3 MathLean.Erdos151.C4
open MathLean.Erdos151.D1 MathLean.Erdos151.D2 MathLean.Erdos151.D3 MathLean.Erdos151.D4
open MathLean.Erdos151.D5 MathLean.Erdos151.D5.SphereMap MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.CaseB2 MathLean.Erdos151.D5.BicW MathLean.Erdos151.D5.BicWCaseB

/-! ## Case 5 Part 6: Universal `H29i` killer + General McCuaig Lemma 44 + Special Subcase (4-Fan) -/

section H29iKiller

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- **Universal `H29i` killer (`H34b`, `H34d`, `H35f`):**
In `G` with bicBoth frame `{u₀, u₁, u₂} × {w₀, w₁, w₂}`, if `fU = ![u₀, u₂, a]`,
`fW = ![b, w₁, w₀]`, `M0 : MatchedChain G pmG u₀ b`, `M1 : MatchedChain G pmG u₂ w₁`,
`M2 : MatchedChain G pmG a w₀`, `L10 : AltChain G pmG u₂ b`, `L20 : AltChain G pmG a b`,
`L21 : AltChain G pmG a w₁`, all internally disjoint from each other and from `{u₀, u₂, a}`,
then `G` has a `K_{3,3}` bisubdivision and is not Pfaffian. -/
theorem not_pfaffian_bicBoth_H29i {G : BipGraph U W}
    (hpf : HasBipartitePfaffianSigning G)
    (u₀ u₂ a : U) (w₀ w₁ b : W)
    (hu02 : u₀ ≠ u₂) (hu0a : u₀ ≠ a) (hu2a : u₂ ≠ a)
    (hw01 : w₀ ≠ w₁) (hw0b : w₀ ≠ b) (hw1b : w₁ ≠ b)
    (hadj00 : G.adj u₀ w₀) (hadj01 : G.adj u₀ w₁) (hadj20 : G.adj u₂ w₀)
    (pmG : U ≃ W) (hpmG : ∀ u, G.adj u (pmG u))
    (M0 M1 M2 : List U)
    (hM0 : MatchedChain G pmG u₀ b M0)
    (hM1 : MatchedChain G pmG u₂ w₁ M1)
    (hM2 : MatchedChain G pmG a w₀ M2)
    (L10 L20 L21 : List U)
    (hL10 : AltChain G pmG u₂ b L10)
    (hL20 : AltChain G pmG a b L20)
    (hL21 : AltChain G pmG a w₁ L21)
    (hM0_av : ∀ v ∈ M0, v ≠ u₀ ∧ v ≠ u₂ ∧ v ≠ a)
    (hM1_av : ∀ v ∈ M1, v ≠ u₀ ∧ v ≠ u₂ ∧ v ≠ a)
    (hM2_av : ∀ v ∈ M2, v ≠ u₀ ∧ v ≠ u₂ ∧ v ≠ a)
    (hL10_av : ∀ v ∈ L10, v ≠ u₀ ∧ v ≠ u₂ ∧ v ≠ a)
    (hL20_av : ∀ v ∈ L20, v ≠ u₀ ∧ v ≠ u₂ ∧ v ≠ a)
    (hL21_av : ∀ v ∈ L21, v ≠ u₀ ∧ v ≠ u₂ ∧ v ≠ a)
    (hM0_M1 : ∀ v ∈ M0, v ∉ M1) (hM0_M2 : ∀ v ∈ M0, v ∉ M2) (hM1_M2 : ∀ v ∈ M1, v ∉ M2)
    (hM0_10 : ∀ v ∈ M0, v ∉ L10) (hM0_20 : ∀ v ∈ M0, v ∉ L20) (hM0_21 : ∀ v ∈ M0, v ∉ L21)
    (hM1_10 : ∀ v ∈ M1, v ∉ L10) (hM1_20 : ∀ v ∈ M1, v ∉ L20) (hM1_21 : ∀ v ∈ M1, v ∉ L21)
    (hM2_10 : ∀ v ∈ M2, v ∉ L10) (hM2_20 : ∀ v ∈ M2, v ∉ L20) (hM2_21 : ∀ v ∈ M2, v ∉ L21)
    (h10_20 : ∀ v ∈ L10, v ∉ L20) (h10_21 : ∀ v ∈ L10, v ∉ L21) (h20_21 : ∀ v ∈ L20, v ∉ L21) :
    False := by
  let fU : Fin 3 → U := ![u₀, u₂, a]
  let fW : Fin 3 → W := ![b, w₁, w₀]
  have hfU_inj : Function.Injective fU := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [fU] at hij ⊢
    all_goals first
      | exact absurd hij hu02 | exact absurd hij.symm hu02
      | exact absurd hij hu0a | exact absurd hij.symm hu0a
      | exact absurd hij hu2a | exact absurd hij.symm hu2a
  have hfW_inj : Function.Injective fW := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [fW] at hij ⊢
    all_goals first
      | exact absurd hij hw1b.symm | exact absurd hij.symm hw1b.symm
      | exact absurd hij hw0b.symm | exact absurd hij.symm hw0b.symm
      | exact absurd hij hw01.symm | exact absurd hij.symm hw01.symm
  have hnot_range : ∀ v, v ≠ u₀ ∧ v ≠ u₂ ∧ v ≠ a → v ∉ Set.range fU := by
    intro v ⟨h0, h1, h2⟩ ⟨i, hi⟩
    fin_cases i <;> simp [fU] at hi
    · exact h0 hi.symm
    · exact h1 hi.symm
    · exact h2 hi.symm
  let M_int : Fin 3 → List U := ![M0, M1, M2]
  let Ls : Fin 3 → Fin 3 → List U := fun i j ↦
    match i, j with
    | 0, 1 => []
    | 0, 2 => []
    | 1, 0 => L10
    | 1, 2 => []
    | 2, 0 => L20
    | 2, 1 => L21
    | _, _ => []
  exact not_pfaffian_of_k33_bisubdivision ((M_int 0).length + (M_int 1).length + (M_int 2).length)
    hpf pmG hpmG fU fW hfU_inj hfW_inj M_int
    (fun i ↦ by fin_cases i; exact hM0; exact hM1; exact hM2)
    Ls
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · change AltChain G pmG u₀ w₁ []
        exact ⟨List.nodup_nil, fun _ ↦ hadj01, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · change AltChain G pmG u₀ w₀ []
        exact ⟨List.nodup_nil, fun _ ↦ hadj00, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · exact hL10
      · exact absurd rfl hij
      · change AltChain G pmG u₂ w₀ []
        exact ⟨List.nodup_nil, fun _ ↦ hadj20, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · exact hL20
      · exact hL21
      · exact absurd rfl hij)
    (fun i v hv ↦ by
      fin_cases i
      · exact hnot_range v (hM0_av v hv)
      · exact hnot_range v (hM1_av v hv)
      · exact hnot_range v (hM2_av v hv))
    (fun i j hij v hv ↦ by
      fin_cases i <;> fin_cases j <;> simp [Ls] at hv
      · exact hnot_range v (hL10_av v hv)
      · exact hnot_range v (hL20_av v hv)
      · exact hnot_range v (hL21_av v hv))
    (fun i₁ i₂ hne v hv1 hv2 ↦ by
      fin_cases i₁ <;> fin_cases i₂ <;> simp [M_int] at hv1 hv2
      · exact hne rfl
      · exact hM0_M1 v hv1 hv2
      · exact hM0_M2 v hv1 hv2
      · exact hM0_M1 v hv2 hv1
      · exact hne rfl
      · exact hM1_M2 v hv1 hv2
      · exact hM0_M2 v hv2 hv1
      · exact hM1_M2 v hv2 hv1
      · exact hne rfl)
    (fun i j₁ j₂ hne v hv1 hv2 ↦ by
      fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> simp [M_int, Ls] at hv1 hv2
      · exact hM0_10 v hv1 hv2
      · exact hM0_20 v hv1 hv2
      · exact hM0_21 v hv1 hv2
      · exact hM1_10 v hv1 hv2
      · exact hM1_20 v hv1 hv2
      · exact hM1_21 v hv1 hv2
      · exact hM2_10 v hv1 hv2
      · exact hM2_20 v hv1 hv2
      · exact hM2_21 v hv1 hv2)
    (fun i₁ j₁ i₂ j₂ _ _ hne v hv1 hv2 ↦ by
      fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> simp [Ls] at hv1 hv2
      · exact hne (Prod.ext rfl rfl)
      · exact h10_20 v hv1 hv2
      · exact h10_21 v hv1 hv2
      · exact h10_20 v hv2 hv1
      · exact hne (Prod.ext rfl rfl)
      · exact h20_21 v hv1 hv2
      · exact h10_21 v hv2 hv1
      · exact h20_21 v hv2 hv1
      · exact hne (Prod.ext rfl rfl))
    rfl

end H29iKiller

/-! ### General McCuaig Lemma 44 for non-adjacent, non-cofacial `x ∈ U, y ∈ W` -/

section Lemma44XY

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- **McCuaig Lemma 44 (general `x ∈ U, y ∈ W` non-adjacent, non-cofacial):**
Let `C` be a `pm`-alternating cycle in a planar brace `(H, M)` with `uC 0 = x` and `wC t = y`
(`1 ≤ t < n`, `¬ H.adj x y`, `x` and `y` not cofacial in `M`).
On **either** side `s : ZMod 2` of `C`, there is a `pm`-alternating ear path strictly on side `s`
connecting the two internal arcs of `C` between `x` and `y`:
- Arc A: `U_A = {uC i | 1 ≤ i < t}`, `W_A = {wC j | 1 ≤ j < t}`,
- Arc B: `U_B = {uC i | t ≤ i < n}`, `W_B = {wC j | t < j ∨ j = 0}`. -/
theorem mccuaig_lemma44_xy {H : BipGraph U W} (hbr : H.IsBrace)
    (M : SphereBipMap H) (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    (n : ℕ) (hn : 2 ≤ n) (t : ℕ) (ht1 : 1 ≤ t) (htn : t < n)
    (uC : Fin n → U) (wC : Fin n → W)
    (huC_inj : Function.Injective uC) (hwC_inj : Function.Injective wC)
    (hpmC : ∀ r : Fin n, pm (uC r) = wC r)
    (hadj_next : ∀ r : Fin n, H.adj (uC r) (wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (hnonadj : ¬ H.adj (uC ⟨0, by omega⟩) (wC ⟨t, htn⟩))
    (hnc : ¬ ∃ (d1 d2 : Dart H), d1.tail = Sum.inl (uC ⟨0, by omega⟩) ∧
      d2.tail = Sum.inr (wC ⟨t, htn⟩) ∧ M.faceOf d1 = M.faceOf d2)
    (xC : SphereMap.Edge H → ZMod 2)
    (hxC_iff : ∀ d : Dart H, xC d.edge ≠ 0 ↔
      ∃ r : Fin n, d.1.1 = (uC r, wC r) ∨
        d.1.1 = (uC r, wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (S : M.F → ZMod 2)
    (hS_rev : ∀ d : Dart H, xC d.edge = 0 → S (M.faceOf (Dart.rev d)) = S (M.faceOf d))
    (hS_rev_C : ∀ d : Dart H, xC d.edge ≠ 0 → S (M.faceOf (Dart.rev d)) ≠ S (M.faceOf d))
    (hS_avoid : ∀ (K : Set (U ⊕ W)), (∀ d : Dart H, xC d.edge ≠ 0 → d.tail ∈ K) →
      ∀ {v1 v2 : U ⊕ W}, BipReachAvoiding H K v1 v2 →
      ∀ d1 d2 : Dart H, d1.tail = v1 → d2.tail = v2 → S (M.faceOf d1) = S (M.faceOf d2))
    (s : ZMod 2) :
    (∃ (i j : Fin n) (L : List U), 1 ≤ i.val ∧ i.val < t ∧ (t < j.val ∨ j.val = 0) ∧
      AltChain H pm (uC i) (wC j) L ∧ (∀ u ∈ L, ∀ r : Fin n, u ≠ uC r) ∧
      (∀ u ∈ L, ∀ d : Dart H, d.tail = Sum.inl u → S (M.faceOf d) = s) ∧
      (L = [] → ∃ d : Dart H, d.1.1 = (uC i, wC j) ∧ S (M.faceOf d) = s)) ∨
    (∃ (i j : Fin n) (L : List U), t ≤ i.val ∧ 1 ≤ j.val ∧ j.val < t ∧
      AltChain H pm (uC i) (wC j) L ∧ (∀ u ∈ L, ∀ r : Fin n, u ≠ uC r) ∧
      (∀ u ∈ L, ∀ d : Dart H, d.tail = Sum.inl u → S (M.faceOf d) = s) ∧
      (L = [] → ∃ d : Dart H, d.1.1 = (uC i, wC j) ∧ S (M.faceOf d) = s)) := by
  classical
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨hno_AB, hno_BA⟩
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  let ft : Fin n := ⟨t, htn⟩
  let x : U := uC f0
  let y : W := wC ft
  have hcardU_ge : n ≤ Fintype.card U := by
    have := Fintype.card_le_of_injective uC huC_inj; simpa using this
  -- Note: t ≥ 2 because ¬ H.adj x y and H.adj (uC 0) (wC 1)!
  have ht2 : 2 ≤ t := by
    by_contra hlt
    have ht_eq : t = 1 := by omega
    have h1 : (⟨(f0.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ft :=
      Fin.ext (by dsimp [f0, ft]; rw [ht_eq]; exact Nat.mod_eq_of_lt (by omega))
    have hadj := hadj_next f0
    rw [h1] at hadj
    exact hnonadj hadj
  let VC : Set (U ⊕ W) := { v | (∃ r : Fin n, v = Sum.inl (uC r)) ∨ (∃ r : Fin n, v = Sum.inr (wC r)) }
  have hVC_cover : ∀ d : Dart H, xC d.edge ≠ 0 → d.tail ∈ VC := by
    intro d hd
    rcases (hxC_iff d).mp hd with ⟨r, h | h⟩ <;>
    · rcases hd0 : d with ⟨⟨⟨u, w⟩, b⟩, _⟩
      rw [hd0] at h; dsimp at h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      cases b
      · exact Or.inl ⟨r, rfl⟩
      · exact Or.inr ⟨_, rfl⟩
  have hu_sameS : ∀ u : U, (∀ r : Fin n, u ≠ uC r) →
      ∀ d₁ d₂ : Dart H, d₁.tail = Sum.inl u → d₂.tail = Sum.inl u → S (M.faceOf d₁) = S (M.faceOf d₂) := by
    intro u hu d₁ d₂ h1 h2
    apply hS_avoid VC hVC_cover (BipReachAvoiding.refl (by
      rintro (⟨r, hr⟩ | ⟨r, hr⟩)
      · exact hu r (Sum.inl.inj hr)
      · exact Sum.inl_ne_inr hr)) d₁ d₂ h1 h2
  have hpm_sameS : ∀ u : U, (∀ r : Fin n, u ≠ uC r) →
      ∀ d₁ d₂ : Dart H, d₁.tail = Sum.inl u → d₂.tail = Sum.inr (pm u) → S (M.faceOf d₁) = S (M.faceOf d₂) := by
    intro u hu d₁ d₂ h1 h2
    have hnotU : Sum.inl u ∉ VC := by rintro (⟨r, hr⟩ | ⟨r, hr⟩); exact hu r (Sum.inl.inj hr); exact Sum.inl_ne_inr hr
    have hnotW : Sum.inr (pm u) ∉ VC := by
      rintro (⟨r, hr⟩ | ⟨r, hr⟩)
      · exact Sum.inr_ne_inl hr
      · exact hu r (pm.injective ((Sum.inr.inj hr).trans (hpmC r).symm))
    exact hS_avoid VC hVC_cover (BipReachAvoiding.stepU (BipReachAvoiding.refl hnotU) (hpm u) hnotW) d₁ d₂ h1 h2
  have hadj_sameS : ∀ u : U, (∀ r : Fin n, u ≠ uC r) → ∀ w : W, (∀ r : Fin n, w ≠ wC r) → H.adj u w →
      ∀ d₁ d₂ : Dart H, d₁.tail = Sum.inl u → d₂.tail = Sum.inr w → S (M.faceOf d₁) = S (M.faceOf d₂) := by
    intro u hu w hw hadj d₁ d₂ h1 h2
    have hnotU : Sum.inl u ∉ VC := by rintro (⟨r, hr⟩ | ⟨r, hr⟩); exact hu r (Sum.inl.inj hr); exact Sum.inl_ne_inr hr
    have hnotW : Sum.inr w ∉ VC := by rintro (⟨r, hr⟩ | ⟨r, hr⟩); exact Sum.inr_ne_inl hr; exact hw r (Sum.inr.inj hr)
    exact hS_avoid VC hVC_cover (BipReachAvoiding.stepU (BipReachAvoiding.refl hnotU) hadj hnotW) d₁ d₂ h1 h2
  let du : U → Dart H := fun u ↦ ⟨((u, pm u), false), hpm u⟩
  let Side_U : Finset U := Finset.univ.filter (fun u ↦ (∀ r : Fin n, u ≠ uC r) ∧ S (M.faceOf (du u)) = s)
  have hSide_all : ∀ u ∈ Side_U, ∀ d : Dart H, d.tail = Sum.inl u → S (M.faceOf d) = s := by
    intro u hu d hd
    have h := (Finset.mem_filter.mp hu).2
    rw [hu_sameS u h.1 d (du u) hd rfl, h.2]
  have hSide_adj_Side : ∀ u ∈ Side_U, ∀ v : U, (∀ r : Fin n, v ≠ uC r) → H.adj u (pm v) → v ∈ Side_U := by
    intro u hu v hv hadj
    have hu' := (Finset.mem_filter.mp hu).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, ?_⟩
    have hvW : ∀ r : Fin n, pm v ≠ wC r := fun r h ↦ hv r (pm.injective (h.trans (hpmC r).symm))
    have h1 := hadj_sameS u hu'.1 (pm v) hvW hadj (du u) (Dart.rev (du v)) rfl rfl
    have h2 := hpm_sameS v hv (du v) (Dart.rev (du v)) rfl rfl
    rw [h2, ← h1, hu'.2]
  have hSide_adj_rev : ∀ u : U, (∀ r : Fin n, u ≠ uC r) → ∀ v ∈ Side_U, H.adj u (pm v) → u ∈ Side_U := by
    intro u hu v hv hadj
    have hv' := (Finset.mem_filter.mp hv).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, ?_⟩
    have hvW : ∀ r : Fin n, pm v ≠ wC r := fun r h ↦ hv'.1 r (pm.injective (h.trans (hpmC r).symm))
    have h1 := hadj_sameS u hu (pm v) hvW hadj (du u) (Dart.rev (du v)) rfl rfl
    have h2 := hpm_sameS v hv'.1 (du v) (Dart.rev (du v)) rfl rfl
    rw [h1, ← h2, hv'.2]
  let DReach : U → U → Prop := fun a b ↦
    ∃ (L : List U) (hne : L ≠ []), L.Nodup ∧ (∀ v ∈ L, v ∈ Side_U) ∧
      L[0]'(List.length_pos_of_ne_nil hne) = a ∧
      L[L.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega) = b ∧
      ∀ i (hi : i + 1 < L.length), H.adj (L[i]'(by omega)) (pm (L[i + 1]'hi))
  have hDReach_refl : ∀ u ∈ Side_U, DReach u u := fun u hu ↦
    ⟨[u], List.cons_ne_nil _ _, List.nodup_singleton _, fun v hv ↦ by rw [List.mem_singleton] at hv; rwa [hv],
      rfl, rfl, fun i hi ↦ by simp at hi⟩
  have hDReach_step : ∀ {a b c : U}, DReach a b → c ∈ Side_U → H.adj b (pm c) → DReach a c := by
    intro a b c ⟨L, hne, hnd, hmem, h0, hlast, hst⟩ hc hadj
    by_cases hcin : c ∈ L
    · let idx := L.idxOf c
      have hidx : idx < L.length := List.idxOf_lt_length_of_mem hcin
      refine ⟨L.take (idx + 1), (by
          intro h; have h0' : (L.take (idx + 1)).length = 0 := by rw [h]; rfl
          rw [List.length_take_of_le (by omega)] at h0'; omega),
        hnd.take, fun v hv ↦ hmem v (List.mem_of_mem_take hv), ?_, ?_, ?_⟩
      · rw [List.getElem_take]; exact h0
      · rw [List.getElem_take, getElem_eq_of_eq L (by rw [List.length_take_of_le (by omega)]; omega) hidx
            (by rw [List.length_take_of_le (by omega)]; omega)]
        exact List.getElem_idxOf hidx
      · intro i hi; rw [List.length_take_of_le (by omega)] at hi
        rw [List.getElem_take, List.getElem_take]; exact hst i (by omega)
    · refine ⟨L ++ [c], by simp, List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, fun v hv z hz h ↦ by
          rw [List.mem_singleton] at hz; subst hz; subst h; exact hcin hv⟩,
        fun v hv ↦ by rcases List.mem_append.mp hv with h1 | h2; exact hmem v h1; rw [List.mem_singleton] at h2; rwa [h2],
        ?_, ?_, ?_⟩
      · rw [List.getElem_append_left (List.length_pos_of_ne_nil hne)]; exact h0
      · rw [List.getElem_append_right (by simp)]; simp
      · intro i hi; simp only [List.length_append, List.length_singleton] at hi
        by_cases h1 : i + 1 < L.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]; exact hst i h1
        · have hi_eq : i = L.length - 1 := by omega
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
              getElem_eq_of_eq L (by omega) (by have := List.length_pos_of_ne_nil hne; omega) hi_eq, hlast]
          have hsub : i + 1 - L.length = 0 := by omega
          simp [hsub, hadj]
  have hDtrans : ∀ {a b c : U}, DReach a b → DReach b c → DReach a c := by
    intro a b c hab ⟨L, hne, _, hmem, h0, hlast, hst⟩
    have hrec : ∀ k (hk : k < L.length), DReach a (L[k]'hk) := by
      intro k; induction k with
      | zero => intro hk; rw [h0]; exact hab
      | succ k ih => intro hk; exact hDReach_step (ih (by omega)) (hmem _ (List.getElem_mem hk)) (hst k hk)
    rw [← hlast]; exact hrec (L.length - 1) (by have := List.length_pos_of_ne_nil hne; omega)
  let isAW : Fin n → Prop := fun j ↦ 1 ≤ j.val ∧ j.val < t
  let isBW : Fin n → Prop := fun j ↦ t < j.val ∨ j.val = 0
  let S_A : Finset U := Side_U.filter (fun u ↦ ∃ v ∈ Side_U, DReach u v ∧ ∃ j : Fin n, isAW j ∧ H.adj v (wC j))
  let S_B : Finset U := Side_U.filter (fun u ↦ ∃ v ∈ Side_U, DReach u v ∧ ∃ j : Fin n, isBW j ∧ H.adj v (wC j))
  -- Fact 1: Every u ∈ Side_U is in S_A ∪ S_B
  have hSide_cov : ∀ u ∈ Side_U, u ∈ S_A ∨ u ∈ S_B := by
    intro u hu
    let R : Finset U := Side_U.filter (fun v ↦ DReach u v)
    have huR : u ∈ R := Finset.mem_filter.mpr ⟨hu, hDReach_refl u hu⟩
    have hR_le : R.card + 2 ≤ Fintype.card U := by
      have hsub : R ⊆ (Finset.univ.erase x).erase (uC ft) := by
        intro v hv; have hvC := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.1
        exact Finset.mem_erase.mpr ⟨hvC ft, Finset.mem_erase.mpr ⟨hvC f0, Finset.mem_univ _⟩⟩
      have hne0t : uC ft ≠ x := fun h ↦ by have := congrArg Fin.val (huC_inj h); dsimp [ft, f0] at this; omega
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne0t, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hc
      omega
    have hbrR : R.card + 2 ≤ (nbrU H R).card := hbr.2 R ⟨u, huR⟩ hR_le
    have hex : ∃ v ∈ R, ∃ j : Fin n, j ≠ ft ∧ H.adj v (wC j) := by
      by_contra hno; push Not at hno
      have hsub : nbrU H R ⊆ insert y (R.image pm) := by
        intro w hw; rcases (Finset.mem_filter.mp hw).2 with ⟨v, hvR, hvw⟩
        have hvS := (Finset.mem_filter.mp hvR).1
        have hvD := (Finset.mem_filter.mp hvR).2
        by_cases hwy : w = y
        · subst hwy; exact Finset.mem_insert_self _ _
        · have hnotC : ∀ r : Fin n, pm.symm w ≠ uC r := by
            intro r hr
            have hwr : w = wC r := by rw [← hpmC r, ← hr, Equiv.apply_symm_apply]
            have hrt : r ≠ ft := fun h ↦ hwy (by rw [hwr, h])
            exact hno v hvR r hrt (by rwa [← hwr])
          have hmemS : pm.symm w ∈ Side_U := hSide_adj_Side v hvS (pm.symm w) hnotC (by simpa using hvw)
          have hmemR : pm.symm w ∈ R := Finset.mem_filter.mpr ⟨hmemS, hDReach_step hvD hmemS (by simpa using hvw)⟩
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨pm.symm w, hmemR, Equiv.apply_symm_apply pm w⟩)
      have hle1 : (nbrU H R).card ≤ (insert y (R.image pm)).card := Finset.card_le_card hsub
      have hle2 : (insert y (R.image pm)).card ≤ (R.image pm).card + 1 := Finset.card_insert_le y (R.image pm)
      have hle3 : (R.image pm).card ≤ R.card := Finset.card_image_le
      omega
    rcases hex with ⟨v, hvR, j, hjt, hvj⟩
    have hvS := (Finset.mem_filter.mp hvR).1
    have hvD := (Finset.mem_filter.mp hvR).2
    by_cases hj : isAW j
    · exact Or.inl (Finset.mem_filter.mpr ⟨hu, v, hvS, hvD, j, hj, hvj⟩)
    · have hjne : j.val ≠ t := fun h ↦ hjt (Fin.ext h)
      have hjB : isBW j := by dsimp [isAW, isBW] at *; omega
      exact Or.inr (Finset.mem_filter.mpr ⟨hu, v, hvS, hvD, j, hjB, hvj⟩)
  have hDReach_to_chain : ∀ {i j : Fin n} {a b : U}, DReach a b → H.adj (uC i) (pm a) → H.adj b (wC j) →
      ∃ L : List U, AltChain H pm (uC i) (wC j) L ∧ (∀ u ∈ L, ∀ r : Fin n, u ≠ uC r) ∧
        (∀ u ∈ L, ∀ d : Dart H, d.tail = Sum.inl u → S (M.faceOf d) = s) ∧ L ≠ [] := by
    intro i j a b ⟨L, hne, hnd, hmem, h0, hlast, hst⟩ hia hbj
    refine ⟨L, ⟨hnd, fun h ↦ absurd (List.eq_nil_of_length_eq_zero h) hne,
      fun _ ↦ by rw [h0]; exact hia, hst, fun _ ↦ by rw [hlast]; exact hbj⟩,
      fun u hu ↦ (Finset.mem_filter.mp (hmem u hu)).2.1,
      fun u hu ↦ hSide_all u (hmem u hu), hne⟩
  -- Fact 2: S_A ∩ S_B = ∅
  have hSAB_disj : ∀ u, u ∈ S_A → u ∉ S_B := by
    intro u huA huB
    rcases (Finset.mem_filter.mp huA).2 with ⟨vA, _, hDA, jA, hjA, hvA⟩
    rcases (Finset.mem_filter.mp huB).2 with ⟨vB, _, hDB, jB, hjB, hvB⟩
    have huS := (Finset.mem_filter.mp huA).1
    let Z : Finset U := Side_U.filter (fun z ↦ DReach z u)
    have huZ : u ∈ Z := Finset.mem_filter.mpr ⟨huS, hDReach_refl u huS⟩
    have hZ_le : Z.card + 2 ≤ Fintype.card W := by
      rw [← hbr.1]
      have hsub : Z ⊆ (Finset.univ.erase x).erase (uC ft) := by
        intro z hz; have hzC := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2.1
        exact Finset.mem_erase.mpr ⟨hzC ft, Finset.mem_erase.mpr ⟨hzC f0, Finset.mem_univ _⟩⟩
      have hne0t : uC ft ≠ x := fun h ↦ by have := congrArg Fin.val (huC_inj h); dsimp [ft, f0] at this; omega
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne0t, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hc
      omega
    have hZW_card : (Z.image pm).card = Z.card := Finset.card_image_of_injective Z pm.injective
    have hbrZ : (Z.image pm).card + 2 ≤ (nbrU H.dual (Z.image pm)).card :=
      (isBrace_dual hbr).2 (Z.image pm) ⟨pm u, Finset.mem_image_of_mem pm huZ⟩ (by omega)
    have hsub : nbrU H.dual (Z.image pm) ⊆ insert x Z := by
      intro z hz
      rcases (Finset.mem_filter.mp hz).2 with ⟨w, hwZ, hwz⟩
      rcases Finset.mem_image.mp hwZ with ⟨v, hvZ, rfl⟩
      have hvS := (Finset.mem_filter.mp hvZ).1
      have hvD := (Finset.mem_filter.mp hvZ).2
      change H.adj z (pm v) at hwz
      by_cases hzC : ∃ r : Fin n, z = uC r
      · rcases hzC with ⟨r, rfl⟩
        by_cases hr0 : r = f0
        · subst hr0; exact Finset.mem_insert_self _ _
        · by_cases hrA : r.val < t
          · have hr1 : 1 ≤ r.val := by have : r.val ≠ 0 := fun h ↦ hr0 (Fin.ext h); omega
            obtain ⟨L, hch, hav, hS, hLne⟩ := hDReach_to_chain (hDtrans hvD hDB) hwz hvB
            exact False.elim (hLne (hno_AB r jB L hr1 hrA hjB hch hav hS).1)
          · have hrt' : t ≤ r.val := by omega
            obtain ⟨L, hch, hav, hS, hLne⟩ := hDReach_to_chain (hDtrans hvD hDA) hwz hvA
            exact False.elim (hLne (hno_BA r jA L hrt' hjA.1 hjA.2 hch hav hS).1)
      · push Not at hzC
        have hzS : z ∈ Side_U := hSide_adj_rev z hzC v hvS hwz
        have hzv : DReach z v := hDReach_step (hDReach_refl z hzS) hvS hwz
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hzS, hDtrans hzv hvD⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega
  -- Fact 3: No dart on Side s crosses between Comp_A and Comp_B
  let Comp_A : Set (U ⊕ W) := { v |
    (∃ r : Fin n, 1 ≤ r.val ∧ r.val < t ∧ v = Sum.inl (uC r)) ∨
    (∃ r : Fin n, isAW r ∧ v = Sum.inr (wC r)) ∨
    (∃ u ∈ S_A, v = Sum.inl u) ∨
    (∃ u ∈ S_A, v = Sum.inr (pm u)) }
  let Comp_B : Set (U ⊕ W) := { v |
    (∃ r : Fin n, t ≤ r.val ∧ v = Sum.inl (uC r)) ∨
    (∃ r : Fin n, isBW r ∧ v = Sum.inr (wC r)) ∨
    (∃ u ∈ S_B, v = Sum.inl u) ∨
    (∃ u ∈ S_B, v = Sum.inr (pm u)) }
  have hAB_disj : ∀ v, v ∈ Comp_A → v ∉ Comp_B := by
    intro v hA hB
    rcases hA with ⟨i, hi1, hit, rfl⟩ | ⟨i, hiA, rfl⟩ | ⟨u, huA, rfl⟩ | ⟨u, huA, rfl⟩
    · rcases hB with ⟨j, hjt, hj⟩ | ⟨_, _, h⟩ | ⟨u', hu'B, hu'⟩ | ⟨_, _, h⟩
      · have := congrArg Fin.val (huC_inj (Sum.inl.inj hj)); omega
      · exact Sum.inl_ne_inr h
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hu'B).1).2.1 i (Sum.inl.inj hu').symm
      · exact Sum.inl_ne_inr h
    · rcases hB with ⟨_, _, h⟩ | ⟨j, hjB, hj⟩ | ⟨_, _, h⟩ | ⟨u', hu'B, hu'⟩
      · exact Sum.inr_ne_inl h
      · have := congrArg Fin.val (hwC_inj (Sum.inr.inj hj)); dsimp [isAW, isBW] at hiA hjB; omega
      · exact Sum.inr_ne_inl h
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hu'B).1).2.1 i
          (pm.injective ((Sum.inr.inj hu').symm.trans (hpmC i).symm))
    · rcases hB with ⟨j, _, hj⟩ | ⟨_, _, h⟩ | ⟨u', hu'B, hu'⟩ | ⟨_, _, h⟩
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp huA).1).2.1 j (Sum.inl.inj hj)
      · exact Sum.inl_ne_inr h
      · rw [Sum.inl.inj hu'] at huA; exact hSAB_disj u' huA hu'B
      · exact Sum.inl_ne_inr h
    · rcases hB with ⟨_, _, h⟩ | ⟨j, _, hj⟩ | ⟨_, _, h⟩ | ⟨u', hu'B, hu'⟩
      · exact Sum.inr_ne_inl h
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp huA).1).2.1 j
          (pm.injective ((Sum.inr.inj hj).trans (hpmC j).symm))
      · exact Sum.inr_ne_inl h
      · rw [pm.injective (Sum.inr.inj hu')] at huA; exact hSAB_disj u' huA hu'B
  have hno_cross : ∀ d : Dart H, S (M.faceOf d) = s →
      ((d.tail ∈ Comp_A ∧ d.head ∈ Comp_B) ∨ (d.tail ∈ Comp_B ∧ d.head ∈ Comp_A)) → False := by
    have hedge : ∀ (u : U) (w : W) (d : Dart H), d.1.1 = (u, w) → S (M.faceOf d) = s →
        ((Sum.inl u ∈ Comp_A ∧ Sum.inr w ∈ Comp_B) ∨ (Sum.inl u ∈ Comp_B ∧ Sum.inr w ∈ Comp_A)) → False := by
      intro u w d hd_eq hdS hcr
      have hadj : H.adj u w := by rcases d with ⟨⟨⟨u', w'⟩, b⟩, h⟩; dsimp at hd_eq; rcases Prod.mk.inj hd_eq with ⟨rfl, rfl⟩; exact h
      rcases hcr with ⟨huA, hwB⟩ | ⟨huB, hwA⟩
      · rcases huA with ⟨i, hi1, hit, hi_eq⟩ | ⟨_, _, h⟩ | ⟨u', hu'A, hu_eq⟩ | ⟨_, _, h⟩
        · have hi_eq' := Sum.inl.inj hi_eq; subst hi_eq'
          rcases hwB with ⟨_, _, h⟩ | ⟨j, hjB, hj_eq⟩ | ⟨_, _, h⟩ | ⟨v', hv'B, hv_eq⟩
          · exact Sum.inr_ne_inl h
          · have hj_eq' := Sum.inr.inj hj_eq; subst hj_eq'
            have hch : AltChain H pm (uC i) (wC j) [] := ⟨List.nodup_nil, fun _ ↦ hadj, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
            exact (hno_AB i j [] hi1 hit hjB hch (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)).2 d hd_eq hdS
          · exact Sum.inr_ne_inl h
          · have hv_eq' := Sum.inr.inj hv_eq; subst hv_eq'
            rcases (Finset.mem_filter.mp hv'B).2 with ⟨vB, _, hDB, jB, hjB, hvB⟩
            obtain ⟨L, hch, hav, hS, hLne⟩ := hDReach_to_chain hDB hadj hvB
            exact hLne (hno_AB i jB L hi1 hit hjB hch hav hS).1
        · exact Sum.inl_ne_inr h
        · have hu_eq' := Sum.inl.inj hu_eq; subst hu_eq'
          have huS := (Finset.mem_filter.mp hu'A).1
          rcases hwB with ⟨_, _, h⟩ | ⟨j, hjB, hj_eq⟩ | ⟨_, _, h⟩ | ⟨v', hv'B, hv_eq⟩
          · exact Sum.inr_ne_inl h
          · have hj_eq' := Sum.inr.inj hj_eq; subst hj_eq'
            exact hSAB_disj u hu'A (Finset.mem_filter.mpr ⟨huS, u, huS, hDReach_refl u huS, j, hjB, hadj⟩)
          · exact Sum.inr_ne_inl h
          · have hv_eq' := Sum.inr.inj hv_eq; subst hv_eq'
            have hv'S := (Finset.mem_filter.mp hv'B).1
            rcases (Finset.mem_filter.mp hv'B).2 with ⟨vB, hvBS, hDB, jB, hjB, hvB⟩
            exact hSAB_disj u hu'A (Finset.mem_filter.mpr ⟨huS, vB, hvBS, hDtrans (hDReach_step (hDReach_refl u huS) hv'S hadj) hDB, jB, hjB, hvB⟩)
        · exact Sum.inl_ne_inr h
      · rcases huB with ⟨i, hit, hi_eq⟩ | ⟨_, _, h⟩ | ⟨u', hu'B, hu_eq⟩ | ⟨_, _, h⟩
        · have hi_eq' := Sum.inl.inj hi_eq; subst hi_eq'
          rcases hwA with ⟨_, _, _, h⟩ | ⟨j, hjA, hj_eq⟩ | ⟨_, _, h⟩ | ⟨v', hv'A, hv_eq⟩
          · exact Sum.inr_ne_inl h
          · have hj_eq' := Sum.inr.inj hj_eq; subst hj_eq'
            have hch : AltChain H pm (uC i) (wC j) [] := ⟨List.nodup_nil, fun _ ↦ hadj, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
            exact (hno_BA i j [] hit hjA.1 hjA.2 hch (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)).2 d hd_eq hdS
          · exact Sum.inr_ne_inl h
          · have hv_eq' := Sum.inr.inj hv_eq; subst hv_eq'
            rcases (Finset.mem_filter.mp hv'A).2 with ⟨vA, _, hDA, jA, hjA, hvA⟩
            obtain ⟨L, hch, hav, hS, hLne⟩ := hDReach_to_chain hDA hadj hvA
            exact hLne (hno_BA i jA L hit hjA.1 hjA.2 hch hav hS).1
        · exact Sum.inl_ne_inr h
        · have hu_eq' := Sum.inl.inj hu_eq; subst hu_eq'
          have huS := (Finset.mem_filter.mp hu'B).1
          rcases hwA with ⟨_, _, _, h⟩ | ⟨j, hjA, hj_eq⟩ | ⟨_, _, h⟩ | ⟨v', hv'A, hv_eq⟩
          · exact Sum.inr_ne_inl h
          · have hj_eq' := Sum.inr.inj hj_eq; subst hj_eq'
            exact hSAB_disj u (Finset.mem_filter.mpr ⟨huS, u, huS, hDReach_refl u huS, j, hjA, hadj⟩) hu'B
          · exact Sum.inr_ne_inl h
          · have hv_eq' := Sum.inr.inj hv_eq; subst hv_eq'
            have hv'S := (Finset.mem_filter.mp hv'A).1
            rcases (Finset.mem_filter.mp hv'A).2 with ⟨vA, hvAS, hDA, jA, hjA, hvA⟩
            exact hSAB_disj u (Finset.mem_filter.mpr ⟨huS, vA, hvAS, hDtrans (hDReach_step (hDReach_refl u huS) hv'S hadj) hDA, jA, hjA, hvA⟩) hu'B
        · exact Sum.inl_ne_inr h
    intro d hdS hcr
    rcases hd0 : d with ⟨⟨⟨u, w⟩, b⟩, h⟩
    cases b
    · have ht : d.tail = Sum.inl u := by rw [hd0]; rfl
      have hh : d.head = Sum.inr w := by rw [hd0]; rfl
      rw [ht, hh] at hcr; exact hedge u w d (by rw [hd0]) hdS hcr
    · have ht : d.tail = Sum.inr w := by rw [hd0]; rfl
      have hh : d.head = Sum.inl u := by rw [hd0]; rfl
      rw [ht, hh] at hcr
      exact hedge u w d (by rw [hd0]) hdS (by rcases hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩)
  -- Fact 4: Every vertex v ∉ {Sum.inl x, Sum.inr y} with a dart on Side s lies in Comp_A ∪ Comp_B!
  have hv_cov : ∀ d : Dart H, S (M.faceOf d) = s →
      d.tail ≠ Sum.inl x → d.tail ≠ Sum.inr y → d.tail ∈ Comp_A ∨ d.tail ∈ Comp_B := by
    intro d hdS hnex hney
    rcases ht : d.tail with u | w
    · by_cases huC : ∃ r : Fin n, u = uC r
      · rcases huC with ⟨r, rfl⟩
        have hr0 : r.val ≠ 0 := fun h ↦ hnex (by rw [ht]; exact congrArg (fun k ↦ Sum.inl (uC k)) (Fin.ext h))
        by_cases hlt : r.val < t
        · exact Or.inl (Or.inl ⟨r, by omega, hlt, rfl⟩)
        · exact Or.inr (Or.inl ⟨r, by omega, rfl⟩)
      · push Not at huC
        have huS : u ∈ Side_U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huC, by rw [hu_sameS u huC (du u) d rfl ht, hdS]⟩
        rcases hSide_cov u huS with hA | hB
        · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨u, hA, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u, hB, rfl⟩)))
    · by_cases hwC : ∃ r : Fin n, w = wC r
      · rcases hwC with ⟨r, rfl⟩
        have hrt : r.val ≠ t := fun h ↦ hney (by rw [ht]; exact congrArg (fun k ↦ Sum.inr (wC k)) (Fin.ext h))
        by_cases hA : isAW r
        · exact Or.inl (Or.inr (Or.inl ⟨r, hA, rfl⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨r, by dsimp [isAW, isBW] at *; omega, rfl⟩))
      · push Not at hwC
        let u := pm.symm w
        have huC : ∀ r : Fin n, u ≠ uC r := fun r h ↦ hwC r (by rw [← hpmC r, ← h, Equiv.apply_symm_apply])
        have huS : u ∈ Side_U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huC, by
          rw [hpm_sameS u huC (du u) d rfl (by rw [ht, Equiv.apply_symm_apply]), hdS]⟩
        rcases hSide_cov u huS with hA | hB
        · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨u, hA, by simp [u]⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hB, by simp [u]⟩)))
  -- Fact 5: First-return bijection on Side-s darts at x!
  have hf1_eq : (⟨(f0.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = f1 :=
    Fin.ext (by dsimp [f0, f1]; exact Nat.mod_eq_of_lt (by omega))
  let d₁ : Dart H := ⟨((x, wC f1), false), by rw [← hf1_eq]; exact hadj_next f0⟩
  let d₂ : Dart H := ⟨((x, wC f0), false), by rw [← hpmC f0]; exact hpm x⟩
  have hd₁_inC : xC d₁.edge ≠ 0 := (hxC_iff d₁).mpr ⟨f0, Or.inr (by rw [hf1_eq])⟩
  have hd₂_inC : xC d₂.edge ≠ 0 := (hxC_iff d₂).mpr ⟨f0, Or.inl rfl⟩
  have hS_step_at_x : ∀ d : Dart H, d.tail = Sum.inl x → xC d.edge = 0 →
      S (M.faceOf (M.σ d)) = S (M.faceOf d) := by
    intro d _ hnotC
    have h1 : M.faceOf (M.σ d) = M.faceOf (Dart.rev d) := by
      have hφ : M.φ (Dart.rev d) = M.σ d := by
        show M.σ (Dart.rev (Dart.rev d)) = M.σ d; rw [Dart.rev_rev]
      rw [← hφ, M.faceOf_φ]
    rw [h1, hS_rev d hnotC]
  have hS_step_C : ∀ d : Dart H, xC d.edge ≠ 0 → S (M.faceOf (M.σ d)) ≠ S (M.faceOf d) := by
    intro d hC
    have h1 : M.faceOf (M.σ d) = M.faceOf (Dart.rev d) := by
      have hφ : M.φ (Dart.rev d) = M.σ d := by
        show M.σ (Dart.rev (Dart.rev d)) = M.σ d; rw [Dart.rev_rev]
      rw [← hφ, M.faceOf_φ]
    rw [h1]; exact hS_rev_C d hC
  have hσ_only_d12 : ∀ d : Dart H, d.tail = Sum.inl x → xC d.edge ≠ 0 → d = d₁ ∨ d = d₂ := by
    intro d ht hC
    rcases (hxC_iff d).mp hC with ⟨r, h1 | h2⟩
    · rcases hd0 : d with ⟨⟨⟨u, w⟩, b⟩, h⟩; rw [hd0] at ht h1; cases b
      · dsimp [Dart.tail] at ht h1; rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        have hr0 : r = f0 := huC_inj (Sum.inl.inj ht)
        subst hr0; exact Or.inr (Subtype.ext (by simp [d₂, x]))
      · exact nomatch Sum.inr_ne_inl ht
    · rcases hd0 : d with ⟨⟨⟨u, w⟩, b⟩, h⟩; rw [hd0] at ht h2; cases b
      · dsimp [Dart.tail] at ht h2; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        have hr0 : r = f0 := huC_inj (Sum.inl.inj ht)
        subst hr0; exact Or.inl (Subtype.ext (by simp [d₁, hf1_eq, x]))
      · exact nomatch Sum.inr_ne_inl ht
  let X_s : Finset (Dart H) := Finset.univ.filter (fun d ↦ d.tail = Sum.inl x ∧ S (M.faceOf d) = s)
  let Y_s : Finset (Dart H) := Finset.univ.filter (fun d ↦ d.tail = Sum.inl x ∧ S (M.faceOf (M.σ d)) = s)
  -- |X_s| = |Y_s| via the bijection M.σ : Y_s → X_s!
  have hcard_XY : X_s.card = Y_s.card := by
    symm
    refine Finset.card_bij (fun d _ ↦ M.σ d) ?_ ?_ ?_
    · intro d hd
      rcases (Finset.mem_filter.mp hd).2 with ⟨ht, hS⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (M.tail_σ d).trans ht, hS⟩
    · intro a _ b _ hab; exact M.σ.injective hab
    · intro e he
      rcases (Finset.mem_filter.mp he).2 with ⟨ht, hS⟩
      refine ⟨M.σ.symm e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by simpa using hS⟩, M.σ.apply_symm_apply e⟩
      have := M.tail_σ (M.σ.symm e); rw [M.σ.apply_symm_apply] at this; exact this.symm.trans ht
  -- Every dart e ∈ X_s has e.head ∈ Comp_A ∨ e.head ∈ Comp_B
  have hX_head_cov : ∀ e ∈ X_s, e.head ∈ Comp_A ∨ e.head ∈ Comp_B := by
    intro e he
    rcases (Finset.mem_filter.mp he).2 with ⟨htx, hSe⟩
    have hφ_S : S (M.faceOf (M.φ e)) = s := by rw [M.faceOf_φ, hSe]
    have hφ_tail : (M.φ e).tail = e.head := M.tail_φ e
    have hne_x : (M.φ e).tail ≠ Sum.inl x := by
      rw [hφ_tail]; rcases he0 : e with ⟨⟨⟨u, w⟩, b⟩, h⟩; rw [he0] at htx; cases b
      · exact Sum.inr_ne_inl
      · exact nomatch Sum.inr_ne_inl htx
    have hne_y : (M.φ e).tail ≠ Sum.inr y := by
      rw [hφ_tail]; intro hy
      rcases he0 : e with ⟨⟨⟨u, w⟩, b⟩, h⟩; rw [he0] at htx hy; cases b
      · dsimp [Dart.tail, Dart.head] at htx hy; rw [Sum.inl.inj htx, Sum.inr.inj hy] at h; exact hnonadj h
      · exact nomatch Sum.inr_ne_inl htx
    rw [← hφ_tail]; exact hv_cov (M.φ e) hφ_S hne_x hne_y
  have hY_head_cov : ∀ d ∈ Y_s, d.head ∈ Comp_A ∨ d.head ∈ Comp_B := by
    intro d hd
    rcases (Finset.mem_filter.mp hd).2 with ⟨htx, hSσ⟩
    have hrev_S : S (M.faceOf (Dart.rev d)) = s := by
      have hφ : M.φ (Dart.rev d) = M.σ d := by
        show M.σ (Dart.rev (Dart.rev d)) = M.σ d; rw [Dart.rev_rev]
      rw [← M.faceOf_φ (Dart.rev d), hφ]; exact hSσ
    have hrev_tail : (Dart.rev d).tail = d.head := Dart.tail_rev d
    have hne_x : (Dart.rev d).tail ≠ Sum.inl x := by
      rw [hrev_tail]; rcases hd0 : d with ⟨⟨⟨u, w⟩, b⟩, h⟩; rw [hd0] at htx; cases b
      · exact Sum.inr_ne_inl
      · exact nomatch Sum.inr_ne_inl htx
    have hne_y : (Dart.rev d).tail ≠ Sum.inr y := by
      rw [hrev_tail]; intro hy
      rcases hd0 : d with ⟨⟨⟨u, w⟩, b⟩, h⟩; rw [hd0] at htx hy; cases b
      · dsimp [Dart.tail, Dart.head] at htx hy; rw [Sum.inl.inj htx, Sum.inr.inj hy] at h; exact hnonadj h
      · exact nomatch Sum.inr_ne_inl htx
    rw [← hrev_tail]; exact hv_cov (Dart.rev d) hrev_S hne_x hne_y
  -- Define first-return time k(e) ≥ 1 for e ∈ X_s and ret(e) = Dart.rev (M.φ^[k(e) - 1] e) ∈ Y_s!
  have hex_ret : ∀ e ∈ X_s, ∃ k : ℕ, 1 ≤ k ∧ ((M.φ^[k]) e).tail = Sum.inl x := by
    intro e he
    have hpos := orderOf_pos M.φ
    refine ⟨orderOf M.φ, hpos, ?_⟩
    change ((M.φ ^ orderOf M.φ) e).tail = Sum.inl x
    rw [pow_orderOf_eq_one]; exact (Finset.mem_filter.mp he).2.1
  let kRet : Dart H → ℕ := fun e ↦ if h : e ∈ X_s then Nat.find (hex_ret e h) else 0
  let ret : Dart H → Dart H := fun e ↦ Dart.rev ((M.φ^[kRet e - 1]) e)
  have hface_iter : ∀ (e : Dart H) (k : ℕ), M.faceOf ((M.φ^[k]) e) = M.faceOf e := by
    intro e k; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', M.faceOf_φ, ih]
  have hret_mem : ∀ e ∈ X_s, ret e ∈ Y_s := by
    intro e he
    have hk_spec : 1 ≤ kRet e ∧ ((M.φ^[kRet e]) e).tail = Sum.inl x := by
      dsimp only [kRet]; rw [dite_eq_left he]; exact Nat.find_spec (hex_ret e he)
    have hσ_ret : M.σ (ret e) = (M.φ^[kRet e]) e := by
      have h1 : M.σ (ret e) = M.φ ((M.φ^[kRet e - 1]) e) := by
        show M.σ (Dart.rev ((M.φ^[kRet e - 1]) e)) = M.σ (Dart.rev ((M.φ^[kRet e - 1]) e)); rfl
      rw [h1, ← Function.iterate_succ_apply' M.φ, show (kRet e - 1).succ = kRet e by omega]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [Dart.tail_rev, ← M.tail_φ, ← Function.iterate_succ_apply' M.φ, show (kRet e - 1).succ = kRet e by omega]
      exact hk_spec.2
    · rw [hσ_ret, hface_iter]; exact (Finset.mem_filter.mp he).2.2
  have hret_inj : ∀ e₁ ∈ X_s, ∀ e₂ ∈ X_s, ret e₁ = ret e₂ → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ heq
    have hk1 : 1 ≤ kRet e₁ ∧ ((M.φ^[kRet e₁]) e₁).tail = Sum.inl x := by
      dsimp only [kRet]; rw [dite_eq_left he₁]; exact Nat.find_spec (hex_ret e₁ he₁)
    have hk2 : 1 ≤ kRet e₂ ∧ ((M.φ^[kRet e₂]) e₂).tail = Sum.inl x := by
      dsimp only [kRet]; rw [dite_eq_left he₂]; exact Nat.find_spec (hex_ret e₂ he₂)
    have hmin1 : ∀ r, 1 ≤ r → r < kRet e₁ → ((M.φ^[r]) e₁).tail ≠ Sum.inl x := by
      intro r hr1 hrk h; dsimp only [kRet] at hrk; rw [dite_eq_left he₁] at hrk
      exact Nat.find_min (hex_ret e₁ he₁) hrk ⟨hr1, h⟩
    have hmin2 : ∀ r, 1 ≤ r → r < kRet e₂ → ((M.φ^[r]) e₂).tail ≠ Sum.inl x := by
      intro r hr1 hrk h; dsimp only [kRet] at hrk; rw [dite_eq_left he₂] at hrk
      exact Nat.find_min (hex_ret e₂ he₂) hrk ⟨hr1, h⟩
    have hφ_eq : (M.φ^[kRet e₁]) e₁ = (M.φ^[kRet e₂]) e₂ := by
      have h1 : (M.φ^[kRet e₁ - 1]) e₁ = (M.φ^[kRet e₂ - 1]) e₂ := by
        have := congrArg Dart.rev heq; simpa [ret, Dart.rev_rev] using this
      have := congrArg M.φ h1
      rw [← Function.iterate_succ_apply' M.φ, ← Function.iterate_succ_apply' M.φ,
          show (kRet e₁ - 1).succ = kRet e₁ by omega, show (kRet e₂ - 1).succ = kRet e₂ by omega] at this
      exact this
    have hk_eq : kRet e₁ = kRet e₂ := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hsplit : (M.φ^[kRet e₁]) ((M.φ^[kRet e₂ - kRet e₁]) e₂) = (M.φ^[kRet e₁]) e₁ := by
          rw [← Function.iterate_add_apply, show kRet e₁ + (kRet e₂ - kRet e₁) = kRet e₂ by omega, hφ_eq]
        have hstep : (M.φ^[kRet e₂ - kRet e₁]) e₂ = e₁ := (M.φ.injective.iterate (kRet e₁)) hsplit
        exact hmin2 (kRet e₂ - kRet e₁) (by omega) (by omega) (by rw [hstep]; exact (Finset.mem_filter.mp he₁).2.1)
      · have hsplit : (M.φ^[kRet e₂]) ((M.φ^[kRet e₁ - kRet e₂]) e₁) = (M.φ^[kRet e₂]) e₂ := by
          rw [← Function.iterate_add_apply, show kRet e₂ + (kRet e₁ - kRet e₂) = kRet e₁ by omega, hφ_eq]
        have hstep : (M.φ^[kRet e₁ - kRet e₂]) e₁ = e₂ := (M.φ.injective.iterate (kRet e₂)) hsplit
        exact hmin1 (kRet e₁ - kRet e₂) (by omega) (by omega) (by rw [hstep]; exact (Finset.mem_filter.mp he₂).2.1)
    rw [hk_eq] at hφ_eq
    exact (M.φ.injective.iterate (kRet e₂)) hφ_eq
  -- ret preserves Comp_A and Comp_B!
  have hret_same_comp : ∀ e ∈ X_s, (e.head ∈ Comp_A → (ret e).head ∈ Comp_A) ∧ (e.head ∈ Comp_B → (ret e).head ∈ Comp_B) := by
    intro e he
    have hk_spec : 1 ≤ kRet e ∧ ((M.φ^[kRet e]) e).tail = Sum.inl x := by
      dsimp only [kRet]; rw [dite_eq_left he]; exact Nat.find_spec (hex_ret e he)
    have hmin : ∀ r, 1 ≤ r → r < kRet e → ((M.φ^[r]) e).tail ≠ Sum.inl x := by
      intro r hr1 hrk h; dsimp only [kRet] at hrk; rw [dite_eq_left he] at hrk
      exact Nat.find_min (hex_ret e he) hrk ⟨hr1, h⟩
    have hSe : S (M.faceOf e) = s := (Finset.mem_filter.mp he).2.2
    have htx : e.tail = Sum.inl x := (Finset.mem_filter.mp he).2.1
    have hne_y_all : ∀ r, ((M.φ^[r]) e).tail ≠ Sum.inr y := fun r hy ↦
      hnc ⟨e, (M.φ^[r]) e, htx, hy, (hface_iter e r).symm⟩
    have hstayA : e.head ∈ Comp_A → ∀ r, 1 ≤ r → r ≤ kRet e - 1 → ((M.φ^[r]) e).tail ∈ Comp_A := by
      intro hA r hr1 hrk
      induction r with
      | zero => omega
      | succ r ih =>
        by_cases hr0 : r = 0
        · subst hr0; rw [Function.iterate_one, M.tail_φ]; exact hA
        · have hprev := ih (by omega) (by omega)
          have hS_r : S (M.faceOf ((M.φ^[r]) e)) = s := by rw [hface_iter, hSe]
          have hS_r1 : S (M.faceOf ((M.φ^[r + 1]) e)) = s := by rw [hface_iter, hSe]
          have hcov := hv_cov ((M.φ^[r + 1]) e) hS_r1 (hmin (r + 1) (by omega) (by omega)) (hne_y_all (r + 1))
          rcases hcov with h1 | h2
          · exact h1
          · exfalso; apply hno_cross ((M.φ^[r]) e) hS_r (Or.inl ⟨hprev, ?_⟩)
            rw [← M.tail_φ, ← Function.iterate_succ_apply' M.φ]; exact h2
    have hstayB : e.head ∈ Comp_B → ∀ r, 1 ≤ r → r ≤ kRet e - 1 → ((M.φ^[r]) e).tail ∈ Comp_B := by
      intro hB r hr1 hrk
      induction r with
      | zero => omega
      | succ r ih =>
        by_cases hr0 : r = 0
        · subst hr0; rw [Function.iterate_one, M.tail_φ]; exact hB
        · have hprev := ih (by omega) (by omega)
          have hS_r : S (M.faceOf ((M.φ^[r]) e)) = s := by rw [hface_iter, hSe]
          have hS_r1 : S (M.faceOf ((M.φ^[r + 1]) e)) = s := by rw [hface_iter, hSe]
          have hcov := hv_cov ((M.φ^[r + 1]) e) hS_r1 (hmin (r + 1) (by omega) (by omega)) (hne_y_all (r + 1))
          rcases hcov with h1 | h2
          · exfalso; apply hno_cross ((M.φ^[r]) e) hS_r (Or.inr ⟨hprev, ?_⟩)
            rw [← M.tail_φ, ← Function.iterate_succ_apply' M.φ]; exact h1
          · exact h2
    have hk_ge2 : 2 ≤ kRet e := by
      by_contra hlt
      have hk1 : kRet e = 1 := by omega
      have h1 : ((M.φ^[1]) e).tail = Sum.inl x := hk1 ▸ hk_spec.2
      rw [Function.iterate_one, M.tail_φ] at h1
      rcases he0 : e with ⟨⟨⟨u, w⟩, b⟩, h⟩; rw [he0] at htx h1; cases b
      · exact Sum.inr_ne_inl h1
      · exact nomatch Sum.inr_ne_inl htx
    have hret_head : (ret e).head = ((M.φ^[kRet e - 1]) e).tail := Dart.head_rev _
    constructor
    · intro hA; rw [hret_head]; exact hstayA hA (kRet e - 1) (by omega) le_rfl
    · intro hB; rw [hret_head]; exact hstayB hB (kRet e - 1) (by omega) le_rfl
  -- Partition X_s = A_X ⊔ B_X and Y_s = A_Y ⊔ B_Y
  let A_X : Finset (Dart H) := X_s.filter (fun d ↦ d.head ∈ Comp_A)
  let B_X : Finset (Dart H) := X_s.filter (fun d ↦ d.head ∈ Comp_B)
  let A_Y : Finset (Dart H) := Y_s.filter (fun d ↦ d.head ∈ Comp_A)
  let B_Y : Finset (Dart H) := Y_s.filter (fun d ↦ d.head ∈ Comp_B)
  have hX_split : A_X.card + B_X.card = X_s.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext d; simp only [A_X, B_X, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases hX_head_cov d h with hA | hB; exact Or.inl ⟨h, hA⟩; exact Or.inr ⟨h, hB⟩
    · rw [Finset.disjoint_left]; intro d hA hB
      exact hAB_disj d.head (Finset.mem_filter.mp hA).2 (Finset.mem_filter.mp hB).2
  have hY_split : A_Y.card + B_Y.card = Y_s.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext d; simp only [A_Y, B_Y, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases hY_head_cov d h with hA | hB; exact Or.inl ⟨h, hA⟩; exact Or.inr ⟨h, hB⟩
    · rw [Finset.disjoint_left]; intro d hA hB
      exact hAB_disj d.head (Finset.mem_filter.mp hA).2 (Finset.mem_filter.mp hB).2
  have hAX_le : A_X.card ≤ A_Y.card := Finset.card_le_card_of_injOn ret
    (fun e he ↦ Finset.mem_filter.mpr ⟨hret_mem e (Finset.mem_filter.mp he).1,
      (hret_same_comp e (Finset.mem_filter.mp he).1).1 (Finset.mem_filter.mp he).2⟩)
    (fun e₁ he₁ e₂ he₂ heq ↦ hret_inj e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1 heq)
  have hBX_le : B_X.card ≤ B_Y.card := Finset.card_le_card_of_injOn ret
    (fun e he ↦ Finset.mem_filter.mpr ⟨hret_mem e (Finset.mem_filter.mp he).1,
      (hret_same_comp e (Finset.mem_filter.mp he).1).2 (Finset.mem_filter.mp he).2⟩)
    (fun e₁ he₁ e₂ he₂ heq ↦ hret_inj e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1 heq)
  have hAX_eq : A_X.card = A_Y.card := by omega
  -- Now compare A_X and A_Y directly: they agree on every d ≠ d₁, while d₁ is in EXACTLY ONE of them!
  have hd1_A : d₁.head ∈ Comp_A := Or.inr (Or.inl ⟨f1, ⟨by dsimp [f1]; omega, by dsimp [f1]; omega⟩, rfl⟩)
  have hd2_notA : d₂.head ∉ Comp_A := fun hA ↦
    hAB_disj d₂.head hA (Or.inr (Or.inl ⟨f0, Or.inr rfl, rfl⟩))
  have hagree : ∀ d : Dart H, d ≠ d₁ → (d ∈ A_X ↔ d ∈ A_Y) := by
    intro d hd1
    simp only [A_X, A_Y, X_s, Y_s, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨htx, hS⟩, hA⟩
      have hnotC : xC d.edge = 0 := by
        by_contra hC
        rcases hσ_only_d12 d htx hC with rfl | rfl
        · exact hd1 rfl
        · exact hd2_notA hA
      exact ⟨⟨htx, (hS_step_at_x d htx hnotC).trans hS⟩, hA⟩
    · rintro ⟨⟨htx, hSσ⟩, hA⟩
      have hnotC : xC d.edge = 0 := by
        by_contra hC
        rcases hσ_only_d12 d htx hC with rfl | rfl
        · exact hd1 rfl
        · exact hd2_notA hA
      exact ⟨⟨htx, (hS_step_at_x d htx hnotC).symm.trans hSσ⟩, hA⟩
  have hd1_xor : (d₁ ∈ A_X ∧ d₁ ∉ A_Y) ∨ (d₁ ∉ A_X ∧ d₁ ∈ A_Y) := by
    have hneq := hS_step_C d₁ hd₁_inC
    by_cases h1 : S (M.faceOf d₁) = s
    · left
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, h1⟩, hd1_A⟩, ?_⟩
      intro hY; exact hneq ((Finset.mem_filter.mp (Finset.mem_filter.mp hY).1).2.2.trans h1.symm)
    · right
      have h2 : S (M.faceOf (M.σ d₁)) = s := by
        -- In ZMod 2, there are only two elements!
        have h2' : ∀ a b c : ZMod 2, a ≠ b → b ≠ c → a = c := by decide
        exact h2' _ _ _ hneq h1
      refine ⟨fun hX ↦ h1 (Finset.mem_filter.mp (Finset.mem_filter.mp hX).1).2.2,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, h2⟩, hd1_A⟩⟩
  rcases hd1_xor with ⟨hin, hout⟩ | ⟨hout, hin⟩
  · have heq : A_X = insert d₁ A_Y := by
      ext d; by_cases hd : d = d₁
      · subst hd; simp [hin]
      · simp [hd, hagree d hd]
    rw [heq, Finset.card_insert_of_notMem hout] at hAX_eq; omega
  · have heq : A_Y = insert d₁ A_X := by
      ext d; by_cases hd : d = d₁
      · subst hd; simp [hin]
      · simp [hd, hagree d hd]
    rw [heq, Finset.card_insert_of_notMem hout] at hAX_eq; omega

end Lemma44XY

end MathLean.Erdos151.D5.BicBoth

-- === Merged from hbicBoth_caseB_case5_part7.lean ===
namespace MathLean.Erdos151.D5.BicBoth

open MathLean.Erdos151.C1 MathLean.Erdos151.C3 MathLean.Erdos151.C4
open MathLean.Erdos151.D1 MathLean.Erdos151.D2 MathLean.Erdos151.D3 MathLean.Erdos151.D4
open MathLean.Erdos151.D5 MathLean.Erdos151.D5.SphereMap MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.CaseB2 MathLean.Erdos151.D5.BicW MathLean.Erdos151.D5.BicWCaseB

/-! ## Case 5 Part 7: Lifting wrappers (`H29g`, `H29i`, `H34e`), Lemma 31 on 4-Fans, and `hbicBoth_case5_fourFan` -/

section Helpers

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- Reverses an `AltChain H pm a b L` into a `MatchedChain H pm b' a' L.reverse` when `pm a' = b` and `pm b' = a`?
More directly: for `P0 : AltChain H pm (pm.symm y) (pm x) L0` in `H`, lifting `pm` to `pmG` on `G`
with `pmG u₁ = (pm x).1.1`, `pmG (pm.symm y).1.1 = w₁`, and `pmG u.1.1 = (pm u).1.1` for `u ∈ L0`
turns `L0.reverse.map (·.1.1) ++ [(pm.symm y).1.1]` into a `MatchedChain G pmG u₁ w₁`! -/
lemma altChain_to_matchedChain_rev {G : BipGraph U W} {pmG : U ≃ W}
    {u_start : U} {w_end : W} {u_last : U} {w_first : W}
    {L : List U}
    (hL : AltChain G pmG u_last w_first L)
    (hpm_start : pmG u_start = w_first)
    (hpm_last : pmG u_last = w_end)
    (hlast_not : u_last ∉ L) :
    MatchedChain G pmG u_start w_end (L.reverse ++ [u_last]) := by
  have hnd : (L.reverse ++ [u_last]).Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr hL.nodup, List.nodup_singleton _, ?_⟩
    intro v hv z hz h; rw [List.mem_singleton] at hz; subst hz; subst h
    exact hlast_not (List.mem_reverse.mp hv)
  have hlen : (L.reverse ++ [u_last]).length = L.length + 1 := by simp
  refine ⟨hnd, fun h0 ↦ by simp at h0, ?_, ?_, ?_⟩
  · intro _
    by_cases hL0 : L.length = 0
    · have hLnil : L = [] := List.eq_nil_of_length_eq_zero hL0
      subst hLnil; simp only [List.reverse_nil, List.nil_append, List.getElem_singleton]
      rw [hpm_start]; exact hL.empty_adj (by simp)
    · have hpos : 0 < L.length := Nat.pos_of_ne_zero hL0
      rw [List.getElem_append_left (by simp; omega), List.getElem_reverse]
      have hidx : L.length - 1 - 0 = L.length - 1 := by omega
      simp only [hidx, hpm_start]
      exact hL.last_adj hpos
  · intro i hi
    rw [hlen] at hi
    by_cases h1 : i + 1 < L.length
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_reverse, List.getElem_reverse]
      have hst := hL.mid_adj (L.length - 2 - i) (by omega)
      have ha : L.length - 2 - i + 1 = L.length - 1 - i := by omega
      have hb : L.length - 2 - i = L.length - 1 - (i + 1) := by omega
      have hst1 : L[L.length - 2 - i]'(by omega) = L[L.length - 1 - (i + 1)]'(by omega) := by congr 1
      have hst2 : L[L.length - 2 - i + 1]'(by omega) = L[L.length - 1 - i]'(by omega) := by congr 1
      rw [hst1, hst2] at hst; exact hst
    · have hi_eq : i = L.length - 1 := by omega
      have hLpos : 0 < L.length := by omega
      have hlen_rev : L.reverse.length = L.length := List.length_reverse
      have h1lt : i < L.reverse.length := by rw [hlen_rev]; omega
      have h2le : L.reverse.length ≤ i + 1 := by rw [hlen_rev]; omega
      rw [List.getElem_append_left h1lt, List.getElem_append_right h2le,
          List.getElem_reverse]
      have h1 : (L[L.length - 1 - i]'(by omega)) = L[0]'hLpos := by congr 1; omega
      have h2 : ([u_last][i + 1 - L.reverse.length]'(by rw [hlen_rev]; simp; omega)) = u_last := by simp
      rw [h1, h2]
      exact hL.head_adj hLpos
  · intro _
    rw [List.getElem_append_right (by simp)]
    have hb : (L.reverse ++ [u_last]).length - 1 - L.reverse.length = 0 := by simp
    simp only [hb, List.getElem_singleton]
    exact hpm_last

/-- Lift a `pm : UH ≃ WH` on `H = bicBothGraph G ...` (with `pm x ≠ y`) to a PM `pmG : U ≃ W` on `G`
where `pmG u₀ = wB`, `pmG u₂ = w₀`, `pmG u₁ = (pm x).1.1`, `pmG (pm.symm y).1.1 = wA`,
and `pmG u.1.1 = (pm u).1.1` for all other `u ∈ UH`. -/
noncomputable def liftPM_bicBoth_H29g
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (pm : ({u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) ≃ ({w : {w : W // w ≠ w₀} // w ≠ w₂}))
    (hxy : pm ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ≠ ⟨w₁, hdegU.1⟩)
    (wA wB : W)
    (hwAB : (wA = w₁.1 ∧ wB = w₂.1) ∨ (wA = w₂.1 ∧ wB = w₁.1)) :
    U ≃ W := by
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  have hu01 : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
  have hu12 : u₁ ≠ u₂ := hdegW.1
  have hw0A : w₀ ≠ wA := by rcases hwAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact w₁.2.symm; exact w₂.2.symm
  have hw0B : w₀ ≠ wB := by rcases hwAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact w₂.2.symm; exact w₁.2.symm
  have hwAB_ne : wA ≠ wB := by
    rcases hwAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun h ↦ hdegU.1 (Subtype.ext h)
    · exact fun h ↦ hdegU.1 (Subtype.ext h.symm)
  have hpmx_ne_y : pm x ≠ y := hxy
  have hpmsy_ne_x : pm.symm y ≠ x := fun h ↦ hpmx_ne_y (by rw [← h, Equiv.apply_symm_apply])
  let f : U → W := fun u ↦
    if hu2 : u = u₂ then w₀
    else if hu0 : u = u₀ then wB
    else
      let uH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u, hu2⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩
      if uH = pm.symm y then wA else (pm uH).1.1
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_cases ha2 : a = u₂ <;> by_cases hb2 : b = u₂
    · exact ha2.trans hb2.symm
    · exfalso; dsimp only [f] at hab; rw [dite_eq_left ha2, dite_eq_right hb2] at hab
      by_cases hb0 : b = u₀
      · rw [dite_eq_left hb0] at hab; exact hw0B hab
      · rw [dite_eq_right hb0] at hab; split_ifs at hab
        · exact hw0A hab
        · exact (pm _).1.2 hab.symm
    · exfalso; dsimp only [f] at hab; rw [dite_eq_right ha2, dite_eq_left hb2] at hab
      by_cases ha0 : a = u₀
      · rw [dite_eq_left ha0] at hab; exact hw0B hab.symm
      · rw [dite_eq_right ha0] at hab; split_ifs at hab
        · exact hw0A hab.symm
        · exact (pm _).1.2 hab
    · by_cases ha0 : a = u₀ <;> by_cases hb0 : b = u₀
      · exact ha0.trans hb0.symm
      · exfalso; dsimp only [f] at hab; rw [dite_eq_right ha2, dite_eq_right hb2, dite_eq_left ha0, dite_eq_right hb0] at hab
        split_ifs at hab with hby
        · exact hwAB_ne hab.symm
        · have hne1 : (pm ⟨⟨b, hb2⟩, fun h ↦ hb0 (congrArg Subtype.val h)⟩).1 ≠ w₁ :=
            fun h ↦ hby (by apply pm.injective; rw [Equiv.apply_symm_apply]; exact Subtype.ext h)
          have hne2 : (pm ⟨⟨b, hb2⟩, fun h ↦ hb0 (congrArg Subtype.val h)⟩).1 ≠ w₂ := (pm _).2
          rcases hwAB with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact hne2 (Subtype.ext hab.symm)
          · exact hne1 (Subtype.ext hab.symm)
      · exfalso; dsimp only [f] at hab; rw [dite_eq_right ha2, dite_eq_right hb2, dite_eq_right ha0, dite_eq_left hb0] at hab
        split_ifs at hab with hay
        · exact hwAB_ne hab
        · have hne1 : (pm ⟨⟨a, ha2⟩, fun h ↦ ha0 (congrArg Subtype.val h)⟩).1 ≠ w₁ :=
            fun h ↦ hay (by apply pm.injective; rw [Equiv.apply_symm_apply]; exact Subtype.ext h)
          have hne2 : (pm ⟨⟨a, ha2⟩, fun h ↦ ha0 (congrArg Subtype.val h)⟩).1 ≠ w₂ := (pm _).2
          rcases hwAB with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact hne2 (Subtype.ext hab)
          · exact hne1 (Subtype.ext hab)
      · dsimp only [f] at hab; rw [dite_eq_right ha2, dite_eq_right hb2, dite_eq_right ha0, dite_eq_right hb0] at hab
        split_ifs at hab with hay hby hby
        · exact congrArg (fun v : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ v.1.1) (hay.trans hby.symm)
        · exfalso
          have hne1 : (pm ⟨⟨b, hb2⟩, fun h ↦ hb0 (congrArg Subtype.val h)⟩).1 ≠ w₁ :=
            fun h ↦ hby (by apply pm.injective; rw [Equiv.apply_symm_apply]; exact Subtype.ext h)
          have hne2 : (pm ⟨⟨b, hb2⟩, fun h ↦ hb0 (congrArg Subtype.val h)⟩).1 ≠ w₂ := (pm _).2
          rcases hwAB with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hne1 (Subtype.ext hab.symm)
          · exact hne2 (Subtype.ext hab.symm)
        · exfalso
          have hne1 : (pm ⟨⟨a, ha2⟩, fun h ↦ ha0 (congrArg Subtype.val h)⟩).1 ≠ w₁ :=
            fun h ↦ hay (by apply pm.injective; rw [Equiv.apply_symm_apply]; exact Subtype.ext h)
          have hne2 : (pm ⟨⟨a, ha2⟩, fun h ↦ ha0 (congrArg Subtype.val h)⟩).1 ≠ w₂ := (pm _).2
          rcases hwAB with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hne1 (Subtype.ext hab)
          · exact hne2 (Subtype.ext hab)
        · have heq := pm.injective (Subtype.ext (Subtype.ext hab))
          exact congrArg (fun v : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ v.1.1) heq
  have hcard : Fintype.card U = Fintype.card W := by
    have h1 := Fintype.card_congr pm
    simp only [Fintype.card_subtype_compl, Fintype.card_subtype_eq] at h1
    have hU2 : 2 ≤ Fintype.card U := by
      have : ({u₀, u₂} : Finset U).card ≤ Fintype.card U := Finset.card_le_univ _
      rw [Finset.card_pair hu₀] at this; exact this
    have hW2 : 2 ≤ Fintype.card W := by
      have : ({w₀, w₂.1} : Finset W).card ≤ Fintype.card W := Finset.card_le_univ _
      rw [Finset.card_pair w₂.2.symm] at this; exact this
    omega
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩)

/-- Lift an `AltChain H pm a b L` in `H = bicBothGraph G ...` avoiding `{x, pm.symm y}` to
`AltChain G pmG u_start w_end (L.map (·.1.1))`, assuming `pmG` agrees with `pm` on `L`. -/
lemma altChain_lift_bicBoth
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    {pm : ({u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) ≃ ({w : {w : W // w ≠ w₀} // w ≠ w₂})}
    {pmG : U ≃ W}
    {a : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}}
    {b : {w : {w : W // w ≠ w₀} // w ≠ w₂}}
    {L : List {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}}
    (hL : AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) pm a b L)
    (u_start : U) (w_end : W)
    (hL_av : ∀ u ∈ L, u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧
      pm u ≠ ⟨w₁, hdegU.1⟩)
    (hpm_agree : ∀ u ∈ L, pmG u.1.1 = (pm u).1.1)
    (hnil : L = [] → G.adj u_start w_end)
    (hfirst : ∀ hpos : 0 < L.length, G.adj u_start (pm (L[0]'hpos)).1.1)
    (hlast : ∀ hpos : 0 < L.length, G.adj (L[L.length - 1]'(by omega)).1.1 w_end) :
    AltChain G pmG u_start w_end (L.map (fun u ↦ u.1.1)) := by
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  have hG_adj : ∀ u w, u ≠ x → w ≠ y → H.adj u w → G.adj u.1.1 w.1.1 := by
    intro u w hux hwy hadj
    have h1 := (bicBoth_adj_iff hdegW u w).mp hadj
    have hu1 : u.1.1 ≠ u₁ := fun h ↦ hux (Subtype.ext (Subtype.ext h))
    have hw1 : w.1 ≠ w₁ := fun h ↦ hwy (Subtype.ext h)
    simp only [hu1, hw1, ↓reduceIte] at h1
    exact h1
  refine ⟨hL.nodup.map (fun p q h ↦ Subtype.ext (Subtype.ext h)), ?_, ?_, ?_, ?_⟩
  · intro h0; exact hnil (List.eq_nil_of_length_eq_zero (by simpa using h0))
  · intro hpos; rw [List.length_map] at hpos
    rw [List.getElem_map, hpm_agree _ (List.getElem_mem hpos)]
    exact hfirst hpos
  · intro r hr; rw [List.length_map] at hr
    rw [List.getElem_map, List.getElem_map, hpm_agree _ (List.getElem_mem hr)]
    exact hG_adj _ _ (hL_av _ (List.getElem_mem (Nat.lt_of_succ_lt hr))).1
      (hL_av _ (List.getElem_mem hr)).2 (hL.mid_adj r hr)
  · intro hpos; rw [List.length_map] at hpos
    rw [List.getElem_map]; simp only [List.length_map]
    exact hlast hpos

/-- **`H29g` killer directly from a `WellFittedFourFan H x y`** with all 4 color pairs
`P0 : (u₁, w₁)`, `P1 : (u₁, w₂)`, `P2 : (u₂, w₁)`, `P3 : (u₂, w₂)`. -/
theorem not_pfaffian_bicBoth_H29g_of_fourFan
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (hpf : HasBipartitePfaffianSigning G) (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (K : WellFittedFourFan (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂)
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩)
    (h0x : G.adj u₁ (K.firstW 0).1.1) (h0y : G.adj (K.lastU 0).1.1 w₁.1)
    (h1x : G.adj u₁ (K.firstW 1).1.1) (h1y : G.adj (K.lastU 1).1.1 w₂.1)
    (h2x : G.adj u₂ (K.firstW 2).1.1) (h2y : G.adj (K.lastU 2).1.1 w₁.1)
    (h3x : G.adj u₂ (K.firstW 3).1.1) (h3y : G.adj (K.lastU 3).1.1 w₂.1) :
    False := by
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  have hu01 : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
  have hu12 : u₁ ≠ u₂ := hdegW.1
  have hw01 : w₀ ≠ w₁.1 := w₁.2.symm
  have hw02 : w₀ ≠ w₂.1 := w₂.2.symm
  have hw12 : w₁.1 ≠ w₂.1 := fun h ↦ hdegU.1 (Subtype.ext h)
  have hadj10 : G.adj u₁ w₀ := ((hdegW.2 u₁).mpr (Or.inl rfl)).1
  have hadj20 : G.adj u₂ w₀ := ((hdegW.2 u₂).mpr (Or.inr rfl)).1
  have hadj01 : G.adj u₀ w₁.1 := by
    have h := (hdegU.2 w₁).mpr (Or.inl rfl)
    change (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj ⟨u₀, hu₀⟩ w₁ at h
    exact (by simpa [bicontractW, deleteEdge, hu01, hu₀] using h : G.adj _ _ ∧ _).1
  have hadj02 : G.adj u₀ w₂.1 := by
    have h := (hdegU.2 w₂).mpr (Or.inr rfl)
    change (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj ⟨u₀, hu₀⟩ w₂ at h
    exact (by simpa [bicontractW, deleteEdge, hu01, hu₀] using h : G.adj _ _ ∧ _).1
  let pmG := liftPM_bicBoth_H29g hdegW hdegU K.pm K.hxy w₁.1 w₂.1 (Or.inl ⟨rfl, rfl⟩)
  have hpmG_u0 : pmG u₀ = w₂.1 := by
    dsimp only [pmG, liftPM_bicBoth_H29g, Equiv.ofBijective_apply]
    rw [dite_eq_right hu₀, dite_eq_left rfl]
  have hpmG_u2 : pmG u₂ = w₀ := by
    dsimp only [pmG, liftPM_bicBoth_H29g, Equiv.ofBijective_apply]
    rw [dite_eq_left rfl]
  have hpmG_u1 : pmG u₁ = (K.pm x).1.1 := by
    dsimp only [pmG, liftPM_bicBoth_H29g, Equiv.ofBijective_apply]
    rw [dite_eq_right hu12, dite_eq_right hu01.symm]
    have hKxy : K.pm x ≠ y := K.hxy
    have hne : x ≠ K.pm.symm y := fun h ↦ hKxy (by rw [h, Equiv.apply_symm_apply])
    exact ite_eq_right hne
  have hpmG_sy : pmG (K.pm.symm y).1.1 = w₁.1 := by
    dsimp only [pmG, liftPM_bicBoth_H29g, Equiv.ofBijective_apply]
    have h2 : (K.pm.symm y).1.1 ≠ u₂ := (K.pm.symm y).1.2
    have h0 : (K.pm.symm y).1.1 ≠ u₀ := fun h ↦ (K.pm.symm y).2 (Subtype.ext h)
    rw [dite_eq_right h2, dite_eq_right h0]
    exact ite_eq_left rfl
  have hpmG_other : ∀ u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩},
      u ≠ K.pm.symm y → pmG u.1.1 = (K.pm u).1.1 := by
    intro u hu
    dsimp only [pmG, liftPM_bicBoth_H29g, Equiv.ofBijective_apply]
    rw [dite_eq_right u.1.2, dite_eq_right (fun h ↦ u.2 (Subtype.ext h))]
    exact ite_eq_right hu
  have hpmG_adj : ∀ u, G.adj u (pmG u) := by
    intro u
    by_cases h2 : u = u₂
    · subst h2; rw [hpmG_u2]; exact hadj20
    · by_cases h0 : u = u₀
      · subst h0; rw [hpmG_u0]; exact hadj02
      · let uH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u, h2⟩, fun h ↦ h0 (congrArg Subtype.val h)⟩
        by_cases hsy : uH = K.pm.symm y
        · have hu_eq : u = (K.pm.symm y).1.1 := congrArg (fun v : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ v.1.1) hsy
          rw [hu_eq, hpmG_sy]; exact h0y
        · rw [show u = uH.1.1 from rfl, hpmG_other uH hsy]
          by_cases hx : uH = x
          · rw [hx]; exact h0x
          · have hwy : K.pm uH ≠ y := fun h ↦ hsy (by apply K.pm.injective; rw [Equiv.apply_symm_apply]; exact h)
            have h1 := (bicBoth_adj_iff hdegW uH (K.pm uH)).mp (K.hpm uH)
            have hu1 : uH.1.1 ≠ u₁ := fun h ↦ hx (Subtype.ext (Subtype.ext h))
            have hw1 : (K.pm uH).1 ≠ w₁ := fun h ↦ hwy (Subtype.ext h)
            simp only [hu1, hw1, ↓reduceIte] at h1; exact h1
  have hG_adj_H : ∀ u w, u ≠ x → w ≠ y → H.adj u w → G.adj u.1.1 w.1.1 := by
    intro u w hux hwy h
    have h1 := (bicBoth_adj_iff hdegW u w).mp h
    have hu1 : u.1.1 ≠ u₁ := fun hh ↦ hux (Subtype.ext (Subtype.ext hh))
    have hw1 : w.1 ≠ w₁ := fun hh ↦ hwy (Subtype.ext hh)
    simp only [hu1, hw1, ↓reduceIte] at h1; exact h1
  have hav_H : ∀ u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩},
      u ≠ x → u.1.1 ≠ u₀ ∧ u.1.1 ≠ u₁ ∧ u.1.1 ≠ u₂ :=
    fun u hux ↦ ⟨fun h ↦ u.2 (Subtype.ext h), fun h ↦ hux (Subtype.ext (Subtype.ext h)), u.1.2⟩
  -- Lift P0 to AltChain G pmG (pm.symm y).1.1 (pm x).1.1, then reverse to MatchedChain G pmG u₁ w₁.1!
  have hP0_alt : AltChain G pmG (K.pm.symm y).1.1 (K.pm x).1.1 (K.P0.map (fun u ↦ u.1.1)) := by
    refine altChain_lift_bicBoth hdegW hdegU K.hP0 _ _
      (fun u hu ↦ ⟨(K.hP0_av u hu).1, fun h ↦ (K.hP0_av u hu).2 (K.pm.injective (h.trans (Equiv.apply_symm_apply K.pm y).symm))⟩)
      (fun u hu ↦ hpmG_other u (K.hP0_av u hu).2)
      (fun hnil ↦ hG_adj_H _ _ (fun h ↦ (show K.pm x ≠ y from K.hxy) (by rw [← h, Equiv.apply_symm_apply])) K.hxy (K.hP0.empty_adj (by simp [hnil])))
      (fun hpos ↦ hG_adj_H _ _ (fun h ↦ (show K.pm x ≠ y from K.hxy) (by rw [← h, Equiv.apply_symm_apply]))
        (fun h ↦ (K.hP0_av _ (List.getElem_mem hpos)).2 (K.pm.injective (h.trans (Equiv.apply_symm_apply K.pm y).symm)))
        (K.hP0.head_adj hpos))
      (fun hpos ↦ hG_adj_H _ _ (K.hP0_av _ (List.getElem_mem _)).1 K.hxy (K.hP0.last_adj hpos))
  have hP11 : MatchedChain G pmG u₁ w₁.1 ((K.P0.map (fun u ↦ u.1.1)).reverse ++ [(K.pm.symm y).1.1]) :=
    altChain_to_matchedChain_rev hP0_alt hpmG_u1 hpmG_sy (by
      intro hmem; rcases List.mem_map.mp hmem with ⟨u, hu, heq⟩
      exact (K.hP0_av u hu).2 (Subtype.ext (Subtype.ext heq)))
  have hP12 : AltChain G pmG u₁ w₂.1 (K.P1.map (fun u ↦ u.1.1)) :=
    altChain_lift_bicBoth hdegW hdegU K.hP1 _ _
      (fun u hu ↦ ⟨(K.hP1_av u hu).1, fun h ↦ (K.hP1_av u hu).2 (K.pm.injective (h.trans (Equiv.apply_symm_apply K.pm y).symm))⟩)
      (fun u hu ↦ hpmG_other u (K.hP1_av u hu).2)
      (fun hnil ↦ absurd (by simp [hnil]) K.hP1_ne)
      (fun hpos ↦ by simpa [WellFittedFourFan.firstW, List.head_eq_getElem_zero] using h1x)
      (fun hpos ↦ by simpa [WellFittedFourFan.lastU, List.getLast_eq_getElem] using h1y)
  have hP21 : AltChain G pmG u₂ w₁.1 (K.P2.map (fun u ↦ u.1.1)) :=
    altChain_lift_bicBoth hdegW hdegU K.hP2 _ _
      (fun u hu ↦ ⟨(K.hP2_av u hu).1, fun h ↦ (K.hP2_av u hu).2 (K.pm.injective (h.trans (Equiv.apply_symm_apply K.pm y).symm))⟩)
      (fun u hu ↦ hpmG_other u (K.hP2_av u hu).2)
      (fun hnil ↦ absurd (by simp [hnil]) K.hP2_ne)
      (fun hpos ↦ by simpa [WellFittedFourFan.firstW, List.head_eq_getElem_zero] using h2x)
      (fun hpos ↦ by simpa [WellFittedFourFan.lastU, List.getLast_eq_getElem] using h2y)
  have hP22 : AltChain G pmG u₂ w₂.1 (K.P3.map (fun u ↦ u.1.1)) :=
    altChain_lift_bicBoth hdegW hdegU K.hP3 _ _
      (fun u hu ↦ ⟨(K.hP3_av u hu).1, fun h ↦ (K.hP3_av u hu).2 (K.pm.injective (h.trans (Equiv.apply_symm_apply K.pm y).symm))⟩)
      (fun u hu ↦ hpmG_other u (K.hP3_av u hu).2)
      (fun hnil ↦ absurd (by simp [hnil]) K.hP3_ne)
      (fun hpos ↦ by simpa [WellFittedFourFan.firstW, List.head_eq_getElem_zero] using h3x)
      (fun hpos ↦ by simpa [WellFittedFourFan.lastU, List.getLast_eq_getElem] using h3y)
  have hsy_ne : (K.pm.symm y).1.1 ≠ u₀ ∧ (K.pm.symm y).1.1 ≠ u₁ ∧ (K.pm.symm y).1.1 ≠ u₂ :=
    hav_H _ (fun h ↦ (show K.pm x ≠ y from K.hxy) (by rw [← h, Equiv.apply_symm_apply]))
  have hmem_map_disj : ∀ (A B : List {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}),
      (∀ u ∈ A, u ∉ B) → ∀ v ∈ A.map (fun u ↦ u.1.1), v ∉ B.map (fun u ↦ u.1.1) := by
    intro A B hd v hv1 hv2
    rcases List.mem_map.mp hv1 with ⟨a, ha, rfl⟩
    rcases List.mem_map.mp hv2 with ⟨b, hb, hab⟩
    have : a = b := Subtype.ext (Subtype.ext hab.symm)
    subst this; exact hd a ha hb
  exact not_pfaffian_bicBoth_H29g hpf u₀ u₁ u₂ w₀ w₁.1 w₂.1 hu01 hu₀ hu12 hw01 hw02 hw12
    hadj hadj10 hadj01 pmG hpmG_adj hpmG_u0 hpmG_u2 _ _ _ _ hP11 hP12 hP21 hP22
    (fun v hv ↦ by
      rcases List.mem_append.mp hv with h1 | h2
      · rcases List.mem_map.mp (List.mem_reverse.mp h1) with ⟨u, hu, rfl⟩; exact hav_H u (K.hP0_av u hu).1
      · rw [List.mem_singleton] at h2; subst h2; exact hsy_ne)
    (fun v hv ↦ by rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩; exact hav_H u (K.hP1_av u hu).1)
    (fun v hv ↦ by rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩; exact hav_H u (K.hP2_av u hu).1)
    (fun v hv ↦ by rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩; exact hav_H u (K.hP3_av u hu).1)
    (fun v hv1 hv2 ↦ by
      rcases List.mem_append.mp hv1 with h1 | h2
      · exact hmem_map_disj K.P0 K.P1 K.h01 v (List.mem_reverse.mp h1) hv2
      · rw [List.mem_singleton] at h2; subst h2; rcases List.mem_map.mp hv2 with ⟨u, hu, heq⟩
        exact (K.hP1_av u hu).2 (Subtype.ext (Subtype.ext heq)))
    (fun v hv1 hv2 ↦ by
      rcases List.mem_append.mp hv1 with h1 | h2
      · exact hmem_map_disj K.P0 K.P2 K.h02 v (List.mem_reverse.mp h1) hv2
      · rw [List.mem_singleton] at h2; subst h2; rcases List.mem_map.mp hv2 with ⟨u, hu, heq⟩
        exact (K.hP2_av u hu).2 (Subtype.ext (Subtype.ext heq)))
    (fun v hv1 hv2 ↦ by
      rcases List.mem_append.mp hv1 with h1 | h2
      · exact hmem_map_disj K.P0 K.P3 K.h03 v (List.mem_reverse.mp h1) hv2
      · rw [List.mem_singleton] at h2; subst h2; rcases List.mem_map.mp hv2 with ⟨u, hu, heq⟩
        exact (K.hP3_av u hu).2 (Subtype.ext (Subtype.ext heq)))
    (hmem_map_disj K.P1 K.P2 K.h12) (hmem_map_disj K.P1 K.P3 K.h13) (hmem_map_disj K.P2 K.P3 K.h23)

end Helpers

end MathLean.Erdos151.D5.BicBoth

-- === Merged from hbicBoth_caseB_case5_part8.lean ===
namespace MathLean.Erdos151.D5.BicBoth

open MathLean.Erdos151.C1 MathLean.Erdos151.C3 MathLean.Erdos151.C4
open MathLean.Erdos151.D1 MathLean.Erdos151.D2 MathLean.Erdos151.D3 MathLean.Erdos151.D4
open MathLean.Erdos151.D5 MathLean.Erdos151.D5.SphereMap MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.CaseB2 MathLean.Erdos151.D5.BicW MathLean.Erdos151.D5.BicWCaseB

/-! ## Case 5 Part 8: `altChain_split`, `liftPM_bicBoth_gen_spec`, and `not_pfaffian_bicBoth_H29i_of_H` -/

section SplitAndH29iH

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- Split an `AltChain H pm a b L` at an internal vertex `v ∈ L` into
`L.take (L.idxOf v) : AltChain H pm a (pm v)` and
`L.drop (L.idxOf v + 1) : AltChain H pm v b`. -/
lemma altChain_split {H : BipGraph U W} {pm : U → W} {a : U} {b : W} {L : List U}
    (hL : AltChain H pm a b L) {v : U} (hv : v ∈ L) :
    AltChain H pm a (pm v) (L.take (L.idxOf v)) ∧
    AltChain H pm v b (L.drop (L.idxOf v + 1)) := by
  let idx := L.idxOf v
  have hidx : idx < L.length := List.idxOf_lt_length_of_mem hv
  have hget : L[idx]'hidx = v := List.getElem_idxOf hidx
  have hlen_t : (L.take idx).length = idx := List.length_take_of_le (by omega)
  have hlen_d : (L.drop (idx + 1)).length = L.length - (idx + 1) := List.length_drop
  constructor
  · refine ⟨hL.nodup.take, ?_, ?_, ?_, ?_⟩
    · intro h0
      have hidx0 : idx = 0 := by rw [hlen_t] at h0; exact h0
      have hpos : 0 < L.length := by omega
      have h0eq : L[0]'hpos = v := by simpa [hidx0] using hget
      rw [← h0eq]; exact hL.head_adj hpos
    · intro hpos
      rw [List.getElem_take]
      exact hL.head_adj (by omega)
    · intro k hk
      rw [hlen_t] at hk
      rw [List.getElem_take, List.getElem_take]
      exact hL.mid_adj k (by omega)
    · intro hpos
      rw [List.getElem_take]
      have hst := hL.mid_adj (idx - 1) (by rw [hlen_t] at hpos; omega)
      have h1 : L[(L.take idx).length - 1]'(by omega) = L[idx - 1]'(by omega) := by congr 1; rw [hlen_t]
      have h2 : L[idx - 1 + 1]'(by rw [hlen_t] at hpos; omega) = v := by
        have : L[idx - 1 + 1]'(by rw [hlen_t] at hpos; omega) = L[idx]'hidx := by congr 1; rw [hlen_t] at hpos; omega
        rw [this, hget]
      rw [h1]; rw [h2] at hst; exact hst
  · refine ⟨hL.nodup.drop, ?_, ?_, ?_, ?_⟩
    · intro h0
      have hlast : idx = L.length - 1 := by rw [hlen_d] at h0; omega
      have hpos : 0 < L.length := by omega
      have hle : L[L.length - 1]'(by omega) = v := by simpa [hlast] using hget
      rw [← hle]; exact hL.last_adj hpos
    · intro hpos
      rw [List.getElem_drop]
      have hst := hL.mid_adj idx (by rw [hlen_d] at hpos; omega)
      rw [hget] at hst
      simpa [Nat.add_zero] using hst
    · intro k hk
      rw [hlen_d] at hk
      rw [List.getElem_drop, List.getElem_drop]
      have hst := hL.mid_adj (idx + 1 + k) (by omega)
      have h1 : L[List.idxOf v L + 1 + (k + 1)]'(by omega) = L[idx + 1 + k + 1]'(by omega) := by congr 1
      rw [h1]; exact hst
    · intro hpos
      rw [List.getElem_drop]
      have h1 : L[idx + 1 + ((L.drop (idx + 1)).length - 1)]'(by rw [hlen_d] at hpos ⊢; omega) =
          L[L.length - 1]'(by omega) := by congr 1; rw [hlen_d] at hpos ⊢; omega
      rw [h1]; exact hL.last_adj (by omega)

/-- Packaged opaque existential form of `altChain_split` to keep downstream goals fast. -/
lemma altChain_split_exists {H : BipGraph U W} {pm : U → W} {a : U} {b : W} {L : List U}
    (hL : AltChain H pm a b L) (hL_ne : L ≠ []) {v : U} (hv : v ∈ L) :
    ∃ L_lo L_hi : List U,
      AltChain H pm a (pm v) L_lo ∧
      AltChain H pm v b L_hi ∧
      (∀ u ∈ L_lo, u ∈ L) ∧
      (∀ u ∈ L_hi, u ∈ L) ∧
      v ∉ L_lo ∧
      v ∉ L_hi ∧
      (∀ u ∈ L_lo, u ∉ L_hi) ∧
      (L_lo = [] → v = L.head hL_ne) ∧
      (∀ hpos : 0 < L_lo.length, L_lo[0]'hpos = L.head hL_ne) ∧
      (L_hi = [] → v = L.getLast hL_ne) ∧
      (∀ hpos : 0 < L_hi.length, L_hi[L_hi.length - 1]'(by omega) = L.getLast hL_ne) := by
  let idx := L.idxOf v
  have hidx : idx < L.length := List.idxOf_lt_length_of_mem hv
  have hget : L[idx]'hidx = v := List.getElem_idxOf hidx
  have hlen_t : (L.take idx).length = idx := List.length_take_of_le (by omega)
  have hlen_d : (L.drop (idx + 1)).length = L.length - (idx + 1) := List.length_drop
  obtain ⟨hlo, hhi⟩ := altChain_split hL hv
  refine ⟨L.take idx, L.drop (idx + 1), hlo, hhi,
    fun _ hu ↦ List.mem_of_mem_take hu,
    fun _ hu ↦ List.mem_of_mem_drop hu,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    rcases List.getElem_of_mem h with ⟨i, hi, heq⟩
    rw [List.getElem_take] at heq
    have hi' : i < idx := by rw [hlen_t] at hi; exact hi
    have hlt : i < L.length := by omega
    have hinj := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hL.nodup)
      (a₁ := ⟨i, hlt⟩) (a₂ := ⟨idx, hidx⟩) (heq.trans hget.symm))
    dsimp at hinj; omega
  · intro h
    rcases List.getElem_of_mem h with ⟨i, hi, heq⟩
    rw [List.getElem_drop] at heq
    have hi' : i < L.length - (idx + 1) := by rw [hlen_d] at hi; exact hi
    have hlt : idx + 1 + i < L.length := by omega
    have hinj := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hL.nodup)
      (a₁ := ⟨idx + 1 + i, hlt⟩) (a₂ := ⟨idx, hidx⟩) (heq.trans hget.symm))
    dsimp at hinj; omega
  · intro u h1 h2
    rcases List.getElem_of_mem h1 with ⟨i, hi, heq1⟩
    rcases List.getElem_of_mem h2 with ⟨j, hj, heq2⟩
    rw [List.getElem_take] at heq1; rw [List.getElem_drop] at heq2
    have hi' : i < idx := by rw [hlen_t] at hi; exact hi
    have hj' : j < L.length - (idx + 1) := by rw [hlen_d] at hj; exact hj
    have hinj := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hL.nodup)
      (a₁ := ⟨i, by omega⟩) (a₂ := ⟨idx + 1 + j, by omega⟩) (heq1.trans heq2.symm))
    dsimp at hinj; omega
  · intro hnil
    have hidx0 : idx = 0 := by rw [← hlen_t, hnil]; rfl
    rw [List.head_eq_getElem_zero]; simpa [hidx0] using hget.symm
  · intro hpos
    rw [List.getElem_take, List.head_eq_getElem_zero]
  · intro hnil
    have hlen0 : (L.drop (idx + 1)).length = 0 := by rw [hnil]; rfl
    have hlast : idx = L.length - 1 := by rw [hlen_d] at hlen0; omega
    rw [List.getLast_eq_getElem]; simpa [hlast] using hget.symm
  · intro hpos
    rw [List.getElem_drop, List.getLast_eq_getElem]
    congr 1; rw [hlen_d] at hpos ⊢; omega

/-- Packaged opaque existential form of `liftPM_bicBoth_H29g` (with optional `u₁ ↔ u₂` swap)
so downstream theorems never unfold `Equiv.ofBijective`. -/
lemma liftPM_bicBoth_gen_spec
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (pm : ({u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) ≃ ({w : {w : W // w ≠ w₀} // w ≠ w₂}))
    (hxy : pm ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ≠ ⟨w₁, hdegU.1⟩)
    (uA uB : U) (huAB : (uA = u₁ ∧ uB = u₂) ∨ (uA = u₂ ∧ uB = u₁))
    (wA wB : W) (hwAB : (wA = w₁.1 ∧ wB = w₂.1) ∨ (wA = w₂.1 ∧ wB = w₁.1)) :
    ∃ pmG : U ≃ W,
      pmG u₀ = wB ∧
      pmG uA = w₀ ∧
      pmG uB = (pm ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩).1.1 ∧
      pmG (pm.symm ⟨w₁, hdegU.1⟩).1.1 = wA ∧
      ∀ u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩},
        u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ →
        u ≠ pm.symm ⟨w₁, hdegU.1⟩ →
        pmG u.1.1 = (pm u).1.1 := by
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  have hu01 : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
  have hu12 : u₁ ≠ u₂ := hdegW.1
  let base : U ≃ W := liftPM_bicBoth_H29g hdegW hdegU pm hxy wA wB hwAB
  have hbase_u0 : base u₀ = wB := by
    dsimp only [base, liftPM_bicBoth_H29g, Equiv.ofBijective_apply]
    rw [dite_eq_right hu₀, dite_eq_left rfl]
  have hbase_u2 : base u₂ = w₀ := by
    dsimp only [base, liftPM_bicBoth_H29g, Equiv.ofBijective_apply]
    rw [dite_eq_left rfl]
  have hbase_u1 : base u₁ = (pm x).1.1 := by
    have hne : x ≠ pm.symm y := fun h ↦ hxy (by
      have : pm x = pm (pm.symm y) := congrArg pm h
      simpa using this)
    dsimp only [base, liftPM_bicBoth_H29g, Equiv.ofBijective_apply]
    rw [dite_eq_right hu12, dite_eq_right hu01.symm, ite_eq_right hne]
  have hbase_sy : base (pm.symm y).1.1 = wA := by
    have hne2 : (pm.symm y).1.1 ≠ u₂ := (pm.symm y).1.2
    have hne0 : (pm.symm y).1.1 ≠ u₀ := fun h ↦ (pm.symm y).2 (Subtype.ext h)
    dsimp only [base, liftPM_bicBoth_H29g, Equiv.ofBijective_apply]
    rw [dite_eq_right hne2, dite_eq_right hne0, ite_eq_left rfl]
  have hbase_other : ∀ u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩},
      u ≠ x → u ≠ pm.symm y → base u.1.1 = (pm u).1.1 := by
    intro u _ husy
    have hne2 : u.1.1 ≠ u₂ := u.1.2
    have hne0 : u.1.1 ≠ u₀ := fun h ↦ u.2 (Subtype.ext h)
    dsimp only [base, liftPM_bicBoth_H29g, Equiv.ofBijective_apply]
    rw [dite_eq_right hne2, dite_eq_right hne0, ite_eq_right husy]
  rcases huAB with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨(Equiv.swap u₁ u₂).trans base, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hu01 hu₀, hbase_u0]
    · rw [h1]; simp only [Equiv.trans_apply, Equiv.swap_apply_left, hbase_u2]
    · rw [h2]; simp only [Equiv.trans_apply, Equiv.swap_apply_right, hbase_u1]; rfl
    · have hne1 : (pm.symm y).1.1 ≠ u₁ := fun h ↦ hxy (by
        have h1' : pm.symm y = x := Subtype.ext (Subtype.ext h)
        have h2' : pm (pm.symm y) = pm x := congrArg pm h1'
        simpa [y] using h2'.symm)
      have hne2 : (pm.symm y).1.1 ≠ u₂ := (pm.symm y).1.2
      change base (Equiv.swap u₁ u₂ (pm.symm y).1.1) = wA
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, hbase_sy]
    · intro u hux husy
      have hne1 : u.1.1 ≠ u₁ := fun h ↦ hux (Subtype.ext (Subtype.ext h))
      have hne2 : u.1.1 ≠ u₂ := u.1.2
      simp only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2, hbase_other u hux husy]
  · rw [h1, h2]; exact ⟨base, hbase_u0, hbase_u2, hbase_u1, hbase_sy, hbase_other⟩
/-- **`H`-level `H29i` killer (all 4 color symmetries at once!):**
In `H = bicBothGraph G ...` with PM `pm` (`pm x ≠ y`), `{uA, uB} = {u₁, u₂}`, `{wA, wB} = {w₁.1, w₂.1}`:
- `P_T : AltChain H pm (pm.symm y) (pm x)` of color `(uB, wA)`,
- `P_A : AltChain H pm x y` (nonempty) of color `(uA, wA)` with `a ∈ P_A`,
- `P_B : AltChain H pm x y` (nonempty) of color `(uB, wB)` with `v_b ∈ P_B`,
- `Q : AltChain H pm a (pm v_b)`,
all pairwise disjoint and avoiding `{x, pm.symm y}`, implies `False`. -/
theorem not_pfaffian_bicBoth_H29i_of_H
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (hpf : HasBipartitePfaffianSigning G) (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (pm : ({u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) ≃ ({w : {w : W // w ≠ w₀} // w ≠ w₂}))
    (hpm : ∀ u, (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj u (pm u))
    (hxy : pm ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ≠ ⟨w₁, hdegU.1⟩)
    (uA uB : U) (huAB : (uA = u₁ ∧ uB = u₂) ∨ (uA = u₂ ∧ uB = u₁))
    (wA wB : W) (hwAB : (wA = w₁.1 ∧ wB = w₂.1) ∨ (wA = w₂.1 ∧ wB = w₁.1))
    (P_T P_A P_B Q : List {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
    (hPT : AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) pm
      (pm.symm ⟨w₁, hdegU.1⟩) (pm ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩) P_T)
    (hPA : AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) pm
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩ P_A)
    (hPB : AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) pm
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩ P_B)
    (hPA_ne : P_A ≠ []) (hPB_ne : P_B ≠ [])
    (a v_b : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
    (ha : a ∈ P_A) (hvb : v_b ∈ P_B)
    (hQ : AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) pm a (pm v_b) Q)
    (hTx : G.adj uB (pm ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩).1.1)
    (hTy : G.adj (pm.symm ⟨w₁, hdegU.1⟩).1.1 wA)
    (hAx : G.adj uA (pm (P_A.head hPA_ne)).1.1)
    (hAy : G.adj (P_A.getLast hPA_ne).1.1 wA)
    (hBx : G.adj uB (pm (P_B.head hPB_ne)).1.1)
    (hBy : G.adj (P_B.getLast hPB_ne).1.1 wB)
    (hPT_av : ∀ u ∈ P_T, u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧ u ≠ pm.symm ⟨w₁, hdegU.1⟩)
    (hPA_av : ∀ u ∈ P_A, u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧ u ≠ pm.symm ⟨w₁, hdegU.1⟩)
    (hPB_av : ∀ u ∈ P_B, u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧ u ≠ pm.symm ⟨w₁, hdegU.1⟩)
    (hQ_av : ∀ u ∈ Q, u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧ u ≠ pm.symm ⟨w₁, hdegU.1⟩)
    (hTA : ∀ u ∈ P_T, u ∉ P_A) (hTB : ∀ u ∈ P_T, u ∉ P_B) (hTQ : ∀ u ∈ P_T, u ∉ Q)
    (hAB : ∀ u ∈ P_A, u ∉ P_B) (hAQ : ∀ u ∈ P_A, u ∉ Q) (hBQ : ∀ u ∈ P_B, u ∉ Q) :
    False := by
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  have hxy' : pm x ≠ y := hxy
  have hu01 : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
  have hu12 : u₁ ≠ u₂ := hdegW.1
  have hu0A : u₀ ≠ uA := by rcases huAB with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]; exact hu01; exact hu₀
  have hu0B : u₀ ≠ uB := by rcases huAB with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]; exact hu₀; exact hu01
  have huAB_ne : uA ≠ uB := by rcases huAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]; exact hu12; exact hu12.symm
  have hw0A : w₀ ≠ wA := by rcases hwAB with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]; exact w₁.2.symm; exact w₂.2.symm
  have hadj10 : G.adj u₁ w₀ := ((hdegW.2 u₁).mpr (Or.inl rfl)).1
  have hadj20 : G.adj u₂ w₀ := ((hdegW.2 u₂).mpr (Or.inr rfl)).1
  have hadjA0 : G.adj uA w₀ := by rcases huAB with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]; exact hadj10; exact hadj20
  have hadjB0 : G.adj uB w₀ := by rcases huAB with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]; exact hadj20; exact hadj10
  have hadj01 : G.adj u₀ w₁.1 := by
    have h := (hdegU.2 w₁).mpr (Or.inl rfl)
    change (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj ⟨u₀, hu₀⟩ w₁ at h
    exact (by simpa [bicontractW, deleteEdge, hu01, hu₀] using h : G.adj _ _ ∧ _).1
  have hadj02 : G.adj u₀ w₂.1 := by
    have h := (hdegU.2 w₂).mpr (Or.inr rfl)
    change (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj ⟨u₀, hu₀⟩ w₂ at h
    exact (by simpa [bicontractW, deleteEdge, hu01, hu₀] using h : G.adj _ _ ∧ _).1
  have hadj0A : G.adj u₀ wA := by rcases hwAB with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]; exact hadj01; exact hadj02
  have hadj0B : G.adj u₀ wB := by rcases hwAB with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]; exact hadj02; exact hadj01
  obtain ⟨pmG, hpmG_u0, hpmG_uA, hpmG_uB, hpmG_sy, hpmG_other⟩ :=
    liftPM_bicBoth_gen_spec hdegW hdegU pm hxy uA uB huAB wA wB hwAB
  have hG_adj_H : ∀ u w, u ≠ x → w ≠ y → (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj u w → G.adj u.1.1 w.1.1 := by
    intro u w hux hwy h
    have h1 := (bicBoth_adj_iff hdegW u w).mp h
    have hu1 : u.1.1 ≠ u₁ := fun hh ↦ hux (Subtype.ext (Subtype.ext hh))
    have hw1 : w.1 ≠ w₁ := fun hh ↦ hwy (Subtype.ext hh)
    simp only [hu1, hw1, ↓reduceIte] at h1; exact h1
  have hpmG_adj : ∀ u, G.adj u (pmG u) := by
    intro u
    by_cases h0 : u = u₀
    · rw [h0, hpmG_u0]; exact hadj0B
    · by_cases hA : u = uA
      · rw [hA, hpmG_uA]; exact hadjA0
      · by_cases hB : u = uB
        · rw [hB, hpmG_uB]; exact hTx
        · have hu1 : u ≠ u₁ := by rcases huAB with ⟨h1, _⟩ | ⟨_, h2⟩; rw [← h1]; exact hA; rw [← h2]; exact hB
          have hu2 : u ≠ u₂ := by rcases huAB with ⟨_, h2⟩ | ⟨h1, _⟩; rw [← h2]; exact hB; rw [← h1]; exact hA
          let uH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u, hu2⟩, fun h ↦ h0 (congrArg Subtype.val h)⟩
          have hux : uH ≠ x := fun h ↦ hu1 (congrArg (fun v : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ v.1.1) h)
          by_cases hsy : uH = pm.symm y
          · have : u = (pm.symm y).1.1 := congrArg (fun v : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ v.1.1) hsy
            rw [this, hpmG_sy]; exact hTy
          · rw [show u = uH.1.1 from rfl, hpmG_other uH hux hsy]
            exact hG_adj_H uH (pm uH) hux (fun h ↦ hsy (by apply pm.injective; rw [Equiv.apply_symm_apply]; exact h)) (hpm uH)
  obtain ⟨PA_lo, PA_hi, hPA_lo, hPA_hi, hPA_lo_sub, hPA_hi_sub, ha_not_lo, ha_not_hi, hPA_lo_hi,
    hPA_lo_nil, hPA_lo_head, hPA_hi_nil, hPA_hi_last⟩ := altChain_split_exists hPA hPA_ne ha
  obtain ⟨PB_lo, PB_hi, hPB_lo, hPB_hi, hPB_lo_sub, hPB_hi_sub, hvb_not_lo, hvb_not_hi, hPB_lo_hi,
    hPB_lo_nil, hPB_lo_head, hPB_hi_nil, hPB_hi_last⟩ := altChain_split_exists hPB hPB_ne hvb
  have hG_PT : AltChain G pmG (pm.symm y).1.1 (pm x).1.1 (P_T.map (·.1.1)) :=
    altChain_lift_bicBoth hdegW hdegU hPT _ _
      (fun u hu ↦ ⟨(hPT_av u hu).1, fun h ↦ (hPT_av u hu).2 (pm.injective (h.trans (Equiv.apply_symm_apply pm y).symm))⟩)
      (fun u hu ↦ hpmG_other u (hPT_av u hu).1 (hPT_av u hu).2)
      (fun hnil ↦ hG_adj_H _ _ (fun h ↦ hxy' (by rw [← h, Equiv.apply_symm_apply])) hxy' (hPT.empty_adj (by simp [hnil])))
      (fun hpos ↦ hG_adj_H _ _ (fun h ↦ hxy' (by rw [← h, Equiv.apply_symm_apply]))
        (fun h ↦ (hPT_av _ (List.getElem_mem hpos)).2 (pm.injective (h.trans (Equiv.apply_symm_apply pm y).symm)))
        (hPT.head_adj hpos))
      (fun hpos ↦ hG_adj_H _ _ (hPT_av _ (List.getElem_mem _)).1 hxy' (hPT.last_adj hpos))
  have hM1 : MatchedChain G pmG uB wA ((P_T.map (·.1.1)).reverse ++ [(pm.symm y).1.1]) :=
    altChain_to_matchedChain_rev hG_PT hpmG_uB hpmG_sy (by
      intro hmem; rcases List.mem_map.mp hmem with ⟨u, hu, heq⟩
      exact (hPT_av u hu).2 (Subtype.ext (Subtype.ext heq)))
  have hG_PB_hi : AltChain G pmG v_b.1.1 wB (PB_hi.map (·.1.1)) :=
    altChain_lift_bicBoth hdegW hdegU hPB_hi _ _
      (fun u hu ↦ ⟨(hPB_av u (hPB_hi_sub u hu)).1, fun h ↦ (hPB_av u (hPB_hi_sub u hu)).2 (pm.injective (h.trans (Equiv.apply_symm_apply pm y).symm))⟩)
      (fun u hu ↦ hpmG_other u (hPB_av u (hPB_hi_sub u hu)).1 (hPB_av u (hPB_hi_sub u hu)).2)
      (fun hnil ↦ by rw [hPB_hi_nil hnil]; exact hBy)
      (fun hpos ↦ hG_adj_H _ _ (hPB_av v_b hvb).1
        (fun h ↦ (hPB_av _ (hPB_hi_sub _ (List.getElem_mem hpos))).2 (pm.injective (h.trans (Equiv.apply_symm_apply pm y).symm)))
        (hPB_hi.head_adj hpos))
      (fun hpos ↦ by rw [hPB_hi_last hpos]; exact hBy)
  have hM0 : MatchedChain G pmG u₀ (pm v_b).1.1 ((PB_hi.map (·.1.1)).reverse ++ [v_b.1.1]) :=
    altChain_to_matchedChain_rev hG_PB_hi hpmG_u0 (hpmG_other v_b (hPB_av v_b hvb).1 (hPB_av v_b hvb).2) (by
      intro hmem; rcases List.mem_map.mp hmem with ⟨u, hu, heq⟩
      have : u = v_b := Subtype.ext (Subtype.ext heq); rw [this] at hu; exact hvb_not_hi hu)
  have hG_PA_lo : AltChain G pmG uA (pm a).1.1 (PA_lo.map (·.1.1)) :=
    altChain_lift_bicBoth hdegW hdegU hPA_lo _ _
      (fun u hu ↦ ⟨(hPA_av u (hPA_lo_sub u hu)).1, fun h ↦ (hPA_av u (hPA_lo_sub u hu)).2 (pm.injective (h.trans (Equiv.apply_symm_apply pm y).symm))⟩)
      (fun u hu ↦ hpmG_other u (hPA_av u (hPA_lo_sub u hu)).1 (hPA_av u (hPA_lo_sub u hu)).2)
      (fun hnil ↦ by rw [hPA_lo_nil hnil]; exact hAx)
      (fun hpos ↦ by rw [hPA_lo_head hpos]; exact hAx)
      (fun hpos ↦ hG_adj_H _ _ (hPA_av _ (hPA_lo_sub _ (List.getElem_mem _))).1
        (fun h ↦ (hPA_av a ha).2 (pm.injective (h.trans (Equiv.apply_symm_apply pm y).symm)))
        (hPA_lo.last_adj hpos))
  have hM2 : MatchedChain G pmG a.1.1 w₀ ((PA_lo.map (·.1.1)).reverse ++ [uA]) :=
    altChain_to_matchedChain_rev hG_PA_lo (hpmG_other a (hPA_av a ha).1 (hPA_av a ha).2) hpmG_uA (by
      intro hmem; rcases List.mem_map.mp hmem with ⟨u, hu, heq⟩
      rcases huAB with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1] at heq; exact (hPA_av u (hPA_lo_sub u hu)).1 (Subtype.ext (Subtype.ext heq))
      · rw [h1] at heq; exact u.1.2 heq)
  have hL10 : AltChain G pmG uB (pm v_b).1.1 (PB_lo.map (·.1.1)) :=
    altChain_lift_bicBoth hdegW hdegU hPB_lo _ _
      (fun u hu ↦ ⟨(hPB_av u (hPB_lo_sub u hu)).1, fun h ↦ (hPB_av u (hPB_lo_sub u hu)).2 (pm.injective (h.trans (Equiv.apply_symm_apply pm y).symm))⟩)
      (fun u hu ↦ hpmG_other u (hPB_av u (hPB_lo_sub u hu)).1 (hPB_av u (hPB_lo_sub u hu)).2)
      (fun hnil ↦ by rw [hPB_lo_nil hnil]; exact hBx)
      (fun hpos ↦ by rw [hPB_lo_head hpos]; exact hBx)
      (fun hpos ↦ hG_adj_H _ _ (hPB_av _ (hPB_lo_sub _ (List.getElem_mem _))).1
        (fun h ↦ (hPB_av v_b hvb).2 (pm.injective (h.trans (Equiv.apply_symm_apply pm y).symm)))
        (hPB_lo.last_adj hpos))
  have hL20 : AltChain G pmG a.1.1 (pm v_b).1.1 (Q.map (·.1.1)) :=
    altChain_lift_bicBoth hdegW hdegU hQ _ _
      (fun u hu ↦ ⟨(hQ_av u hu).1, fun h ↦ (hQ_av u hu).2 (pm.injective (h.trans (Equiv.apply_symm_apply pm y).symm))⟩)
      (fun u hu ↦ hpmG_other u (hQ_av u hu).1 (hQ_av u hu).2)
      (fun hnil ↦ hG_adj_H _ _ (hPA_av a ha).1
        (fun h ↦ (hPB_av v_b hvb).2 (pm.injective (h.trans (Equiv.apply_symm_apply pm y).symm)))
        (hQ.empty_adj (by simp [hnil])))
      (fun hpos ↦ hG_adj_H _ _ (hPA_av a ha).1
        (fun h ↦ (hQ_av _ (List.getElem_mem hpos)).2 (pm.injective (h.trans (Equiv.apply_symm_apply pm y).symm)))
        (hQ.head_adj hpos))
      (fun hpos ↦ hG_adj_H _ _ (hQ_av _ (List.getElem_mem _)).1
        (fun h ↦ (hPB_av v_b hvb).2 (pm.injective (h.trans (Equiv.apply_symm_apply pm y).symm)))
        (hQ.last_adj hpos))
  have hL21 : AltChain G pmG a.1.1 wA (PA_hi.map (·.1.1)) :=
    altChain_lift_bicBoth hdegW hdegU hPA_hi _ _
      (fun u hu ↦ ⟨(hPA_av u (hPA_hi_sub u hu)).1, fun h ↦ (hPA_av u (hPA_hi_sub u hu)).2 (pm.injective (h.trans (Equiv.apply_symm_apply pm y).symm))⟩)
      (fun u hu ↦ hpmG_other u (hPA_av u (hPA_hi_sub u hu)).1 (hPA_av u (hPA_hi_sub u hu)).2)
      (fun hnil ↦ by rw [hPA_hi_nil hnil]; exact hAy)
      (fun hpos ↦ hG_adj_H _ _ (hPA_av a ha).1
        (fun h ↦ (hPA_av _ (hPA_hi_sub _ (List.getElem_mem hpos))).2 (pm.injective (h.trans (Equiv.apply_symm_apply pm y).symm)))
        (hPA_hi.head_adj hpos))
      (fun hpos ↦ by rw [hPA_hi_last hpos]; exact hAy)
  have hav_H : ∀ u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩},
      u ≠ x → u ≠ a → u.1.1 ≠ u₀ ∧ u.1.1 ≠ uB ∧ u.1.1 ≠ a.1.1 := by
    intro u hux hua
    refine ⟨fun h ↦ u.2 (Subtype.ext h), ?_, fun h ↦ hua (Subtype.ext (Subtype.ext h))⟩
    rcases huAB with ⟨_, h2⟩ | ⟨_, h2⟩
    · rw [h2]; exact u.1.2
    · rw [h2]; exact fun h ↦ hux (Subtype.ext (Subtype.ext h))
  have hmem_map_disj : ∀ (X Y : List {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}),
      (∀ u ∈ X, u ∉ Y) → ∀ v ∈ X.map (·.1.1), v ∉ Y.map (·.1.1) := by
    intro X Y hd v hv1 hv2
    rcases List.mem_map.mp hv1 with ⟨p, hp, rfl⟩
    rcases List.mem_map.mp hv2 with ⟨q, hq, hpq⟩
    have : p = q := Subtype.ext (Subtype.ext hpq.symm); rw [this] at hp; exact hd q hp hq
  have hu0a : u₀ ≠ a.1.1 := fun h ↦ a.2 (Subtype.ext h.symm)
  have huBa : uB ≠ a.1.1 := by
    rcases huAB with ⟨_, h2⟩ | ⟨_, h2⟩
    · rw [h2]; exact a.1.2.symm
    · rw [h2]; exact fun h ↦ (hPA_av a ha).1 (Subtype.ext (Subtype.ext h.symm))
  have hw0b : w₀ ≠ (pm v_b).1.1 := (pm v_b).1.2.symm
  have hwAb : wA ≠ (pm v_b).1.1 := by
    intro h
    rcases hwAB with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1] at h
      exact (hPB_av v_b hvb).2 (pm.injective ((Subtype.ext (Subtype.ext h)).symm.trans (Equiv.apply_symm_apply pm y).symm))
    · rw [h1] at h; exact (pm v_b).2 (Subtype.ext h.symm)
  have hsy_ne_x : pm.symm y ≠ x := fun h ↦ hxy' (by rw [← h, Equiv.apply_symm_apply])
  have hsy_ne_a : pm.symm y ≠ a := fun h ↦ (hPA_av a ha).2 h.symm
  have hvb_ne_a : v_b ≠ a := fun h ↦ hAB a ha (h ▸ hvb)
  have huA_ne_H : ∀ u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}, u ≠ x → uA ≠ u.1.1 := by
    intro u hux h
    rcases huAB with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1] at h; exact hux (Subtype.ext (Subtype.ext h.symm))
    · rw [h1] at h; exact u.1.2 h.symm
  exact not_pfaffian_bicBoth_H29i hpf u₀ uB a.1.1 w₀ wA (pm v_b).1.1 hu0B hu0a huBa hw0A hw0b hwAb
    hadj hadj0A hadjB0 pmG hpmG_adj
    ((PB_hi.map (·.1.1)).reverse ++ [v_b.1.1])
    ((P_T.map (·.1.1)).reverse ++ [(pm.symm y).1.1])
    ((PA_lo.map (·.1.1)).reverse ++ [uA])
    hM0 hM1 hM2 (PB_lo.map (·.1.1)) (Q.map (·.1.1)) (PA_hi.map (·.1.1)) hL10 hL20 hL21
    (fun v hv ↦ by
      rcases List.mem_append.mp hv with h1 | h2
      · rcases List.mem_map.mp (List.mem_reverse.mp h1) with ⟨u, hu, rfl⟩
        exact hav_H u (hPB_av u (hPB_hi_sub u hu)).1 (fun h ↦ hAB a ha (h ▸ hPB_hi_sub u hu))
      · rw [List.mem_singleton] at h2; rw [h2]; exact hav_H v_b (hPB_av v_b hvb).1 hvb_ne_a)
    (fun v hv ↦ by
      rcases List.mem_append.mp hv with h1 | h2
      · rcases List.mem_map.mp (List.mem_reverse.mp h1) with ⟨u, hu, rfl⟩
        exact hav_H u (hPT_av u hu).1 (fun h ↦ hTA u hu (h ▸ ha))
      · rw [List.mem_singleton] at h2; rw [h2]; exact hav_H _ hsy_ne_x hsy_ne_a)
    (fun v hv ↦ by
      rcases List.mem_append.mp hv with h1 | h2
      · rcases List.mem_map.mp (List.mem_reverse.mp h1) with ⟨u, hu, rfl⟩
        exact hav_H u (hPA_av u (hPA_lo_sub u hu)).1 (fun h ↦ ha_not_lo (h ▸ hu))
      · rw [List.mem_singleton] at h2; rw [h2]
        exact ⟨hu0A.symm, huAB_ne, huA_ne_H a (hPA_av a ha).1⟩)
    (fun v hv ↦ by
      rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
      exact hav_H u (hPB_av u (hPB_lo_sub u hu)).1 (fun h ↦ hAB a ha (h ▸ hPB_lo_sub u hu)))
    (fun v hv ↦ by
      rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
      exact hav_H u (hQ_av u hu).1 (fun h ↦ hAQ a ha (h ▸ hu)))
    (fun v hv ↦ by
      rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
      exact hav_H u (hPA_av u (hPA_hi_sub u hu)).1 (fun h ↦ ha_not_hi (h ▸ hu)))
    (fun v hv1 hv2 ↦ by
      rcases List.mem_append.mp hv1 with h1 | h2
      · rcases List.mem_append.mp hv2 with h3 | h4
        · exact hmem_map_disj PB_hi P_T (fun u hu ht ↦ hTB u ht (hPB_hi_sub u hu)) v (List.mem_reverse.mp h1) (List.mem_reverse.mp h3)
        · rw [List.mem_singleton] at h4; rw [h4] at h1; rcases List.mem_map.mp (List.mem_reverse.mp h1) with ⟨u, hu, heq⟩
          exact (hPB_av u (hPB_hi_sub u hu)).2 (Subtype.ext (Subtype.ext heq))
      · rw [List.mem_singleton] at h2; rw [h2] at hv2
        rcases List.mem_append.mp hv2 with h3 | h4
        · rcases List.mem_map.mp (List.mem_reverse.mp h3) with ⟨u, hu, heq⟩
          exact hTB u hu ((Subtype.ext (Subtype.ext heq.symm) : v_b = u) ▸ hvb)
        · rw [List.mem_singleton] at h4; exact (hPB_av v_b hvb).2 (Subtype.ext (Subtype.ext h4)))
    (fun v hv1 hv2 ↦ by
      rcases List.mem_append.mp hv1 with h1 | h2
      · rcases List.mem_append.mp hv2 with h3 | h4
        · exact hmem_map_disj PB_hi PA_lo (fun u hu ha' ↦ hAB u (hPA_lo_sub u ha') (hPB_hi_sub u hu)) v (List.mem_reverse.mp h1) (List.mem_reverse.mp h3)
        · rw [List.mem_singleton] at h4; rw [h4] at h1; rcases List.mem_map.mp (List.mem_reverse.mp h1) with ⟨u, hu, heq⟩
          exact huA_ne_H u (hPB_av u (hPB_hi_sub u hu)).1 heq.symm
      · rw [List.mem_singleton] at h2; rw [h2] at hv2
        rcases List.mem_append.mp hv2 with h3 | h4
        · rcases List.mem_map.mp (List.mem_reverse.mp h3) with ⟨u, hu, heq⟩
          exact hAB u (hPA_lo_sub u hu) ((Subtype.ext (Subtype.ext heq.symm) : v_b = u) ▸ hvb)
        · rw [List.mem_singleton] at h4; exact huA_ne_H v_b (hPB_av v_b hvb).1 h4.symm)
    (fun v hv1 hv2 ↦ by
      rcases List.mem_append.mp hv1 with h1 | h2
      · rcases List.mem_append.mp hv2 with h3 | h4
        · exact hmem_map_disj P_T PA_lo (fun u hu ha' ↦ hTA u hu (hPA_lo_sub u ha')) v (List.mem_reverse.mp h1) (List.mem_reverse.mp h3)
        · rw [List.mem_singleton] at h4; rw [h4] at h1; rcases List.mem_map.mp (List.mem_reverse.mp h1) with ⟨u, hu, heq⟩
          exact huA_ne_H u (hPT_av u hu).1 heq.symm
      · rw [List.mem_singleton] at h2; rw [h2] at hv2
        rcases List.mem_append.mp hv2 with h3 | h4
        · rcases List.mem_map.mp (List.mem_reverse.mp h3) with ⟨u, hu, heq⟩
          exact (hPA_av u (hPA_lo_sub u hu)).2 (Subtype.ext (Subtype.ext heq))
        · rw [List.mem_singleton] at h4; exact huA_ne_H _ hsy_ne_x h4.symm)
    (fun v hv1 hv2 ↦ by
      rcases List.mem_append.mp hv1 with h1 | h2
      · exact hmem_map_disj PB_hi PB_lo (fun u hu hl ↦ hPB_lo_hi u hl hu) v (List.mem_reverse.mp h1) hv2
      · rw [List.mem_singleton] at h2; rw [h2] at hv2; rcases List.mem_map.mp hv2 with ⟨u, hu, heq⟩
        exact hvb_not_lo ((Subtype.ext (Subtype.ext heq) : u = v_b) ▸ hu))
    (fun v hv1 hv2 ↦ by
      rcases List.mem_append.mp hv1 with h1 | h2
      · exact hmem_map_disj PB_hi Q (fun u hu hq ↦ hBQ u (hPB_hi_sub u hu) hq) v (List.mem_reverse.mp h1) hv2
      · rw [List.mem_singleton] at h2; rw [h2] at hv2; rcases List.mem_map.mp hv2 with ⟨u, hu, heq⟩
        exact hBQ v_b hvb ((Subtype.ext (Subtype.ext heq) : u = v_b) ▸ hu))
    (fun v hv1 hv2 ↦ by
      rcases List.mem_append.mp hv1 with h1 | h2
      · exact hmem_map_disj PB_hi PA_hi (fun u hu ha' ↦ hAB u (hPA_hi_sub u ha') (hPB_hi_sub u hu)) v (List.mem_reverse.mp h1) hv2
      · rw [List.mem_singleton] at h2; rw [h2] at hv2; rcases List.mem_map.mp hv2 with ⟨u, hu, heq⟩
        exact hAB v_b (hPA_hi_sub v_b ((Subtype.ext (Subtype.ext heq) : u = v_b) ▸ hu)) hvb)
    (fun v hv1 hv2 ↦ by
      rcases List.mem_append.mp hv1 with h1 | h2
      · exact hmem_map_disj P_T PB_lo (fun u hu hl ↦ hTB u hu (hPB_lo_sub u hl)) v (List.mem_reverse.mp h1) hv2
      · rw [List.mem_singleton] at h2; rw [h2] at hv2; rcases List.mem_map.mp hv2 with ⟨u, hu, heq⟩
        exact (hPB_av u (hPB_lo_sub u hu)).2 (Subtype.ext (Subtype.ext heq)))
    (fun v hv1 hv2 ↦ by
      rcases List.mem_append.mp hv1 with h1 | h2
      · exact hmem_map_disj P_T Q hTQ v (List.mem_reverse.mp h1) hv2
      · rw [List.mem_singleton] at h2; rw [h2] at hv2; rcases List.mem_map.mp hv2 with ⟨u, hu, heq⟩
        exact (hQ_av u hu).2 (Subtype.ext (Subtype.ext heq)))
    (fun v hv1 hv2 ↦ by
      rcases List.mem_append.mp hv1 with h1 | h2
      · exact hmem_map_disj P_T PA_hi (fun u hu ha' ↦ hTA u hu (hPA_hi_sub u ha')) v (List.mem_reverse.mp h1) hv2
      · rw [List.mem_singleton] at h2; rw [h2] at hv2; rcases List.mem_map.mp hv2 with ⟨u, hu, heq⟩
        exact (hPA_av u (hPA_hi_sub u hu)).2 (Subtype.ext (Subtype.ext heq)))
    (fun v hv1 hv2 ↦ by
      rcases List.mem_append.mp hv1 with h1 | h2
      · exact hmem_map_disj PA_lo PB_lo (fun u hu hl ↦ hAB u (hPA_lo_sub u hu) (hPB_lo_sub u hl)) v (List.mem_reverse.mp h1) hv2
      · rw [List.mem_singleton] at h2; rw [h2] at hv2; rcases List.mem_map.mp hv2 with ⟨u, hu, heq⟩
        exact huA_ne_H u (hPB_av u (hPB_lo_sub u hu)).1 heq.symm)
    (fun v hv1 hv2 ↦ by
      rcases List.mem_append.mp hv1 with h1 | h2
      · exact hmem_map_disj PA_lo Q (fun u hu hq ↦ hAQ u (hPA_lo_sub u hu) hq) v (List.mem_reverse.mp h1) hv2
      · rw [List.mem_singleton] at h2; rw [h2] at hv2; rcases List.mem_map.mp hv2 with ⟨u, hu, heq⟩
        exact huA_ne_H u (hQ_av u hu).1 heq.symm)
    (fun v hv1 hv2 ↦ by
      rcases List.mem_append.mp hv1 with h1 | h2
      · exact hmem_map_disj PA_lo PA_hi hPA_lo_hi v (List.mem_reverse.mp h1) hv2
      · rw [List.mem_singleton] at h2; rw [h2] at hv2; rcases List.mem_map.mp hv2 with ⟨u, hu, heq⟩
        exact huA_ne_H u (hPA_av u (hPA_hi_sub u hu)).1 heq.symm)
    (hmem_map_disj PB_lo Q (fun u hu hq ↦ hBQ u (hPB_lo_sub u hu) hq))
    (hmem_map_disj PB_lo PA_hi (fun u hu ha' ↦ hAB u (hPA_hi_sub u ha') (hPB_lo_sub u hu)))
    (hmem_map_disj Q PA_hi (fun u hu ha' ↦ hAQ u (hPA_hi_sub u ha') hu))

end SplitAndH29iH

end MathLean.Erdos151.D5.BicBoth

-- === Merged from hbicBoth_caseB_case5_part9.lean ===
namespace MathLean.Erdos151.D5.BicBoth

open MathLean.Erdos151.C1 MathLean.Erdos151.C3 MathLean.Erdos151.C4
open MathLean.Erdos151.D1 MathLean.Erdos151.D2 MathLean.Erdos151.D3 MathLean.Erdos151.D4
open MathLean.Erdos151.D5 MathLean.Erdos151.D5.SphereMap MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.CaseB2 MathLean.Erdos151.D5.BicW MathLean.Erdos151.D5.BicWCaseB

/-! ## Case 5 Part 9: Generalized `H29g` killer + Ear-flipping `P_T` builders + `H29i` Matching-Ears killer -/

section Part9

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- **Generalized `H29g` killer from a `WellFittedFourFan H x y`** for any choice of
`{uA, uB} = {u₁, u₂}` and `{wA, wB} = {w₁.1, w₂.1}`:
`P0 : (uA, wA)`, `P1 : (uA, wB)`, `P2 : (uB, wA)`, `P3 : (uB, wB)`. -/
theorem not_pfaffian_bicBoth_H29g_of_fourFan_gen
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (hpf : HasBipartitePfaffianSigning G) (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (uA uB : U) (huAB : (uA = u₁ ∧ uB = u₂) ∨ (uA = u₂ ∧ uB = u₁))
    (wA wB : W) (hwAB : (wA = w₁.1 ∧ wB = w₂.1) ∨ (wA = w₂.1 ∧ wB = w₁.1))
    (K : WellFittedFourFan (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂)
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩)
    (h0x : G.adj uA (K.firstW 0).1.1) (h0y : G.adj (K.lastU 0).1.1 wA)
    (h1x : G.adj uA (K.firstW 1).1.1) (h1y : G.adj (K.lastU 1).1.1 wB)
    (h2x : G.adj uB (K.firstW 2).1.1) (h2y : G.adj (K.lastU 2).1.1 wA)
    (h3x : G.adj uB (K.firstW 3).1.1) (h3y : G.adj (K.lastU 3).1.1 wB) :
    False := by
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  have hxy' : K.pm x ≠ y := K.hxy
  have hu01 : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
  have hu12 : u₁ ≠ u₂ := hdegW.1
  have hu0A : u₀ ≠ uA := by rcases huAB with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]; exact hu01; exact hu₀
  have hu0B : u₀ ≠ uB := by rcases huAB with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]; exact hu₀; exact hu01
  have huAB_ne : uA ≠ uB := by rcases huAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]; exact hu12; exact hu12.symm
  have hw0A : w₀ ≠ wA := by rcases hwAB with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]; exact w₁.2.symm; exact w₂.2.symm
  have hw0B : w₀ ≠ wB := by rcases hwAB with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]; exact w₂.2.symm; exact w₁.2.symm
  have hwAB_ne : wA ≠ wB := by
    rcases hwAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact fun h ↦ hdegU.1 (Subtype.ext h)
    · exact fun h ↦ hdegU.1 (Subtype.ext h.symm)
  have hadj10 : G.adj u₁ w₀ := ((hdegW.2 u₁).mpr (Or.inl rfl)).1
  have hadj20 : G.adj u₂ w₀ := ((hdegW.2 u₂).mpr (Or.inr rfl)).1
  have hadjA0 : G.adj uA w₀ := by rcases huAB with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]; exact hadj10; exact hadj20
  have hadjB0 : G.adj uB w₀ := by rcases huAB with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]; exact hadj20; exact hadj10
  have hadj01 : G.adj u₀ w₁.1 := by
    have h := (hdegU.2 w₁).mpr (Or.inl rfl)
    change (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj ⟨u₀, hu₀⟩ w₁ at h
    exact (by simpa [bicontractW, deleteEdge, hu01, hu₀] using h : G.adj _ _ ∧ _).1
  have hadj02 : G.adj u₀ w₂.1 := by
    have h := (hdegU.2 w₂).mpr (Or.inr rfl)
    change (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj ⟨u₀, hu₀⟩ w₂ at h
    exact (by simpa [bicontractW, deleteEdge, hu01, hu₀] using h : G.adj _ _ ∧ _).1
  have hadj0A : G.adj u₀ wA := by rcases hwAB with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]; exact hadj01; exact hadj02
  have hadj0B : G.adj u₀ wB := by rcases hwAB with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]; exact hadj02; exact hadj01
  have huBA : (uB = u₁ ∧ uA = u₂) ∨ (uB = u₂ ∧ uA = u₁) := by
    rcases huAB with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  obtain ⟨pmG, hpmG_u0, hpmG_uB, hpmG_uA, hpmG_sy, hpmG_other⟩ :=
    liftPM_bicBoth_gen_spec hdegW hdegU K.pm K.hxy uB uA huBA wA wB hwAB
  have hG_adj_H : ∀ u w, u ≠ x → w ≠ y → (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj u w → G.adj u.1.1 w.1.1 := by
    intro u w hux hwy h
    have h1 := (bicBoth_adj_iff hdegW u w).mp h
    have hu1 : u.1.1 ≠ u₁ := fun hh ↦ hux (Subtype.ext (Subtype.ext hh))
    have hw1 : w.1 ≠ w₁ := fun hh ↦ hwy (Subtype.ext hh)
    simp only [hu1, hw1, ↓reduceIte] at h1; exact h1
  have hpmG_adj : ∀ u, G.adj u (pmG u) := by
    intro u
    by_cases h0 : u = u₀
    · rw [h0, hpmG_u0]; exact hadj0B
    · by_cases hB : u = uB
      · rw [hB, hpmG_uB]; exact hadjB0
      · by_cases hA : u = uA
        · rw [hA, hpmG_uA]; exact h0x
        · have hu1 : u ≠ u₁ := by rcases huAB with ⟨h1, _⟩ | ⟨_, h2⟩; rw [← h1]; exact hA; rw [← h2]; exact hB
          have hu2 : u ≠ u₂ := by rcases huAB with ⟨_, h2⟩ | ⟨h1, _⟩; rw [← h2]; exact hB; rw [← h1]; exact hA
          let uH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u, hu2⟩, fun h ↦ h0 (congrArg Subtype.val h)⟩
          have hux : uH ≠ x := fun h ↦ hu1 (congrArg (fun v : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ v.1.1) h)
          by_cases hsy : uH = K.pm.symm y
          · have : u = (K.pm.symm y).1.1 := congrArg (fun v : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ v.1.1) hsy
            rw [this, hpmG_sy]; exact h0y
          · rw [show u = uH.1.1 from rfl, hpmG_other uH hux hsy]
            exact hG_adj_H uH (K.pm uH) hux (fun h ↦ hsy (by apply K.pm.injective; rw [Equiv.apply_symm_apply]; exact h)) (K.hpm uH)
  have hG_P0 : AltChain G pmG (K.pm.symm y).1.1 (K.pm x).1.1 (K.P0.map (·.1.1)) :=
    altChain_lift_bicBoth hdegW hdegU K.hP0 _ _
      (fun u hu ↦ ⟨(K.hP0_av u hu).1, fun h ↦ (K.hP0_av u hu).2 (K.pm.injective (h.trans (Equiv.apply_symm_apply K.pm y).symm))⟩)
      (fun u hu ↦ hpmG_other u (K.hP0_av u hu).1 (K.hP0_av u hu).2)
      (fun hnil ↦ hG_adj_H _ _ (fun h ↦ hxy' (by rw [← h, Equiv.apply_symm_apply])) hxy' (K.hP0.empty_adj (by simp [hnil])))
      (fun hpos ↦ hG_adj_H _ _ (fun h ↦ hxy' (by rw [← h, Equiv.apply_symm_apply]))
        (fun h ↦ (K.hP0_av _ (List.getElem_mem hpos)).2 (K.pm.injective (h.trans (Equiv.apply_symm_apply K.pm y).symm)))
        (K.hP0.head_adj hpos))
      (fun hpos ↦ hG_adj_H _ _ (K.hP0_av _ (List.getElem_mem _)).1 K.hxy (K.hP0.last_adj hpos))
  have hM : MatchedChain G pmG uA wA ((K.P0.map (·.1.1)).reverse ++ [(K.pm.symm y).1.1]) :=
    altChain_to_matchedChain_rev hG_P0 hpmG_uA hpmG_sy (by
      intro hmem; rcases List.mem_map.mp hmem with ⟨u, hu, heq⟩
      exact (K.hP0_av u hu).2 (Subtype.ext (Subtype.ext heq)))
  have hlift_Pi : ∀ (P : List {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) (hP : AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) K.pm x y P)
      (hP_ne : P ≠ []) (hP_av : ∀ u ∈ P, u ≠ x ∧ u ≠ K.pm.symm y) (uS : U) (wT : W),
      G.adj uS (K.pm (P.head hP_ne)).1.1 → G.adj (P.getLast hP_ne).1.1 wT →
      AltChain G pmG uS wT (P.map (·.1.1)) := by
    intro P hP hP_ne hP_av uS wT hS hT
    exact altChain_lift_bicBoth hdegW hdegU hP uS wT
      (fun u hu ↦ ⟨(hP_av u hu).1, fun h ↦ (hP_av u hu).2 (K.pm.injective (h.trans (Equiv.apply_symm_apply K.pm y).symm))⟩)
      (fun u hu ↦ hpmG_other u (hP_av u hu).1 (hP_av u hu).2)
      (fun hnil ↦ False.elim (hP_ne hnil))
      (fun hpos ↦ by rw [← List.head_eq_getElem_zero hP_ne]; exact hS)
      (fun hpos ↦ by rw [← List.getLast_eq_getElem hP_ne]; exact hT)
  have hL1 : AltChain G pmG uA wB (K.P1.map (·.1.1)) := hlift_Pi K.P1 K.hP1 K.hP1_ne K.hP1_av uA wB h1x h1y
  have hL2 : AltChain G pmG uB wA (K.P2.map (·.1.1)) := hlift_Pi K.P2 K.hP2 K.hP2_ne K.hP2_av uB wA h2x h2y
  have hL3 : AltChain G pmG uB wB (K.P3.map (·.1.1)) := hlift_Pi K.P3 K.hP3 K.hP3_ne K.hP3_av uB wB h3x h3y
  have hav_H : ∀ u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩},
      u ≠ x → u.1.1 ≠ u₀ ∧ u.1.1 ≠ uA ∧ u.1.1 ≠ uB := by
    intro u hux
    refine ⟨fun h ↦ u.2 (Subtype.ext h), ?_, ?_⟩
    · rcases huAB with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1]; exact fun h ↦ hux (Subtype.ext (Subtype.ext h))
      · rw [h1]; exact u.1.2
    · rcases huAB with ⟨_, h2⟩ | ⟨_, h2⟩
      · rw [h2]; exact u.1.2
      · rw [h2]; exact fun h ↦ hux (Subtype.ext (Subtype.ext h))
  have hmem_map_disj : ∀ (X Y : List {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}),
      (∀ u ∈ X, u ∉ Y) → ∀ v ∈ X.map (·.1.1), v ∉ Y.map (·.1.1) := by
    intro X Y hd v hv1 hv2
    rcases List.mem_map.mp hv1 with ⟨p, hp, rfl⟩
    rcases List.mem_map.mp hv2 with ⟨q, hq, hpq⟩
    have : p = q := Subtype.ext (Subtype.ext hpq.symm); rw [this] at hp; exact hd q hp hq
  have hsy_ne_x : K.pm.symm y ≠ x := fun h ↦ hxy' (by rw [← h, Equiv.apply_symm_apply])
  exact not_pfaffian_bicBoth_H29g hpf u₀ uA uB w₀ wA wB hu0A hu0B huAB_ne hw0A hw0B hwAB_ne
    hadj hadjA0 hadj0A pmG hpmG_adj hpmG_u0 hpmG_uB
    ((K.P0.map (·.1.1)).reverse ++ [(K.pm.symm y).1.1])
    (K.P1.map (·.1.1)) (K.P2.map (·.1.1)) (K.P3.map (·.1.1)) hM hL1 hL2 hL3
    (fun v hv ↦ by
      rcases List.mem_append.mp hv with h1 | h2
      · rcases List.mem_map.mp (List.mem_reverse.mp h1) with ⟨u, hu, rfl⟩
        exact hav_H u (K.hP0_av u hu).1
      · rw [List.mem_singleton] at h2; rw [h2]; exact hav_H _ hsy_ne_x)
    (fun v hv ↦ by rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩; exact hav_H u (K.hP1_av u hu).1)
    (fun v hv ↦ by rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩; exact hav_H u (K.hP2_av u hu).1)
    (fun v hv ↦ by rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩; exact hav_H u (K.hP3_av u hu).1)
    (fun v hv1 hv2 ↦ by
      rcases List.mem_append.mp hv1 with h1 | h2
      · exact hmem_map_disj K.P0 K.P1 K.h01 v (List.mem_reverse.mp h1) hv2
      · rw [List.mem_singleton] at h2; rw [h2] at hv2
        rcases List.mem_map.mp hv2 with ⟨u, hu, heq⟩
        exact (K.hP1_av u hu).2 (Subtype.ext (Subtype.ext heq)))
    (fun v hv1 hv2 ↦ by
      rcases List.mem_append.mp hv1 with h1 | h2
      · exact hmem_map_disj K.P0 K.P2 K.h02 v (List.mem_reverse.mp h1) hv2
      · rw [List.mem_singleton] at h2; rw [h2] at hv2
        rcases List.mem_map.mp hv2 with ⟨u, hu, heq⟩
        exact (K.hP2_av u hu).2 (Subtype.ext (Subtype.ext heq)))
    (fun v hv1 hv2 ↦ by
      rcases List.mem_append.mp hv1 with h1 | h2
      · exact hmem_map_disj K.P0 K.P3 K.h03 v (List.mem_reverse.mp h1) hv2
      · rw [List.mem_singleton] at h2; rw [h2] at hv2
        rcases List.mem_map.mp hv2 with ⟨u, hu, heq⟩
        exact (K.hP3_av u hu).2 (Subtype.ext (Subtype.ext heq)))
    (hmem_map_disj K.P1 K.P2 K.h12)
    (hmem_map_disj K.P1 K.P3 K.h13)
    (hmem_map_disj K.P2 K.P3 K.h23)

/-- Helper: an `AltChain H pm s (pm s) L` with `L ≠ []` gives cyclic adjacency on `C = s :: L`. -/
lemma altChain_to_cycle_adj {H : BipGraph U W} {pm : U → W} {s : U} {L : List U}
    (hL : AltChain H pm s (pm s) L) (hL_ne : L ≠ []) :
    ∀ i (hi : i < (s :: L).length),
      H.adj ((s :: L)[i]'hi) (pm ((s :: L)[(i + 1) % (s :: L).length]'(Nat.mod_lt _ (by simp)))) := by
  have hLpos : 0 < L.length := List.length_pos_iff_ne_nil.mpr hL_ne
  intro i hi
  cases i with
  | zero =>
    have hmod : (0 + 1) % (s :: L).length = 1 := Nat.mod_eq_of_lt (by simp; omega)
    have h1 : (s :: L)[(0 + 1) % (s :: L).length]'(Nat.mod_lt _ (by simp)) = L[0]'hLpos := by
      simp only [hmod, List.getElem_cons_succ]
    rw [List.getElem_cons_zero, h1]; exact hL.head_adj hLpos
  | succ j =>
    have hj : j < L.length := by simp at hi; omega
    by_cases hlast : j + 1 = L.length
    · have hmod : (j + 1 + 1) % (s :: L).length = 0 := by
        rw [show j + 1 + 1 = (s :: L).length by simp; omega, Nat.mod_self]
      have h0 : (s :: L)[(j + 1 + 1) % (s :: L).length]'(Nat.mod_lt _ (by simp)) = s := by
        simp only [hmod, List.getElem_cons_zero]
      rw [List.getElem_cons_succ, h0]
      have hjeq : L[j]'hj = L[L.length - 1]'(by omega) := by congr 1; omega
      rw [hjeq]; exact hL.last_adj hLpos
    · have hmod : (j + 1 + 1) % (s :: L).length = j + 2 := Nat.mod_eq_of_lt (by simp; omega)
      have h2 : (s :: L)[(j + 1 + 1) % (s :: L).length]'(Nat.mod_lt _ (by simp)) = L[j + 1]'(by omega) := by
        simp only [hmod, List.getElem_cons_succ]
      rw [List.getElem_cons_succ, h2]; exact hL.mid_adj j (by omega)

/-- Helper: given a `pm`-alternating cycle `C` (nodup, length ≥ 2, with `H.adj C[i] (pm C[(i+1)%m])`),
flipping `pm` along `C` gives `pm' u = pm (cycPermList C ... u)` which is a valid PM on `H`,
fixes all vertices outside `C`, and makes any reversed contiguous segment of `C` an `AltChain` in `pm'`. -/
lemma altCycle_flip_backwards {H : BipGraph U W} (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    (C : List U) (hC_nd : C.Nodup) (hC_len : 2 ≤ C.length)
    (hC_adj : ∀ i (hi : i < C.length), H.adj (C[i]'hi) (pm (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))))) :
    let hC_ne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
    let pm' : U ≃ W := (cycPermList C hC_nd hC_ne).trans pm
    (∀ u, H.adj u (pm' u)) ∧
    (∀ u, u ∉ C → pm' u = pm u) ∧
    (∀ i (hi : i < C.length), pm' (C[i]'hi) = pm (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))) ∧
    (∀ (p q : ℕ) (hpq : p < q) (hq : q < C.length),
      AltChain H pm' (C[q]'hq) (pm' (C[p]'(by omega)))
        (((C.drop (p + 1)).take (q - p - 1)).reverse)) := by
  have hC_ne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
  let σ := cycPermList C hC_nd hC_ne
  let pm' : U ≃ W := σ.trans pm
  have hpm'_C : ∀ i (hi : i < C.length), pm' (C[i]'hi) = pm (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))) := by
    intro i hi; change pm (σ (C[i]'hi)) = _; rw [cycPermList_getElem C hC_nd hC_ne i hi]
  have hpm'_out : ∀ u, u ∉ C → pm' u = pm u := by
    intro u hu; change pm (σ u) = pm u; rw [cycPermList_notMem C hC_nd hC_ne u hu]
  have hpm'_adj : ∀ u, H.adj u (pm' u) := by
    intro u
    by_cases hu : u ∈ C
    · rcases List.getElem_of_mem hu with ⟨i, hi, rfl⟩
      rw [hpm'_C i hi]; exact hC_adj i hi
    · rw [hpm'_out u hu]; exact hpm u
  refine ⟨hpm'_adj, hpm'_out, hpm'_C, ?_⟩
  intro p q hpq hq
  let L := ((C.drop (p + 1)).take (q - p - 1)).reverse
  have hL_len : L.length = q - p - 1 := by
    simp only [L, List.length_reverse, List.length_take, List.length_drop]; omega
  have hL_get : ∀ k (hk : k < L.length), L[k]'hk = C[q - 1 - k]'(by rw [hL_len] at hk; omega) := by
    intro k hk
    rw [hL_len] at hk
    simp only [L, List.getElem_reverse, List.getElem_take, List.getElem_drop, List.length_take, List.length_drop]
    congr 1; omega
  have hstep_rev : ∀ j (hj1 : 1 ≤ j) (hj2 : j < C.length), H.adj (C[j]'hj2) (pm' (C[j - 1]'(by omega))) := by
    intro j hj1 hj2
    rw [hpm'_C (j - 1) (by omega)]
    have hmod : (j - 1 + 1) % C.length = j := by rw [show j - 1 + 1 = j by omega]; exact Nat.mod_eq_of_lt hj2
    have heq : C[(j - 1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = C[j]'hj2 := by congr 1
    rw [heq]; exact hpm (C[j]'hj2)
  refine ⟨List.nodup_reverse.mpr ((hC_nd.drop).take), ?_, ?_, ?_, ?_⟩
  · intro hlen0
    have hqp : q = p + 1 := by rw [hL_len] at hlen0; omega
    have := hstep_rev q (by omega) hq
    have hpeq : C[q - 1]'(by omega) = C[p]'(by omega) := by congr 1; omega
    rw [hpeq] at this; exact this
  · intro hpos
    rw [hL_get 0 hpos]
    exact hstep_rev q (by omega) hq
  · intro k hk
    have hk' : k + 1 < q - p - 1 := by rwa [hL_len] at hk
    rw [hL_get k (by omega), hL_get (k + 1) hk]
    have := hstep_rev (q - 1 - k) (by omega) (by omega)
    have heq : C[q - 1 - k - 1]'(by omega) = C[q - 1 - (k + 1)]'(by omega) := by congr 1
    rw [heq] at this; exact this
  · intro hpos
    have hpos' : 0 < q - p - 1 := by rwa [hL_len] at hpos
    rw [hL_get (L.length - 1) (by omega)]
    have h1 : C[q - 1 - (L.length - 1)]'(by omega) = C[p + 1]'(by omega) := by
      congr 1; rw [hL_len]; omega
    rw [h1]
    have := hstep_rev (p + 1) (by omega) (by omega)
    have h2 : C[p + 1 - 1]'(by omega) = C[p]'(by omega) := by congr 1
    rw [h2] at this; exact this

/-- Append two disjoint `AltChain`s `L1 : a → pm v` and `L2 : v → b` (with `v ∉ L1, v ∉ L2`)
into `L1 ++ v :: L2 : a → b`. -/
lemma altChain_append_mid {H : BipGraph U W} {pm : U → W} {a v : U} {b : W} {L1 L2 : List U}
    (h1 : AltChain H pm a (pm v) L1) (h2 : AltChain H pm v b L2)
    (hv1 : v ∉ L1) (hv2 : v ∉ L2) (h12 : ∀ u ∈ L1, u ∉ L2) :
    AltChain H pm a b (L1 ++ v :: L2) := by
  have hnd : (L1 ++ v :: L2).Nodup := by
    rw [List.nodup_append]
    refine ⟨h1.nodup, List.nodup_cons.mpr ⟨hv2, h2.nodup⟩, fun u hu1 w hw2 heq ↦ ?_⟩
    subst heq
    rcases List.mem_cons.mp hw2 with rfl | hu2'
    · exact hv1 hu1
    · exact h12 u hu1 hu2'
  refine ⟨hnd, fun h0 ↦ by simp at h0, ?_, ?_, ?_⟩
  · intro hpos
    by_cases h1ne : 0 < L1.length
    · rw [List.getElem_append_left h1ne]; exact h1.head_adj h1ne
    · have h1len0 : L1.length = 0 := by omega
      have h1nil : L1 = [] := List.eq_nil_of_length_eq_zero h1len0
      subst h1nil; simpa using h1.empty_adj (by rfl)
  · intro k hk
    rw [List.length_append, List.length_cons] at hk
    by_cases hlt : k + 1 < L1.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
      exact h1.mid_adj k hlt
    · by_cases heq : k + 1 = L1.length
      · have hpos1 : 0 < L1.length := by omega
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hidx0 : k + 1 - L1.length = 0 := by omega
        simp only [hidx0, List.getElem_cons_zero]
        have : L1[k]'(by omega) = L1[L1.length - 1]'(by omega) := by congr 1; omega
        rw [this]; exact h1.last_adj hpos1
      · by_cases hkL1 : k = L1.length
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          have h0 : k - L1.length = 0 := by omega
          have h1' : k + 1 - L1.length = 1 := by omega
          simp only [h0, h1', List.getElem_cons_zero, List.getElem_cons_succ]
          exact h2.head_adj (by omega)
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          let m := k - L1.length - 1
          have hm1 : k - L1.length = m + 1 := by omega
          have hm2 : k + 1 - L1.length = (m + 1) + 1 := by omega
          have heq1 : (v :: L2)[k - L1.length]'(by rw [List.length_cons]; omega) = L2[m]'(by omega) := by simp only [hm1, List.getElem_cons_succ]
          have heq2 : (v :: L2)[k + 1 - L1.length]'(by rw [List.length_cons]; omega) = L2[m + 1]'(by omega) := by simp only [hm2, List.getElem_cons_succ]
          rw [heq1, heq2]; exact h2.mid_adj m (by omega)
  · intro hpos
    by_cases h2ne : 0 < L2.length
    · have hge : L1.length ≤ (L1 ++ v :: L2).length - 1 := by simp
      rw [List.getElem_append_right hge]
      have hidx : (L1 ++ v :: L2).length - 1 - L1.length = (L2.length - 1) + 1 := by simp; omega
      have hlast_eq : (v :: L2)[(L1 ++ v :: L2).length - 1 - L1.length]'(by rw [List.length_append, List.length_cons] at *; omega) = L2[L2.length - 1]'(by omega) := by
        simp only [hidx, List.getElem_cons_succ]
      rw [hlast_eq]; exact h2.last_adj h2ne
    · have h2len0 : L2.length = 0 := by omega
      have h2nil : L2 = [] := List.eq_nil_of_length_eq_zero h2len0
      subst h2nil
      have hge : L1.length ≤ (L1 ++ [v]).length - 1 := by simp
      rw [List.getElem_append_right hge]
      have hidx : (L1 ++ [v]).length - 1 - L1.length = 0 := by simp
      simp only [hidx, List.getElem_cons_zero]
      exact h2.empty_adj (by rfl)

/-- **Ear-flipping `P_T` builder (Direction 1: `Q : b ∈ (pm.symm y) :: P0 → a ∈ P1`):**
Flips the cycle `y →_{P0_lo} b →_Q a →_{P1_hi} y` to produce `pm'` and `P_T : pm'.symm y → pm' x`
with `pm' x = K.firstW 0`, `pm'.symm y = K.lastU 1`, and `pm' u = K.pm u` outside `{K.pm.symm y} ∪ P0 ∪ P1 ∪ Q`. -/
lemma fourFan_ear_flip_fwd {H : BipGraph U W} {x : U} {y : W}
    (K : WellFittedFourFan H x y)
    (b : U) (hb : b = K.pm.symm y ∨ b ∈ K.P0)
    (a : U) (ha : a ∈ K.P1)
    (Q : List U) (hQ : AltChain H K.pm b (K.pm a) Q)
    (hQ_av : ∀ u ∈ Q, u ≠ x ∧ u ≠ K.pm.symm y)
    (hQ0 : ∀ u ∈ Q, u ∉ K.P0) (hQ1 : ∀ u ∈ Q, u ∉ K.P1) :
    ∃ (pm' : U ≃ W) (P_T : List U),
      (∀ u, H.adj u (pm' u)) ∧
      pm' x = K.pm x ∧
      pm'.symm y = K.P1.getLast K.hP1_ne ∧
      pm' x ≠ y ∧
      (∀ u, u ≠ K.pm.symm y → u ∉ K.P0 → u ∉ K.P1 → u ∉ Q → pm' u = K.pm u) ∧
      AltChain H pm' (pm'.symm y) (pm' x) P_T ∧
      (∀ u ∈ P_T, u ≠ x ∧ u ≠ pm'.symm y) ∧
      (∀ u ∈ P_T, u = K.pm.symm y ∨ u ∈ K.P0 ∨ u ∈ K.P1 ∨ u ∈ Q) := by
  obtain ⟨P1_lo, P1_hi, hP1_lo, hP1_hi, hP1_lo_sub, hP1_hi_sub, ha_not_lo, ha_not_hi, hP1_lo_hi,
    _, _, hP1_hi_nil, hP1_hi_last⟩ := altChain_split_exists K.hP1 K.hP1_ne ha
  have hP0_split : ∃ (P0_pref P0_hi : List U),
      (b = K.pm.symm y → P0_pref = [] ∧ P0_hi = K.P0) ∧
      (b ∈ K.P0 → AltChain H K.pm (K.pm.symm y) (K.pm b) P0_pref ∧
        AltChain H K.pm b (K.pm x) P0_hi ∧
        (∀ u ∈ P0_pref, u ∈ K.P0) ∧ (∀ u ∈ P0_hi, u ∈ K.P0) ∧
        b ∉ P0_pref ∧ b ∉ P0_hi ∧ (∀ u ∈ P0_pref, u ∉ P0_hi)) := by
    by_cases hby : b = K.pm.symm y
    · exact ⟨[], K.P0, fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ False.elim ((K.hP0_av b h).2 hby)⟩
    · have hb0 : b ∈ K.P0 := hb.resolve_left hby
      have hP0_ne : K.P0 ≠ [] := List.ne_nil_of_mem hb0
      obtain ⟨lo, hi, hlo, hhi, hlos, hhis, hbnl, hbnh, hlh, _, _, _, _⟩ :=
        altChain_split_exists K.hP0 hP0_ne hb0
      exact ⟨lo, hi, fun h ↦ False.elim (hby h), fun _ ↦ ⟨hlo, hhi, hlos, hhis, hbnl, hbnh, hlh⟩⟩
  obtain ⟨P0_pref, P0_hi, hP0_eq, hP0_mem⟩ := hP0_split
  have hC_ex : ∃ (C : List U) (k : ℕ) (hk : k < C.length),
      C.Nodup ∧ 2 ≤ C.length ∧
      C[0]'(by omega) = K.pm.symm y ∧
      C[k]'hk = b ∧
      C[C.length - 1]'(by omega) = K.P1.getLast K.hP1_ne ∧
      k < C.length - 1 ∧
      (∀ i (hi : i < C.length), H.adj (C[i]'hi) (K.pm (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))))) ∧
      (∀ u ∈ C, u = K.pm.symm y ∨ u ∈ K.P0 ∨ u ∈ K.P1 ∨ u ∈ Q) ∧
      x ∉ C ∧
      (∀ u ∈ P0_hi, u ∉ C) ∧
      AltChain H K.pm b (K.pm x) P0_hi ∧
      (∀ u ∈ P0_hi, u ∈ K.P0) := by
    have hlast_aP1 : (a :: P1_hi).getLast (List.cons_ne_nil _ _) = K.P1.getLast K.hP1_ne := by
      by_cases hnil : P1_hi = []
      · subst hnil; simp [hP1_hi_nil rfl]
      · have hpos : 0 < P1_hi.length := List.length_pos_iff_ne_nil.mpr hnil
        rw [List.getLast_cons hnil, List.getLast_eq_getElem]
        exact hP1_hi_last hpos
    have hQaP1 : AltChain H K.pm b y (Q ++ a :: P1_hi) :=
      altChain_append_mid hQ hP1_hi (fun h ↦ hQ1 a h ha) ha_not_hi (fun u hu h2 ↦ hQ1 u hu (hP1_hi_sub u h2))
    have hQaP1_ne : Q ++ a :: P1_hi ≠ [] := by simp
    have hQaP1_last : (Q ++ a :: P1_hi).getLast hQaP1_ne = K.P1.getLast K.hP1_ne := by
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; exact hlast_aP1
    by_cases hby : b = K.pm.symm y
    · obtain ⟨_, hhi_eq⟩ := hP0_eq hby
      let C := (K.pm.symm y) :: (Q ++ a :: P1_hi)
      have hC_len : 2 ≤ C.length := by simp [C]; omega
      have hC_nd : C.Nodup := List.nodup_cons.mpr ⟨by
        intro hmem; rcases List.mem_append.mp hmem with hq | ha'
        · exact (hQ_av _ hq).2 rfl
        · rcases List.mem_cons.mp ha' with heq | hhi'
          · exact (K.hP1_av a ha).2 heq.symm
          · exact (K.hP1_av _ (hP1_hi_sub _ hhi')).2 rfl, hQaP1.nodup⟩
      have hQaP1' : AltChain H K.pm (K.pm.symm y) (K.pm (K.pm.symm y)) (Q ++ a :: P1_hi) := by
        rw [Equiv.apply_symm_apply, ← hby]; exact hQaP1
      refine ⟨C, 0, by omega, hC_nd, hC_len, rfl, hby.symm, ?_, by omega,
        altChain_to_cycle_adj hQaP1' hQaP1_ne, ?_, ?_, ?_, ?_, fun _ h ↦ hhi_eq ▸ h⟩
      · have : C[C.length - 1]'(by omega) = C.getLast (List.cons_ne_nil _ _) := (List.getLast_eq_getElem _).symm
        rw [this, List.getLast_cons hQaP1_ne]; exact hQaP1_last
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact Or.inl rfl
        · rcases List.mem_append.mp hu' with hq | ha'
          · exact Or.inr (Or.inr (Or.inr hq))
          · rcases List.mem_cons.mp ha' with rfl | hhi'
            · exact Or.inr (Or.inr (Or.inl ha))
            · exact Or.inr (Or.inr (Or.inl (hP1_hi_sub u hhi')))
      · intro hx
        rcases List.mem_cons.mp hx with h | hx'
        · exact K.hxy (by have h2 := congrArg K.pm h; simpa using h2)
        · rcases List.mem_append.mp hx' with hq | ha'
          · exact (hQ_av x hq).1 rfl
          · rcases List.mem_cons.mp ha' with h | hhi'
            · exact (K.hP1_av a ha).1 h.symm
            · exact (K.hP1_av x (hP1_hi_sub x hhi')).1 rfl
      · intro u hu hC
        rw [hhi_eq] at hu
        rcases List.mem_cons.mp hC with rfl | hC'
        · exact (K.hP0_av _ hu).2 rfl
        · rcases List.mem_append.mp hC' with hq | ha'
          · exact hQ0 u hq hu
          · rcases List.mem_cons.mp ha' with rfl | hhi'
            · exact K.h01 u hu ha
            · exact K.h01 u hu (hP1_hi_sub u hhi')
      · rw [hhi_eq, hby]; exact K.hP0
    · have hb0 : b ∈ K.P0 := hb.resolve_left hby
      obtain ⟨hlo, hhi, hlos, hhis, hbnl, hbnh, hlh⟩ := hP0_mem hb0
      have hfull : AltChain H K.pm (K.pm.symm y) y (P0_pref ++ b :: (Q ++ a :: P1_hi)) :=
        altChain_append_mid hlo hQaP1 hbnl (by
          intro hm; rcases List.mem_append.mp hm with hq | ha'
          · exact hQ0 b hq hb0
          · rcases List.mem_cons.mp ha' with rfl | hhi'
            · exact K.h01 b hb0 ha
            · exact K.h01 b hb0 (hP1_hi_sub b hhi')) (fun u hu hm ↦ by
          rcases List.mem_append.mp hm with hq | ha'
          · exact hQ0 u hq (hlos u hu)
          · rcases List.mem_cons.mp ha' with rfl | hhi'
            · exact K.h01 u (hlos u hu) ha
            · exact K.h01 u (hlos u hu) (hP1_hi_sub u hhi'))
      let Rest := P0_pref ++ b :: (Q ++ a :: P1_hi)
      let C := (K.pm.symm y) :: Rest
      have hRest_ne : Rest ≠ [] := by simp [Rest]
      have hC_len : 2 ≤ C.length := by simp [C, Rest]; omega
      have hC_nd : C.Nodup := List.nodup_cons.mpr ⟨by
        intro hm; rcases List.mem_append.mp hm with hp | h2
        · exact (K.hP0_av _ (hlos _ hp)).2 rfl
        · rcases List.mem_cons.mp h2 with heq | h3
          · exact hby heq.symm
          · rcases List.mem_append.mp h3 with hq | ha'
            · exact (hQ_av _ hq).2 rfl
            · rcases List.mem_cons.mp ha' with heq | hhi'
              · exact (K.hP1_av a ha).2 heq.symm
              · exact (K.hP1_av _ (hP1_hi_sub _ hhi')).2 rfl, hfull.nodup⟩
      have hk_lt : P0_pref.length + 1 < C.length - 1 := by simp [C, Rest]
      have hfull' : AltChain H K.pm (K.pm.symm y) (K.pm (K.pm.symm y)) Rest := by
        rw [Equiv.apply_symm_apply]; exact hfull
      refine ⟨C, P0_pref.length + 1, by omega, hC_nd, hC_len, rfl, ?_, ?_, hk_lt,
        altChain_to_cycle_adj hfull' hRest_ne, ?_, ?_, ?_, hhi, hhis⟩
      · simp only [C, Rest, List.getElem_cons_succ, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
      · have : C[C.length - 1]'(by omega) = C.getLast (List.cons_ne_nil _ _) := (List.getLast_eq_getElem _).symm
        rw [this, List.getLast_cons hRest_ne, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast_cons hQaP1_ne]
        exact hQaP1_last
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact Or.inl rfl
        · rcases List.mem_append.mp hu' with hp | h2
          · exact Or.inr (Or.inl (hlos u hp))
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact Or.inr (Or.inl hb0)
            · rcases List.mem_append.mp h3 with hq | ha'
              · exact Or.inr (Or.inr (Or.inr hq))
              · rcases List.mem_cons.mp ha' with rfl | hhi'
                · exact Or.inr (Or.inr (Or.inl ha))
                · exact Or.inr (Or.inr (Or.inl (hP1_hi_sub u hhi')))
      · intro hx
        rcases List.mem_cons.mp hx with h | hx'
        · exact K.hxy (by have h2 := congrArg K.pm h; simpa using h2)
        · rcases List.mem_append.mp hx' with hp | h2
          · exact (K.hP0_av x (hlos x hp)).1 rfl
          · rcases List.mem_cons.mp h2 with h | h3
            · exact (K.hP0_av b hb0).1 h.symm
            · rcases List.mem_append.mp h3 with hq | ha'
              · exact (hQ_av x hq).1 rfl
              · rcases List.mem_cons.mp ha' with h | hhi'
                · exact (K.hP1_av a ha).1 h.symm
                · exact (K.hP1_av x (hP1_hi_sub x hhi')).1 rfl
      · intro u hu hC
        rcases List.mem_cons.mp hC with rfl | hC'
        · exact (K.hP0_av _ (hhis _ hu)).2 rfl
        · rcases List.mem_append.mp hC' with hp | h2
          · exact hlh u hp hu
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact hbnh hu
            · rcases List.mem_append.mp h3 with hq | ha'
              · exact hQ0 u hq (hhis u hu)
              · rcases List.mem_cons.mp ha' with rfl | hhi'
                · exact K.h01 u (hhis u hu) ha
                · exact K.h01 u (hhis u hu) (hP1_hi_sub u hhi')
  obtain ⟨C, k, hk, hC_nd, hC_len, hC0, hCk, hClast, hk_lt, hC_adj, hC_sub, hxC, hhiC, hP0_hi_ac, hP0_hi_sub⟩ := hC_ex
  have hC_ne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
  let pm' : U ≃ W := (cycPermList C hC_nd hC_ne).trans K.pm
  obtain ⟨hpm'_adj, hpm'_out, hpm'_C, hback⟩ := altCycle_flip_backwards K.pm K.hpm C hC_nd hC_len hC_adj
  have hpm'_x : pm' x = K.pm x := hpm'_out x hxC
  have hpm'_last : pm' (K.P1.getLast K.hP1_ne) = y := by
    rw [← hClast, hpm'_C (C.length - 1) (by omega)]
    have hmod : (C.length - 1 + 1) % C.length = 0 := by rw [show C.length - 1 + 1 = C.length by omega, Nat.mod_self]
    have h0 : C[(C.length - 1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = C[0]'(by omega) := by congr 1
    rw [h0, hC0, Equiv.apply_symm_apply]
  have hpm'_sy : pm'.symm y = K.P1.getLast K.hP1_ne := by
    apply pm'.injective; rw [Equiv.apply_symm_apply, hpm'_last]
  have hback' : AltChain H pm' (pm'.symm y) (pm' b) (((C.drop (k + 1)).take ((C.length - 1) - k - 1)).reverse) := by
    have := hback k (C.length - 1) hk_lt (by omega)
    rwa [hClast, hCk, ← hpm'_sy] at this
  have hP0_hi' : AltChain H pm' b (pm' x) P0_hi := by
    rw [hpm'_x]
    refine ⟨hP0_hi_ac.nodup, hP0_hi_ac.empty_adj, ?_, ?_, hP0_hi_ac.last_adj⟩
    · intro hpos; rw [hpm'_out _ (hhiC _ (List.getElem_mem hpos))]; exact hP0_hi_ac.head_adj hpos
    · intro j hj; rw [hpm'_out _ (hhiC _ (List.getElem_mem hj))]; exact hP0_hi_ac.mid_adj j hj
  let L_back := ((C.drop (k + 1)).take ((C.length - 1) - k - 1)).reverse
  have hLb_sub : ∀ u ∈ L_back, u ∈ C := fun u hu ↦
    List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hu))
  have hb_not_Lb : b ∉ L_back := by
    intro hm
    have hm' := List.mem_reverse.mp hm
    rcases List.getElem_of_mem hm' with ⟨j, hj, heq⟩
    rw [List.getElem_take, List.getElem_drop] at heq
    have hj' : j < C.length - 1 - k - 1 := by simp only [List.length_take, List.length_drop] at hj; omega
    have hinj := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hC_nd)
      (a₁ := ⟨k + 1 + j, by omega⟩) (a₂ := ⟨k, hk⟩) (heq.trans hCk.symm))
    dsimp at hinj; omega
  have hlast_not_Lb : pm'.symm y ∉ L_back := by
    intro hm
    have hm' := List.mem_reverse.mp hm
    rcases List.getElem_of_mem hm' with ⟨j, hj, heq⟩
    rw [List.getElem_take, List.getElem_drop] at heq
    have hj' : j < C.length - 1 - k - 1 := by simp only [List.length_take, List.length_drop] at hj; omega
    have hinj := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hC_nd)
      (a₁ := ⟨k + 1 + j, by omega⟩) (a₂ := ⟨C.length - 1, by omega⟩) (heq.trans (hpm'_sy.trans hClast.symm)))
    dsimp at hinj; omega
  have hPT : AltChain H pm' (pm'.symm y) (pm' x) (L_back ++ b :: P0_hi) :=
    altChain_append_mid hback' hP0_hi' hb_not_Lb (fun h ↦ hhiC b h (hCk ▸ List.getElem_mem hk))
      (fun u hu h2 ↦ hhiC u h2 (hLb_sub u hu))
  refine ⟨pm', L_back ++ b :: P0_hi, hpm'_adj, hpm'_x, hpm'_sy, by rw [hpm'_x]; exact K.hxy, ?_, hPT, ?_, ?_⟩
  · intro u huy h0 h1 hq
    apply hpm'_out u
    intro hC; rcases hC_sub u hC with rfl | h | h | h
    · exact huy rfl
    · exact h0 h
    · exact h1 h
    · exact hq h
  · intro u hu
    rcases List.mem_append.mp hu with h1 | h2
    · exact ⟨fun h ↦ hxC (h ▸ hLb_sub u h1), fun h ↦ hlast_not_Lb (h ▸ h1)⟩
    · rcases List.mem_cons.mp h2 with rfl | h3
      · refine ⟨fun h ↦ hxC (h ▸ hCk ▸ List.getElem_mem hk), ?_⟩
        intro h
        have hinj := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hC_nd)
          (a₁ := ⟨k, hk⟩) (a₂ := ⟨C.length - 1, by omega⟩) (hCk.trans (h.trans (hpm'_sy.trans hClast.symm))))
        dsimp at hinj; omega
      · refine ⟨(K.hP0_av u (hP0_hi_sub u h3)).1, ?_⟩
        rw [hpm'_sy]; exact fun h ↦ K.h01 u (hP0_hi_sub u h3) (h ▸ List.getLast_mem K.hP1_ne)
  · intro u hu
    rcases List.mem_append.mp hu with h1 | h2
    · exact hC_sub u (hLb_sub u h1)
    · rcases List.mem_cons.mp h2 with rfl | h3
      · rcases hb with rfl | hb0; exact Or.inl rfl; exact Or.inr (Or.inl hb0)
      · exact Or.inr (Or.inl (hP0_hi_sub u h3))

/-- **Ear-flipping `P_T` builder (Direction 2: `Q : a ∈ P1 → b ∈ x :: P0`):**
Flips the cycle `x →_{P1_lo} a →_Q b →_{P0_hi} x` to produce `pm'` and `P_T : pm'.symm y → pm' x`
with `pm' x = K.firstW 1`, `pm'.symm y = K.lastU 0`, and `pm' u = K.pm u` outside `{x} ∪ P0 ∪ P1 ∪ Q`. -/
lemma fourFan_ear_flip_bwd {H : BipGraph U W} {x : U} {y : W}
    (K : WellFittedFourFan H x y)
    (a : U) (ha : a ∈ K.P1)
    (b : U) (hb : b = x ∨ b ∈ K.P0)
    (Q : List U) (hQ : AltChain H K.pm a (K.pm b) Q)
    (hQ_av : ∀ u ∈ Q, u ≠ x ∧ u ≠ K.pm.symm y)
    (hQ0 : ∀ u ∈ Q, u ∉ K.P0) (hQ1 : ∀ u ∈ Q, u ∉ K.P1) :
    ∃ (pm' : U ≃ W) (P_T : List U),
      (∀ u, H.adj u (pm' u)) ∧
      pm' x = K.pm (K.P1.head K.hP1_ne) ∧
      pm'.symm y = K.pm.symm y ∧
      pm' x ≠ y ∧
      (∀ u, u ≠ x → u ∉ K.P0 → u ∉ K.P1 → u ∉ Q → pm' u = K.pm u) ∧
      AltChain H pm' (pm'.symm y) (pm' x) P_T ∧
      (∀ u ∈ P_T, u ≠ x ∧ u ≠ pm'.symm y) ∧
      (∀ u ∈ P_T, u ∈ K.P0 ∨ u ∈ K.P1 ∨ u ∈ Q) := by
  obtain ⟨P1_lo, P1_hi, hP1_lo, _, hP1_lo_sub, _, ha_not_lo, _, _,
    hP1_lo_nil, hP1_lo_head, _, _⟩ := altChain_split_exists K.hP1 K.hP1_ne ha
  have hP0_split : ∃ (P0_lo P0_suf : List U),
      (b = x → P0_lo = K.P0 ∧ P0_suf = []) ∧
      (b ∈ K.P0 → AltChain H K.pm (K.pm.symm y) (K.pm b) P0_lo ∧
        AltChain H K.pm b (K.pm x) P0_suf ∧
        (∀ u ∈ P0_lo, u ∈ K.P0) ∧ (∀ u ∈ P0_suf, u ∈ K.P0) ∧
        b ∉ P0_lo ∧ b ∉ P0_suf ∧ (∀ u ∈ P0_lo, u ∉ P0_suf)) := by
    by_cases hbx : b = x
    · exact ⟨K.P0, [], fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ False.elim ((K.hP0_av b h).1 hbx)⟩
    · have hb0 : b ∈ K.P0 := hb.resolve_left hbx
      have hP0_ne : K.P0 ≠ [] := List.ne_nil_of_mem hb0
      obtain ⟨lo, hi, hlo, hhi, hlos, hhis, hbnl, hbnh, hlh, _, _, _, _⟩ :=
        altChain_split_exists K.hP0 hP0_ne hb0
      exact ⟨lo, hi, fun h ↦ False.elim (hbx h), fun _ ↦ ⟨hlo, hhi, hlos, hhis, hbnl, hbnh, hlh⟩⟩
  obtain ⟨P0_lo, P0_suf, hP0_eq, hP0_mem⟩ := hP0_split
  have hP1Q : AltChain H K.pm x (K.pm b) (P1_lo ++ a :: Q) :=
    altChain_append_mid hP1_lo hQ ha_not_lo (fun h ↦ hQ1 a h ha) (fun u hu hq ↦ hQ1 u hq (hP1_lo_sub u hu))
  have hP1Q_ne : P1_lo ++ a :: Q ≠ [] := by simp
  have hP1Q_head : (P1_lo ++ a :: Q)[0]'(by simp) = K.P1.head K.hP1_ne := by
    by_cases hpos : 0 < P1_lo.length
    · rw [List.getElem_append_left hpos]; exact hP1_lo_head hpos
    · have hnil : P1_lo = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos hpos)
      have h0 := hP1_lo_nil hnil
      subst hnil; simpa using h0
  have hC_ex : ∃ (C : List U) (q : ℕ) (hq : q < C.length) (hC_len : 2 ≤ C.length),
      C.Nodup ∧
      C[0]'(by omega) = x ∧
      C[1]'(by omega) = K.P1.head K.hP1_ne ∧
      1 ≤ q ∧
      C[(q + 1) % C.length]'(Nat.mod_lt _ (by omega)) = b ∧
      (∀ i (hi : i < C.length), H.adj (C[i]'hi) (K.pm (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))))) ∧
      (∀ u ∈ C, u = x ∨ u ∈ K.P0 ∨ u ∈ K.P1 ∨ u ∈ Q) ∧
      K.pm.symm y ∉ C ∧
      (∀ u ∈ P0_lo, u ∉ C) ∧
      AltChain H K.pm (K.pm.symm y) (K.pm b) P0_lo ∧
      (∀ u ∈ P0_lo, u ∈ K.P0) := by
    by_cases hbx : b = x
    · obtain ⟨hlo_eq, _⟩ := hP0_eq hbx
      let C := x :: (P1_lo ++ a :: Q)
      have hC_len : 2 ≤ C.length := by simp [C]; omega
      have hC_nd : C.Nodup := List.nodup_cons.mpr ⟨by
        intro hm; rcases List.mem_append.mp hm with h1 | h2
        · exact (K.hP1_av x (hP1_lo_sub x h1)).1 rfl
        · rcases List.mem_cons.mp h2 with heq | hq
          · exact (K.hP1_av a ha).1 heq.symm
          · exact (hQ_av x hq).1 rfl, hP1Q.nodup⟩
      have hP1Q' : AltChain H K.pm x (K.pm x) (P1_lo ++ a :: Q) := by
        have hpb : K.pm b = K.pm x := congrArg K.pm hbx
        rwa [hpb] at hP1Q
      refine ⟨C, C.length - 1, by omega, hC_len, hC_nd, rfl, hP1Q_head, by omega, ?_,
        altChain_to_cycle_adj hP1Q' hP1Q_ne, ?_, ?_, ?_, ?_, fun _ h ↦ hlo_eq ▸ h⟩
      · have hmod : (C.length - 1 + 1) % C.length = 0 := by rw [show C.length - 1 + 1 = C.length by omega, Nat.mod_self]
        simp only [hmod, C, List.getElem_cons_zero]; exact hbx.symm
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact Or.inl rfl
        · rcases List.mem_append.mp hu' with h1 | h2
          · exact Or.inr (Or.inr (Or.inl (hP1_lo_sub u h1)))
          · rcases List.mem_cons.mp h2 with rfl | hq
            · exact Or.inr (Or.inr (Or.inl ha))
            · exact Or.inr (Or.inr (Or.inr hq))
      · intro hsy
        rcases List.mem_cons.mp hsy with h | hsy'
        · exact K.hxy (by have h2 := congrArg K.pm h; simpa using h2.symm)
        · rcases List.mem_append.mp hsy' with h1 | h2
          · exact (K.hP1_av _ (hP1_lo_sub _ h1)).2 rfl
          · rcases List.mem_cons.mp h2 with h | hq
            · exact (K.hP1_av a ha).2 h.symm
            · exact (hQ_av _ hq).2 rfl
      · intro u hu hC
        rw [hlo_eq] at hu
        rcases List.mem_cons.mp hC with rfl | hC'
        · exact (K.hP0_av _ hu).1 rfl
        · rcases List.mem_append.mp hC' with h1 | h2
          · exact K.h01 u hu (hP1_lo_sub u h1)
          · rcases List.mem_cons.mp h2 with rfl | hq
            · exact K.h01 u hu ha
            · exact hQ0 u hq hu
      · rw [hlo_eq, hbx]; exact K.hP0
    · have hb0 : b ∈ K.P0 := hb.resolve_left hbx
      obtain ⟨hlo, hhi, hlos, hhis, hbnl, hbnh, hlh⟩ := hP0_mem hb0
      have hfull : AltChain H K.pm x (K.pm x) ((P1_lo ++ a :: Q) ++ b :: P0_suf) :=
        altChain_append_mid hP1Q hhi (by
          intro hm; rcases List.mem_append.mp hm with h1 | h2
          · exact K.h01 b hb0 (hP1_lo_sub b h1)
          · rcases List.mem_cons.mp h2 with rfl | hq
            · exact K.h01 b hb0 ha
            · exact hQ0 b hq hb0) hbnh (fun u hu h2 ↦ by
          rcases List.mem_append.mp hu with h1 | h3
          · exact K.h01 u (hhis u h2) (hP1_lo_sub u h1)
          · rcases List.mem_cons.mp h3 with heq | hq
            · rw [heq] at h2; exact K.h01 a (hhis a h2) ha
            · exact hQ0 u hq (hhis u h2))
      let Rest := (P1_lo ++ a :: Q) ++ b :: P0_suf
      let C := x :: Rest
      have hRest_ne : Rest ≠ [] := by simp [Rest]
      have hC_len : 2 ≤ C.length := by simp [C, Rest]; omega
      have hC_nd : C.Nodup := List.nodup_cons.mpr ⟨by
        intro hm; rcases List.mem_append.mp hm with h1 | h2
        · rcases List.mem_append.mp h1 with h1' | h1''
          · exact (K.hP1_av x (hP1_lo_sub x h1')).1 rfl
          · rcases List.mem_cons.mp h1'' with heq | hq
            · exact (K.hP1_av a ha).1 heq.symm
            · exact (hQ_av x hq).1 rfl
        · rcases List.mem_cons.mp h2 with heq | hsuf
          · exact hbx heq.symm
          · exact (K.hP0_av x (hhis x hsuf)).1 rfl, hfull.nodup⟩
      let q := (P1_lo ++ a :: Q).length
      have hq_lt : q < C.length := by simp [C, Rest, q]
      have hq1 : 1 ≤ q := by dsimp [q]; rw [List.length_append, List.length_cons]; omega
      refine ⟨C, q, hq_lt, hC_len, hC_nd, rfl, ?_, hq1, ?_,
        altChain_to_cycle_adj hfull hRest_ne, ?_, ?_, ?_, hlo, hlos⟩
      · simp only [C, Rest, List.getElem_cons_succ, List.getElem_append_left (show 0 < (P1_lo ++ a :: Q).length by simp)]
        exact hP1Q_head
      · have hmod : (q + 1) % C.length = q + 1 := Nat.mod_eq_of_lt (by simp [C, Rest, q])
        have h1 : C[(q + 1) % C.length]'(Nat.mod_lt _ (by omega)) = Rest[q]'(by simp [Rest, q]) := by
          simp only [hmod, C, List.getElem_cons_succ]
        rw [h1]; simp only [Rest, q, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact Or.inl rfl
        · rcases List.mem_append.mp hu' with h1 | h2
          · rcases List.mem_append.mp h1 with h1' | h1''
            · exact Or.inr (Or.inr (Or.inl (hP1_lo_sub u h1')))
            · rcases List.mem_cons.mp h1'' with rfl | hq
              · exact Or.inr (Or.inr (Or.inl ha))
              · exact Or.inr (Or.inr (Or.inr hq))
          · rcases List.mem_cons.mp h2 with rfl | hsuf
            · exact Or.inr (Or.inl hb0)
            · exact Or.inr (Or.inl (hhis u hsuf))
      · intro hsy
        rcases List.mem_cons.mp hsy with h | hsy'
        · exact K.hxy (by have h2 := congrArg K.pm h; simpa using h2.symm)
        · rcases List.mem_append.mp hsy' with h1 | h2
          · rcases List.mem_append.mp h1 with h1' | h1''
            · exact (K.hP1_av _ (hP1_lo_sub _ h1')).2 rfl
            · rcases List.mem_cons.mp h1'' with h | hq
              · exact (K.hP1_av a ha).2 h.symm
              · exact (hQ_av _ hq).2 rfl
          · rcases List.mem_cons.mp h2 with h | hsuf
            · exact (K.hP0_av b hb0).2 h.symm
            · exact (K.hP0_av _ (hhis _ hsuf)).2 rfl
      · intro u hu hC
        rcases List.mem_cons.mp hC with rfl | hC'
        · exact (K.hP0_av _ (hlos _ hu)).1 rfl
        · rcases List.mem_append.mp hC' with h1 | h2
          · rcases List.mem_append.mp h1 with h1' | h1''
            · exact K.h01 u (hlos u hu) (hP1_lo_sub u h1')
            · rcases List.mem_cons.mp h1'' with rfl | hq
              · exact K.h01 u (hlos u hu) ha
              · exact hQ0 u hq (hlos u hu)
          · rcases List.mem_cons.mp h2 with rfl | hsuf
            · exact hbnl hu
            · exact hlh u hu hsuf
  obtain ⟨C, q, hq, hC_len, hC_nd, hC0, hC1, hq1, hCq1, hC_adj, hC_sub, hsyC, hloC, hP0_lo_ac, hP0_lo_sub⟩ := hC_ex
  have hC_ne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
  let pm' : U ≃ W := (cycPermList C hC_nd hC_ne).trans K.pm
  obtain ⟨hpm'_adj, hpm'_out, hpm'_C, hback⟩ := altCycle_flip_backwards K.pm K.hpm C hC_nd hC_len hC_adj
  have hpm'_x : pm' x = K.pm (K.P1.head K.hP1_ne) := by
    have h0 := hpm'_C 0 (by omega)
    rw [hC0] at h0
    have hmod : (0 + 1) % C.length = 1 := Nat.mod_eq_of_lt (by omega)
    have h1 : C[(0 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = C[1]'(by omega) := by congr 1
    rw [h0, h1, hC1]
  have hpm'_sy : pm'.symm y = K.pm.symm y := by
    apply pm'.injective; rw [Equiv.apply_symm_apply, hpm'_out _ hsyC, Equiv.apply_symm_apply]
  have hpm'_x_ne_y : pm' x ≠ y := by
    rw [hpm'_x]; intro h
    exact (K.hP1_av (K.P1.head K.hP1_ne) (List.head_mem K.hP1_ne)).2 (K.pm.injective (h.trans (Equiv.apply_symm_apply K.pm y).symm))
  have hpm'_Cq : pm' (C[q]'hq) = K.pm b := by rw [hpm'_C q hq, hCq1]
  have hP0_lo' : AltChain H pm' (pm'.symm y) (pm' (C[q]'hq)) P0_lo := by
    rw [hpm'_sy, hpm'_Cq]
    refine ⟨hP0_lo_ac.nodup, hP0_lo_ac.empty_adj, ?_, ?_, hP0_lo_ac.last_adj⟩
    · intro hpos; rw [hpm'_out _ (hloC _ (List.getElem_mem hpos))]; exact hP0_lo_ac.head_adj hpos
    · intro j hj; rw [hpm'_out _ (hloC _ (List.getElem_mem hj))]; exact hP0_lo_ac.mid_adj j hj
  have hback' : AltChain H pm' (C[q]'hq) (pm' x) (((C.drop 1).take (q - 1)).reverse) := by
    have := hback 0 q hq1 hq
    rwa [hC0] at this
  let L_back := ((C.drop 1).take (q - 1)).reverse
  have hLb_sub : ∀ u ∈ L_back, u ∈ C := fun u hu ↦
    List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hu))
  have hCq_not_Lb : C[q]'hq ∉ L_back := by
    intro hm; have hm' := List.mem_reverse.mp hm
    rcases List.getElem_of_mem hm' with ⟨j, hj, heq⟩
    rw [List.getElem_take, List.getElem_drop] at heq
    have hj' : j < q - 1 := by simp only [List.length_take, List.length_drop] at hj; omega
    have hinj := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hC_nd)
      (a₁ := ⟨1 + j, by omega⟩) (a₂ := ⟨q, hq⟩) heq)
    dsimp at hinj; omega
  have hx_not_Lb : x ∉ L_back := by
    intro hm; have hm' := List.mem_reverse.mp hm
    rcases List.getElem_of_mem hm' with ⟨j, hj, heq⟩
    rw [List.getElem_take, List.getElem_drop] at heq
    have hj' : j < q - 1 := by simp only [List.length_take, List.length_drop] at hj; omega
    have hinj := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hC_nd)
      (a₁ := ⟨1 + j, by omega⟩) (a₂ := ⟨0, by omega⟩) (heq.trans hC0.symm))
    dsimp at hinj; omega
  have hPT : AltChain H pm' (pm'.symm y) (pm' x) (P0_lo ++ (C[q]'hq) :: L_back) :=
    altChain_append_mid hP0_lo' hback' (fun h ↦ hloC _ h (List.getElem_mem hq)) hCq_not_Lb
      (fun u hu h2 ↦ hloC u hu (hLb_sub u h2))
  refine ⟨pm', P0_lo ++ (C[q]'hq) :: L_back, hpm'_adj, hpm'_x, hpm'_sy, hpm'_x_ne_y, ?_, hPT, ?_, ?_⟩
  · intro u hux h0 h1 hq'
    apply hpm'_out u
    intro hC; rcases hC_sub u hC with rfl | h | h | h
    · exact hux rfl
    · exact h0 h
    · exact h1 h
    · exact hq' h
  · intro u hu
    rcases List.mem_append.mp hu with h1 | h2
    · rw [hpm'_sy]; exact K.hP0_av u (hP0_lo_sub u h1)
    · rcases List.mem_cons.mp h2 with rfl | h3
      · refine ⟨?_, fun h ↦ hsyC (hpm'_sy ▸ h ▸ List.getElem_mem hq)⟩
        intro h
        have hinj := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hC_nd)
          (a₁ := ⟨q, hq⟩) (a₂ := ⟨0, by omega⟩) (h.trans hC0.symm))
        dsimp at hinj; omega
      · exact ⟨fun h ↦ hx_not_Lb (h ▸ h3), fun h ↦ hsyC (hpm'_sy ▸ h ▸ hLb_sub u h3)⟩
  · intro u hu
    rcases List.mem_append.mp hu with h1 | h2
    · exact Or.inl (hP0_lo_sub u h1)
    · rcases List.mem_cons.mp h2 with rfl | h3
      · rcases hC_sub _ (List.getElem_mem hq) with hx | h0 | h1 | hq'
        · exfalso
          have hinj := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hC_nd)
            (a₁ := ⟨q, hq⟩) (a₂ := ⟨0, by omega⟩) (hx.trans hC0.symm))
          dsimp at hinj; omega
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr hq')
      · rcases hC_sub u (hLb_sub u h3) with rfl | h0 | h1 | hq'
        · exact False.elim (hx_not_Lb h3)
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr hq')

/-- **Master Matching-Ears Killer (`H34b` and `H34d`):**
Given a `WellFittedFourFan H x y` `K` with `P0, P3` of color `(uB, wB)` and `P1, P2` of color `(uA, wA)`:
- **Fwd:** An ear `Q1 : b ∈ (K.pm.symm y) :: P0 → a ∈ P1` and a disjoint ear `Q2 : a2 ∈ P2 → b3 ∈ P3` → `False`.
- **Bwd:** An ear `Q1 : a ∈ P1 → b ∈ x :: P0` and a disjoint ear `Q2 : b3 ∈ P3 → a2 ∈ P2` → `False`. -/
theorem not_pfaffian_bicBoth_fourFan_matching_ears_fwd
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (hpf : HasBipartitePfaffianSigning G) (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (uA uB : U) (huAB : (uA = u₁ ∧ uB = u₂) ∨ (uA = u₂ ∧ uB = u₁))
    (wA wB : W) (hwAB : (wA = w₁.1 ∧ wB = w₂.1) ∨ (wA = w₂.1 ∧ wB = w₁.1))
    (K : WellFittedFourFan (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂)
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩)
    (h0x : G.adj uB (K.firstW 0).1.1) (h1y : G.adj (K.lastU 1).1.1 wA)
    (h2x : G.adj uA (K.firstW 2).1.1) (h2y : G.adj (K.lastU 2).1.1 wA)
    (h3x : G.adj uB (K.firstW 3).1.1) (h3y : G.adj (K.lastU 3).1.1 wB)
    (b a : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
    (hb : b = K.pm.symm ⟨w₁, hdegU.1⟩ ∨ b ∈ K.P0) (ha : a ∈ K.P1)
    (Q1 : List {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
    (hQ1 : AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) K.pm b (K.pm a) Q1)
    (hQ1_av : ∀ u ∈ Q1, u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧ u ≠ K.pm.symm ⟨w₁, hdegU.1⟩)
    (hQ1_0 : ∀ u ∈ Q1, u ∉ K.P0) (hQ1_1 : ∀ u ∈ Q1, u ∉ K.P1)
    (hQ1_2 : ∀ u ∈ Q1, u ∉ K.P2) (hQ1_3 : ∀ u ∈ Q1, u ∉ K.P3)
    (a2 b3 : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
    (ha2 : a2 ∈ K.P2) (hb3 : b3 ∈ K.P3)
    (Q2 : List {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
    (hQ2 : AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) K.pm a2 (K.pm b3) Q2)
    (hQ2_av : ∀ u ∈ Q2, u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧ u ≠ K.pm.symm ⟨w₁, hdegU.1⟩)
    (hQ2_0 : ∀ u ∈ Q2, u ∉ K.P0) (hQ2_1 : ∀ u ∈ Q2, u ∉ K.P1)
    (hQ2_2 : ∀ u ∈ Q2, u ∉ K.P2) (hQ2_3 : ∀ u ∈ Q2, u ∉ K.P3)
    (hQ12 : ∀ u ∈ Q1, u ∉ Q2) :
    False := by
  obtain ⟨pm', P_T, hpm', hpm'_x, hpm'_sy, hpm'_xy, hpm'_out, hPT, hPT_av, hPT_sub⟩ :=
    fourFan_ear_flip_fwd K b hb a ha Q1 hQ1 hQ1_av hQ1_0 hQ1_1
  have hpm'_P2 : ∀ u ∈ K.P2, pm' u = K.pm u := fun u hu ↦
    hpm'_out u (K.hP2_av u hu).2 (fun h ↦ K.h02 u h hu) (fun h ↦ K.h12 u h hu) (fun h ↦ hQ1_2 u h hu)
  have hpm'_P3 : ∀ u ∈ K.P3, pm' u = K.pm u := fun u hu ↦
    hpm'_out u (K.hP3_av u hu).2 (fun h ↦ K.h03 u h hu) (fun h ↦ K.h13 u h hu) (fun h ↦ hQ1_3 u h hu)
  have hpm'_Q2 : ∀ u ∈ Q2, pm' u = K.pm u := fun u hu ↦
    hpm'_out u (hQ2_av u hu).2 (hQ2_0 u hu) (hQ2_1 u hu) (fun h ↦ hQ12 u h hu)
  have htr : ∀ {s t L}, AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) K.pm s t L →
      (∀ u ∈ L, pm' u = K.pm u) → AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) pm' s t L := by
    intro s t L hL heq
    refine ⟨hL.nodup, hL.empty_adj, ?_, ?_, hL.last_adj⟩
    · intro hpos; rw [heq _ (List.getElem_mem hpos)]; exact hL.head_adj hpos
    · intro k hk; rw [heq _ (List.getElem_mem hk)]; exact hL.mid_adj k hk
  have hP2' := htr K.hP2 hpm'_P2
  have hP3' := htr K.hP3 hpm'_P3
  have hQ2' : AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) pm' a2 (pm' b3) Q2 := by
    rw [hpm'_P3 b3 hb3]; exact htr hQ2 hpm'_Q2
  exact not_pfaffian_bicBoth_H29i_of_H hpf hadj hdegW hdegU pm' hpm' hpm'_xy uA uB huAB wA wB hwAB
    P_T K.P2 K.P3 Q2 hPT hP2' hP3' K.hP2_ne K.hP3_ne a2 b3 ha2 hb3 hQ2'
    (by rw [hpm'_x]; exact h0x)
    (by rw [hpm'_sy]; exact h1y)
    (by rw [hpm'_P2 _ (List.head_mem K.hP2_ne)]; exact h2x) h2y
    (by rw [hpm'_P3 _ (List.head_mem K.hP3_ne)]; exact h3x) h3y
    hPT_av
    (fun u hu ↦ ⟨(K.hP2_av u hu).1, by rw [hpm'_sy]; exact fun h ↦ K.h12 u (h ▸ List.getLast_mem K.hP1_ne) hu⟩)
    (fun u hu ↦ ⟨(K.hP3_av u hu).1, by rw [hpm'_sy]; exact fun h ↦ K.h13 u (h ▸ List.getLast_mem K.hP1_ne) hu⟩)
    (fun u hu ↦ ⟨(hQ2_av u hu).1, by rw [hpm'_sy]; exact fun h ↦ hQ2_1 u hu (h ▸ List.getLast_mem K.hP1_ne)⟩)
    (fun u hu h2 ↦ by
      rcases hPT_sub u hu with rfl | h0 | h1 | hq
      · exact (K.hP2_av _ h2).2 rfl
      · exact K.h02 u h0 h2
      · exact K.h12 u h1 h2
      · exact hQ1_2 u hq h2)
    (fun u hu h3 ↦ by
      rcases hPT_sub u hu with rfl | h0 | h1 | hq
      · exact (K.hP3_av _ h3).2 rfl
      · exact K.h03 u h0 h3
      · exact K.h13 u h1 h3
      · exact hQ1_3 u hq h3)
    (fun u hu hq2 ↦ by
      rcases hPT_sub u hu with rfl | h0 | h1 | hq
      · exact (hQ2_av _ hq2).2 rfl
      · exact hQ2_0 u hq2 h0
      · exact hQ2_1 u hq2 h1
      · exact hQ12 u hq hq2)
    K.h23 (fun u hu hq ↦ hQ2_2 u hq hu) (fun u hu hq ↦ hQ2_3 u hq hu)

theorem not_pfaffian_bicBoth_fourFan_matching_ears_bwd
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (hpf : HasBipartitePfaffianSigning G) (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (uA uB : U) (huAB : (uA = u₁ ∧ uB = u₂) ∨ (uA = u₂ ∧ uB = u₁))
    (wA wB : W) (hwAB : (wA = w₁.1 ∧ wB = w₂.1) ∨ (wA = w₂.1 ∧ wB = w₁.1))
    (K : WellFittedFourFan (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂)
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩)
    (h0y : G.adj (K.lastU 0).1.1 wB) (h1x : G.adj uA (K.firstW 1).1.1)
    (h2x : G.adj uA (K.firstW 2).1.1) (h2y : G.adj (K.lastU 2).1.1 wA)
    (h3x : G.adj uB (K.firstW 3).1.1) (h3y : G.adj (K.lastU 3).1.1 wB)
    (a b : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
    (ha : a ∈ K.P1)
    (hb : b = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∨ b ∈ K.P0)
    (Q1 : List {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
    (hQ1 : AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) K.pm a (K.pm b) Q1)
    (hQ1_av : ∀ u ∈ Q1, u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧ u ≠ K.pm.symm ⟨w₁, hdegU.1⟩)
    (hQ1_0 : ∀ u ∈ Q1, u ∉ K.P0) (hQ1_1 : ∀ u ∈ Q1, u ∉ K.P1)
    (hQ1_2 : ∀ u ∈ Q1, u ∉ K.P2) (hQ1_3 : ∀ u ∈ Q1, u ∉ K.P3)
    (b3 a2 : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
    (hb3 : b3 ∈ K.P3) (ha2 : a2 ∈ K.P2)
    (Q2 : List {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
    (hQ2 : AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) K.pm b3 (K.pm a2) Q2)
    (hQ2_av : ∀ u ∈ Q2, u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧ u ≠ K.pm.symm ⟨w₁, hdegU.1⟩)
    (hQ2_0 : ∀ u ∈ Q2, u ∉ K.P0) (hQ2_1 : ∀ u ∈ Q2, u ∉ K.P1)
    (hQ2_2 : ∀ u ∈ Q2, u ∉ K.P2) (hQ2_3 : ∀ u ∈ Q2, u ∉ K.P3)
    (hQ12 : ∀ u ∈ Q1, u ∉ Q2) :
    False := by
  obtain ⟨pm', P_T, hpm', hpm'_x, hpm'_sy, hpm'_xy, hpm'_out, hPT, hPT_av, hPT_sub⟩ :=
    fourFan_ear_flip_bwd K a ha b hb Q1 hQ1 hQ1_av hQ1_0 hQ1_1
  have hpm'_P2 : ∀ u ∈ K.P2, pm' u = K.pm u := fun u hu ↦
    hpm'_out u (K.hP2_av u hu).1 (fun h ↦ K.h02 u h hu) (fun h ↦ K.h12 u h hu) (fun h ↦ hQ1_2 u h hu)
  have hpm'_P3 : ∀ u ∈ K.P3, pm' u = K.pm u := fun u hu ↦
    hpm'_out u (K.hP3_av u hu).1 (fun h ↦ K.h03 u h hu) (fun h ↦ K.h13 u h hu) (fun h ↦ hQ1_3 u h hu)
  have hpm'_Q2 : ∀ u ∈ Q2, pm' u = K.pm u := fun u hu ↦
    hpm'_out u (hQ2_av u hu).1 (hQ2_0 u hu) (hQ2_1 u hu) (fun h ↦ hQ12 u h hu)
  have htr : ∀ {s t L}, AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) K.pm s t L →
      (∀ u ∈ L, pm' u = K.pm u) → AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) pm' s t L := by
    intro s t L hL heq
    refine ⟨hL.nodup, hL.empty_adj, ?_, ?_, hL.last_adj⟩
    · intro hpos; rw [heq _ (List.getElem_mem hpos)]; exact hL.head_adj hpos
    · intro k hk; rw [heq _ (List.getElem_mem hk)]; exact hL.mid_adj k hk
  have hP2' := htr K.hP2 hpm'_P2
  have hP3' := htr K.hP3 hpm'_P3
  have hQ2' : AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) pm' b3 (pm' a2) Q2 := by
    rw [hpm'_P2 a2 ha2]; exact htr hQ2 hpm'_Q2
  have huBA : (uB = u₁ ∧ uA = u₂) ∨ (uB = u₂ ∧ uA = u₁) := by
    rcases huAB with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩
  have hwBA : (wB = w₁.1 ∧ wA = w₂.1) ∨ (wB = w₂.1 ∧ wA = w₁.1) := by
    rcases hwAB with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩
  exact not_pfaffian_bicBoth_H29i_of_H hpf hadj hdegW hdegU pm' hpm' hpm'_xy uB uA huBA wB wA hwBA
    P_T K.P3 K.P2 Q2 hPT hP3' hP2' K.hP3_ne K.hP2_ne b3 a2 hb3 ha2 hQ2'
    (by rw [hpm'_x]; exact h1x)
    (by rw [hpm'_sy]; exact h0y)
    (by rw [hpm'_P3 _ (List.head_mem K.hP3_ne)]; exact h3x) h3y
    (by rw [hpm'_P2 _ (List.head_mem K.hP2_ne)]; exact h2x) h2y
    hPT_av
    (fun u hu ↦ by rw [hpm'_sy]; exact K.hP3_av u hu)
    (fun u hu ↦ by rw [hpm'_sy]; exact K.hP2_av u hu)
    (fun u hu ↦ by rw [hpm'_sy]; exact hQ2_av u hu)
    (fun u hu h3 ↦ by
      rcases hPT_sub u hu with h0 | h1 | hq
      · exact K.h03 u h0 h3
      · exact K.h13 u h1 h3
      · exact hQ1_3 u hq h3)
    (fun u hu h2 ↦ by
      rcases hPT_sub u hu with h0 | h1 | hq
      · exact K.h02 u h0 h2
      · exact K.h12 u h1 h2
      · exact hQ1_2 u hq h2)
    (fun u hu hq2 ↦ by
      rcases hPT_sub u hu with h0 | h1 | hq
      · exact hQ2_0 u hq2 h0
      · exact hQ2_1 u hq2 h1
      · exact hQ12 u hq hq2)
    (fun u hu h2 ↦ K.h23 u h2 hu) (fun u hu hq ↦ hQ2_3 u hq hu) (fun u hu hq ↦ hQ2_2 u hq hu)

end Part9

end MathLean.Erdos151.D5.BicBoth
