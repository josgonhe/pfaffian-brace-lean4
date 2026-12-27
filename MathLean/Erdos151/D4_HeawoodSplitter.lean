module

public import MathLean.Erdos151.D3_BraceGeneration
import Mathlib.Combinatorics.Hall.Basic

/-!
# Fase D, Bloque D4: Heawood Splitter Theorem (D4_HeawoodSplitter.lean)

Attacks and formalizes the Heawood splitter theorem (Robertson–Seymour–Thomas 1999, (6.7) /
McCuaig 2004): no Pfaffian brace other than the Heawood graph contains the Heawood graph as a
matching minor.
-/

@[expose] public section

namespace MathLean.Erdos151.D4

open Finset MathLean.Erdos151.C3 MathLean.Erdos151.C4 MathLean.Erdos151.D1 MathLean.Erdos151.D3

/-! ### 1. Target statement and Heawood bridge -/

/-- **Heawood Splitter Theorem (RST 1999, (6.7) / McCuaig 2004):**
Every Pfaffian brace containing HeawoodGraph.toBipGraph as a matching minor is isomorphic to
HeawoodGraph.toBipGraph. -/
def HeawoodSplitterTheorem : Prop :=
  ∀ {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W),
    G.IsBrace →
    HasBipartitePfaffianSigning G →
    HasMatchingMinor HeawoodGraph.toBipGraph G →
    Nonempty (HeawoodGraph.toBipGraph.Iso G)

/-- HeawoodGraph.toBipGraph is a brace in D1's BipGraph language. -/
theorem heawoodGraph_toBipGraph_isBrace : HeawoodGraph.toBipGraph.IsBrace := by
  rcases heawood_retract_biwheel_four with ⟨_, _, _, _, _, _, _, hbr, _⟩
  exact hbr

/-- HeawoodGraph.toBipGraph admits a bipartite Pfaffian signing. -/
theorem heawoodGraph_toBipGraph_pfaffian :
    HasBipartitePfaffianSigning HeawoodGraph.toBipGraph :=
  hasBipartitePfaffianSigning_heawoodGraph

/-- Direct D5 corollary from HeawoodSplitterTheorem: no Pfaffian brace with 8 ≤ |U|
contains HeawoodGraph.toBipGraph as a matching minor. -/
theorem not_hasMatchingMinor_heawood_of_pfaffian_of_eight_le_of_splitter
    (hsplit : HeawoodSplitterTheorem)
    {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W)
    (hbr : G.IsBrace)
    (hpf : HasBipartitePfaffianSigning G)
    (h8 : 8 ≤ Fintype.card U) :
    ¬ HasMatchingMinor HeawoodGraph.toBipGraph G := by
  intro hm
  rcases hsplit G hbr hpf hm with ⟨iso⟩
  have hcard : Fintype.card (Fin 7) = Fintype.card U := Fintype.card_congr iso.eU
  simp only [Fintype.card_fin] at hcard
  omega

/-! ### 2. addEdge obstruction on HeawoodGraph -/

/-- Shift isomorphism on Fin 7: addEdge HeawoodGraph 0 (w - u) ≅ addEdge HeawoodGraph u w. -/
def addEdge_heawood_iso_shift (u w : Fin 7) :
    BipGraph.Iso (addEdge HeawoodGraph.toBipGraph (0 : Fin 7) (w - u))
      (addEdge HeawoodGraph.toBipGraph u w) where
  eU := Equiv.addRight u
  eW := Equiv.addRight u
  map_adj a b := by
    change (HeawoodGraph.adj (a + u) (b + u) ∨ (a + u = u ∧ b + u = w)) ↔
      (HeawoodGraph.adj a b ∨ (a = 0 ∧ b = w - u))
    have hadj : HeawoodGraph.adj (a + u) (b + u) ↔ HeawoodGraph.adj a b := by
      simp [HeawoodGraph]
    have heq : (a + u = u ∧ b + u = w) ↔ (a = 0 ∧ b = w - u) := by
      constructor
      · rintro ⟨ha, hb⟩
        exact ⟨by simpa using congrArg (· - u) ha, by simpa using congrArg (· - u) hb⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨by simp, by simp⟩
    exact or_congr hadj heq

/-- Multiplication-by-2 automorphism of HeawoodGraph mapping (0, d) to (0, 2 * d + 1):
cycles 2 ↦ 5 ↦ 4 ↦ 2. -/
def addEdge_heawood_iso_mul2 (d : Fin 7) :
    BipGraph.Iso (addEdge HeawoodGraph.toBipGraph (0 : Fin 7) d)
      (addEdge HeawoodGraph.toBipGraph (0 : Fin 7) (2 * d + 1)) where
  eU :=
    { toFun := fun x ↦ 2 * x
      invFun := fun x ↦ 4 * x
      left_inv := fun x ↦ by fin_cases x <;> decide
      right_inv := fun x ↦ by fin_cases x <;> decide }
  eW :=
    { toFun := fun y ↦ 2 * y + 1
      invFun := fun y ↦ 4 * (y - 1)
      left_inv := fun y ↦ by fin_cases y <;> decide
      right_inv := fun y ↦ by fin_cases y <;> decide }
  map_adj a b := by
    change (HeawoodGraph.adj (2 * a) (2 * b + 1) ∨ (2 * a = 0 ∧ 2 * b + 1 = 2 * d + 1)) ↔
      (HeawoodGraph.adj a b ∨ (a = 0 ∧ b = d))
    have hadj : HeawoodGraph.adj (2 * a) (2 * b + 1) ↔ HeawoodGraph.adj a b := by
      fin_cases a <;> fin_cases b <;> decide
    have heq : (2 * a = 0 ∧ 2 * b + 1 = 2 * d + 1) ↔ (a = 0 ∧ b = d) := by
      fin_cases a <;> fin_cases b <;> fin_cases d <;> decide
    exact or_congr hadj heq

/-- Helper: addEdge HeawoodGraph.toBipGraph 0 2 admits no bipartite Pfaffian signing
(5-cycle GF(2) parity certificate on digraph (Equiv.refl (Fin 7))). -/
private theorem not_pfaffian_addEdge_heawood_0_2 :
    ¬ HasBipartitePfaffianSigning (addEdge HeawoodGraph.toBipGraph (0 : Fin 7) (2 : Fin 7)) := by
  intro hpf
  let G := addEdge HeawoodGraph.toBipGraph (0 : Fin 7) (2 : Fin 7)
  have hM : ∀ u : Fin 7, G.adj u ((Equiv.refl (Fin 7)) u) := fun u ↦ Or.inl (Or.inl (by simp))
  rcases hasPfaffianSigning_of_hasBipartitePfaffianSigning hpf (Equiv.refl (Fin 7)) hM with ⟨s, hs⟩
  let f1 : Fin 5 ↪ Fin 7 := ⟨![0, 6, 5, 4, 3], by decide⟩
  let f2 : Fin 6 ↪ Fin 7 := ⟨![0, 6, 5, 4, 3, 2], by decide⟩
  let f3 : Fin 5 ↪ Fin 7 := ⟨![0, 4, 1, 5, 2], by decide⟩
  let f4 : Fin 7 ↪ Fin 7 := ⟨![0, 4, 1, 5, 2, 6, 3], by decide⟩
  let f5 : Fin 3 ↪ Fin 7 := ⟨![2, 6, 3], by decide⟩
  have h1 := hs 5 (by omega) f1 (by intro i; fin_cases i <;> simp [BipGraph.digraph, addEdge, CubicBip.toBipGraph, HeawoodGraph, f1] <;> decide)
  have h2 := hs 6 (by omega) f2 (by intro i; fin_cases i <;> simp [BipGraph.digraph, addEdge, CubicBip.toBipGraph, HeawoodGraph, f2] <;> decide)
  have h3 := hs 5 (by omega) f3 (by intro i; fin_cases i <;> simp [BipGraph.digraph, addEdge, CubicBip.toBipGraph, HeawoodGraph, f3] <;> decide)
  have h4 := hs 7 (by omega) f4 (by intro i; fin_cases i <;> simp [BipGraph.digraph, addEdge, CubicBip.toBipGraph, HeawoodGraph, f4] <;> decide)
  have h5 := hs 3 (by omega) f5 (by intro i; fin_cases i <;> simp [BipGraph.digraph, addEdge, CubicBip.toBipGraph, HeawoodGraph, f5] <;> decide)
  simp only [cycleSignSum, Fin.sum_univ_three, Fin.sum_univ_five, Fin.sum_univ_six,
    Fin.sum_univ_seven, f1, f2, f3, f4, f5, Function.Embedding.coeFn_mk] at h1 h2 h3 h4 h5
  norm_num at h1 h2 h3 h4 h5
  omega

/-- Helper: addEdge HeawoodGraph.toBipGraph 0 6 admits no bipartite Pfaffian signing
(5-cycle GF(2) parity certificate on digraph (Equiv.refl (Fin 7))). -/
private theorem not_pfaffian_addEdge_heawood_0_6 :
    ¬ HasBipartitePfaffianSigning (addEdge HeawoodGraph.toBipGraph (0 : Fin 7) (6 : Fin 7)) := by
  intro hpf
  let G := addEdge HeawoodGraph.toBipGraph (0 : Fin 7) (6 : Fin 7)
  have hM : ∀ u : Fin 7, G.adj u ((Equiv.refl (Fin 7)) u) := fun u ↦ Or.inl (Or.inl (by simp))
  rcases hasPfaffianSigning_of_hasBipartitePfaffianSigning hpf (Equiv.refl (Fin 7)) hM with ⟨s, hs⟩
  let f1 : Fin 2 ↪ Fin 7 := ⟨![0, 6], by decide⟩
  let f2 : Fin 5 ↪ Fin 7 := ⟨![0, 6, 5, 4, 3], by decide⟩
  let f3 : Fin 3 ↪ Fin 7 := ⟨![0, 4, 3], by decide⟩
  let f4 : Fin 5 ↪ Fin 7 := ⟨![0, 4, 3, 2, 6], by decide⟩
  let f5 : Fin 5 ↪ Fin 7 := ⟨![2, 6, 5, 4, 3], by decide⟩
  have h1 := hs 2 (by omega) f1 (by intro i; fin_cases i <;> simp [BipGraph.digraph, addEdge, CubicBip.toBipGraph, HeawoodGraph, f1] <;> decide)
  have h2 := hs 5 (by omega) f2 (by intro i; fin_cases i <;> simp [BipGraph.digraph, addEdge, CubicBip.toBipGraph, HeawoodGraph, f2] <;> decide)
  have h3 := hs 3 (by omega) f3 (by intro i; fin_cases i <;> simp [BipGraph.digraph, addEdge, CubicBip.toBipGraph, HeawoodGraph, f3] <;> decide)
  have h4 := hs 5 (by omega) f4 (by intro i; fin_cases i <;> simp [BipGraph.digraph, addEdge, CubicBip.toBipGraph, HeawoodGraph, f4] <;> decide)
  have h5 := hs 5 (by omega) f5 (by intro i; fin_cases i <;> simp [BipGraph.digraph, addEdge, CubicBip.toBipGraph, HeawoodGraph, f5] <;> decide)
  simp only [cycleSignSum, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_five,
    f1, f2, f3, f4, f5, Function.Embedding.coeFn_mk] at h1 h2 h3 h4 h5
  norm_num at h1 h2 h3 h4 h5
  omega

/-- **addEdge obstruction on HeawoodGraph:** adding any non-edge (u, w) to
HeawoodGraph.toBipGraph destroys HasBipartitePfaffianSigning. -/
theorem not_pfaffian_addEdge_heawood (u w : Fin 7) (hnadj : ¬ HeawoodGraph.adj u w) :
    ¬ HasBipartitePfaffianSigning (addEdge HeawoodGraph.toBipGraph u w) := by
  intro hpf
  have hpf0 : HasBipartitePfaffianSigning (addEdge HeawoodGraph.toBipGraph 0 (w - u)) :=
    hasBipartitePfaffianSigning_of_matchingMinor
      (HasMatchingMinor.iso (addEdge_heawood_iso_shift u w)) hpf
  have hd : w - u = 2 ∨ w - u = 4 ∨ w - u = 5 ∨ w - u = 6 := by
    have hnot : ¬ (w - u = 0 ∨ w - u = 1 ∨ w - u = 3) := hnadj
    generalize w - u = d at hnot ⊢
    fin_cases d <;> simp_all
  rcases hd with hd | hd | hd | hd <;> rw [hd] at hpf0
  · exact not_pfaffian_addEdge_heawood_0_2 hpf0
  · have h5 : HasBipartitePfaffianSigning (addEdge HeawoodGraph.toBipGraph 0 5) :=
      hasBipartitePfaffianSigning_of_matchingMinor
        (HasMatchingMinor.iso (addEdge_heawood_iso_mul2 5)) hpf0
    have h2 : HasBipartitePfaffianSigning (addEdge HeawoodGraph.toBipGraph 0 2) :=
      hasBipartitePfaffianSigning_of_matchingMinor
        (HasMatchingMinor.iso (addEdge_heawood_iso_mul2 2)) h5
    exact not_pfaffian_addEdge_heawood_0_2 h2
  · have h2 : HasBipartitePfaffianSigning (addEdge HeawoodGraph.toBipGraph 0 2) :=
      hasBipartitePfaffianSigning_of_matchingMinor
        (HasMatchingMinor.iso (addEdge_heawood_iso_mul2 2)) hpf0
    exact not_pfaffian_addEdge_heawood_0_2 h2
  · exact not_pfaffian_addEdge_heawood_0_6 hpf0


/-! ### 3. Conformal bisubdivision normal form and the |U| = 7 base case -/

/-- Maximum degree at most 3 on both sides of a bipartite graph. -/
def HasMaxDegLeThree {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W) : Prop :=
  letI := G.decAdj
  (∀ u : U, (Finset.univ.filter (fun w : W ↦ G.adj u w)).card ≤ 3) ∧
  (∀ w : W, (Finset.univ.filter (fun u : U ↦ G.adj u w)).card ≤ 3)

/-- HeawoodGraph.toBipGraph has maximum degree ≤ 3 (in fact 3-regular). -/
theorem heawoodGraph_hasMaxDegLeThree : HasMaxDegLeThree HeawoodGraph.toBipGraph := by
  refine ⟨fun u ↦ ?_, fun w ↦ ?_⟩
  · exact (HeawoodGraph.degU u).le
  · exact (HeawoodGraph.degW w).le

/-- K is a bisubdivision of H: generated by isomorphisms, atomic edge bisubdivisions, and
transitivity. -/
inductive IsBisubdivision :
    ∀ {U₁ W₁ U₂ W₂ : Type} [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
      [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂],
      BipGraph U₁ W₁ → BipGraph U₂ W₂ → Prop
  | iso {U₁ W₁ U₂ W₂ : Type} [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
      [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
      {H : BipGraph U₁ W₁} {K : BipGraph U₂ W₂} :
      BipGraph.Iso H K → IsBisubdivision H K
  | bisubdivide {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
      (H : BipGraph U W) (u₀ : U) (w₀ : W) (hadj : H.adj u₀ w₀) :
      IsBisubdivision H (edgeBisubdivide H u₀ w₀)
  | trans {U₁ W₁ U₂ W₂ U₃ W₃ : Type}
      [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
      [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
      [Fintype U₃] [Fintype W₃] [DecidableEq U₃] [DecidableEq W₃]
      {H : BipGraph U₁ W₁} {K : BipGraph U₂ W₂} {L : BipGraph U₃ W₃} :
      IsBisubdivision H K → IsBisubdivision K L → IsBisubdivision H L

/-- G contains a conformal bisubdivision of H. -/
def HasConformalBisubdivision {U₁ W₁ U₂ W₂ : Type}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    (H : BipGraph U₁ W₁) (G : BipGraph U₂ W₂) : Prop :=
  ∃ (U' W' : Type) (_ : Fintype U') (_ : Fintype W') (_ : DecidableEq U') (_ : DecidableEq W')
    (K : BipGraph U' W'),
    IsBisubdivision H K ∧ Nonempty (ConformalSubgraph K G)

/-- Every bisubdivision is a matching minor. -/
theorem hasMatchingMinor_of_isBisubdivision {U₁ W₁ U₂ W₂ : Type}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H : BipGraph U₁ W₁} {K : BipGraph U₂ W₂}
    (hb : IsBisubdivision H K) : HasMatchingMinor H K := by
  induction hb with
  | iso e => exact HasMatchingMinor.iso e
  | bisubdivide H u₀ w₀ hadj => exact HasMatchingMinor.bisubdivide H u₀ w₀ hadj
  | trans _ _ ih₁ ih₂ => exact HasMatchingMinor.trans ih₁ ih₂

/-- Every conformal bisubdivision is a matching minor. -/
theorem hasMatchingMinor_of_hasConformalBisubdivision {U₁ W₁ U₂ W₂ : Type}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H : BipGraph U₁ W₁} {G : BipGraph U₂ W₂}
    (hcb : HasConformalBisubdivision H G) : HasMatchingMinor H G := by
  rcases hcb with ⟨_, _, _, _, _, _, K, hb, ⟨cs⟩⟩
  exact HasMatchingMinor.trans (hasMatchingMinor_of_isBisubdivision hb)
    (HasMatchingMinor.conformal cs)

/-- Reflexivity of BipGraph.Iso. -/
def bipGraphIso_refl {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W) : BipGraph.Iso G G where
  eU := Equiv.refl U
  eW := Equiv.refl W
  map_adj _ _ := Iff.rfl

/-- Symmetry of BipGraph.Iso. -/
def bipGraphIso_symm {U₁ W₁ U₂ W₂ : Type*} [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {G₁ : BipGraph U₁ W₁} {G₂ : BipGraph U₂ W₂} (e : BipGraph.Iso G₁ G₂) :
    BipGraph.Iso G₂ G₁ where
  eU := e.eU.symm
  eW := e.eW.symm
  map_adj u w := by simpa using (e.map_adj (e.eU.symm u) (e.eW.symm w)).symm

/-- Transitivity of BipGraph.Iso. -/
def bipGraphIso_trans {U₁ W₁ U₂ W₂ U₃ W₃ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    [Fintype U₃] [Fintype W₃] [DecidableEq U₃] [DecidableEq W₃]
    {G₁ : BipGraph U₁ W₁} {G₂ : BipGraph U₂ W₂} {G₃ : BipGraph U₃ W₃}
    (e₁ : BipGraph.Iso G₁ G₂) (e₂ : BipGraph.Iso G₂ G₃) : BipGraph.Iso G₁ G₃ where
  eU := e₁.eU.trans e₂.eU
  eW := e₁.eW.trans e₂.eW
  map_adj u w := (e₂.map_adj _ _).trans (e₁.map_adj u w)

/-- Duality of BipGraph.Iso. -/
def bipGraphIso_dual {U₁ W₁ U₂ W₂ : Type*} [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {G₁ : BipGraph U₁ W₁} {G₂ : BipGraph U₂ W₂} (e : BipGraph.Iso G₁ G₂) :
    BipGraph.Iso G₁.dual G₂.dual where
  eU := e.eW
  eW := e.eU
  map_adj w u := e.map_adj u w

/-- Duality of ConformalSubgraph. -/
def conformalSubgraph_dual {U₁ W₁ U₂ W₂ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H : BipGraph U₁ W₁} {G : BipGraph U₂ W₂} (cs : ConformalSubgraph H G) :
    ConformalSubgraph H.dual G.dual where
  ιU := cs.ιW
  ιW := cs.ιU
  map_adj w u h := cs.map_adj u w h
  M_rest := cs.M_rest.symm
  M_rest_adj w := by
    change G.adj (cs.M_rest.symm w).val w.val
    have h := cs.M_rest_adj (cs.M_rest.symm w)
    simpa using h

/-- Duality of edgeBisubdivide: (edgeBisubdivide H u₀ w₀).dual ≅ edgeBisubdivide H.dual w₀ u₀. -/
def edgeBisubdivide_dual_iso {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (u₀ : U) (w₀ : W) :
    BipGraph.Iso (edgeBisubdivide H u₀ w₀).dual (edgeBisubdivide H.dual w₀ u₀) where
  eU := Equiv.refl (Option W)
  eW := Equiv.refl (Option U)
  map_adj w u := by
    cases w <;> cases u <;> simp [edgeBisubdivide, BipGraph.dual, and_comm]

/-- Transitivity of ConformalSubgraph. -/
noncomputable def conformalSubgraph_trans {U₁ W₁ U₂ W₂ U₃ W₃ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    [Fintype U₃] [Fintype W₃] [DecidableEq U₃] [DecidableEq W₃]
    {H : BipGraph U₁ W₁} {K : BipGraph U₂ W₂} {G : BipGraph U₃ W₃}
    (cs₁ : ConformalSubgraph H K) (cs₂ : ConformalSubgraph K G) :
    ConformalSubgraph H G := by
  classical
  let ιU : U₁ ↪ U₃ := cs₁.ιU.trans cs₂.ιU
  let ιW : W₁ ↪ W₃ := cs₁.ιW.trans cs₂.ιW
  have hpreU : ∀ u : U₃, u ∈ Set.range cs₂.ιU → ∃! x : U₂, cs₂.ιU x = u := fun u ⟨x, hx⟩ ↦
    ⟨x, hx, fun y hy ↦ cs₂.ιU.injective (hy.trans hx.symm)⟩
  have hpreW : ∀ w : W₃, w ∈ Set.range cs₂.ιW → ∃! y : W₂, cs₂.ιW y = w := fun w ⟨y, hy⟩ ↦
    ⟨y, hy, fun z hz ↦ cs₂.ιW.injective (hz.trans hy.symm)⟩
  refine
    { ιU := ιU
      ιW := ιW
      map_adj := fun u w h ↦ cs₂.map_adj _ _ (cs₁.map_adj u w h)
      M_rest :=
        { toFun := fun u ↦
            if hu : u.val ∈ Set.range cs₂.ιU then
              let x := Classical.choose (hpreU u.val hu)
              have hx : cs₂.ιU x = u.val := (Classical.choose_spec (hpreU u.val hu)).1
              have hxf : x ∉ Set.range cs₁.ιU := fun ⟨a, ha⟩ ↦ u.prop ⟨a, by simpa [ιU, ha] using hx⟩
              ⟨cs₂.ιW (cs₁.M_rest ⟨x, hxf⟩).val, fun ⟨b, hb⟩ ↦ (cs₁.M_rest ⟨x, hxf⟩).prop ⟨b, cs₂.ιW.injective hb⟩⟩
            else
              ⟨(cs₂.M_rest ⟨u.val, hu⟩).val, fun ⟨b, hb⟩ ↦ (cs₂.M_rest ⟨u.val, hu⟩).prop ⟨cs₁.ιW b, hb⟩⟩
          invFun := fun w ↦
            if hw : w.val ∈ Set.range cs₂.ιW then
              let y := Classical.choose (hpreW w.val hw)
              have hy : cs₂.ιW y = w.val := (Classical.choose_spec (hpreW w.val hw)).1
              have hyf : y ∉ Set.range cs₁.ιW := fun ⟨b, hb⟩ ↦ w.prop ⟨b, by simpa [ιW, hb] using hy⟩
              ⟨cs₂.ιU (cs₁.M_rest.symm ⟨y, hyf⟩).val, fun ⟨a, ha⟩ ↦ (cs₁.M_rest.symm ⟨y, hyf⟩).prop ⟨a, cs₂.ιU.injective ha⟩⟩
            else
              ⟨(cs₂.M_rest.symm ⟨w.val, hw⟩).val, fun ⟨a, ha⟩ ↦ (cs₂.M_rest.symm ⟨w.val, hw⟩).prop ⟨cs₁.ιU a, ha⟩⟩
          left_inv := fun u ↦ by
            apply Subtype.ext; dsimp only
            split_ifs with hu hw hw'
            · set x := Classical.choose (hpreU u.val hu)
              have hx : cs₂.ιU x = u.val := (Classical.choose_spec (hpreU u.val hu)).1
              have hxf : x ∉ Set.range cs₁.ιU := fun ⟨a, ha⟩ ↦ u.prop ⟨a, by simpa [ιU, ha] using hx⟩
              have hch : Classical.choose (hpreW (cs₂.ιW (cs₁.M_rest ⟨x, hxf⟩).val) hw) = (cs₁.M_rest ⟨x, hxf⟩).val :=
                cs₂.ιW.injective (Classical.choose_spec (hpreW _ hw)).1
              exact (congrArg cs₂.ιU (congrArg Subtype.val ((congrArg cs₁.M_rest.symm (Subtype.ext hch)).trans (cs₁.M_rest.symm_apply_apply ⟨x, hxf⟩)))).trans hx
            · exact (hw ⟨_, rfl⟩).elim
            · exfalso; exact (cs₂.M_rest ⟨u.val, hu⟩).prop hw'
            · convert congrArg Subtype.val (cs₂.M_rest.symm_apply_apply ⟨u.val, hu⟩)
          right_inv := fun w ↦ by
            apply Subtype.ext; dsimp only
            split_ifs with hw hu hu'
            · set y := Classical.choose (hpreW w.val hw)
              have hy : cs₂.ιW y = w.val := (Classical.choose_spec (hpreW w.val hw)).1
              have hyf : y ∉ Set.range cs₁.ιW := fun ⟨b, hb⟩ ↦ w.prop ⟨b, by simpa [ιW, hb] using hy⟩
              have hch : Classical.choose (hpreU (cs₂.ιU (cs₁.M_rest.symm ⟨y, hyf⟩).val) hu) = (cs₁.M_rest.symm ⟨y, hyf⟩).val :=
                cs₂.ιU.injective (Classical.choose_spec (hpreU _ hu)).1
              exact (congrArg cs₂.ιW (congrArg Subtype.val ((congrArg cs₁.M_rest (Subtype.ext hch)).trans (cs₁.M_rest.apply_symm_apply ⟨y, hyf⟩)))).trans hy
            · exact (hu ⟨_, rfl⟩).elim
            · exfalso; exact (cs₂.M_rest.symm ⟨w.val, hw⟩).prop hu'
            · convert congrArg Subtype.val (cs₂.M_rest.apply_symm_apply ⟨w.val, hw⟩) }
      M_rest_adj := fun u ↦ by
        dsimp only [Equiv.coe_fn_mk]
        split_ifs with hu
        · set x := Classical.choose (hpreU u.val hu)
          have hx : cs₂.ιU x = u.val := (Classical.choose_spec (hpreU u.val hu)).1
          have hxf : x ∉ Set.range cs₁.ιU := fun ⟨a, ha⟩ ↦ u.prop ⟨a, by simpa [ιU, ha] using hx⟩
          simpa [hx] using cs₂.map_adj _ _ (cs₁.M_rest_adj ⟨x, hxf⟩)
        · exact cs₂.M_rest_adj ⟨u.val, hu⟩ }

/-- ConformalSubgraph from BipGraph.Iso. -/
def conformalSubgraph_of_iso {U₁ W₁ U₂ W₂ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H : BipGraph U₁ W₁} {G : BipGraph U₂ W₂} (e : BipGraph.Iso H G) :
    ConformalSubgraph H G where
  ιU := e.eU.toEmbedding
  ιW := e.eW.toEmbedding
  map_adj u w h := (e.map_adj u w).mpr h
  M_rest :=
    { toFun := fun u ↦ (u.prop ⟨e.eU.symm u.val, by simp⟩).elim
      invFun := fun w ↦ (w.prop ⟨e.eW.symm w.val, by simp⟩).elim
      left_inv := fun u ↦ (u.prop ⟨e.eU.symm u.val, by simp⟩).elim
      right_inv := fun w ↦ (w.prop ⟨e.eW.symm w.val, by simp⟩).elim }
  M_rest_adj u := (u.prop ⟨e.eU.symm u.val, by simp⟩).elim

/-- Maximum degree ≤ 3 is preserved under isomorphism. -/
theorem hasMaxDegLeThree_of_iso {U₁ W₁ U₂ W₂ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H : BipGraph U₁ W₁} {K : BipGraph U₂ W₂} (e : BipGraph.Iso H K)
    (hH : HasMaxDegLeThree H) : HasMaxDegLeThree K := by
  letI := H.decAdj; letI := K.decAdj
  refine ⟨fun u ↦ ?_, fun w ↦ ?_⟩
  · have hle : (Finset.univ.filter (fun w : W₂ ↦ K.adj u w)).card ≤
        (Finset.univ.filter (fun w : W₁ ↦ H.adj (e.eU.symm u) w)).card := by
      refine Finset.card_le_card_of_injOn e.eW.symm (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ e.eW.symm.injective h)
      have hw' := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e.map_adj _ _).mp (by simpa using hw')⟩)
    exact hle.trans (hH.1 (e.eU.symm u))
  · have hle : (Finset.univ.filter (fun u : U₂ ↦ K.adj u w)).card ≤
        (Finset.univ.filter (fun u : U₁ ↦ H.adj u (e.eW.symm w))).card := by
      refine Finset.card_le_card_of_injOn e.eU.symm (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ e.eU.symm.injective h)
      have hu' := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e.map_adj _ _).mp (by simpa using hu')⟩)
    exact hle.trans (hH.2 (e.eW.symm w))

/-- Maximum degree ≤ 3 is preserved under edgeBisubdivide. -/
private lemma hasMaxDegLeThree_edgeBisubdivide_U {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (G : BipGraph U W) (a : U) (b : W) (hab : G.adj a b)
    (hdeg : letI := G.decAdj; ∀ x : U, (Finset.univ.filter (fun y : W ↦ G.adj x y)).card ≤ 3) :
    letI := (edgeBisubdivide G a b).decAdj
    ∀ u : Option U, (Finset.univ.filter (fun w : Option W ↦ (edgeBisubdivide G a b).adj u w)).card ≤ 3 := by
  letI := G.decAdj
  intro u
  cases u with
  | none =>
    have hsub : Finset.univ.filter (fun w : Option W ↦ (edgeBisubdivide G a b).adj none w) ⊆ {none, some b} := by
      intro w hw
      cases w with
      | none => simp
      | some y =>
        have hy : y = b := (Finset.mem_filter.mp hw).2
        simp [hy]
    exact (Finset.card_le_card hsub).trans (by exact (Finset.card_le_two).trans (by omega))
  | some x =>
    by_cases hx : x = a
    · subst hx
      have hle : (Finset.univ.filter (fun w : Option W ↦ (edgeBisubdivide G x b).adj (some x) w)).card ≤
          (Finset.univ.filter (fun y : W ↦ G.adj x y)).card := by
        refine Finset.card_le_card_of_injOn (fun w : Option W ↦ w.getD b) (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ h ↦ ?_)
        · cases w with
          | none => exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)
          | some y =>
            have hy := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.1⟩)
        · cases w₁ with
          | none =>
            cases w₂ with
            | none => rfl
            | some y₂ =>
              have hy₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hw₂)).2
              exact (hy₂.2 ⟨rfl, h.symm⟩).elim
          | some y₁ =>
            cases w₂ with
            | none =>
              have hy₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hw₁)).2
              exact (hy₁.2 ⟨rfl, h⟩).elim
            | some y₂ => exact congrArg some h
      exact hle.trans (hdeg x)
    · have hle : (Finset.univ.filter (fun w : Option W ↦ (edgeBisubdivide G a b).adj (some x) w)).card ≤
          (Finset.univ.filter (fun y : W ↦ G.adj x y)).card := by
        refine Finset.card_le_card_of_injOn (fun w : Option W ↦ w.getD b) (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ h ↦ ?_)
        · cases w with
          | none => exact (hx (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2).elim
          | some y =>
            have hy := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.1⟩)
        · cases w₁ with
          | none => exact (hx (Finset.mem_filter.mp (Finset.mem_coe.mp hw₁)).2).elim
          | some y₁ =>
            cases w₂ with
            | none => exact (hx (Finset.mem_filter.mp (Finset.mem_coe.mp hw₂)).2).elim
            | some y₂ => exact congrArg some h
      exact hle.trans (hdeg x)
theorem hasMaxDegLeThree_edgeBisubdivide {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {H : BipGraph U W} {u₀ : U} {w₀ : W}
    (hadj : H.adj u₀ w₀) (hH : HasMaxDegLeThree H) :
    HasMaxDegLeThree (edgeBisubdivide H u₀ w₀) := by
  letI := H.decAdj
  refine ⟨hasMaxDegLeThree_edgeBisubdivide_U H u₀ w₀ hadj hH.1, fun w ↦ ?_⟩
  have hW : (Finset.univ.filter (fun u : Option U ↦ (edgeBisubdivide H u₀ w₀).adj u w)).card =
      (Finset.univ.filter (fun u : Option U ↦ (edgeBisubdivide H.dual w₀ u₀).adj w u)).card := by
    congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ((edgeBisubdivide_dual_iso H u₀ w₀).map_adj w u).symm
  rw [hW]
  exact hasMaxDegLeThree_edgeBisubdivide_U H.dual w₀ u₀ hadj hH.2 w


/-- Maximum degree ≤ 3 is preserved under any bisubdivision. -/
theorem hasMaxDegLeThree_of_isBisubdivision {U₁ W₁ U₂ W₂ : Type}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H : BipGraph U₁ W₁} {K : BipGraph U₂ W₂}
    (hb : IsBisubdivision H K) (hH : HasMaxDegLeThree H) : HasMaxDegLeThree K := by
  induction hb with
  | iso e => exact hasMaxDegLeThree_of_iso e hH
  | bisubdivide _ _ _ hadj => exact hasMaxDegLeThree_edgeBisubdivide hadj hH
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hH)

/-- Lifting a conformal subgraph K ⊆_conf G₁ across an edgeBisubdivide G₁ u₀ w₀. -/
theorem lift_conformal_edgeBisubdivide {U_K W_K U₁ W₁ : Type}
    [Fintype U_K] [Fintype W_K] [DecidableEq U_K] [DecidableEq W_K]
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    {K : BipGraph U_K W_K} {G₁ : BipGraph U₁ W₁} {u₀ : U₁} {w₀ : W₁}
    (cs : ConformalSubgraph K G₁) :
    Nonempty (ConformalSubgraph K (edgeBisubdivide G₁ u₀ w₀)) ∨
    ∃ (x : U_K) (y : W_K), K.adj x y ∧
      Nonempty (ConformalSubgraph (edgeBisubdivide K x y) (edgeBisubdivide G₁ u₀ w₀)) := by
  classical
  by_cases hhit : ∃ (x : U_K) (y : W_K), cs.ιU x = u₀ ∧ cs.ιW y = w₀ ∧ K.adj x y
  · rcases hhit with ⟨x₀, y₀, hx₀, hy₀, hKxy⟩
    right
    refine ⟨x₀, y₀, hKxy, ⟨?_⟩⟩
    let ιU : Option U_K ↪ Option U₁ :=
      ⟨Option.map cs.ιU, fun a b h ↦ by
        cases a <;> cases b <;> simp_all [cs.ιU.injective.eq_iff]⟩
    let ιW : Option W_K ↪ Option W₁ :=
      ⟨Option.map cs.ιW, fun a b h ↦ by
        cases a <;> cases b <;> simp_all [cs.ιW.injective.eq_iff]⟩
    have hnotU : ∀ u : Option U₁, u ∉ Set.range ιU → ∃ a : U₁, u = some a ∧ a ∉ Set.range cs.ιU := by
      intro u hu
      cases u with
      | none => exact (hu ⟨none, rfl⟩).elim
      | some a => exact ⟨a, rfl, fun ⟨x, hx⟩ ↦ hu ⟨some x, by change Option.map cs.ιU (some x) = some a; simp [hx]⟩⟩
    have hnotW : ∀ w : Option W₁, w ∉ Set.range ιW → ∃ b : W₁, w = some b ∧ b ∉ Set.range cs.ιW := by
      intro w hw
      cases w with
      | none => exact (hw ⟨none, rfl⟩).elim
      | some b => exact ⟨b, rfl, fun ⟨y, hy⟩ ↦ hw ⟨some y, by change Option.map cs.ιW (some y) = some b; simp [hy]⟩⟩
    refine
      { ιU := ιU
        ιW := ιW
        map_adj := fun u w h ↦ by
          cases u with
          | none =>
            cases w with
            | none => trivial
            | some y =>
              change cs.ιW y = w₀
              have hy : y = y₀ := h
              simp [hy, hy₀]
          | some x =>
            cases w with
            | none =>
              change cs.ιU x = u₀
              have hx : x = x₀ := h
              simp [hx, hx₀]
            | some y =>
              refine ⟨cs.map_adj x y h.1, fun ⟨h1, h2⟩ ↦ h.2 ⟨?_, ?_⟩⟩
              · exact cs.ιU.injective (h1.trans hx₀.symm)
              · exact cs.ιW.injective (h2.trans hy₀.symm)
        M_rest :=
          { toFun := fun u ↦
              let a := Classical.choose (hnotU u.val u.prop)
              have ha := Classical.choose_spec (hnotU u.val u.prop)
              ⟨some (cs.M_rest ⟨a, ha.2⟩).val, fun ⟨y, hy⟩ ↦ by
                cases y with
                | none => cases hy
                | some y => exact (cs.M_rest ⟨a, ha.2⟩).prop ⟨y, Option.some.inj hy⟩⟩
            invFun := fun w ↦
              let b := Classical.choose (hnotW w.val w.prop)
              have hb := Classical.choose_spec (hnotW w.val w.prop)
              ⟨some (cs.M_rest.symm ⟨b, hb.2⟩).val, fun ⟨x, hx⟩ ↦ by
                cases x with
                | none => cases hx
                | some x => exact (cs.M_rest.symm ⟨b, hb.2⟩).prop ⟨x, Option.some.inj hx⟩⟩
            left_inv := fun u ↦ by
              apply Subtype.ext; dsimp only
              set a := Classical.choose (hnotU u.val u.prop)
              have ha := Classical.choose_spec (hnotU u.val u.prop)
              have hw_out : some (cs.M_rest ⟨a, ha.2⟩).val ∉ Set.range ιW := fun ⟨y, hy⟩ ↦ by
                cases y with | none => cases hy | some y => exact (cs.M_rest ⟨a, ha.2⟩).prop ⟨y, Option.some.inj hy⟩
              have hch : Classical.choose (hnotW (some (cs.M_rest ⟨a, ha.2⟩).val) hw_out) = (cs.M_rest ⟨a, ha.2⟩).val :=
                Option.some.inj (Classical.choose_spec (hnotW (some (cs.M_rest ⟨a, ha.2⟩).val) hw_out)).1.symm
              exact (congrArg some (congrArg Subtype.val ((congrArg cs.M_rest.symm (Subtype.ext hch)).trans (cs.M_rest.symm_apply_apply ⟨a, ha.2⟩)))).trans ha.1.symm
            right_inv := fun w ↦ by
              apply Subtype.ext; dsimp only
              set b := Classical.choose (hnotW w.val w.prop)
              have hb := Classical.choose_spec (hnotW w.val w.prop)
              have hu_out : some (cs.M_rest.symm ⟨b, hb.2⟩).val ∉ Set.range ιU := fun ⟨x, hx⟩ ↦ by
                cases x with | none => cases hx | some x => exact (cs.M_rest.symm ⟨b, hb.2⟩).prop ⟨x, Option.some.inj hx⟩
              have hch : Classical.choose (hnotU (some (cs.M_rest.symm ⟨b, hb.2⟩).val) hu_out) = (cs.M_rest.symm ⟨b, hb.2⟩).val :=
                Option.some.inj (Classical.choose_spec (hnotU (some (cs.M_rest.symm ⟨b, hb.2⟩).val) hu_out)).1.symm
              exact (congrArg some (congrArg Subtype.val ((congrArg cs.M_rest (Subtype.ext hch)).trans (cs.M_rest.apply_symm_apply ⟨b, hb.2⟩)))).trans hb.1.symm }
        M_rest_adj := fun u ↦ by
          dsimp only
          set a := Classical.choose (hnotU u.val u.prop)
          have ha := Classical.choose_spec (hnotU u.val u.prop)
          rw [ha.1]
          refine ⟨cs.M_rest_adj ⟨a, ha.2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
          exact ha.2 ⟨x₀, hx₀.trans h1.symm⟩ }
  · left
    -- Edge (u₀, w₀) is NOT used by K; map K into some-vertices and match none ↔ none
    let ιU : U_K ↪ Option U₁ := cs.ιU.trans ⟨some, Option.some_injective _⟩
    let ιW : W_K ↪ Option W₁ := cs.ιW.trans ⟨some, Option.some_injective _⟩
    -- Wait: what if M_rest uses (u₀, w₀)? If so, match u₀ ↔ none and none ↔ w₀!
    have hnotU : ∀ a : U₁, some a ∉ Set.range ιU ↔ a ∉ Set.range cs.ιU := by
      intro a; constructor
      · rintro h ⟨x, hx⟩; exact h ⟨x, by simp [ιU, hx]⟩
      · rintro h ⟨x, hx⟩; exact h ⟨x, Option.some.inj hx⟩
    have hnotW : ∀ b : W₁, some b ∉ Set.range ιW ↔ b ∉ Set.range cs.ιW := by
      intro b; constructor
      · rintro h ⟨y, hy⟩; exact h ⟨y, by simp [ιW, hy]⟩
      · rintro h ⟨y, hy⟩; exact h ⟨y, Option.some.inj hy⟩
    -- Check if u₀ ∉ range cs.ιU and M_rest u₀ = w₀
    by_cases hu0 : ∃ h : u₀ ∉ Set.range cs.ιU, (cs.M_rest ⟨u₀, h⟩).val = w₀
    · rcases hu0 with ⟨hu0_out, hM_u0⟩
      have hw0_out : w₀ ∉ Set.range cs.ιW := hM_u0 ▸ (cs.M_rest ⟨u₀, hu0_out⟩).prop
      refine ⟨{
        ιU := ιU
        ιW := ιW
        map_adj := fun x y h ↦ ⟨cs.map_adj x y h, fun ⟨h1, h2⟩ ↦ hhit ⟨x, y, h1, h2, h⟩⟩
        M_rest :=
          { toFun := fun u ↦
              match u with
              | ⟨none, _⟩ => ⟨some w₀, (hnotW w₀).mpr hw0_out⟩
              | ⟨some a, hu⟩ =>
                if ha0 : a = u₀ then ⟨none, fun ⟨y, hy⟩ ↦ by simp [ιW] at hy⟩
                else ⟨some (cs.M_rest ⟨a, (hnotU a).mp hu⟩).val,
                  (hnotW _).mpr (cs.M_rest ⟨a, (hnotU a).mp hu⟩).prop⟩
            invFun := fun w ↦
              match w with
              | ⟨none, _⟩ => ⟨some u₀, (hnotU u₀).mpr hu0_out⟩
              | ⟨some b, hw⟩ =>
                if hb0 : b = w₀ then ⟨none, fun ⟨x, hx⟩ ↦ by simp [ιU] at hx⟩
                else ⟨some (cs.M_rest.symm ⟨b, (hnotW b).mp hw⟩).val,
                  (hnotU _).mpr (cs.M_rest.symm ⟨b, (hnotW b).mp hw⟩).prop⟩
            left_inv := fun u ↦ by
              apply Subtype.ext
              rcases u with ⟨u, hu⟩
              cases u with
              | none => simp
              | some a =>
                dsimp only
                by_cases ha0 : a = u₀
                · subst ha0; simp
                · have hb0 : (cs.M_rest ⟨a, (hnotU a).mp hu⟩).val ≠ w₀ := fun h ↦
                    ha0 (congrArg Subtype.val (cs.M_rest.injective (Subtype.ext (h.trans hM_u0.symm))))
                  simp only [dif_neg ha0, dif_neg hb0]
                  exact congrArg some (congrArg Subtype.val (cs.M_rest.symm_apply_apply ⟨a, (hnotU a).mp hu⟩))
            right_inv := fun w ↦ by
              apply Subtype.ext
              rcases w with ⟨w, hw⟩
              cases w with
              | none => simp
              | some b =>
                dsimp only
                by_cases hb0 : b = w₀
                · subst hb0; simp
                · have ha0 : (cs.M_rest.symm ⟨b, (hnotW b).mp hw⟩).val ≠ u₀ := fun h ↦ by
                    have h1 : cs.M_rest.symm ⟨b, (hnotW b).mp hw⟩ = ⟨u₀, hu0_out⟩ := Subtype.ext h
                    have h2 := congrArg (fun z ↦ (cs.M_rest z).val) h1
                    simp [hM_u0] at h2; exact hb0 h2
                  simp only [dif_neg hb0, dif_neg ha0]
                  exact congrArg some (congrArg Subtype.val (cs.M_rest.apply_symm_apply ⟨b, (hnotW b).mp hw⟩)) }
        M_rest_adj := fun u ↦ by
          rcases u with ⟨u, hu⟩
          cases u with
          | none => change w₀ = w₀; rfl
          | some a =>
            dsimp only [Equiv.coe_fn_mk]
            split_ifs with ha0
            · exact ha0
            · refine ⟨cs.M_rest_adj ⟨a, (hnotU a).mp hu⟩, fun ⟨h1, _⟩ ↦ ha0 h1⟩ }⟩
    · push Not at hu0
      refine ⟨{
        ιU := ιU
        ιW := ιW
        map_adj := fun x y h ↦ ⟨cs.map_adj x y h, fun ⟨h1, h2⟩ ↦ hhit ⟨x, y, h1, h2, h⟩⟩
        M_rest :=
          { toFun := fun u ↦
              match hu_eq : u.val with
              | none => ⟨none, fun ⟨y, hy⟩ ↦ by simp [ιW] at hy⟩
              | some a => ⟨some (cs.M_rest ⟨a, (hnotU a).mp (hu_eq ▸ u.prop)⟩).val,
                  (hnotW _).mpr (cs.M_rest ⟨a, (hnotU a).mp (hu_eq ▸ u.prop)⟩).prop⟩
            invFun := fun w ↦
              match hw_eq : w.val with
              | none => ⟨none, fun ⟨x, hx⟩ ↦ by simp [ιU] at hx⟩
              | some b => ⟨some (cs.M_rest.symm ⟨b, (hnotW b).mp (hw_eq ▸ w.prop)⟩).val,
                  (hnotU _).mpr (cs.M_rest.symm ⟨b, (hnotW b).mp (hw_eq ▸ w.prop)⟩).prop⟩
            left_inv := fun u ↦ by
              apply Subtype.ext; rcases u with ⟨u, hu⟩; cases u <;> simp
            right_inv := fun w ↦ by
              apply Subtype.ext; rcases w with ⟨w, hw⟩; cases w <;> simp }
        M_rest_adj := fun u ↦ by
          rcases u with ⟨u, hu⟩
          cases u with
          | none => trivial
          | some a =>
            dsimp only [Equiv.coe_fn_mk]
            refine ⟨cs.M_rest_adj ⟨a, (hnotU a).mp hu⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
            subst h1
            exact hu0 ((hnotU a).mp hu) h2 }⟩



/-- Splitting a U-vertex x₀ into two U-vertices (some x₀ keeping neighbors outside {y₁, y₂},
    and none taking {y₁, y₂}), joined by a new degree-2 W-vertex none. -/
noncomputable def splitU {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (K : BipGraph U W) (x₀ : U) (y₁ y₂ : W) : BipGraph (Option U) (Option W) where
  adj a b := match a, b with
    | none, none => True
    | some u, none => u = x₀
    | none, some w => K.adj x₀ w ∧ (w = y₁ ∨ w = y₂)
    | some u, some w => K.adj u w ∧ ¬(u = x₀ ∧ (w = y₁ ∨ w = y₂))
  decAdj := fun _ _ ↦ Classical.dec _

/-- Dual: splitting a W-vertex y₀ into two W-vertices (some y₀ keeping neighbors outside {x₁, x₂},
    and none taking {x₁, x₂}), joined by a new degree-2 U-vertex none. -/
noncomputable def splitW {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (K : BipGraph U W) (y₀ : W) (x₁ x₂ : U) : BipGraph (Option U) (Option W) where
  adj a b := match a, b with
    | none, none => True
    | none, some w => w = y₀
    | some u, none => K.adj u y₀ ∧ (u = x₁ ∨ u = x₂)
    | some u, some w => K.adj u w ∧ ¬(w = y₀ ∧ (u = x₁ ∨ u = x₂))
  decAdj := fun _ _ ↦ Classical.dec _

/-- Lifting a conformal subgraph K ⊆_conf bicontractW G w₀ u₁ u₂ across bicontractW when
every U-vertex of K has degree ≤ 4. If a U-vertex x₀ of degree 4 splits 2+2, returns splitU K x₀ y₁ y₂. -/
theorem lift_conformal_bicontractW_deg4 {U_K W_K U W : Type}
    [Fintype U_K] [Fintype W_K] [DecidableEq U_K] [DecidableEq W_K]
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {K : BipGraph U_K W_K} {G : BipGraph U W} {w₀ : W} {u₁ u₂ : U}
    (hdegU : ∀ u : U_K, (Finset.univ.filter (fun w ↦ K.adj u w)).card ≤ 4)
    (hdegG : HasDegTwoW G w₀ u₁ u₂)
    (cs : ConformalSubgraph K (bicontractW G w₀ u₁ u₂)) :
    Nonempty (ConformalSubgraph K G) ∨
    (∃ (x : U_K) (y : W_K), K.adj x y ∧
      Nonempty (ConformalSubgraph (edgeBisubdivide K x y) G)) ∨
    (∃ (x₀ : U_K) (y₁ y₂ : W_K),
      (Finset.univ.filter (fun w ↦ K.adj x₀ w)).card = 4 ∧
      y₁ ≠ y₂ ∧ K.adj x₀ y₁ ∧ K.adj x₀ y₂ ∧
      Nonempty (ConformalSubgraph (splitU K x₀ y₁ y₂) G)) := by
  classical
  letI := K.decAdj; letI := G.decAdj
  have hne : u₁ ≠ u₂ := hdegG.1
  have hadj1 : G.adj u₁ w₀ := (hdegG.2 u₁).mpr (Or.inl rfl)
  have hadj2 : G.adj u₂ w₀ := (hdegG.2 u₂).mpr (Or.inr rfl)
  let u1s : {u : U // u ≠ u₂} := ⟨u₁, hne⟩
  by_cases hhit : u1s ∈ Set.range cs.ιU
  · rcases hhit with ⟨x₀, hx₀⟩
    let N : Finset W_K := Finset.univ.filter (fun y : W_K ↦ K.adj x₀ y)
    let N₁ : Finset W_K := N.filter (fun y : W_K ↦ G.adj u₁ (cs.ιW y).val)
    let N₂ : Finset W_K := N.filter (fun y : W_K ↦ ¬ G.adj u₁ (cs.ιW y).val)
    have hN_card : N.card ≤ 4 := hdegU x₀
    have hN2_adj : ∀ y ∈ N₂, G.adj u₂ (cs.ιW y).val := by
      intro y hy
      have hyN : y ∈ N := (Finset.mem_filter.mp hy).1
      have hnot1 : ¬ G.adj u₁ (cs.ιW y).val := (Finset.mem_filter.mp hy).2
      have hKxy : K.adj x₀ y := (Finset.mem_filter.mp hyN).2
      have hbic := cs.map_adj x₀ y hKxy
      rw [hx₀] at hbic
      have hor : G.adj u₁ (cs.ιW y).val ∨ G.adj u₂ (cs.ιW y).val := by
        simpa [bicontractW, u1s] using hbic
      exact hor.resolve_left hnot1
    have hpart : N₁.card + N₂.card = N.card :=
      Finset.card_filter_add_card_filter_not (s := N) (p := fun y ↦ G.adj u₁ (cs.ιW y).val)
    -- Helper to lift when all edges of x₀ go to a single endpoint u_a (and u_b matches w₀)
    have lift_direct : ∀ (ua ub : U) (hneq : ua ≠ ub),
        (ua = u₁ ∧ ub = u₂ ∨ ua = u₂ ∧ ub = u₁) →
        G.adj ub w₀ →
        (∀ y : W_K, K.adj x₀ y → G.adj ua (cs.ιW y).val) →
        Nonempty (ConformalSubgraph K G) := by
      intro ua ub hneq hpair hub_w0 hua_all
      have hub_not_range : ∀ x : U_K, (cs.ιU x).val ≠ ub ∨ x = x₀ := by
        intro x
        by_cases hx : x = x₀
        · exact Or.inr hx
        · left
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (cs.ιU x).prop
          · intro heq
            have : cs.ιU x = cs.ιU x₀ := Subtype.ext (heq.trans (congrArg Subtype.val hx₀).symm)
            exact hx (cs.ιU.injective this)
      let ιU : U_K ↪ U :=
        ⟨fun x ↦ if x = x₀ then ua else (cs.ιU x).val, fun a b h ↦ by
          dsimp only at h
          split_ifs at h with ha hb hb
          · exact ha.trans hb.symm
          · exfalso
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have : cs.ιU b = cs.ιU x₀ := Subtype.ext (h.symm.trans (congrArg Subtype.val hx₀).symm)
              exact hb (cs.ιU.injective this)
            · exact (cs.ιU b).prop h.symm
          · exfalso
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have : cs.ιU a = cs.ιU x₀ := Subtype.ext (h.trans (congrArg Subtype.val hx₀).symm)
              exact ha (cs.ιU.injective this)
            · exact (cs.ιU a).prop h
          · exact cs.ιU.injective (Subtype.ext h)⟩
      let ιW : W_K ↪ W := cs.ιW.trans ⟨Subtype.val, Subtype.val_injective⟩
      have hub_out : ub ∉ Set.range ιU := by
        rintro ⟨x, hx⟩
        change (if x = x₀ then ua else (cs.ιU x).val) = ub at hx
        split_ifs at hx with hxx
        · exact hneq hx
        · exact (hub_not_range x).elim (fun h ↦ h hx) hxx
      have hw0_out : w₀ ∉ Set.range ιW := by
        rintro ⟨y, hy⟩; exact (cs.ιW y).prop hy
      have hconvU : ∀ (u : U), u ∉ Set.range ιU → u ≠ ub → ∃ h : u ≠ u₂, (⟨u, h⟩ : {x : U // x ≠ u₂}) ∉ Set.range cs.ιU := by
        intro u hu hne_ub
        have hu2 : u ≠ u₂ := by
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hne_ub
          · intro h; exact hu ⟨x₀, by simp [ιU, h]⟩
        refine ⟨hu2, fun ⟨x, hx⟩ ↦ ?_⟩
        by_cases hxx : x = x₀
        · subst x
          have hu1 : u = u₁ := (congrArg Subtype.val (hx.symm.trans hx₀))
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hu ⟨x₀, by simp [ιU, hu1]⟩
          · exact hne_ub hu1
        · exact hu ⟨x, by change (if x = x₀ then ua else (cs.ιU x).val) = u; simp [hxx, congrArg Subtype.val hx]⟩
      have hconvW : ∀ (w : W), w ∉ Set.range ιW → ∀ (h : w ≠ w₀), (⟨w, h⟩ : {y : W // y ≠ w₀}) ∉ Set.range cs.ιW := by
        intro w hw hne_w0 ⟨y, hy⟩
        exact hw ⟨y, congrArg Subtype.val hy⟩
      have hmapU : ∀ (u : {x : U // x ≠ u₂}), u ∉ Set.range cs.ιU → u.val ∉ Set.range ιU ∧ u.val ≠ ub := by
        intro u hu
        have hne_u1 : u.val ≠ u₁ := fun h ↦ hu ⟨x₀, Subtype.ext ((congrArg Subtype.val hx₀).trans h.symm)⟩
        constructor
        · rintro ⟨x, hx⟩
          change (if x = x₀ then ua else (cs.ιU x).val) = u.val at hx
          split_ifs at hx with hxx
          · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hne_u1 hx.symm
            · exact u.prop hx.symm
          · exact hu ⟨x, Subtype.ext hx⟩
        · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact u.prop
          · exact hne_u1
      have hmapW : ∀ (w : {y : W // y ≠ w₀}), w ∉ Set.range cs.ιW → w.val ∉ Set.range ιW ∧ w.val ≠ w₀ := by
        intro w hw
        exact ⟨fun ⟨y, hy⟩ ↦ hw ⟨y, Subtype.ext hy⟩, w.prop⟩
      refine ⟨{
        ιU := ιU
        ιW := ιW
        map_adj := fun x y h ↦ by
          change G.adj (if x = x₀ then ua else (cs.ιU x).val) (cs.ιW y).val
          split_ifs with hxx
          · subst hxx; exact hua_all y h
          · have hne_u1 : (cs.ιU x).val ≠ u₁ := fun heq ↦
              hxx (cs.ιU.injective (Subtype.ext (heq.trans (congrArg Subtype.val hx₀).symm)))
            have hbic := cs.map_adj x y h
            simpa [bicontractW, hne_u1] using hbic
        M_rest :=
          { toFun := fun u ↦
              if h : u.val = ub then ⟨w₀, hw0_out⟩
              else
                let hc := hconvU u.val u.prop h
                let w := cs.M_rest ⟨⟨u.val, hc.1⟩, hc.2⟩
                ⟨w.val.val, (hmapW w.val w.prop).1⟩
            invFun := fun w ↦
              if h : w.val = w₀ then ⟨ub, hub_out⟩
              else
                let u := cs.M_rest.symm ⟨⟨w.val, h⟩, hconvW w.val w.prop h⟩
                ⟨u.val.val, (hmapU u.val u.prop).1⟩
            left_inv := fun u ↦ by
              apply Subtype.ext; dsimp only
              by_cases h : u.val = ub
              · simp [h]
              · set hc := hconvU u.val u.prop h
                set w := cs.M_rest ⟨⟨u.val, hc.1⟩, hc.2⟩
                have hw : w.val.val ≠ w₀ := w.val.prop
                simp only [h, ↓reduceDIte]; simp only [show (cs.M_rest ⟨⟨u.val, hc.1⟩, hc.2⟩).val.val ≠ w₀ from hw, ↓reduceDIte]
                exact congrArg (fun z ↦ z.val.val) ((congrArg cs.M_rest.symm (Subtype.ext (Subtype.ext rfl))).trans (cs.M_rest.symm_apply_apply ⟨⟨u.val, hc.1⟩, hc.2⟩))
            right_inv := fun w ↦ by
              apply Subtype.ext; dsimp only
              by_cases h : w.val = w₀
              · simp [h]
              · set z := cs.M_rest.symm ⟨⟨w.val, h⟩, hconvW w.val w.prop h⟩
                have hu : z.val.val ≠ ub := (hmapU z.val z.prop).2
                simp only [h, ↓reduceDIte]; simp only [show (cs.M_rest.symm ⟨⟨w.val, h⟩, hconvW w.val w.prop h⟩).val.val ≠ ub from hu, ↓reduceDIte]
                exact congrArg (fun z ↦ z.val.val) ((congrArg cs.M_rest (Subtype.ext (Subtype.ext rfl))).trans (cs.M_rest.apply_symm_apply ⟨⟨w.val, h⟩, hconvW w.val w.prop h⟩)) }
        M_rest_adj := fun u ↦ by
          dsimp only [Equiv.coe_fn_mk]
          split_ifs with h
          · exact h.symm ▸ hub_w0
          · set hc := hconvU u.val u.prop h
            have hne_u1 : u.val ≠ u₁ := fun heq ↦
              hc.2 ⟨x₀, Subtype.ext ((congrArg Subtype.val hx₀).trans heq.symm)⟩
            have hbic := cs.M_rest_adj ⟨⟨u.val, hc.1⟩, hc.2⟩
            simpa [bicontractW, hne_u1] using hbic }⟩
    -- Helper to lift to edgeBisubdivide K x₀ y₀ when y₀ goes to ub and all other neighbors of x₀ go to ua
    have lift_bisub : ∀ (ua ub : U) (hneq : ua ≠ ub) (y₀ : W_K),
        (ua = u₁ ∧ ub = u₂ ∨ ua = u₂ ∧ ub = u₁) →
        K.adj x₀ y₀ → G.adj ua w₀ → G.adj ub w₀ →
        G.adj ub (cs.ιW y₀).val →
        (∀ y : W_K, K.adj x₀ y → y ≠ y₀ → G.adj ua (cs.ιW y).val) →
        Nonempty (ConformalSubgraph (edgeBisubdivide K x₀ y₀) G) := by
      intro ua ub hneq y₀ hpair hKxy hua_w0 hub_w0 hub_y0 hua_rest
      have hnot_ua_ub : ∀ x : U_K, x ≠ x₀ → (cs.ιU x).val ≠ ua ∧ (cs.ιU x).val ≠ ub := by
        intro x hxx
        have hne_u1 : (cs.ιU x).val ≠ u₁ := fun heq ↦
          hxx (cs.ιU.injective (Subtype.ext (heq.trans (congrArg Subtype.val hx₀).symm)))
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hne_u1, (cs.ιU x).prop⟩
        · exact ⟨(cs.ιU x).prop, hne_u1⟩
      let ιU : Option U_K ↪ U :=
        ⟨fun x ↦ match x with | none => ub | some a => if a = x₀ then ua else (cs.ιU a).val,
         fun a b h ↦ by
          cases a with
          | none =>
            cases b with
            | none => rfl
            | some b =>
              dsimp only at h; split_ifs at h with hb
              · exact (hneq h.symm).elim
              · exact ((hnot_ua_ub b hb).2 h.symm).elim
          | some a =>
            cases b with
            | none =>
              dsimp only at h; split_ifs at h with ha
              · exact (hneq h).elim
              · exact ((hnot_ua_ub a ha).2 h).elim
            | some b =>
              dsimp only at h; split_ifs at h with ha hb hb
              · exact congrArg some (ha.trans hb.symm)
              · exact ((hnot_ua_ub b hb).1 h.symm).elim
              · exact ((hnot_ua_ub a ha).1 h).elim
              · exact congrArg some (cs.ιU.injective (Subtype.ext h))⟩
      let ιW : Option W_K ↪ W :=
        ⟨fun y ↦ match y with | none => w₀ | some b => (cs.ιW b).val,
         fun a b h ↦ by
          cases a <;> cases b <;> dsimp only at h
          · rfl
          · exact ((cs.ιW _).prop h.symm).elim
          · exact ((cs.ιW _).prop h).elim
          · exact congrArg some (cs.ιW.injective (Subtype.ext h))⟩
      have hconvU : ∀ (u : U), u ∉ Set.range ιU → ∃ h : u ≠ u₂, (⟨u, h⟩ : {x : U // x ≠ u₂}) ∉ Set.range cs.ιU := by
        intro u hu
        have hne_ua : u ≠ ua := fun h ↦ hu ⟨some x₀, by simp [ιU, h]⟩
        have hne_ub : u ≠ ub := fun h ↦ hu ⟨none, by simp [ιU, h]⟩
        have hu2 : u ≠ u₂ := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hu1 : u ≠ u₁ := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        refine ⟨hu2, fun ⟨x, hx⟩ ↦ ?_⟩
        by_cases hxx : x = x₀
        · subst hxx; exact hu1 (congrArg Subtype.val (hx.symm.trans hx₀))
        · exact hu ⟨some x, by simp [ιU, hxx, congrArg Subtype.val hx]⟩
      have hconvW : ∀ (w : W), w ∉ Set.range ιW → ∃ h : w ≠ w₀, (⟨w, h⟩ : {y : W // y ≠ w₀}) ∉ Set.range cs.ιW := by
        intro w hw
        have hw0 : w ≠ w₀ := fun h ↦ hw ⟨none, h.symm⟩
        exact ⟨hw0, fun ⟨y, hy⟩ ↦ hw ⟨some y, congrArg Subtype.val hy⟩⟩
      have hmapU : ∀ (u : {x : U // x ≠ u₂}), u ∉ Set.range cs.ιU → u.val ∉ Set.range ιU := by
        intro u hu ⟨x, hx⟩
        have hne_u1 : u.val ≠ u₁ := fun h ↦ hu ⟨x₀, Subtype.ext ((congrArg Subtype.val hx₀).trans h.symm)⟩
        cases x with
        | none => rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact u.prop hx.symm; exact hne_u1 hx.symm
        | some a =>
          change (if a = x₀ then ua else (cs.ιU a).val) = u.val at hx
          split_ifs at hx with ha
          · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hne_u1 hx.symm; exact u.prop hx.symm
          · exact hu ⟨a, Subtype.ext hx⟩
      have hmapW : ∀ (w : {y : W // y ≠ w₀}), w ∉ Set.range cs.ιW → w.val ∉ Set.range ιW := by
        intro w hw ⟨y, hy⟩
        cases y with
        | none => exact w.prop hy.symm
        | some b => exact hw ⟨b, Subtype.ext hy⟩
      refine ⟨{
        ιU := ιU
        ιW := ιW
        map_adj := fun x y h ↦ by
          cases x with
          | none =>
            cases y with
            | none => exact hub_w0
            | some b =>
              have hb : b = y₀ := h
              subst hb; exact hub_y0
          | some a =>
            cases y with
            | none =>
              have ha : a = x₀ := h
              subst a; change G.adj (if x₀ = x₀ then ua else (cs.ιU x₀).val) w₀; simpa using hua_w0
            | some b =>
              change G.adj (if a = x₀ then ua else (cs.ιU a).val) (cs.ιW b).val
              split_ifs with ha
              · subst ha; exact hua_rest b h.1 (fun hb ↦ h.2 ⟨rfl, hb⟩)
              · have hne_u1 : (cs.ιU a).val ≠ u₁ := fun heq ↦
                  ha (cs.ιU.injective (Subtype.ext (heq.trans (congrArg Subtype.val hx₀).symm)))
                have hbic := cs.map_adj a b h.1
                simpa [bicontractW, hne_u1] using hbic
        M_rest :=
          { toFun := fun u ↦
              let hc := hconvU u.val u.prop
              let w := cs.M_rest ⟨⟨u.val, hc.1⟩, hc.2⟩
              ⟨w.val.val, hmapW w.val w.prop⟩
            invFun := fun w ↦
              let hc := hconvW w.val w.prop
              let u := cs.M_rest.symm ⟨⟨w.val, hc.1⟩, hc.2⟩
              ⟨u.val.val, hmapU u.val u.prop⟩
            left_inv := fun u ↦ by apply Subtype.ext; simp
            right_inv := fun w ↦ by apply Subtype.ext; simp }
        M_rest_adj := fun u ↦ by
          dsimp only [Equiv.coe_fn_mk]
          set hc := hconvU u.val u.prop
          have hne_u1 : u.val ≠ u₁ := fun heq ↦
            hc.2 ⟨x₀, Subtype.ext ((congrArg Subtype.val hx₀).trans heq.symm)⟩
          have hbic := cs.M_rest_adj ⟨⟨u.val, hc.1⟩, hc.2⟩
          simpa [bicontractW, hne_u1] using hbic }⟩
    -- Now case split on N₁.card and N₂.card (sum ≤ 3)
    by_cases hN2_empty : N₂ = ∅
    · left
      refine lift_direct u₁ u₂ hne (Or.inl ⟨rfl, rfl⟩) hadj2 (fun y hKy ↦ ?_)
      by_contra hnot1
      have hmem : y ∈ N₂ := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKy⟩, hnot1⟩
      rw [hN2_empty] at hmem; exact Finset.notMem_empty _ hmem
    · by_cases hN1_empty : N₁ = ∅
      · left
        refine lift_direct u₂ u₁ hne.symm (Or.inr ⟨rfl, rfl⟩) hadj1 (fun y hKy ↦ ?_)
        have hnot1 : ¬ G.adj u₁ (cs.ιW y).val := fun h1 ↦ by
          have hmem : y ∈ N₁ := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKy⟩, h1⟩
          rw [hN1_empty] at hmem; exact Finset.notMem_empty _ hmem
        exact hN2_adj y (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKy⟩, hnot1⟩)
      · right
        have h1pos : 1 ≤ N₁.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hN1_empty)
        have h2pos : 1 ≤ N₂.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hN2_empty)
        have h1or2 : N₂.card = 1 ∨ N₁.card = 1 ∨ (N₁.card = 2 ∧ N₂.card = 2 ∧ N.card = 4) := by omega
        rcases h1or2 with h2eq | h1eq | ⟨h1_2, h2_2, hN_4⟩
        · left
          rcases Finset.card_eq_one.mp h2eq with ⟨y₀, hy₀⟩
          have hy0_mem : y₀ ∈ N₂ := hy₀ ▸ Finset.mem_singleton_self y₀
          have hKxy : K.adj x₀ y₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hy0_mem).1).2
          refine ⟨x₀, y₀, hKxy, lift_bisub u₁ u₂ hne y₀ (Or.inl ⟨rfl, rfl⟩) hKxy hadj1 hadj2 (hN2_adj y₀ hy0_mem) (fun y hKy hne_y0 ↦ ?_)⟩
          by_contra hnot1
          have hmem : y ∈ N₂ := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKy⟩, hnot1⟩
          rw [hy₀, Finset.mem_singleton] at hmem
          exact hne_y0 hmem
        · left
          rcases Finset.card_eq_one.mp h1eq with ⟨y₀, hy₀⟩
          have hy0_mem : y₀ ∈ N₁ := hy₀ ▸ Finset.mem_singleton_self y₀
          have hKxy : K.adj x₀ y₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hy0_mem).1).2
          have hu1_y0 : G.adj u₁ (cs.ιW y₀).val := (Finset.mem_filter.mp hy0_mem).2
          refine ⟨x₀, y₀, hKxy, lift_bisub u₂ u₁ hne.symm y₀ (Or.inr ⟨rfl, rfl⟩) hKxy hadj2 hadj1 hu1_y0 (fun y hKy hne_y0 ↦ ?_)⟩
          have hnot1 : ¬ G.adj u₁ (cs.ιW y).val := fun h1 ↦ by
            have hmem : y ∈ N₁ := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKy⟩, h1⟩
            rw [hy₀, Finset.mem_singleton] at hmem; exact hne_y0 hmem
          exact hN2_adj y (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKy⟩, hnot1⟩)
        · right
          rcases Finset.card_eq_two.mp h2_2 with ⟨y₁, y₂, hy12, hN2_eq⟩
          have hy1_mem : y₁ ∈ N₂ := by rw [hN2_eq]; simp
          have hy2_mem : y₂ ∈ N₂ := by rw [hN2_eq]; simp
          have hKy1 : K.adj x₀ y₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hy1_mem).1).2
          have hKy2 : K.adj x₀ y₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hy2_mem).1).2
          refine ⟨x₀, y₁, y₂, hN_4, hy12, hKy1, hKy2, ?_⟩
          let ιU : Option U_K ↪ U :=
            ⟨fun x ↦ match x with | none => u₂ | some a => (cs.ιU a).val, fun a b h ↦ by
              rcases a with _ | a <;> rcases b with _ | b
              · rfl
              · exact absurd h.symm (cs.ιU b).prop
              · exact absurd h (cs.ιU a).prop
              · exact congrArg some (cs.ιU.injective (Subtype.ext h))⟩
          let ιW : Option W_K ↪ W :=
            ⟨fun y ↦ match y with | none => w₀ | some b => (cs.ιW b).val, fun a b h ↦ by
              rcases a with _ | a <;> rcases b with _ | b
              · rfl
              · exact absurd h.symm (cs.ιW b).prop
              · exact absurd h (cs.ιW a).prop
              · exact congrArg some (cs.ιW.injective (Subtype.ext h))⟩
          have hnotU : ∀ u : U, u ∉ Set.range ιU ↔
              ∃ h : u ≠ u₂, (⟨u, h⟩ : {x : U // x ≠ u₂}) ∉ Set.range cs.ιU := by
            intro u; constructor
            · intro hu
              have hu2 : u ≠ u₂ := fun h ↦ hu ⟨none, h.symm⟩
              refine ⟨hu2, fun ⟨a, ha⟩ ↦ hu ⟨some a, congrArg Subtype.val ha⟩⟩
            · rintro ⟨hu2, hcs⟩ ⟨a, ha⟩
              cases a with
              | none => exact hu2 ha.symm
              | some a => exact hcs ⟨a, Subtype.ext ha⟩
          have hnotW : ∀ w : W, w ∉ Set.range ιW ↔
              ∃ h : w ≠ w₀, (⟨w, h⟩ : {y : W // y ≠ w₀}) ∉ Set.range cs.ιW := by
            intro w; constructor
            · intro hw
              have hw0 : w ≠ w₀ := fun h ↦ hw ⟨none, h.symm⟩
              refine ⟨hw0, fun ⟨b, hb⟩ ↦ hw ⟨some b, congrArg Subtype.val hb⟩⟩
            · rintro ⟨hw0, hcs⟩ ⟨b, hb⟩
              cases b with
              | none => exact hw0 hb.symm
              | some b => exact hcs ⟨b, Subtype.ext hb⟩
          let eU_rest : { u : U // u ∉ Set.range ιU } ≃ { u : { x : U // x ≠ u₂ } // u ∉ Set.range cs.ιU } :=
            { toFun := fun u ↦ ⟨⟨u.val, ((hnotU u.val).mp u.prop).1⟩, ((hnotU u.val).mp u.prop).2⟩
              invFun := fun u ↦ ⟨u.val.val, (hnotU u.val.val).mpr ⟨u.val.prop, u.prop⟩⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          let eW_rest : { w : { y : W // y ≠ w₀ } // w ∉ Set.range cs.ιW } ≃ { w : W // w ∉ Set.range ιW } :=
            { toFun := fun w ↦ ⟨w.val.val, (hnotW w.val.val).mpr ⟨w.val.prop, w.prop⟩⟩
              invFun := fun w ↦ ⟨⟨w.val, ((hnotW w.val).mp w.prop).1⟩, ((hnotW w.val).mp w.prop).2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          refine ⟨{
            ιU := ιU, ιW := ιW,
            map_adj := fun a b hab ↦ ?_,
            M_rest := (eU_rest.trans cs.M_rest).trans eW_rest,
            M_rest_adj := fun u ↦ ?_ }⟩
          · rcases a with _ | a <;> rcases b with _ | b
            · exact hadj2
            · rcases hab with ⟨_, hb | hb⟩
              · dsimp only [ιU, ιW, Function.Embedding.coeFn_mk]; rw [hb]; exact hN2_adj y₁ hy1_mem
              · dsimp only [ιU, ιW, Function.Embedding.coeFn_mk]; rw [hb]; exact hN2_adj y₂ hy2_mem
            · dsimp only [splitU] at hab
              have hval : (cs.ιU x₀).val = u₁ := congrArg Subtype.val hx₀
              change G.adj (cs.ιU a).val w₀
              rw [hab, hval]; exact hadj1
            · rcases hab with ⟨hK, hnot⟩
              change G.adj (cs.ιU a).val (cs.ιW b).val
              by_cases ha : a = x₀
              · have hval : (cs.ιU x₀).val = u₁ := congrArg Subtype.val hx₀
                rw [ha, hval]
                by_contra hnot1
                have hmem : b ∈ N₂ := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha ▸ hK⟩, hnot1⟩
                rw [hN2_eq] at hmem
                have : b = y₁ ∨ b = y₂ := by simpa using hmem
                exact hnot ⟨ha, this⟩
              · have hne_u1 : (cs.ιU a).val ≠ u₁ := fun h ↦ ha (cs.ιU.injective ((Subtype.ext h).trans hx₀.symm))
                have hbic := cs.map_adj a b hK
                simpa [bicontractW, u1s, hne_u1] using hbic
          · have hne_u1 : u.val ≠ u₁ := fun h ↦ (eU_rest u).prop ⟨x₀, hx₀.trans (Subtype.ext h.symm)⟩
            have hbic := cs.M_rest_adj (eU_rest u)
            simpa [bicontractW, u1s, hne_u1, eU_rest, eW_rest] using hbic
  · -- u1s ∉ Set.range cs.ιU: lift directly without bisubdividing!
    left
    let w_m := cs.M_rest ⟨u1s, hhit⟩
    have hbic_m := cs.M_rest_adj ⟨u1s, hhit⟩
    have hor : G.adj u₁ w_m.val.val ∨ G.adj u₂ w_m.val.val := by simpa [bicontractW, u1s] using hbic_m
    -- Helper: match ua ↔ w_m and ub ↔ w₀
    have lift_unhit : ∀ (ua ub : U) (hneq : ua ≠ ub),
        (ua = u₁ ∧ ub = u₂ ∨ ua = u₂ ∧ ub = u₁) →
        G.adj ua w_m.val.val → G.adj ub w₀ →
        Nonempty (ConformalSubgraph K G) := by
      intro ua ub hneq hpair hua_wm hub_w0
      let ιU : U_K ↪ U := cs.ιU.trans ⟨Subtype.val, Subtype.val_injective⟩
      let ιW : W_K ↪ W := cs.ιW.trans ⟨Subtype.val, Subtype.val_injective⟩
      have hu1_out : u₁ ∉ Set.range ιU := fun ⟨x, hx⟩ ↦ hhit ⟨x, Subtype.ext hx⟩
      have hu2_out : u₂ ∉ Set.range ιU := fun ⟨x, hx⟩ ↦ (cs.ιU x).prop hx
      have hua_out : ua ∉ Set.range ιU := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hub_out : ub ∉ Set.range ιU := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hw0_out : w₀ ∉ Set.range ιW := fun ⟨y, hy⟩ ↦ (cs.ιW y).prop hy
      have hwm_out : w_m.val.val ∉ Set.range ιW := fun ⟨y, hy⟩ ↦ w_m.prop ⟨y, Subtype.ext hy⟩
      have hconvU : ∀ (u : U), u ∉ Set.range ιU → u ≠ ua → u ≠ ub →
          ∃ h : u ≠ u₂, (⟨u, h⟩ : {x : U // x ≠ u₂}) ∉ Set.range cs.ιU ∧ u ≠ u₁ := by
        intro u hu hna hnb
        have hu1 : u ≠ u₁ := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hu2 : u ≠ u₂ := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        exact ⟨hu2, fun ⟨x, hx⟩ ↦ hu ⟨x, congrArg Subtype.val hx⟩, hu1⟩
      have hconvW : ∀ (w : W), w ∉ Set.range ιW → w ≠ w₀ → w ≠ w_m.val.val →
          ∃ h : w ≠ w₀, (⟨w, h⟩ : {y : W // y ≠ w₀}) ∉ Set.range cs.ιW := by
        intro w hw hw0 _
        exact ⟨hw0, fun ⟨y, hy⟩ ↦ hw ⟨y, congrArg Subtype.val hy⟩⟩
      refine ⟨{
        ιU := ιU
        ιW := ιW
        map_adj := fun x y h ↦ by
          have hne_u1 : (cs.ιU x).val ≠ u₁ := fun heq ↦ hhit ⟨x, Subtype.ext heq⟩
          have hbic := cs.map_adj x y h
          simpa [ιU, ιW, bicontractW, hne_u1] using hbic
        M_rest :=
          { toFun := fun u ↦
              if ha : u.val = ua then ⟨w_m.val.val, hwm_out⟩
              else if hb : u.val = ub then ⟨w₀, hw0_out⟩
              else
                let hc := hconvU u.val u.prop ha hb
                let w := cs.M_rest ⟨⟨u.val, hc.1⟩, hc.2.1⟩
                ⟨w.val.val, fun ⟨y, hy⟩ ↦ w.prop ⟨y, Subtype.ext hy⟩⟩
            invFun := fun w ↦
              if hwm : w.val = w_m.val.val then ⟨ua, hua_out⟩
              else if hw0 : w.val = w₀ then ⟨ub, hub_out⟩
              else
                let hc := hconvW w.val w.prop hw0 hwm
                let u := cs.M_rest.symm ⟨⟨w.val, hc.1⟩, hc.2⟩
                ⟨u.val.val, fun ⟨x, hx⟩ ↦ u.prop ⟨x, Subtype.ext hx⟩⟩
            left_inv := fun u ↦ by
              apply Subtype.ext; dsimp only
              by_cases ha : u.val = ua
              · simp only [dif_pos ha, dif_pos rfl]; exact ha.symm
              · by_cases hb : u.val = ub
                · have hne_wm : w₀ ≠ w_m.val.val := w_m.val.prop.symm
                  simp only [dif_neg ha, dif_pos hb, dif_neg hne_wm, dif_pos rfl]; exact hb.symm
                · set hc := hconvU u.val u.prop ha hb
                  set w := cs.M_rest ⟨⟨u.val, hc.1⟩, hc.2.1⟩
                  have hw_ne_wm : w.val.val ≠ w_m.val.val := fun h4 ↦ by
                    have heq : w = w_m := Subtype.ext (Subtype.ext h4)
                    exact hc.2.2 (congrArg (fun z ↦ z.val.val) (cs.M_rest.injective heq))
                  have hw_ne_w0 : w.val.val ≠ w₀ := w.val.prop
                  simp only [ha, hb, ↓reduceDIte]; simp only [show (cs.M_rest ⟨⟨u.val, hc.1⟩, hc.2.1⟩).val.val ≠ w_m.val.val from hw_ne_wm, show (cs.M_rest ⟨⟨u.val, hc.1⟩, hc.2.1⟩).val.val ≠ w₀ from hw_ne_w0, ↓reduceDIte]
                  exact congrArg (fun z ↦ z.val.val) ((congrArg cs.M_rest.symm (Subtype.ext (Subtype.ext rfl))).trans (cs.M_rest.symm_apply_apply ⟨⟨u.val, hc.1⟩, hc.2.1⟩))
            right_inv := fun w ↦ by
              apply Subtype.ext; dsimp only
              by_cases hwm : w.val = w_m.val.val
              · simp only [dif_pos hwm, dif_pos rfl]; exact hwm.symm
              · by_cases hw0 : w.val = w₀
                · simp only [dif_neg hwm, dif_pos hw0, dif_neg hneq.symm, dif_pos rfl]; exact hw0.symm
                · set hc := hconvW w.val w.prop hw0 hwm
                  set z := cs.M_rest.symm ⟨⟨w.val, hc.1⟩, hc.2⟩
                  have hz_ne_u1 : z.val.val ≠ u₁ := fun h4 ↦ by
                    have hz : z = ⟨u1s, hhit⟩ := Subtype.ext (Subtype.ext h4)
                    have hmz := congrArg (fun t ↦ (cs.M_rest t).val.val) hz
                    simp [z] at hmz; exact hwm hmz
                  have hz_ne_u2 : z.val.val ≠ u₂ := z.val.prop
                  have hz_ne_ua : z.val.val ≠ ua := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
                  have hz_ne_ub : z.val.val ≠ ub := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
                  simp only [hwm, hw0, ↓reduceDIte]; simp only [show (cs.M_rest.symm ⟨⟨w.val, hc.1⟩, hc.2⟩).val.val ≠ ua from hz_ne_ua, show (cs.M_rest.symm ⟨⟨w.val, hc.1⟩, hc.2⟩).val.val ≠ ub from hz_ne_ub, ↓reduceDIte]
                  exact congrArg (fun z ↦ z.val.val) ((congrArg cs.M_rest (Subtype.ext (Subtype.ext rfl))).trans (cs.M_rest.apply_symm_apply ⟨⟨w.val, hc.1⟩, hc.2⟩)) }
        M_rest_adj := fun u ↦ by
          dsimp only [Equiv.coe_fn_mk]
          split_ifs with ha hb
          · exact ha.symm ▸ hua_wm
          · exact hb.symm ▸ hub_w0
          · set hc := hconvU u.val u.prop ha hb
            have hbic := cs.M_rest_adj ⟨⟨u.val, hc.1⟩, hc.2.1⟩
            simpa [bicontractW, hc.2.2] using hbic }⟩
    rcases hor with h1 | h2
    · exact lift_unhit u₁ u₂ hne (Or.inl ⟨rfl, rfl⟩) h1 hadj2
    · exact lift_unhit u₂ u₁ hne.symm (Or.inr ⟨rfl, rfl⟩) h2 hadj1


/-- Lifting a conformal subgraph K ⊆_conf bicontractW G w₀ u₁ u₂ across bicontractW when
HasMaxDegLeThree K. -/
theorem lift_conformal_bicontractW {U_K W_K U W : Type}
    [Fintype U_K] [Fintype W_K] [DecidableEq U_K] [DecidableEq W_K]
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {K : BipGraph U_K W_K} {G : BipGraph U W} {w₀ : W} {u₁ u₂ : U}
    (hdegK : HasMaxDegLeThree K)
    (hdegG : HasDegTwoW G w₀ u₁ u₂)
    (cs : ConformalSubgraph K (bicontractW G w₀ u₁ u₂)) :
    Nonempty (ConformalSubgraph K G) ∨
    ∃ (x : U_K) (y : W_K), K.adj x y ∧
      Nonempty (ConformalSubgraph (edgeBisubdivide K x y) G) := by
  rcases lift_conformal_bicontractW_deg4 (fun u ↦ le_trans (hdegK.1 u) (by omega)) hdegG cs with
    h | h | ⟨x₀, _, _, h4, _⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd h4 (by have := hdegK.1 x₀; omega)

/-- Dual lifting lemma across bicontractU when HasMaxDegLeThree K. -/
theorem lift_conformal_bicontractU {U_K W_K U W : Type}
    [Fintype U_K] [Fintype W_K] [DecidableEq U_K] [DecidableEq W_K]
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {K : BipGraph U_K W_K} {G : BipGraph U W} {u₀ : U} {w₁ w₂ : W}
    (hdegK : HasMaxDegLeThree K)
    (hdegG : HasDegTwoU G u₀ w₁ w₂)
    (cs : ConformalSubgraph K (bicontractU G u₀ w₁ w₂)) :
    Nonempty (ConformalSubgraph K G) ∨
    ∃ (x : U_K) (y : W_K), K.adj x y ∧
      Nonempty (ConformalSubgraph (edgeBisubdivide K x y) G) := by
  have hdegKd : HasMaxDegLeThree K.dual := ⟨hdegK.2, hdegK.1⟩
  have hdegGd : HasDegTwoW G.dual u₀ w₁ w₂ := hdegG
  have csd : ConformalSubgraph K.dual (bicontractW G.dual u₀ w₁ w₂) :=
    conformalSubgraph_dual cs
  rcases lift_conformal_bicontractW hdegKd hdegGd csd with hcs | ⟨y, x, hKyx, ⟨cs'⟩⟩
  · rcases hcs with ⟨cs'⟩; exact Or.inl ⟨conformalSubgraph_dual cs'⟩
  · right
    refine ⟨x, y, hKyx, ⟨conformalSubgraph_trans
      (conformalSubgraph_of_iso (bipGraphIso_dual (edgeBisubdivide_dual_iso K x y)))
      (conformalSubgraph_dual cs')⟩⟩

/-- Lifting HasConformalBisubdivision across any HasMatchingMinor step when HasMaxDegLeThree H. -/
theorem hasConformalBisubdivision_trans_matchingMinor {U₁ W₁ U₂ W₂ U₃ W₃ : Type}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    [Fintype U₃] [Fintype W₃] [DecidableEq U₃] [DecidableEq W₃]
    {H : BipGraph U₁ W₁} {G₁ : BipGraph U₂ W₂} {G₂ : BipGraph U₃ W₃}
    (hdegH : HasMaxDegLeThree H)
    (hcb : HasConformalBisubdivision H G₁)
    (hm : HasMatchingMinor G₁ G₂) :
    HasConformalBisubdivision H G₂ := by
  induction hm with
  | iso e =>
    rcases hcb with ⟨UK, WK, _, _, _, _, K, hb, ⟨cs⟩⟩
    exact ⟨UK, WK, inferInstance, inferInstance, inferInstance, inferInstance, K, hb,
      ⟨conformalSubgraph_trans cs (conformalSubgraph_of_iso e)⟩⟩
  | conformal cs₂ =>
    rcases hcb with ⟨UK, WK, _, _, _, _, K, hb, ⟨cs₁⟩⟩
    exact ⟨UK, WK, inferInstance, inferInstance, inferInstance, inferInstance, K, hb,
      ⟨conformalSubgraph_trans cs₁ cs₂⟩⟩
  | bisubdivide G u₀ w₀ hadj =>
    rcases hcb with ⟨UK, WK, _, _, _, _, K, hb, ⟨cs⟩⟩
    rcases lift_conformal_edgeBisubdivide cs with hcs | ⟨x, y, hKxy, ⟨cs'⟩⟩
    · exact ⟨UK, WK, inferInstance, inferInstance, inferInstance, inferInstance, K, hb, hcs⟩
    · exact ⟨Option UK, Option WK, inferInstance, inferInstance, inferInstance, inferInstance,
        edgeBisubdivide K x y, IsBisubdivision.trans hb (IsBisubdivision.bisubdivide K x y hKxy), ⟨cs'⟩⟩
  | bicontractW G w₀ u₁ u₂ hdeg =>
    rcases hcb with ⟨UK, WK, _, _, _, _, K, hb, ⟨cs⟩⟩
    have hdegK := hasMaxDegLeThree_of_isBisubdivision hb hdegH
    rcases lift_conformal_bicontractW hdegK hdeg cs with hcs | ⟨x, y, hKxy, ⟨cs'⟩⟩
    · exact ⟨UK, WK, inferInstance, inferInstance, inferInstance, inferInstance, K, hb, hcs⟩
    · exact ⟨Option UK, Option WK, inferInstance, inferInstance, inferInstance, inferInstance,
        edgeBisubdivide K x y, IsBisubdivision.trans hb (IsBisubdivision.bisubdivide K x y hKxy), ⟨cs'⟩⟩
  | bicontractU G u₀ w₁ w₂ hdeg =>
    rcases hcb with ⟨UK, WK, _, _, _, _, K, hb, ⟨cs⟩⟩
    have hdegK := hasMaxDegLeThree_of_isBisubdivision hb hdegH
    rcases lift_conformal_bicontractU hdegK hdeg cs with hcs | ⟨x, y, hKxy, ⟨cs'⟩⟩
    · exact ⟨UK, WK, inferInstance, inferInstance, inferInstance, inferInstance, K, hb, hcs⟩
    · exact ⟨Option UK, Option WK, inferInstance, inferInstance, inferInstance, inferInstance,
        edgeBisubdivide K x y, IsBisubdivision.trans hb (IsBisubdivision.bisubdivide K x y hKxy), ⟨cs'⟩⟩
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hcb)

/-- **Conformal bisubdivision normal form for Δ(H) ≤ 3:**
If HasMaxDegLeThree H, then HasMatchingMinor H G implies G contains a conformal bisubdivision of H. -/
theorem hasConformalBisubdivision_of_hasMatchingMinor {U₁ W₁ U₂ W₂ : Type}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H : BipGraph U₁ W₁} {G : BipGraph U₂ W₂}
    (hdegH : HasMaxDegLeThree H) (hm : HasMatchingMinor H G) :
    HasConformalBisubdivision H G := by
  have hrefl : HasConformalBisubdivision H H :=
    ⟨U₁, W₁, inferInstance, inferInstance, inferInstance, inferInstance, H,
      IsBisubdivision.iso (bipGraphIso_refl H),
      ⟨conformalSubgraph_of_iso (bipGraphIso_refl H)⟩⟩
  exact hasConformalBisubdivision_trans_matchingMinor hdegH hrefl hm

/-- Cardinality monotonicity under IsBisubdivision. -/
theorem card_le_of_isBisubdivision {U₁ W₁ U₂ W₂ : Type}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H : BipGraph U₁ W₁} {K : BipGraph U₂ W₂} (hb : IsBisubdivision H K) :
    Fintype.card U₁ ≤ Fintype.card U₂ := by
  induction hb with
  | iso e => exact (Fintype.card_congr e.eU).le
  | bisubdivide _ _ _ _ => simp
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- If IsBisubdivision H K and |U(H)| = |U(K)|, then H ≅ K (no bisubdivisions occurred). -/
theorem iso_of_isBisubdivision_of_card_eq {U₁ W₁ U₂ W₂ : Type}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H : BipGraph U₁ W₁} {K : BipGraph U₂ W₂} (hb : IsBisubdivision H K)
    (hcard : Fintype.card U₁ = Fintype.card U₂) : Nonempty (BipGraph.Iso H K) := by
  induction hb with
  | iso e => exact ⟨e⟩
  | bisubdivide H _ _ _ => simp at hcard
  | trans hb₁ hb₂ ih₁ ih₂ =>
    have h1 := card_le_of_isBisubdivision hb₁
    have h2 := card_le_of_isBisubdivision hb₂
    rcases ih₁ (by omega) with ⟨e₁⟩
    rcases ih₂ (by omega) with ⟨e₂⟩
    exact ⟨bipGraphIso_trans e₁ e₂⟩

/-- Cardinality monotonicity under HasMatchingMinor. -/
theorem card_le_of_hasMatchingMinor {U₁ W₁ U₂ W₂ : Type}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H : BipGraph U₁ W₁} {G : BipGraph U₂ W₂} (hm : HasMatchingMinor H G) :
    Fintype.card U₁ ≤ Fintype.card U₂ := by
  induction hm with
  | iso e => exact (Fintype.card_congr e.eU).le
  | conformal cs => exact Fintype.card_le_of_injective cs.ιU cs.ιU.injective
  | bisubdivide _ _ _ _ => simp
  | bicontractW _ _ _ _ _ => simp [Fintype.card_subtype_compl]
  | bicontractU _ _ _ _ _ => simp [Fintype.card_subtype_compl]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Base case |U| = 7 of HeawoodSplitterTheorem (doesn't even require G.IsBrace):**
Any Pfaffian bipartite graph G with |U| = |W| = 7 containing HeawoodGraph as a matching minor
is isomorphic to HeawoodGraph. -/
theorem iso_heawood_of_card_eq_seven_of_hasMatchingMinor
    {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W)
    (hU : Fintype.card U = 7) (hW : Fintype.card W = 7)
    (hpf : HasBipartitePfaffianSigning G)
    (hm : HasMatchingMinor HeawoodGraph.toBipGraph G) :
    Nonempty (HeawoodGraph.toBipGraph.Iso G) := by
  rcases hasConformalBisubdivision_of_hasMatchingMinor heawoodGraph_hasMaxDegLeThree hm with
    ⟨UK, WK, _, _, _, _, K, hb, ⟨cs⟩⟩
  have hle1 : 7 ≤ Fintype.card UK := by simpa using card_le_of_isBisubdivision hb
  have hle2 : Fintype.card UK ≤ 7 := hU ▸ Fintype.card_le_of_injective cs.ιU cs.ιU.injective
  rcases iso_of_isBisubdivision_of_card_eq hb (by simp; omega) with ⟨eHK⟩
  have csH : ConformalSubgraph HeawoodGraph.toBipGraph G :=
    conformalSubgraph_trans (conformalSubgraph_of_iso eHK) cs
  let eU : Fin 7 ≃ U := Equiv.ofBijective csH.ιU
    ((Fintype.bijective_iff_injective_and_card csH.ιU).mpr ⟨csH.ιU.injective, by simp [hU]⟩)
  let eW : Fin 7 ≃ W := Equiv.ofBijective csH.ιW
    ((Fintype.bijective_iff_injective_and_card csH.ιW).mpr ⟨csH.ιW.injective, by simp [hW]⟩)
  refine ⟨{ eU := eU, eW := eW, map_adj := fun u w ↦ ⟨fun hG ↦ ?_, fun hH ↦ by simpa [eU, eW] using csH.map_adj u w hH⟩ }⟩
  by_contra hnadj
  have csAdd : ConformalSubgraph (addEdge HeawoodGraph.toBipGraph u w) G :=
    { ιU := csH.ιU
      ιW := csH.ιW
      map_adj := fun a b h ↦ by
        rcases h with h | ⟨rfl, rfl⟩
        · exact csH.map_adj a b h
        · simpa [eU, eW] using hG
      M_rest := csH.M_rest
      M_rest_adj := csH.M_rest_adj }
  exact not_pfaffian_addEdge_heawood u w hnadj
    (hasBipartitePfaffianSigning_of_conformalSubgraph csAdd hpf)


/-! ### 4. 1-step BraceRetractStepAt obstruction (all 4 constructors) -/

/-- Any spanning subgraph (same vertex types, implication on adj) is a conformal subgraph. -/
def conformalSubgraph_of_adj_imp {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {H G : BipGraph U W} (himp : ∀ u w, H.adj u w → G.adj u w) : ConformalSubgraph H G where
  ιU := Function.Embedding.refl U
  ιW := Function.Embedding.refl W
  map_adj := himp
  M_rest :=
    { toFun := fun u ↦ (u.prop ⟨u.val, rfl⟩).elim
      invFun := fun w ↦ (w.prop ⟨w.val, rfl⟩).elim
      left_inv := fun u ↦ (u.prop ⟨u.val, rfl⟩).elim
      right_inv := fun w ↦ (w.prop ⟨w.val, rfl⟩).elim }
  M_rest_adj u := (u.prop ⟨u.val, rfl⟩).elim

/-- Adding any non-edge to a graph isomorphic to HeawoodGraph destroys Pfaffianity. -/
theorem not_pfaffian_addEdge_of_iso_heawood {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {H : BipGraph U W}
    (e : HeawoodGraph.toBipGraph.Iso H) {u : U} {w : W} (hnadj : ¬ H.adj u w) :
    ¬ HasBipartitePfaffianSigning (addEdge H u w) := by
  intro hpf
  have hnadj' : ¬ HeawoodGraph.adj (e.eU.symm u) (e.eW.symm w) := by
    intro h; exact hnadj (by simpa using (e.map_adj (e.eU.symm u) (e.eW.symm w)).mpr h)
  have isoAdd : BipGraph.Iso (addEdge HeawoodGraph.toBipGraph (e.eU.symm u) (e.eW.symm w))
      (addEdge H u w) :=
    { eU := e.eU
      eW := e.eW
      map_adj := fun a b ↦ by
        change (H.adj (e.eU a) (e.eW b) ∨ (e.eU a = u ∧ e.eW b = w)) ↔
          (HeawoodGraph.adj a b ∨ (a = e.eU.symm u ∧ b = e.eW.symm w))
        exact or_congr (e.map_adj a b)
          (and_congr (e.eU.apply_eq_iff_eq_symm_apply) (e.eW.apply_eq_iff_eq_symm_apply)) }
  exact not_pfaffian_addEdge_heawood (e.eU.symm u) (e.eW.symm w) hnadj'
    (hasBipartitePfaffianSigning_of_matchingMinor (HasMatchingMinor.iso isoAdd) hpf)

/-- Any graph isomorphic to HeawoodGraph is C₄-free. -/
theorem c4Free_of_iso_heawood {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {H : BipGraph U W} (e : HeawoodGraph.toBipGraph.Iso H)
    {u₁ u₂ : U} {w₁ w₂ : W} (hu : u₁ ≠ u₂) (hw : w₁ ≠ w₂)
    (h11 : H.adj u₁ w₁) (h12 : H.adj u₁ w₂) (h21 : H.adj u₂ w₁) (h22 : H.adj u₂ w₂) : False := by
  have hu' : e.eU.symm u₁ ≠ e.eU.symm u₂ := fun h ↦ hu (e.eU.symm.injective h)
  have hw' : e.eW.symm w₁ ≠ e.eW.symm w₂ := fun h ↦ hw (e.eW.symm.injective h)
  have ha11 : HeawoodGraph.adj (e.eU.symm u₁) (e.eW.symm w₁) := (e.map_adj _ _).mp (by simpa using h11)
  have ha12 : HeawoodGraph.adj (e.eU.symm u₁) (e.eW.symm w₂) := (e.map_adj _ _).mp (by simpa using h12)
  have ha21 : HeawoodGraph.adj (e.eU.symm u₂) (e.eW.symm w₁) := (e.map_adj _ _).mp (by simpa using h21)
  have ha22 : HeawoodGraph.adj (e.eU.symm u₂) (e.eW.symm w₂) := (e.map_adj _ _).mp (by simpa using h22)
  have hle := heawoodGraph_isC4Free (e.eW.symm w₁) (e.eW.symm w₂) hw'
  have hsub : ({e.eU.symm u₁, e.eU.symm u₂} : Finset (Fin 7)) ⊆
      Finset.univ.filter (fun u : Fin 7 ↦ HeawoodGraph.adj u (e.eW.symm w₁) ∧ HeawoodGraph.adj u (e.eW.symm w₂)) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha11, ha12⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha21, ha22⟩
  have hcard : 2 ≤ (Finset.univ.filter (fun u : Fin 7 ↦
      HeawoodGraph.adj u (e.eW.symm w₁) ∧ HeawoodGraph.adj u (e.eW.symm w₂))).card := by
    calc 2 = ({e.eU.symm u₁, e.eU.symm u₂} : Finset (Fin 7)).card := (Finset.card_pair hu').symm
      _ ≤ _ := Finset.card_le_card hsub
  omega

/-- Every U-vertex in a graph isomorphic to HeawoodGraph has degree 3. -/
theorem degU_eq_three_of_iso_heawood {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {H : BipGraph U W} (e : HeawoodGraph.toBipGraph.Iso H) (u : U) :
    letI := H.decAdj
    (Finset.univ.filter (fun w : W ↦ H.adj u w)).card = 3 := by
  letI := H.decAdj
  have hcard : (Finset.univ.filter (fun w : W ↦ H.adj u w)).card =
      (Finset.univ.filter (fun w : Fin 7 ↦ HeawoodGraph.adj (e.eU.symm u) w)).card := by
    refine Finset.card_bij (fun w _ ↦ e.eW.symm w) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ e.eW.symm.injective h) (fun y hy ↦ ?_)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e.map_adj _ _).mp (by simpa using (Finset.mem_filter.mp hw).2)⟩
    · refine ⟨e.eW y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      have := (e.map_adj (e.eU.symm u) y).mpr (Finset.mem_filter.mp hy).2
      simpa using this
  rw [hcard]; exact HeawoodGraph.degU (e.eU.symm u)

/-- Every W-vertex in a graph isomorphic to HeawoodGraph has degree 3. -/
theorem degW_eq_three_of_iso_heawood {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {H : BipGraph U W} (e : HeawoodGraph.toBipGraph.Iso H) (w : W) :
    letI := H.decAdj
    (Finset.univ.filter (fun u : U ↦ H.adj u w)).card = 3 := by
  letI := H.decAdj
  have hcard : (Finset.univ.filter (fun u : U ↦ H.adj u w)).card =
      (Finset.univ.filter (fun u : Fin 7 ↦ HeawoodGraph.adj u (e.eW.symm w))).card := by
    refine Finset.card_bij (fun u _ ↦ e.eU.symm u) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ e.eU.symm.injective h) (fun x hx ↦ ?_)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e.map_adj _ _).mp (by simpa using (Finset.mem_filter.mp hu).2)⟩
    · refine ⟨e.eU x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      have := (e.map_adj x (e.eW.symm w)).mpr (Finset.mem_filter.mp hx).2
      simpa using this
  rw [hcard]; exact HeawoodGraph.degW (e.eW.symm w)

/-- In any brace G with 3 ≤ |U|, every U-vertex has degree ≥ 3. -/
theorem degU_ge_three_of_isBrace {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] {G : BipGraph U W} (hbr : G.IsBrace)
    (h3 : 3 ≤ Fintype.card U) (u : U) :
    letI := G.decAdj
    3 ≤ (Finset.univ.filter (fun w : W ↦ G.adj u w)).card := by
  letI := G.decAdj
  have h := hbr.2 {u} (Finset.singleton_nonempty u) (by simp; omega)
  simpa using h

/-- Finset 3-element cover lemma: if A ∪ B = S with |S| = 3 and |A|, |B| ≥ 2,
there exist pairwise distinct x, y, z with x ∈ A ∩ B, y ∈ A, z ∈ B, and S = {x, y, z}. -/
private lemma finset_three_cover {α : Type*} [DecidableEq α] {A B S : Finset α}
    (hunion : A ∪ B = S) (hS : S.card = 3) (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) :
    ∃ x y z : α, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x ∈ A ∧ x ∈ B ∧ y ∈ A ∧ z ∈ B ∧ S = {x, y, z} := by
  have hAB : (A ∩ B).card ≥ 1 := by
    have h := Finset.card_union_add_card_inter A B
    rw [hunion, hS] at h; omega
  rcases Finset.card_pos.mp (by omega : 0 < (A ∩ B).card) with ⟨x, hx⟩
  have hxA : x ∈ A := (Finset.mem_inter.mp hx).1
  have hxB : x ∈ B := (Finset.mem_inter.mp hx).2
  have hA' : 1 ≤ (A.erase x).card := by rw [Finset.card_erase_of_mem hxA]; omega
  have hB' : 1 ≤ (B.erase x).card := by rw [Finset.card_erase_of_mem hxB]; omega
  rcases Finset.card_pos.mp (by omega : 0 < (A.erase x).card) with ⟨y₁, hy₁⟩
  have hy1_ne : y₁ ≠ x := (Finset.mem_erase.mp hy₁).1
  have hy1A : y₁ ∈ A := (Finset.mem_erase.mp hy₁).2
  by_cases hB2 : ∃ z ∈ B.erase x, z ≠ y₁
  · rcases hB2 with ⟨z, hz, hzy⟩
    have hz_ne : z ≠ x := (Finset.mem_erase.mp hz).1
    have hzB : z ∈ B := (Finset.mem_erase.mp hz).2
    refine ⟨x, y₁, z, hy1_ne.symm, hz_ne.symm, hzy.symm, hxA, hxB, hy1A, hzB, ?_⟩
    have hsub : ({x, y₁, z} : Finset α) ⊆ S := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rw [← hunion]; rcases ht with rfl | rfl | rfl
      · exact Finset.mem_union_left _ hxA
      · exact Finset.mem_union_left _ hy1A
      · exact Finset.mem_union_right _ hzB
    have hc3 : ({x, y₁, z} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hzy.symm]
      simp [hy1_ne.symm, hz_ne.symm]
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  · push Not at hB2
    -- Every element of B.erase x is y₁, so B ⊆ {x, y₁}; since |S| = 3, A has a third element z ∉ {x, y₁}
    have hB_sub : B ⊆ {x, y₁} := by
      intro t ht; by_cases htx : t = x
      · simp [htx]
      · simp [hB2 t (Finset.mem_erase.mpr ⟨htx, ht⟩)]
    have hy1B : y₁ ∈ B := by
      rcases Finset.card_pos.mp (by omega : 0 < (B.erase x).card) with ⟨t, ht⟩
      rw [← hB2 t ht]; exact (Finset.mem_erase.mp ht).2
    have hA3 : ∃ z ∈ A, z ≠ x ∧ z ≠ y₁ := by
      by_contra hno; push Not at hno
      have hA_sub : A ⊆ {x, y₁} := fun t ht ↦ by
        by_cases htx : t = x
        · simp [htx]
        · simp [hno t ht htx]
      have hS_sub : S ⊆ {x, y₁} := hunion ▸ Finset.union_subset hA_sub hB_sub
      have := (Finset.card_le_card hS_sub).trans (Finset.card_le_two)
      omega
    rcases hA3 with ⟨z, hzA, hzx, hzy⟩
    refine ⟨x, z, y₁, hzx.symm, hy1_ne.symm, hzy, hxA, hxB, hzA, hy1B, ?_⟩
    have hsub : ({x, z, y₁} : Finset α) ⊆ S := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rw [← hunion]; rcases ht with rfl | rfl | rfl
      · exact Finset.mem_union_left _ hxA
      · exact Finset.mem_union_left _ hzA
      · exact Finset.mem_union_right _ hy1B
    have hc3 : ({x, z, y₁} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hzy]
      simp [hzx.symm, hy1_ne.symm]
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-- Helper for delBicontractW: if G is a brace and bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂ ≅ HeawoodGraph,
then ¬ HasBipartitePfaffianSigning G. -/
private theorem not_pfaffian_of_delBicontractW_iso_heawood
    {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (hbr : G.IsBrace) (hadj : G.adj u₀ w₀)
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (e : HeawoodGraph.toBipGraph.Iso (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂)) :
    ¬ HasBipartitePfaffianSigning G := by
  intro hpf
  letI := G.decAdj
  let H := bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂
  have hne : u₁ ≠ u₂ := hdeg.1
  have h1w0 : G.adj u₁ w₀ := ((hdeg.2 u₁).mpr (Or.inl rfl)).1
  have h2w0 : G.adj u₂ w₀ := ((hdeg.2 u₂).mpr (Or.inr rfl)).1
  have hu0_ne1 : u₀ ≠ u₁ := fun h ↦ ((hdeg.2 u₁).mpr (Or.inl rfl)).2 ⟨h.symm, rfl⟩
  have hu0_ne2 : u₀ ≠ u₂ := fun h ↦ ((hdeg.2 u₂).mpr (Or.inr rfl)).2 ⟨h.symm, rfl⟩
  have hcardH : Fintype.card {u : U // u ≠ u₂} = 7 := (Fintype.card_congr e.eU).symm.trans (by simp)
  have hcardU : Fintype.card U = 8 := by
    have hpos : 0 < Fintype.card U := Fintype.card_pos_iff.mpr ⟨u₂⟩
    have hsub : Fintype.card {u : U // u ≠ u₂} = Fintype.card U - 1 := by
      simpa [Fintype.card_subtype_eq] using Fintype.card_subtype_compl (fun u : U ↦ u = u₂)
    omega
  -- Neighbor sets of u₁ and u₂ in {w : W // w ≠ w₀}
  let N₁ : Finset {w : W // w ≠ w₀} := Finset.univ.filter (fun w ↦ G.adj u₁ w.val)
  let N₂ : Finset {w : W // w ≠ w₀} := Finset.univ.filter (fun w ↦ G.adj u₂ w.val)
  let NH : Finset {w : W // w ≠ w₀} := Finset.univ.filter (fun w ↦ H.adj ⟨u₁, hne⟩ w)
  have hunion : N₁ ∪ N₂ = NH := by
    ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, N₁, N₂, NH, H, bicontractW, deleteEdge]
    simp [w.prop]
  have hNH : NH.card = 3 := degU_eq_three_of_iso_heawood e ⟨u₁, hne⟩
  have hN1 : 2 ≤ N₁.card := by
    let S := Finset.univ.filter (fun w : W ↦ G.adj u₁ w)
    have h3 : 3 ≤ S.card := by convert degU_ge_three_of_isBrace hbr (by omega) u₁
    have hsub : S.erase w₀ ⊆ N₁.image Subtype.val := by
      intro w hw
      rcases Finset.mem_erase.mp hw with ⟨hw0, hwf⟩
      exact Finset.mem_image.mpr ⟨⟨w, hw0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hwf).2⟩, rfl⟩
    have hc1 : S.card - 1 ≤ N₁.card := by
      have h := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Subtype.val_injective,
          Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1w0⟩)] at h
      exact h
    omega
  have hN2 : 2 ≤ N₂.card := by
    let S := Finset.univ.filter (fun w : W ↦ G.adj u₂ w)
    have h3 : 3 ≤ S.card := by convert degU_ge_three_of_isBrace hbr (by omega) u₂
    have hsub : S.erase w₀ ⊆ N₂.image Subtype.val := by
      intro w hw
      rcases Finset.mem_erase.mp hw with ⟨hw0, hwf⟩
      exact Finset.mem_image.mpr ⟨⟨w, hw0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hwf).2⟩, rfl⟩
    have hc1 : S.card - 1 ≤ N₂.card := by
      have h := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Subtype.val_injective,
          Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2w0⟩)] at h
      exact h
    omega
  rcases finset_three_cover hunion hNH hN1 hN2 with ⟨wa, wb, wc, hab, hac, hbc, hwa1, hwa2, hwb1, hwc2, hNH_eq⟩
  -- By C₄-freeness of H, ⟨u₀, hu0_ne2⟩ cannot be adjacent to both wb and wc in H
  have hnotboth : ¬ H.adj ⟨u₀, hu0_ne2⟩ wb ∨ ¬ H.adj ⟨u₀, hu0_ne2⟩ wc := by
    by_contra h; push Not at h
    have h1b : H.adj ⟨u₁, hne⟩ wb := (Finset.mem_filter.mp (hNH_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self wb _))).2
    have h1c : H.adj ⟨u₁, hne⟩ wc := (Finset.mem_filter.mp (hNH_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self wc)))).2
    exact c4Free_of_iso_heawood e (fun heq ↦ hu0_ne1 (congrArg Subtype.val heq).symm) hbc h1b h1c h.1 h.2
  -- Symmetric reduction: given u_keep, u_del ∈ {u₁, u₂} distinct and w_t ∈ {w // w ≠ w₀} with
  -- G.adj u_del w_t, G.adj u_del w₀, G.adj u_keep w₀, ∀ w ∈ NH, w ≠ w_t → G.adj u_keep w, ¬ H.adj ⟨u₀, hu0_ne2⟩ w_t:
  have finish : ∀ (uk ud : U) (hneq : uk ≠ ud) (wt : {w : W // w ≠ w₀}),
      (uk = u₁ ∧ ud = u₂ ∨ uk = u₂ ∧ ud = u₁) →
      G.adj ud wt.val → G.adj ud w₀ → G.adj uk w₀ →
      (∀ w : {w : W // w ≠ w₀}, H.adj ⟨u₁, hne⟩ w → w ≠ wt → G.adj uk w.val) →
      ¬ H.adj ⟨u₀, hu0_ne2⟩ wt → False := by
    intro uk ud hneq wt hpair hud_wt hud_w0 huk_w0 huk_rest hnot_u0_wt
    have hu0_ne_ud : u₀ ≠ ud := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    -- Form spanning subgraph G₁ of G where ud has ONLY neighbors wt.val and w₀
    let G₁ : BipGraph U W :=
      { adj := fun u w ↦ if u = ud then w = wt.val ∨ w = w₀ else G.adj u w
        decAdj := fun u w ↦ inferInstance }
    have hcs1 : ConformalSubgraph G₁ G := conformalSubgraph_of_adj_imp (fun u w h ↦ by
      dsimp only [G₁] at h; split_ifs at h with hu
      · subst hu; rcases h with rfl | rfl <;> assumption
      · exact h)
    have hdegU1 : HasDegTwoU G₁ ud wt.val w₀ := ⟨wt.prop, fun w ↦ by simp [G₁]⟩
    let B := bicontractU G₁ ud wt.val w₀
    -- Bijection U(H) = {u // u ≠ u₂} ≃ U(B) = {u // u ≠ ud}, mapping ⟨u₁, hne⟩ ↦ ⟨uk, hneq⟩
    let eU : {u : U // u ≠ u₂} ≃ {u : U // u ≠ ud} :=
      { toFun := fun u ↦ if h : u.val = u₁ then ⟨uk, hneq⟩ else ⟨u.val, by
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact u.prop
          · exact h⟩
        invFun := fun u ↦ if h : u.val = uk then ⟨u₁, hne⟩ else ⟨u.val, by
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact u.prop
          · exact h⟩
        left_inv := fun u ↦ by
          apply Subtype.ext; dsimp only
          by_cases h : u.val = u₁
          · simp [h]
          · have h' : u.val ≠ uk := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h; exact u.prop
            simp [h, h']
        right_inv := fun u ↦ by
          apply Subtype.ext; dsimp only
          by_cases h : u.val = uk
          · simp [h]
          · have h' : u.val ≠ u₁ := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h; exact u.prop
            simp [h, h'] }
    -- Embed addEdge H ⟨u₀, hu0_ne2⟩ wt into B via eU and id on {w // w ≠ w₀}
    have hcs2 : ConformalSubgraph (addEdge H ⟨u₀, hu0_ne2⟩ wt) B :=
      { ιU := eU.toEmbedding
        ιW := Function.Embedding.refl {w : W // w ≠ w₀}
        map_adj := fun u w hadj_add ↦ by
          change if w.val = wt.val then G₁.adj (eU u).val wt.val ∨ G₁.adj (eU u).val w₀ else G₁.adj (eU u).val w.val
          have hne_ud : (eU u).val ≠ ud := (eU u).prop
          rcases hadj_add with hH | ⟨hu_eq, hw_eq⟩
          · by_cases hu1 : u.val = u₁
            · have heU1 : (eU u).val = uk := by simp [eU, hu1]
              rw [heU1]
              split_ifs with hwt
              · right; simp [G₁, hneq, huk_w0]
              · simp only [G₁, if_neg hneq]
                exact huk_rest w ((Subtype.ext hu1 : u = ⟨u₁, hne⟩) ▸ hH) (fun h ↦ hwt (congrArg Subtype.val h))
            · have heU2 : (eU u).val = u.val := by simp [eU, hu1]
              have hG_uw : G.adj u.val w.val := by
                have := hH; simp [H, bicontractW, deleteEdge, hu1] at this; exact this.1
              have hu_ne_ud : u.val ≠ ud := heU2 ▸ hne_ud
              rw [heU2]
              split_ifs with hwt
              · left; simp [G₁, hu_ne_ud, ← hwt, hG_uw]
              · simp [G₁, hu_ne_ud, hG_uw]
          · subst hu_eq; subst hw_eq
            have heU0 : (eU ⟨u₀, hu0_ne2⟩).val = u₀ := by simp [eU, hu0_ne1]
            rw [heU0]; simp [G₁, hu0_ne_ud, hadj]
        M_rest :=
          { toFun := fun u ↦ (u.prop ⟨eU.symm u.val, by simp⟩).elim
            invFun := fun w ↦ (w.prop ⟨w.val, rfl⟩).elim
            left_inv := fun u ↦ (u.prop ⟨eU.symm u.val, by simp⟩).elim
            right_inv := fun w ↦ (w.prop ⟨w.val, rfl⟩).elim }
        M_rest_adj := fun u ↦ (u.prop ⟨eU.symm u.val, by simp⟩).elim }
    have hm : HasMatchingMinor (addEdge H ⟨u₀, hu0_ne2⟩ wt) G :=
      HasMatchingMinor.trans (HasMatchingMinor.conformal hcs2)
        (HasMatchingMinor.trans (HasMatchingMinor.bicontractU G₁ ud wt.val w₀ hdegU1)
          (HasMatchingMinor.conformal hcs1))
    exact not_pfaffian_addEdge_of_iso_heawood e hnot_u0_wt
      (hasBipartitePfaffianSigning_of_matchingMinor hm hpf)
  rcases hnotboth with hnb | hnc
  · refine finish u₂ u₁ hne.symm wb (Or.inr ⟨rfl, rfl⟩) (Finset.mem_filter.mp hwb1).2 h1w0 h2w0 (fun w hw hne_wb ↦ ?_) hnb
    have hw_mem : w ∈ ({wa, wb, wc} : Finset {w : W // w ≠ w₀}) := hNH_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
    rcases hw_mem with rfl | rfl | rfl
    · exact (Finset.mem_filter.mp hwa2).2
    · exact (hne_wb rfl).elim
    · exact (Finset.mem_filter.mp hwc2).2
  · refine finish u₁ u₂ hne wc (Or.inl ⟨rfl, rfl⟩) (Finset.mem_filter.mp hwc2).2 h2w0 h1w0 (fun w hw hne_wc ↦ ?_) hnc
    have hw_mem : w ∈ ({wa, wb, wc} : Finset {w : W // w ≠ w₀}) := hNH_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
    rcases hw_mem with rfl | rfl | rfl
    · exact (Finset.mem_filter.mp hwa1).2
    · exact (Finset.mem_filter.mp hwb1).2
    · exact (hne_wc rfl).elim


/-- Helper: BipGraph.Iso from HeawoodGraph.toBipGraph.dual to HeawoodGraph.toBipGraph. -/
def heawoodGraph_toBipGraph_iso_dual :
    BipGraph.Iso HeawoodGraph.toBipGraph.dual HeawoodGraph.toBipGraph where
  eU := heawoodGraph_iso_dual.eU
  eW := heawoodGraph_iso_dual.eW
  map_adj := heawoodGraph_iso_dual.map_adj

/-- Helper for delBicontractU: exact dual of delBicontractW. -/
private theorem not_pfaffian_of_delBicontractU_iso_heawood
    {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {G : BipGraph U W} {u₀ : U} {w₀ w₁ w₂ : W}
    (hbr : G.IsBrace) (hadj : G.adj u₀ w₀)
    (hdeg : HasDegTwoU (deleteEdge G u₀ w₀) u₀ w₁ w₂)
    (e : HeawoodGraph.toBipGraph.Iso (bicontractU (deleteEdge G u₀ w₀) u₀ w₁ w₂)) :
    ¬ HasBipartitePfaffianSigning G := by
  intro hpf
  have hbr_d : G.dual.IsBrace := isBrace_dual hbr
  have hpf_d : HasBipartitePfaffianSigning G.dual := hasBipartitePfaffianSigning_dual.mp hpf
  have hdeg_d : HasDegTwoW (deleteEdge G.dual w₀ u₀) u₀ w₁ w₂ := by
    refine ⟨hdeg.1, fun w ↦ ?_⟩
    simpa [deleteEdge, BipGraph.dual, and_comm] using hdeg.2 w
  have e_d : HeawoodGraph.toBipGraph.Iso (bicontractW (deleteEdge G.dual w₀ u₀) u₀ w₁ w₂) :=
    bipGraphIso_trans (bipGraphIso_symm heawoodGraph_toBipGraph_iso_dual)
      (bipGraphIso_trans (bipGraphIso_dual e)
        { eU := Equiv.refl _
          eW := Equiv.refl _
          map_adj := fun w u ↦ by
            change (if w.val = w₁ then (G.adj u.val w₁ ∧ ¬(w₁ = w₀ ∧ u.val = u₀)) ∨ (G.adj u.val w₂ ∧ ¬(w₂ = w₀ ∧ u.val = u₀)) else G.adj u.val w.val ∧ ¬(w.val = w₀ ∧ u.val = u₀)) ↔
              (if w.val = w₁ then (G.adj u.val w₁ ∧ ¬(u.val = u₀ ∧ w₁ = w₀)) ∨ (G.adj u.val w₂ ∧ ¬(u.val = u₀ ∧ w₂ = w₀)) else G.adj u.val w.val ∧ ¬(u.val = u₀ ∧ w.val = w₀))
            simp [and_comm] })
  exact not_pfaffian_of_delBicontractW_iso_heawood hbr_d hadj hdeg_d e_d hpf_d

/-- Finset 2-element cover helper: if A, B are nonempty with A ∪ B = S and |S| = 2,
there exists z ∈ B such that S.erase z ⊆ A. -/
private lemma finset_two_cover {α : Type*} [DecidableEq α] {A B S : Finset α}
    (hunion : A ∪ B = S) (hS : S.card = 2) (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ z ∈ B, ∀ x ∈ S, x ≠ z → x ∈ A := by
  rcases Finset.card_eq_two.mp hS with ⟨x, y, hxy, rfl⟩
  have hx : x ∈ A ∨ x ∈ B := by rw [← Finset.mem_union, hunion]; simp
  have hy : y ∈ A ∨ y ∈ B := by rw [← Finset.mem_union, hunion]; simp
  by_cases hyB : y ∈ B
  · by_cases hxA : x ∈ A
    · refine ⟨y, hyB, fun t ht hty ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl; exact hxA; exact (hty rfl).elim
    · have hxB : x ∈ B := hx.resolve_left hxA
      have hyA : y ∈ A := by
        rcases hA with ⟨a, ha⟩
        have haS : a ∈ ({x, y} : Finset α) := hunion ▸ Finset.mem_union_left B ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at haS
        rcases haS with rfl | rfl; exact (hxA ha).elim; exact ha
      refine ⟨x, hxB, fun t ht htx ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl; exact (htx rfl).elim; exact hyA
  · have hyA : y ∈ A := hy.resolve_right hyB
    have hxB : x ∈ B := by
      rcases hB with ⟨b, hb⟩
      have hbS : b ∈ ({x, y} : Finset α) := hunion ▸ Finset.mem_union_right A hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hbS
      rcases hbS with rfl | rfl; exact hb; exact (hyB hb).elim
    refine ⟨x, hxB, fun t ht htx ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl; exact (htx rfl).elim; exact hyA

set_option maxHeartbeats 400000 in
private theorem delBicontractBoth_finish
    {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (hadj : G.adj u₀ w₀)
    (hneU : u₁ ≠ u₂) (hu₀ : u₀ ≠ u₂) (hu0_ne1 : u₀ ≠ u₁)
    (w₁ w₂ : {w : W // w ≠ w₀}) (hneW : w₁ ≠ w₂)
    (h1w0 : G.adj u₁ w₀) (h2w0 : G.adj u₂ w₀)
    (hu0_w1 : G.adj u₀ w₁.val) (hu0_w2 : G.adj u₀ w₂.val)
    (e : HeawoodGraph.toBipGraph.Iso
      (bicontractU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂))
    (hpf : HasBipartitePfaffianSigning G)
    (uk ud : U) (hneqU : uk ≠ ud) (wk wd : {w : W // w ≠ w₀}) (hneqW : wk ≠ wd)
    (ut : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) (wt : {w : {w : W // w ≠ w₀} // w ≠ w₂})
    (hpairU : uk = u₁ ∧ ud = u₂ ∨ uk = u₂ ∧ ud = u₁)
    (hpairW : wk = w₁ ∧ wd = w₂ ∨ wk = w₂ ∧ wd = w₁)
    (huS_wt : (bicontractU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂).adj
      ⟨⟨u₁, hneU⟩, fun h ↦ hu0_ne1 (congrArg Subtype.val h).symm⟩ wt)
    (hut_wS : (bicontractU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂).adj
      ut ⟨w₁, hneW⟩)
    (hnot_ut_wt : ¬ (bicontractU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂).adj ut wt)
    (hstar_adj : (bicontractU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂).adj
      ⟨⟨u₁, hneU⟩, fun h ↦ hu0_ne1 (congrArg Subtype.val h).symm⟩ ⟨w₁, hneW⟩ → G.adj uk wk.val)
    (hG_ud_wt : G.adj ud wt.val.val)
    (huk_rest : ∀ w : {w : {w : W // w ≠ w₀} // w ≠ w₂},
      (bicontractU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂).adj
        ⟨⟨u₁, hneU⟩, fun h ↦ hu0_ne1 (congrArg Subtype.val h).symm⟩ w →
      w ≠ wt → w ≠ ⟨w₁, hneW⟩ → G.adj uk w.val.val)
    (hG_ut_wd : G.adj ut.val.val wd.val)
    (hwk_rest : ∀ u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩},
      (bicontractU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂).adj u ⟨w₁, hneW⟩ →
      u ≠ ut → u ≠ ⟨⟨u₁, hneU⟩, fun h ↦ hu0_ne1 (congrArg Subtype.val h).symm⟩ → G.adj u.val.val wk.val) :
    False := by
  letI := G.decAdj
  let G' := deleteEdge G u₀ w₀
  let H₁ := bicontractW G' w₀ u₁ u₂
  let H := bicontractU H₁ ⟨u₀, hu₀⟩ w₁ w₂
  let uStar : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u₁, hneU⟩, fun h ↦ hu0_ne1 (congrArg Subtype.val h).symm⟩
  let wStar : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hneW⟩
  have hut_ne_uS : ut ≠ uStar := fun h ↦ hnot_ut_wt (h ▸ huS_wt)
  have hwt_ne_wS : wt ≠ wStar := fun h ↦ hnot_ut_wt (h ▸ hut_wS)
  have hut_ne_u1 : ut.val.val ≠ u₁ := fun h ↦ hut_ne_uS (Subtype.ext (Subtype.ext h))
  have hut_ne_u2 : ut.val.val ≠ u₂ := ut.val.prop
  have hut_ne_u0 : ut.val.val ≠ u₀ := fun h ↦ ut.prop (Subtype.ext h)
  have hwt_ne_w1 : wt.val.val ≠ w₁.val := fun h ↦ hwt_ne_wS (Subtype.ext (Subtype.ext h))
  have hwt_ne_w2 : wt.val.val ≠ w₂.val := fun h ↦ wt.prop (Subtype.ext h)
  have hwt_ne_w0 : wt.val.val ≠ w₀ := wt.val.prop
  have hG_ud_w0 : G.adj ud w₀ := by rcases hpairU with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hG_uk_w0 : G.adj uk w₀ := by rcases hpairU with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hG_u0_wd : G.adj u₀ wd.val := by rcases hpairW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hG_u0_wk : G.adj u₀ wk.val := by rcases hpairW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hu0_ne_ud : u₀ ≠ ud := by rcases hpairU with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hu0_ne_uk : u₀ ≠ uk := by rcases hpairU with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hut_ne_ud : ut.val.val ≠ ud := by rcases hpairU with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hut_ne_uk : ut.val.val ≠ uk := by rcases hpairU with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hwt_ne_wd : wt.val.val ≠ wd.val := by rcases hpairW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hwt_ne_wk : wt.val.val ≠ wk.val := by rcases hpairW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hneqW_val : wk.val ≠ wd.val := fun h ↦ hneqW (Subtype.ext h)
  let G₁ : BipGraph U W :=
    { adj := fun u w ↦
        if u = ud then w = wt.val.val ∨ w = w₀
        else if w = wd.val then u = ut.val.val ∨ u = u₀
        else G.adj u w
      decAdj := fun u w ↦ inferInstance }
  have hcs1 : ConformalSubgraph G₁ G := conformalSubgraph_of_adj_imp (fun u w h ↦ by
    dsimp only [G₁] at h; split_ifs at h with hu hw
    · subst hu; rcases h with rfl | rfl <;> assumption
    · subst hw; rcases h with rfl | rfl <;> assumption
    · exact h)
  have hdegU1 : HasDegTwoU G₁ ud wt.val.val w₀ := ⟨hwt_ne_w0, fun w ↦ by simp [G₁]⟩
  let B₁ := bicontractU G₁ ud wt.val.val w₀
  have hdegW1 : HasDegTwoW B₁ ⟨wd.val, wd.prop⟩ ⟨ut.val.val, hut_ne_ud⟩ ⟨u₀, hu0_ne_ud⟩ := by
    refine ⟨fun h ↦ hut_ne_u0 (congrArg Subtype.val h), fun u ↦ ?_⟩
    have hne_wt : wd.val ≠ wt.val.val := hwt_ne_wd.symm
    change (if wd.val = wt.val.val then G₁.adj u.val wt.val.val ∨ G₁.adj u.val w₀ else G₁.adj u.val wd.val) ↔
      u = ⟨ut.val.val, hut_ne_ud⟩ ∨ u = ⟨u₀, hu0_ne_ud⟩
    rw [if_neg hne_wt]; simp [G₁, u.prop, Subtype.ext_iff]
  let B₂ := bicontractW B₁ ⟨wd.val, wd.prop⟩ ⟨ut.val.val, hut_ne_ud⟩ ⟨u₀, hu0_ne_ud⟩
  let eU : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ≃ {u : {u : U // u ≠ ud} // u ≠ ⟨u₀, hu0_ne_ud⟩} :=
    { toFun := fun u ↦
        if h : u.val.val = u₁ then ⟨⟨uk, hneqU⟩, fun heq ↦ hu0_ne_uk (congrArg Subtype.val heq).symm⟩
        else ⟨⟨u.val.val, by rcases hpairU with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact u.val.prop; exact h⟩,
          fun heq ↦ u.prop (Subtype.ext (congrArg Subtype.val heq : u.val.val = u₀))⟩
      invFun := fun u ↦
        if h : u.val.val = uk then uStar
        else ⟨⟨u.val.val, by rcases hpairU with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact u.val.prop; exact h⟩,
          fun heq ↦ u.prop (Subtype.ext (congrArg Subtype.val heq : u.val.val = u₀))⟩
      left_inv := fun u ↦ by
        apply Subtype.ext; apply Subtype.ext; dsimp only
        by_cases h : u.val.val = u₁
        · simp [h, uStar]
        · have h' : u.val.val ≠ uk := by rcases hpairU with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h; exact u.val.prop
          simp [h, h']
      right_inv := fun u ↦ by
        apply Subtype.ext; apply Subtype.ext; dsimp only
        by_cases h : u.val.val = uk
        · simp [h, uStar]
        · have h' : u.val.val ≠ u₁ := by rcases hpairU with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h; exact u.val.prop
          simp [h, h'] }
  let eW : {w : {w : W // w ≠ w₀} // w ≠ w₂} ≃ {w : {w : W // w ≠ w₀} // w ≠ ⟨wd.val, wd.prop⟩} :=
    { toFun := fun w ↦
        if h : w.val = w₁ then ⟨wk, fun heq ↦ hneqW_val (congrArg Subtype.val heq)⟩
        else ⟨w.val, by rcases hpairW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact w.prop; exact h⟩
      invFun := fun w ↦
        if h : w.val = wk then wStar
        else ⟨w.val, by rcases hpairW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact w.prop; exact h⟩
      left_inv := fun w ↦ by
        apply Subtype.ext; apply Subtype.ext; dsimp only
        by_cases h : w.val = w₁
        · simp [h, wStar]
        · have h' : w.val ≠ wk := by rcases hpairW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h; exact w.prop
          simp [h, h']
      right_inv := fun w ↦ by
        apply Subtype.ext; apply Subtype.ext; dsimp only
        by_cases h : w.val = wk
        · simp [h, wStar]
        · have h' : w.val ≠ w₁ := by rcases hpairW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h; exact w.prop
          simp [h, h'] }
  have heU_pos : ∀ u, u.val.val = u₁ → (eU u).val.val = uk := fun u h ↦ by
    dsimp only [eU, Equiv.coe_fn_mk]; rw [dif_pos h]
  have heU_neg : ∀ u, u.val.val ≠ u₁ → (eU u).val.val = u.val.val := fun u h ↦ by
    dsimp only [eU, Equiv.coe_fn_mk]; rw [dif_neg h]
  have heW_pos : ∀ w, w.val = w₁ → (eW w).val.val = wk.val := fun w h ↦ by
    dsimp only [eW, Equiv.coe_fn_mk]; rw [dif_pos h]
  have heW_neg : ∀ w, w.val ≠ w₁ → (eW w).val.val = w.val.val := fun w h ↦ by
    dsimp only [eW, Equiv.coe_fn_mk]; rw [dif_neg h]
  have hwt_val_ne_w1 : wt.val ≠ w₁ := fun h ↦ hwt_ne_w1 (congrArg Subtype.val h)
  have hG1_adj : ∀ u w, G₁.adj u w ↔
      (if u = ud then w = wt.val.val ∨ w = w₀
       else if w = wd.val then u = ut.val.val ∨ u = u₀
       else G.adj u w) := fun _ _ ↦ Iff.rfl
  have hB1_adj : ∀ (u : {u : U // u ≠ ud}) (w : {w : W // w ≠ w₀}), B₁.adj u w ↔
      (if w.val = wt.val.val then G₁.adj u.val wt.val.val ∨ G₁.adj u.val w₀ else G₁.adj u.val w.val) := by
    intro u w
    change (if w.val = wt.val.val then G₁.adj u.val wt.val.val ∨ G₁.adj u.val w₀ else G₁.adj u.val w.val) ↔ _
    rfl
  have hB2_adj : ∀ (u : {u : {u : U // u ≠ ud} // u ≠ ⟨u₀, hu0_ne_ud⟩})
      (w : {w : {w : W // w ≠ w₀} // w ≠ ⟨wd.val, wd.prop⟩}), B₂.adj u w ↔
      (if u.val = ⟨ut.val.val, hut_ne_ud⟩ then B₁.adj ⟨ut.val.val, hut_ne_ud⟩ w.val ∨ B₁.adj ⟨u₀, hu0_ne_ud⟩ w.val else B₁.adj u.val w.val) :=
    fun _ _ ↦ Iff.rfl
  have hcs2 : ConformalSubgraph (addEdge H ut wt) B₂ :=
    { ιU := eU.toEmbedding
      ιW := eW.toEmbedding
      map_adj := fun u w hadj_add ↦ by
        have hne_ud : (eU u).val.val ≠ ud := (eU u).val.prop
        have hne_wd : (eW w).val.val ≠ wd.val := fun h ↦ (eW w).prop (Subtype.ext h)
        rw [Equiv.toEmbedding_apply, Equiv.toEmbedding_apply, hB2_adj]
        rcases hadj_add with hH | ⟨hu_eq, hw_eq⟩
        · by_cases hu1 : u.val.val = u₁
          · have hu_eq_uS : u = uStar := Subtype.ext (Subtype.ext hu1)
            have heU1 : (eU u).val = ⟨uk, hneqU⟩ := Subtype.ext (heU_pos u hu1)
            have heU1_ne_ut : (eU u).val ≠ ⟨ut.val.val, hut_ne_ud⟩ := fun h ↦
              hut_ne_uk ((congrArg Subtype.val h).symm.trans (congrArg Subtype.val heU1))
            rw [if_neg heU1_ne_ut, heU1, hB1_adj]
            by_cases hwt_eq : w = wt
            · rw [hwt_eq, heW_neg wt hwt_val_ne_w1, if_pos rfl]; right
              rw [hG1_adj, if_neg hneqU, if_neg wd.prop.symm]; exact hG_uk_w0
            · have heW_ne_wt : (eW w).val.val ≠ wt.val.val := by
                by_cases hw1 : w.val = w₁
                · rw [heW_pos w hw1]; exact hwt_ne_wk.symm
                · rw [heW_neg w hw1]; intro h; exact hwt_eq (Subtype.ext (Subtype.ext h))
              rw [if_neg heW_ne_wt]
              by_cases hw1 : w.val = w₁
              · have hw_eq_wS : w = wStar := Subtype.ext hw1
                rw [heW_pos w hw1, hG1_adj, if_neg hneqU, if_neg hneqW_val]
                exact hstar_adj (by rw [hu_eq_uS, hw_eq_wS] at hH; exact hH)
              · have hw_ne_wS : w ≠ wStar := fun h ↦ hw1 (congrArg Subtype.val h)
                have heW_val := heW_neg w hw1
                rw [heW_val, hG1_adj, if_neg hneqU, if_neg (heW_val ▸ hne_wd)]
                exact huk_rest w (by rw [hu_eq_uS] at hH; exact hH) hwt_eq hw_ne_wS
          · have hu_ne_uS : u ≠ uStar := fun h ↦ hu1 (congrArg (fun z ↦ z.val.val) h)
            have heU_val := heU_neg u hu1
            by_cases hw1 : w.val = w₁
            · have hw_eq_wS : w = wStar := Subtype.ext hw1
              have heW_wk := heW_pos w hw1
              by_cases hut_eq : u = ut
              · have heU_ut : (eU u).val = ⟨ut.val.val, hut_ne_ud⟩ := Subtype.ext (heU_val.trans (congrArg (fun z ↦ z.val.val) hut_eq))
                rw [if_pos heU_ut]; right
                rw [hB1_adj, heW_wk, if_neg hwt_ne_wk.symm, hG1_adj, if_neg hu0_ne_ud, if_neg hneqW_val]
                exact hG_u0_wk
              · have heU_ne_ut : (eU u).val ≠ ⟨ut.val.val, hut_ne_ud⟩ := fun h ↦
                  hut_eq (Subtype.ext (Subtype.ext (heU_val.symm.trans (congrArg Subtype.val h))))
                rw [if_neg heU_ne_ut, hB1_adj, heW_wk, if_neg hwt_ne_wk.symm, heU_val, hG1_adj,
                  if_neg (heU_val ▸ hne_ud), if_neg hneqW_val]
                exact hwk_rest u (by rw [hw_eq_wS] at hH; exact hH) hut_eq hu_ne_uS
            · have hG_uw : G.adj u.val.val w.val.val := by
                have := hH; simp only [H, bicontractU, H₁, bicontractW, G', deleteEdge, BipGraph.dual, if_neg hu1, if_neg hw1] at this; exact this.1
              have heW_val := heW_neg w hw1
              have hB1 : B₁.adj (eU u).val (eW w).val := by
                rw [hB1_adj, heU_val, heW_val]
                split_ifs with hwt_v
                · left; rw [hG1_adj, if_neg (heU_val ▸ hne_ud), if_neg hwt_ne_wd]; exact hwt_v ▸ hG_uw
                · rw [hG1_adj, if_neg (heU_val ▸ hne_ud), if_neg (heW_val ▸ hne_wd)]; exact hG_uw
              split_ifs with hut_e
              · left; exact hut_e ▸ hB1
              · exact hB1
        · rw [hu_eq, hw_eq]
          have heU_ut : (eU ut).val = ⟨ut.val.val, hut_ne_ud⟩ := Subtype.ext (heU_neg ut hut_ne_u1)
          rw [if_pos heU_ut]; right
          rw [hB1_adj, heW_neg wt hwt_val_ne_w1, if_pos rfl]; right
          rw [hG1_adj, if_neg hu0_ne_ud, if_neg wd.prop.symm]; exact hadj
      M_rest :=
        { toFun := fun u ↦ (u.prop ⟨eU.symm u.val, eU.apply_symm_apply u.val⟩).elim
          invFun := fun w ↦ (w.prop ⟨eW.symm w.val, eW.apply_symm_apply w.val⟩).elim
          left_inv := fun u ↦ (u.prop ⟨eU.symm u.val, eU.apply_symm_apply u.val⟩).elim
          right_inv := fun w ↦ (w.prop ⟨eW.symm w.val, eW.apply_symm_apply w.val⟩).elim }
      M_rest_adj := fun u ↦ (u.prop ⟨eU.symm u.val, eU.apply_symm_apply u.val⟩).elim }
  have hm : HasMatchingMinor (addEdge H ut wt) G :=
    HasMatchingMinor.trans (HasMatchingMinor.conformal hcs2)
      (HasMatchingMinor.trans (HasMatchingMinor.bicontractW B₁ ⟨wd.val, wd.prop⟩ ⟨ut.val.val, hut_ne_ud⟩ ⟨u₀, hu0_ne_ud⟩ hdegW1)
        (HasMatchingMinor.trans (HasMatchingMinor.bicontractU G₁ ud wt.val.val w₀ hdegU1)
          (HasMatchingMinor.conformal hcs1)))
  exact not_pfaffian_addEdge_of_iso_heawood e hnot_ut_wt
    (hasBipartitePfaffianSigning_of_matchingMinor hm hpf)

set_option maxHeartbeats 400000 in
/-- Helper for delBicontractBoth: if G is a brace and
bicontractU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂ ≅ HeawoodGraph,
then ¬ HasBipartitePfaffianSigning G. -/
private theorem not_pfaffian_of_delBicontractBoth_iso_heawood
    {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (hbr : G.IsBrace) (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hu₀ : u₀ ≠ u₂)
    (w₁ w₂ : {w : W // w ≠ w₀})
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (e : HeawoodGraph.toBipGraph.Iso
      (bicontractU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)) :
    ¬ HasBipartitePfaffianSigning G := by
  intro hpf
  letI := G.decAdj
  let G' := deleteEdge G u₀ w₀
  let H₁ := bicontractW G' w₀ u₁ u₂
  let H := bicontractU H₁ ⟨u₀, hu₀⟩ w₁ w₂
  have hneU : u₁ ≠ u₂ := hdegW.1
  have hneW : w₁ ≠ w₂ := hdegU.1
  have h1w0 : G.adj u₁ w₀ := ((hdegW.2 u₁).mpr (Or.inl rfl)).1
  have h2w0 : G.adj u₂ w₀ := ((hdegW.2 u₂).mpr (Or.inr rfl)).1
  have hu0_ne1 : u₀ ≠ u₁ := fun h ↦ ((hdegW.2 u₁).mpr (Or.inl rfl)).2 ⟨h.symm, rfl⟩
  have hu0_w1 : G.adj u₀ w₁.val := by
    have h := (hdegU.2 w₁).mpr (Or.inl rfl)
    simpa [H₁, bicontractW, G', deleteEdge, hu0_ne1, w₁.prop] using h
  have hu0_w2 : G.adj u₀ w₂.val := by
    have h := (hdegU.2 w₂).mpr (Or.inr rfl)
    simpa [H₁, bicontractW, G', deleteEdge, hu0_ne1, w₂.prop] using h
  have hu0_nbrs : ∀ w : W, G.adj u₀ w ↔ w = w₀ ∨ w = w₁.val ∨ w = w₂.val := by
    intro w
    by_cases hw0 : w = w₀
    · subst hw0; simp [hadj]
    · have hiff := hdegU.2 ⟨w, hw0⟩
      have hiff' : G.adj u₀ w ↔ (⟨w, hw0⟩ : {w : W // w ≠ w₀}) = w₁ ∨ (⟨w, hw0⟩ : {w : W // w ≠ w₀}) = w₂ := by
        simpa [H₁, bicontractW, G', deleteEdge, hu0_ne1, hw0] using hiff
      rw [hiff']; simp [Subtype.ext_iff, hw0]
  have hw0_nbrs : ∀ u : U, G.adj u w₀ ↔ u = u₀ ∨ u = u₁ ∨ u = u₂ := by
    intro u
    by_cases hu0' : u = u₀
    · subst hu0'; simp [hadj]
    · have hiff := hdegW.2 u
      simpa [G', deleteEdge, hu0'] using hiff
  have hcardH : Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} = 7 :=
    (Fintype.card_congr e.eU).symm.trans (by simp)
  have hcardH1 : Fintype.card {u : U // u ≠ u₂} = 8 := by
    have hpos : 0 < Fintype.card {u : U // u ≠ u₂} := Fintype.card_pos_iff.mpr ⟨⟨u₀, hu₀⟩⟩
    have hsub : Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} = Fintype.card {u : U // u ≠ u₂} - 1 := by
      simpa [Fintype.card_subtype_eq] using Fintype.card_subtype_compl (fun u : {u : U // u ≠ u₂} ↦ u = ⟨u₀, hu₀⟩)
    omega
  have hcardU : Fintype.card U = 9 := by
    have hpos : 0 < Fintype.card U := Fintype.card_pos_iff.mpr ⟨u₂⟩
    have hsub : Fintype.card {u : U // u ≠ u₂} = Fintype.card U - 1 := by
      simpa [Fintype.card_subtype_eq] using Fintype.card_subtype_compl (fun u : U ↦ u = u₂)
    omega
  have hcardW : Fintype.card W = 9 := hbr.1.symm.trans hcardU
  let uStar : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u₁, hneU⟩, fun h ↦ hu0_ne1 (congrArg Subtype.val h).symm⟩
  let wStar : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hneW⟩
  let projW_adj (u : U) (w : {w : {w : W // w ≠ w₀} // w ≠ w₂}) : Prop :=
    if w.val = w₁ then G.adj u w₁.val ∨ G.adj u w₂.val else G.adj u w.val.val
  let N₁' : Finset {w : {w : W // w ≠ w₀} // w ≠ w₂} := Finset.univ.filter (fun w ↦ projW_adj u₁ w)
  let N₂' : Finset {w : {w : W // w ≠ w₀} // w ≠ w₂} := Finset.univ.filter (fun w ↦ projW_adj u₂ w)
  let NH_u : Finset {w : {w : W // w ≠ w₀} // w ≠ w₂} := Finset.univ.filter (fun w ↦ H.adj uStar w)
  have hNH_u_eq : N₁' ∪ N₂' = NH_u := by
    ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, N₁', N₂', NH_u, projW_adj, H, bicontractU, H₁, bicontractW, G', deleteEdge, uStar, BipGraph.dual]
    split_ifs with hw1
    · simp [w₁.prop, w₂.prop]; tauto
    · simp [w.val.prop]
  have hNH_u_card : NH_u.card = 3 := degU_eq_three_of_iso_heawood e uStar
  have hex_outW : ∀ (ui : U), ui ≠ u₀ → ∃ w : W, w ≠ w₀ ∧ w ≠ w₁.val ∧ w ≠ w₂.val ∧ G.adj ui w := by
    intro ui hui_ne
    have hbr2 := hbr.2 {u₀, ui} (by simp) (by rw [Finset.card_pair hui_ne.symm]; omega)
    rw [Finset.card_pair hui_ne.symm] at hbr2
    by_contra hno; push Not at hno
    have hsub : Finset.univ.filter (fun w : W ↦ ∃ u ∈ ({u₀, ui} : Finset U), G.adj u w) ⊆ {w₀, w₁.val, w₂.val} := by
      intro w hw; rcases (Finset.mem_filter.mp hw).2 with ⟨u, hu, hadj_uw⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with rfl | rfl
      · exact (hu0_nbrs w).mp hadj_uw
      · by_cases h0 : w = w₀; · exact Or.inl h0
        by_cases h1 : w = w₁.val; · exact Or.inr (Or.inl h1)
        by_cases h2 : w = w₂.val; · exact Or.inr (Or.inr h2)
        exact (hno w h0 h1 h2 hadj_uw).elim
    have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have hle2 := Finset.card_le_two (a := w₁.val) (b := w₂.val); omega
  have hN_ge2 : ∀ (ui : U), ui ≠ u₀ →
      2 ≤ (Finset.univ.filter (fun w : {w : {w : W // w ≠ w₀} // w ≠ w₂} ↦ projW_adj ui w)).card := by
    intro ui hui_ne
    rcases hex_outW ui hui_ne with ⟨w_out, hw0, hw1, hw2, hui_out⟩
    have hw_out_mem : (⟨⟨w_out, hw0⟩, fun h ↦ hw2 (congrArg Subtype.val h)⟩ : {w : {w : W // w ≠ w₀} // w ≠ w₂}) ∈
        Finset.univ.filter (fun w ↦ projW_adj ui w) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp [projW_adj, show (⟨w_out, hw0⟩ : {w : W // w ≠ w₀}) ≠ w₁ from fun h ↦ hw1 (congrArg Subtype.val h), hui_out]
    have h3 : 3 ≤ (Finset.univ.filter (fun w : W ↦ G.adj ui w)).card := degU_ge_three_of_isBrace hbr (by omega) ui
    have hex_other : ∃ w : W, w ≠ w₀ ∧ w ≠ w_out ∧ G.adj ui w := by
      by_contra hno; push Not at hno
      have hsub : Finset.univ.filter (fun w : W ↦ G.adj ui w) ⊆ {w₀, w_out} := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases h0 : w = w₀; · exact Or.inl h0
        by_cases ho : w = w_out; · exact Or.inr ho
        exact (hno w h0 ho (Finset.mem_filter.mp hw).2).elim
      have := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
    rcases hex_other with ⟨w_oth, hwo0, hwo_out, hui_oth⟩
    by_cases hwo2 : w_oth = w₂.val
    · have hwS_mem : wStar ∈ Finset.univ.filter (fun w ↦ projW_adj ui w) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; simp [projW_adj, wStar, hwo2 ▸ hui_oth]
      have hne_pair : wStar ≠ ⟨⟨w_out, hw0⟩, fun h ↦ hw2 (congrArg Subtype.val h)⟩ :=
        fun h ↦ hw1 (congrArg (fun z ↦ z.val.val) h).symm
      have hsub : ({wStar, ⟨⟨w_out, hw0⟩, fun h ↦ hw2 (congrArg Subtype.val h)⟩} : Finset _) ⊆
          Finset.univ.filter (fun w ↦ projW_adj ui w) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      calc 2 = ({wStar, ⟨⟨w_out, hw0⟩, fun h ↦ hw2 (congrArg Subtype.val h)⟩} : Finset _).card := (Finset.card_pair hne_pair).symm
        _ ≤ _ := Finset.card_le_card hsub
    · let wO : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨⟨w_oth, hwo0⟩, fun h ↦ hwo2 (congrArg Subtype.val h)⟩
      have hwO_mem : wO ∈ Finset.univ.filter (fun w ↦ projW_adj ui w) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [projW_adj, wO]; split_ifs with h1
        · left; exact (congrArg Subtype.val h1) ▸ hui_oth
        · exact hui_oth
      have hne_pair : wO ≠ ⟨⟨w_out, hw0⟩, fun h ↦ hw2 (congrArg Subtype.val h)⟩ :=
        fun h ↦ hwo_out (congrArg (fun z ↦ z.val.val) h)
      have hsub : ({wO, ⟨⟨w_out, hw0⟩, fun h ↦ hw2 (congrArg Subtype.val h)⟩} : Finset _) ⊆
          Finset.univ.filter (fun w ↦ projW_adj ui w) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      calc 2 = ({wO, ⟨⟨w_out, hw0⟩, fun h ↦ hw2 (congrArg Subtype.val h)⟩} : Finset _).card := (Finset.card_pair hne_pair).symm
        _ ≤ _ := Finset.card_le_card hsub
  let projU_adj (u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) (w : W) : Prop :=
    if u.val.val = u₁ then G.adj u₁ w ∨ G.adj u₂ w else G.adj u.val.val w
  let M₁' : Finset {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := Finset.univ.filter (fun u ↦ projU_adj u w₁.val)
  let M₂' : Finset {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := Finset.univ.filter (fun u ↦ projU_adj u w₂.val)
  let NH_w : Finset {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := Finset.univ.filter (fun u ↦ H.adj u wStar)
  have hNH_w_eq : M₁' ∪ M₂' = NH_w := by
    ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, M₁', M₂', NH_w, projU_adj, H, bicontractU, H₁, bicontractW, G', deleteEdge, wStar, BipGraph.dual]
    split_ifs with hu1
    · simp [w₁.prop, w₂.prop]
    · simp [w₁.prop, w₂.prop]
  have hNH_w_card : NH_w.card = 3 := degW_eq_three_of_iso_heawood e wStar
  have hbr_d : G.dual.IsBrace := isBrace_dual hbr
  have hex_outU : ∀ (wi : {w : W // w ≠ w₀}), ∃ u : U, u ≠ u₀ ∧ u ≠ u₁ ∧ u ≠ u₂ ∧ G.adj u wi.val := by
    intro wi
    have hbr2 := hbr_d.2 {w₀, wi.val} (by simp) (by rw [Finset.card_pair wi.prop.symm, hcardW]; omega)
    rw [Finset.card_pair wi.prop.symm] at hbr2
    by_contra hno; push Not at hno
    let S := Finset.univ.filter (fun u : U ↦ ∃ w ∈ ({w₀, wi.val} : Finset W), G.adj u w)
    have hbr2' : 2 + 2 ≤ S.card := by simpa [S, BipGraph.dual] using hbr2
    have hsub : S ⊆ {u₀, u₁, u₂} := by
      intro u hu; rcases (Finset.mem_filter.mp hu).2 with ⟨w, hw, hadj_uw⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw with rfl | rfl
      · exact (hw0_nbrs u).mp hadj_uw
      · by_cases h0 : u = u₀; · exact Or.inl h0
        by_cases h1 : u = u₁; · exact Or.inr (Or.inl h1)
        by_cases h2 : u = u₂; · exact Or.inr (Or.inr h2)
        exact (hno u h0 h1 h2 hadj_uw).elim
    have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have hle2 := Finset.card_le_two (a := u₁) (b := u₂); omega
  have hM_ge2 : ∀ (wi : {w : W // w ≠ w₀}),
      2 ≤ (Finset.univ.filter (fun u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ projU_adj u wi.val)).card := by
    intro wi
    rcases hex_outU wi with ⟨u_out, hu0', hu1', hu2', hwi_out⟩
    have hu_out_mem : (⟨⟨u_out, hu2'⟩, fun h ↦ hu0' (congrArg Subtype.val h)⟩ : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) ∈
        Finset.univ.filter (fun u ↦ projU_adj u wi.val) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; simp [projU_adj, hu1', hwi_out]
    have h3 : 3 ≤ (Finset.univ.filter (fun u : U ↦ G.adj u wi.val)).card := degU_ge_three_of_isBrace hbr_d (by rw [hcardW]; omega) wi.val
    have hex_other : ∃ u : U, u ≠ u₀ ∧ u ≠ u_out ∧ G.adj u wi.val := by
      by_contra hno; push Not at hno
      have hsub : Finset.univ.filter (fun u : U ↦ G.adj u wi.val) ⊆ {u₀, u_out} := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases h0 : u = u₀; · exact Or.inl h0
        by_cases ho : u = u_out; · exact Or.inr ho
        exact (hno u h0 ho (Finset.mem_filter.mp hu).2).elim
      have := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
    rcases hex_other with ⟨u_oth, huo0, huo_out, hwi_oth⟩
    by_cases huo2 : u_oth = u₂
    · have huS_mem : uStar ∈ Finset.univ.filter (fun u ↦ projU_adj u wi.val) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; simp [projU_adj, uStar, huo2 ▸ hwi_oth]
      have hne_pair : uStar ≠ ⟨⟨u_out, hu2'⟩, fun h ↦ hu0' (congrArg Subtype.val h)⟩ :=
        fun h ↦ hu1' (congrArg (fun z ↦ z.val.val) h).symm
      have hsub : ({uStar, ⟨⟨u_out, hu2'⟩, fun h ↦ hu0' (congrArg Subtype.val h)⟩} : Finset _) ⊆
          Finset.univ.filter (fun u ↦ projU_adj u wi.val) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      have hle := Finset.card_le_card hsub
      rwa [Finset.card_pair hne_pair] at hle
    · let uO : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u_oth, huo2⟩, fun h ↦ huo0 (congrArg Subtype.val h)⟩
      have huO_mem : uO ∈ Finset.univ.filter (fun u ↦ projU_adj u wi.val) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [projU_adj, uO]; split_ifs with h1
        · left; exact h1 ▸ hwi_oth
        · exact hwi_oth
      have hne_pair : uO ≠ ⟨⟨u_out, hu2'⟩, fun h ↦ hu0' (congrArg Subtype.val h)⟩ :=
        fun h ↦ huo_out (congrArg (fun z ↦ z.val.val) h)
      have hsub : ({uO, ⟨⟨u_out, hu2'⟩, fun h ↦ hu0' (congrArg Subtype.val h)⟩} : Finset _) ⊆
          Finset.univ.filter (fun u ↦ projU_adj u wi.val) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      have hle := Finset.card_le_card hsub
      rwa [Finset.card_pair hne_pair] at hle
  have finish2 := delBicontractBoth_finish hadj hneU hu₀ hu0_ne1 w₁ w₂ hneW h1w0 h2w0 hu0_w1 hu0_w2 e hpf
  -- Now split on whether H.adj uStar wStar!
  by_cases hSW : H.adj uStar wStar
  · -- Case B: H.adj uStar wStar. Pick (uk, wk) ∈ {u₁, u₂} × {w₁, w₂} with G.adj uk wk.val!
    have hex_pair : (G.adj u₁ w₁.val ∨ G.adj u₁ w₂.val) ∨ (G.adj u₂ w₁.val ∨ G.adj u₂ w₂.val) := by
      have hmem : wStar ∈ N₁' ∪ N₂' := by rw [hNH_u_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSW⟩
      rcases Finset.mem_union.mp hmem with h1 | h2
      · left; simpa [N₁', projW_adj, wStar] using (Finset.mem_filter.mp h1).2
      · right; simpa [N₂', projW_adj, wStar] using (Finset.mem_filter.mp h2).2
    have run_star : ∀ (uk ud : U) (hneqU : uk ≠ ud) (wk wd : {w : W // w ≠ w₀}) (hneqW : wk ≠ wd),
        (uk = u₁ ∧ ud = u₂ ∨ uk = u₂ ∧ ud = u₁) →
        (wk = w₁ ∧ wd = w₂ ∨ wk = w₂ ∧ wd = w₁) →
        G.adj uk wk.val → False := by
      intro uk ud hneqU wk wd hneqW hpairU hpairW hG_uk_wk
      have hA_ne : (Finset.univ.filter (fun w : {w : {w : W // w ≠ w₀} // w ≠ w₂} ↦ w ≠ wStar ∧ G.adj uk w.val.val)).Nonempty := by
        have huk_ne0 : uk ≠ u₀ := by rcases hpairU with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu0_ne1.symm; exact hu₀.symm
        rcases hex_outW uk huk_ne0 with ⟨w, hw0, hw1, hw2, hadj_w⟩
        exact ⟨⟨⟨w, hw0⟩, fun h ↦ hw2 (congrArg Subtype.val h)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hw1 (congrArg (fun z ↦ z.val.val) h), hadj_w⟩⟩
      have hB_ne : (Finset.univ.filter (fun w : {w : {w : W // w ≠ w₀} // w ≠ w₂} ↦ w ≠ wStar ∧ G.adj ud w.val.val)).Nonempty := by
        have hud_ne0 : ud ≠ u₀ := by rcases hpairU with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu₀.symm; exact hu0_ne1.symm
        rcases hex_outW ud hud_ne0 with ⟨w, hw0, hw1, hw2, hadj_w⟩
        exact ⟨⟨⟨w, hw0⟩, fun h ↦ hw2 (congrArg Subtype.val h)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hw1 (congrArg (fun z ↦ z.val.val) h), hadj_w⟩⟩
      have hSW_mem : wStar ∈ NH_u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSW⟩
      have hAB_union : Finset.univ.filter (fun w : {w : {w : W // w ≠ w₀} // w ≠ w₂} ↦ w ≠ wStar ∧ G.adj uk w.val.val) ∪
          Finset.univ.filter (fun w : {w : {w : W // w ≠ w₀} // w ≠ w₂} ↦ w ≠ wStar ∧ G.adj ud w.val.val) = NH_u.erase wStar := by
        ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ← hNH_u_eq, N₁', N₂', projW_adj]
        have hiff : (w ≠ wStar) ↔ (w.val ≠ w₁) := by simp [wStar, Subtype.ext_iff]
        rcases hpairU with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        · by_cases hw1 : w.val = w₁
          · simp [hiff, hw1]
          · simp [hiff, hw1, or_comm]
      rcases finset_two_cover hAB_union (by rw [Finset.card_erase_of_mem hSW_mem, hNH_u_card]) hA_ne hB_ne with ⟨wt, hwtB, hwt_rest⟩
      have hwt_ne_wS : wt ≠ wStar := (Finset.mem_filter.mp hwtB).2.1
      have hG_ud_wt : G.adj ud wt.val.val := (Finset.mem_filter.mp hwtB).2.2
      have huS_wt : H.adj uStar wt := by
        have h1 : wt ∈ NH_u.erase wStar := by rw [← hAB_union]; exact Finset.mem_union_right _ hwtB
        exact (Finset.mem_filter.mp (Finset.erase_subset _ _ h1)).2
      -- Dual side on U(H)
      have hC_ne : (Finset.univ.filter (fun u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ u ≠ uStar ∧ G.adj u.val.val wk.val)).Nonempty := by
        rcases hex_outU wk with ⟨u, hu0', hu1', hu2', hadj_u⟩
        exact ⟨⟨⟨u, hu2'⟩, fun h ↦ hu0' (congrArg Subtype.val h)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hu1' (congrArg (fun z ↦ z.val.val) h), hadj_u⟩⟩
      have hD_ne : (Finset.univ.filter (fun u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ u ≠ uStar ∧ G.adj u.val.val wd.val)).Nonempty := by
        rcases hex_outU wd with ⟨u, hu0', hu1', hu2', hadj_u⟩
        exact ⟨⟨⟨u, hu2'⟩, fun h ↦ hu0' (congrArg Subtype.val h)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hu1' (congrArg (fun z ↦ z.val.val) h), hadj_u⟩⟩
      have hUS_mem : uStar ∈ NH_w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSW⟩
      have hCD_union : Finset.univ.filter (fun u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ u ≠ uStar ∧ G.adj u.val.val wk.val) ∪
          Finset.univ.filter (fun u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ u ≠ uStar ∧ G.adj u.val.val wd.val) = NH_w.erase uStar := by
        ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ← hNH_w_eq, M₁', M₂', projU_adj]
        have hiff : (u ≠ uStar) ↔ (u.val.val ≠ u₁) := by simp [uStar, Subtype.ext_iff]
        rcases hpairW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        · by_cases hu1 : u.val.val = u₁
          · simp [hiff, hu1]
          · simp [hiff, hu1, or_comm]
      rcases finset_two_cover hCD_union (by rw [Finset.card_erase_of_mem hUS_mem, hNH_w_card]) hC_ne hD_ne with ⟨ut, hutD, hut_rest⟩
      have hut_ne_uS : ut ≠ uStar := (Finset.mem_filter.mp hutD).2.1
      have hG_ut_wd : G.adj ut.val.val wd.val := (Finset.mem_filter.mp hutD).2.2
      have hut_wS : H.adj ut wStar := by
        have h1 : ut ∈ NH_w.erase uStar := by rw [← hCD_union]; exact Finset.mem_union_right _ hutD
        exact (Finset.mem_filter.mp (Finset.erase_subset _ _ h1)).2
      have hnot_ut_wt : ¬ H.adj ut wt := fun h ↦ c4Free_of_iso_heawood e hut_ne_uS.symm hwt_ne_wS.symm hSW huS_wt hut_wS h
      exact finish2 uk ud hneqU wk wd hneqW ut wt hpairU hpairW huS_wt hut_wS hnot_ut_wt (fun _ ↦ hG_uk_wk)
        hG_ud_wt (fun w hw hne_wt hne_wS ↦ (Finset.mem_filter.mp (hwt_rest w (Finset.mem_erase.mpr ⟨hne_wS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩) hne_wt)).2.2)
        hG_ut_wd (fun u hu hne_ut hne_uS ↦ (Finset.mem_filter.mp (hut_rest u (Finset.mem_erase.mpr ⟨hne_uS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩) hne_ut)).2.2)
    rcases hex_pair with (h11 | h12) | (h21 | h22)
    · exact run_star u₁ u₂ hneU w₁ w₂ hneW (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) h11
    · exact run_star u₁ u₂ hneU w₂ w₁ hneW.symm (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) h12
    · exact run_star u₂ u₁ hneU.symm w₁ w₂ hneW (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) h21
    · exact run_star u₂ u₁ hneU.symm w₂ w₁ hneW.symm (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) h22
  · -- Case A: ¬ H.adj uStar wStar. Use finset_three_cover on both sides + C₄-freeness!
    rcases finset_three_cover hNH_u_eq hNH_u_card (hN_ge2 u₁ hu0_ne1.symm) (hN_ge2 u₂ hu₀.symm) with
      ⟨wa, wb, wc, _, _, hbcW, hwa1, hwa2, hwb1, hwc2, hNH_u_set⟩
    rcases finset_three_cover hNH_w_eq hNH_w_card (hM_ge2 w₁) (hM_ge2 w₂) with
      ⟨ua, ub, uc, _, _, hbcU, hua1, hua2, hub1, huc2, hNH_w_set⟩
    have hnonedge : ¬ H.adj ub wb ∨ ¬ H.adj ub wc ∨ ¬ H.adj uc wb ∨ ¬ H.adj uc wc := by
      by_contra h; push Not at h
      exact c4Free_of_iso_heawood e hbcU hbcW h.1 h.2.1 h.2.2.1 h.2.2.2
    have hW_adj : ∀ (ui : U) (w : {w : {w : W // w ≠ w₀} // w ≠ w₂}), H.adj uStar w → projW_adj ui w → G.adj ui w.val.val := by
      intro ui w hw hp
      have hw1 : w.val ≠ w₁ := fun h ↦ hSW ((Subtype.ext h : w = wStar) ▸ hw)
      simpa [projW_adj, hw1] using hp
    have hU_adj : ∀ (u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) (wi : W), H.adj u wStar → projU_adj u wi → G.adj u.val.val wi := by
      intro u wi hu hp
      have hu1 : u.val.val ≠ u₁ := fun h ↦ hSW ((Subtype.ext (Subtype.ext h) : u = uStar) ▸ hu)
      simpa [projU_adj, hu1] using hp
    have hwb_H : H.adj uStar wb := by
      have h : wb ∈ NH_u := by rw [hNH_u_set]; simp
      exact (Finset.mem_filter.mp h).2
    have hwc_H : H.adj uStar wc := by
      have h : wc ∈ NH_u := by rw [hNH_u_set]; simp
      exact (Finset.mem_filter.mp h).2
    have hub_H : H.adj ub wStar := by
      have h : ub ∈ NH_w := by rw [hNH_w_set]; simp
      exact (Finset.mem_filter.mp h).2
    have huc_H : H.adj uc wStar := by
      have h : uc ∈ NH_w := by rw [hNH_w_set]; simp
      exact (Finset.mem_filter.mp h).2
    have hwa_H : H.adj uStar wa := by
      have h : wa ∈ NH_u := by rw [hNH_u_set]; simp
      exact (Finset.mem_filter.mp h).2
    have hua_H : H.adj ua wStar := by
      have h : ua ∈ NH_w := by rw [hNH_w_set]; simp
      exact (Finset.mem_filter.mp h).2
    have hrestW1 : ∀ w, H.adj uStar w → w ≠ wc → w ≠ wStar → G.adj u₁ w.val.val := fun w hw hne _ ↦ by
      have hm : w ∈ ({wa, wb, wc} : Finset _) := by rw [← hNH_u_set]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact hW_adj u₁ w hwa_H (Finset.mem_filter.mp hwa1).2
      · exact hW_adj u₁ w hwb_H (Finset.mem_filter.mp hwb1).2
      · exact (hne rfl).elim
    have hrestW2 : ∀ w, H.adj uStar w → w ≠ wb → w ≠ wStar → G.adj u₂ w.val.val := fun w hw hne _ ↦ by
      have hm : w ∈ ({wa, wb, wc} : Finset _) := by rw [← hNH_u_set]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact hW_adj u₂ w hwa_H (Finset.mem_filter.mp hwa2).2
      · exact (hne rfl).elim
      · exact hW_adj u₂ w hwc_H (Finset.mem_filter.mp hwc2).2
    have hrestU1 : ∀ u, H.adj u wStar → u ≠ uc → u ≠ uStar → G.adj u.val.val w₁.val := fun u hu hne _ ↦ by
      have hm : u ∈ ({ua, ub, uc} : Finset _) := by rw [← hNH_w_set]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact hU_adj u w₁.val hua_H (Finset.mem_filter.mp hua1).2
      · exact hU_adj u w₁.val hub_H (Finset.mem_filter.mp hub1).2
      · exact (hne rfl).elim
    have hrestU2 : ∀ u, H.adj u wStar → u ≠ ub → u ≠ uStar → G.adj u.val.val w₂.val := fun u hu hne _ ↦ by
      have hm : u ∈ ({ua, ub, uc} : Finset _) := by rw [← hNH_w_set]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact hU_adj u w₂.val hua_H (Finset.mem_filter.mp hua2).2
      · exact (hne rfl).elim
      · exact hU_adj u w₂.val huc_H (Finset.mem_filter.mp huc2).2
    rcases hnonedge with hbb | hbc | hcb | hcc
    · exact finish2 u₂ u₁ hneU.symm w₂ w₁ hneW.symm ub wb (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) hwb_H hub_H hbb (fun h ↦ (hSW h).elim) (hW_adj u₁ wb hwb_H (Finset.mem_filter.mp hwb1).2) hrestW2 (hU_adj ub w₁.val hub_H (Finset.mem_filter.mp hub1).2) hrestU2
    · exact finish2 u₁ u₂ hneU w₂ w₁ hneW.symm ub wc (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) hwc_H hub_H hbc (fun h ↦ (hSW h).elim) (hW_adj u₂ wc hwc_H (Finset.mem_filter.mp hwc2).2) hrestW1 (hU_adj ub w₁.val hub_H (Finset.mem_filter.mp hub1).2) hrestU2
    · exact finish2 u₂ u₁ hneU.symm w₁ w₂ hneW uc wb (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hwb_H huc_H hcb (fun h ↦ (hSW h).elim) (hW_adj u₁ wb hwb_H (Finset.mem_filter.mp hwb1).2) hrestW2 (hU_adj uc w₂.val huc_H (Finset.mem_filter.mp huc2).2) hrestU1
    · exact finish2 u₁ u₂ hneU w₁ w₂ hneW uc wc (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hwc_H huc_H hcc (fun h ↦ (hSW h).elim) (hW_adj u₂ wc hwc_H (Finset.mem_filter.mp hwc2).2) hrestW1 (hU_adj uc w₂.val huc_H (Finset.mem_filter.mp huc2).2) hrestU1

/-- **1-step BraceRetractStepAt obstruction (all 4 constructors):**
No Pfaffian brace G admits a 1-step McCuaig retraction to a graph isomorphic to HeawoodGraph. -/
theorem not_pfaffian_of_braceRetractStepAt_iso_heawood
    {U W U' W' : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
    {G : BipGraph U W} {u₀ : U} {w₀ : W} {H : BipGraph U' W'}
    (hbr : G.IsBrace) (hstep : BraceRetractStepAt G u₀ w₀ H)
    (hiso : Nonempty (HeawoodGraph.toBipGraph.Iso H)) :
    ¬ HasBipartitePfaffianSigning G := by
  rcases hiso with ⟨e⟩
  cases hstep with
  | del hadj =>
    intro hpf
    have hnadj : ¬ (deleteEdge G u₀ w₀).adj u₀ w₀ := fun h ↦ h.2 ⟨rfl, rfl⟩
    have hcs : ConformalSubgraph (addEdge (deleteEdge G u₀ w₀) u₀ w₀) G :=
      conformalSubgraph_of_adj_imp (fun u w h ↦ by
        rcases h with h | ⟨rfl, rfl⟩; exact h.1; exact hadj)
    exact not_pfaffian_addEdge_of_iso_heawood e hnadj
      (hasBipartitePfaffianSigning_of_conformalSubgraph hcs hpf)
  | delBicontractW hadj hdeg =>
    exact not_pfaffian_of_delBicontractW_iso_heawood hbr hadj hdeg e
  | delBicontractU hadj _ hdeg =>
    exact not_pfaffian_of_delBicontractU_iso_heawood hbr hadj hdeg e
  | delBicontractBoth hadj _ hdegW hu₀ w₁ w₂ hdegU =>
    exact not_pfaffian_of_delBicontractBoth_iso_heawood hbr hadj hdegW hu₀ w₁ w₂ hdegU e

/-! ### 5. Section 5: Heawood Splitter Theorem (RST 1999, (4.1)–(6.7)) -/


/-! ### Part 5A: Alternating K-paths, RST (4.1), and Case 1 of RST (6.6) -/

/-- An M_rest-alternating K-path in G from x ∈ U₁ to y ∈ W₁. -/
structure AltPath {U₁ W₁ U₂ W₂ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {K : BipGraph U₁ W₁} {G : BipGraph U₂ W₂}
    (cs : ConformalSubgraph K G) (x : U₁) (y : W₁) where
  len : ℕ
  us : Fin len → {u : U₂ // u ∉ Set.range cs.ιU}
  us_inj : Function.Injective us
  adj_first : if h : len = 0 then G.adj (cs.ιU x) (cs.ιW y)
    else G.adj (cs.ιU x) (cs.M_rest (us ⟨0, Nat.pos_of_ne_zero h⟩)).val
  adj_mid : ∀ (i : Fin len) (hi : i.val + 1 < len),
    G.adj (us i).val (cs.M_rest (us ⟨i.val + 1, hi⟩)).val
  adj_last : ∀ (h : 0 < len),
    G.adj (us ⟨len - 1, Nat.sub_lt h Nat.one_pos⟩).val (cs.ιW y)

/-- Reachability in n alternating steps from X ⊆ U₁ in G relative to cs.M_rest. -/
noncomputable def altReachU {U₁ W₁ U₂ W₂ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {K : BipGraph U₁ W₁} {G : BipGraph U₂ W₂}
    (cs : ConformalSubgraph K G) (X : Finset U₁) : ℕ → Finset U₂
  | 0 => X.image cs.ιU
  | n + 1 =>
    open Classical in
    altReachU cs X n ∪ Finset.univ.filter (fun u : U₂ ↦
      ∃ (hu : u ∉ Set.range cs.ιU), ∃ u' ∈ altReachU cs X n,
        G.adj u' (cs.M_rest ⟨u, hu⟩).val)

lemma altReachU_mono {U₁ W₁ U₂ W₂ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {K : BipGraph U₁ W₁} {G : BipGraph U₂ W₂}
    (cs : ConformalSubgraph K G) (X : Finset U₁) :
    Monotone (altReachU cs X) := by
  intro a b hab
  induction hab with
  | refl => exact Subset.rfl
  | @step m _ ih => exact ih.trans Finset.subset_union_left

lemma altReachU_stabilizes {U₁ W₁ U₂ W₂ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {K : BipGraph U₁ W₁} {G : BipGraph U₂ W₂}
    (cs : ConformalSubgraph K G) (X : Finset U₁) :
    ∃ N : ℕ, altReachU cs X (N + 1) = altReachU cs X N := by
  by_contra h
  push Not at h
  have hlt : ∀ n, (altReachU cs X n).card < (altReachU cs X (n + 1)).card := by
    intro n
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨altReachU_mono cs X (Nat.le_succ n), (h n).symm⟩)
  have hle : ∀ n, n ≤ (altReachU cs X n).card := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hlt n))
  have hbig := hle (Fintype.card U₂ + 1)
  have hbound : (altReachU cs X (Fintype.card U₂ + 1)).card ≤ Fintype.card U₂ :=
    Finset.card_le_univ _
  omega

lemma exists_chain_of_mem_altReachU {U₁ W₁ U₂ W₂ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {K : BipGraph U₁ W₁} {G : BipGraph U₂ W₂}
    (cs : ConformalSubgraph K G) (X : Finset U₁) :
    ∀ n (u : U₂), u ∈ altReachU cs X n →
      ∃ (m : ℕ) (x : U₁) (us : Fin m → {v : U₂ // v ∉ Set.range cs.ιU}),
        x ∈ X ∧
        Function.Injective us ∧
        (if h : m = 0 then u = cs.ιU x
         else (us ⟨m - 1, Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos⟩).val = u ∧
              G.adj (cs.ιU x) (cs.M_rest (us ⟨0, Nat.pos_of_ne_zero h⟩)).val) ∧
        (∀ (i : Fin m) (hi : i.val + 1 < m),
          G.adj (us i).val (cs.M_rest (us ⟨i.val + 1, hi⟩)).val) := by
  intro n
  induction n with
  | zero =>
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    exact ⟨0, x, Fin.elim0, hx, fun i ↦ i.elim0, by simp, fun i ↦ i.elim0⟩
  | succ n ih =>
    intro u hu
    rcases Finset.mem_union.mp hu with hu' | hu'
    · exact ih u hu'
    · rcases (Finset.mem_filter.mp hu').2 with ⟨hu_nr, u', hu'_mem, hadj⟩
      rcases ih u' hu'_mem with ⟨m, x, us, hx, hinj, hfirst, hmid⟩
      by_cases hmem : ∃ j : Fin m, (us j).val = u
      · rcases hmem with ⟨j, hj⟩
        let m' := j.val + 1
        let us' : Fin m' → {v : U₂ // v ∉ Set.range cs.ιU} :=
          fun i ↦ us ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt j.isLt)⟩
        have hm0 : m ≠ 0 := by have := j.isLt; omega
        have hm'0 : m' ≠ 0 := Nat.succ_ne_zero _
        refine ⟨m', x, us', hx, ?_, ?_, ?_⟩
        · intro a b hab
          exact Fin.ext (by simpa using congrArg Fin.val (hinj hab))
        · simp only [hm'0, ↓reduceDIte]
          simp only [hm0, ↓reduceDIte] at hfirst
          exact ⟨hj, hfirst.2⟩
        · intro i hi
          exact hmid ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt j.isLt)⟩
            (lt_of_lt_of_le hi (Nat.succ_le_of_lt j.isLt))
      · push Not at hmem
        let us' : Fin (m + 1) → {v : U₂ // v ∉ Set.range cs.ιU} :=
          Fin.snoc us ⟨u, hu_nr⟩
        refine ⟨m + 1, x, us', hx, ?_, ?_, ?_⟩
        · intro a b hab
          by_cases ha : a.val < m <;> by_cases hb : b.val < m
          · have ha' : us' a = us ⟨a.val, ha⟩ := by simp [us', Fin.snoc, ha]; rfl
            have hb' : us' b = us ⟨b.val, hb⟩ := by simp [us', Fin.snoc, hb]; rfl
            rw [ha', hb'] at hab
            exact Fin.ext (by simpa using congrArg Fin.val (hinj hab))
          · have hb_eq : b = Fin.last m := Fin.ext (by simp [Fin.val_last]; have := b.isLt; omega)
            have ha' : us' a = us ⟨a.val, ha⟩ := by simp [us', Fin.snoc, ha]; rfl
            rw [ha', hb_eq] at hab; simp [us'] at hab
            exact (hmem ⟨a.val, ha⟩ (congrArg Subtype.val hab)).elim
          · have ha_eq : a = Fin.last m := Fin.ext (by simp [Fin.val_last]; have := a.isLt; omega)
            have hb' : us' b = us ⟨b.val, hb⟩ := by simp [us', Fin.snoc, hb]; rfl
            rw [hb', ha_eq] at hab; simp [us'] at hab
            exact (hmem ⟨b.val, hb⟩ (congrArg Subtype.val hab.symm)).elim
          · exact Fin.ext (by omega)
        · simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
          constructor
          · change (us' (Fin.last m)).val = u
            simp [us']
          · by_cases hm : m = 0
            · subst hm
              simp only [↓reduceDIte] at hfirst
              subst hfirst
              change G.adj (cs.ιU x) (cs.M_rest (us' (Fin.last 0))).val
              rw [show us' (Fin.last 0) = ⟨u, hu_nr⟩ from Fin.snoc_last _ _]; exact hadj
            · simp only [hm, ↓reduceDIte] at hfirst
              have h0lt : (0 : ℕ) < m := Nat.pos_of_ne_zero hm
              have h0 : us' ⟨0, Nat.succ_pos m⟩ = us ⟨0, h0lt⟩ := by
                simp [us', Fin.snoc, h0lt]; rfl
              rw [h0]
              exact hfirst.2
        · intro i hi
          by_cases him : i.val + 1 < m
          · have hi_lt : i.val < m := by omega
            have h1 : us' i = us ⟨i.val, hi_lt⟩ := by simp [us', Fin.snoc, hi_lt]; rfl
            have h2 : us' ⟨i.val + 1, hi⟩ = us ⟨i.val + 1, him⟩ := by simp [us', Fin.snoc, him]
            rw [h1, h2]
            exact hmid ⟨i.val, hi_lt⟩ him
          · have hi_eq : i.val = m - 1 := by omega
            have hm0 : m ≠ 0 := by omega
            have hi_lt : i.val < m := by omega
            have h1 : us' i = us ⟨m - 1, Nat.sub_lt (Nat.pos_of_ne_zero hm0) Nat.one_pos⟩ := by
              have : us' i = us ⟨i.val, hi_lt⟩ := by simp [us', Fin.snoc, hi_lt]; rfl
              rw [this]; congr 1; exact Fin.ext hi_eq
            have h2 : us' ⟨i.val + 1, hi⟩ = ⟨u, hu_nr⟩ := by
              have : (⟨i.val + 1, hi⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
              rw [this]; simp [us']
            rw [h1, h2]
            simp only [hm0, ↓reduceDIte] at hfirst
            rw [hfirst.1]
            exact hadj

/-- **RST (1999) Lemma (4.1):**
Let K be a conformal subgraph of a brace G (with 3 ≤ |U|), and let X ⊆ U₁ be nonempty
with |N_K(X)| ≤ |X| + 1 and N_K(X) ≠ univ. Then there exists an M_rest-alternating K-path
in G from some x ∈ X to some y ∈ W₁ \ N_K(X). -/
theorem exists_altPath_of_brace {U₁ W₁ U₂ W₂ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {K : BipGraph U₁ W₁} {G : BipGraph U₂ W₂}
    (hbr : G.IsBrace) (h3 : 3 ≤ Fintype.card U₂)
    (cs : ConformalSubgraph K G)
    (X : Finset U₁) (hXne : X.Nonempty)
    (hXcard : (nbrs K X).card ≤ X.card + 1)
    (hXlt : nbrs K X ≠ Finset.univ) :
    ∃ x ∈ X, ∃ y : W₁, y ∉ nbrs K X ∧ Nonempty (AltPath cs x y) := by
  rcases altReachU_stabilizes cs X with ⟨N, hN⟩
  set RU := altReachU cs X N with hRU_def
  by_cases hhit : ∃ u ∈ RU, ∃ y : W₁, y ∉ nbrs K X ∧ G.adj u (cs.ιW y)
  · rcases hhit with ⟨u, hu, y, hy, hadj⟩
    rcases exists_chain_of_mem_altReachU cs X N u hu with
      ⟨m, x, us, hx, hinj, hfirst, hmid⟩
    refine ⟨x, hx, y, hy, ⟨⟨m, us, hinj, ?_, hmid, ?_⟩⟩⟩
    · by_cases hm : m = 0
      · simp only [hm, ↓reduceDIte] at hfirst ⊢
        rw [← hfirst]
        exact hadj
      · simp only [hm, ↓reduceDIte] at hfirst ⊢
        exact hfirst.2
    · intro hm
      have hm0 : m ≠ 0 := Nat.ne_of_gt hm
      simp only [hm0, ↓reduceDIte] at hfirst
      rw [hfirst.1]
      exact hadj
  · push Not at hhit
    have hXsub : X.image cs.ιU ⊆ RU := altReachU_mono cs X (Nat.zero_le N)
    have hRU_ne : RU.Nonempty := (hXne.image cs.ιU).mono hXsub
    have ⟨y₀, hy₀⟩ : ∃ y : W₁, y ∉ nbrs K X := by
      by_contra hall
      push Not at hall
      exact hXlt (Finset.eq_univ_iff_forall.mpr hall)
    have hy₀_not_nbr : cs.ιW y₀ ∉ nbrs G RU := by
      intro hmem
      rcases mem_nbrs.mp hmem with ⟨u, hu, hadj⟩
      exact hhit u hu y₀ hy₀ hadj
    classical
    let outU : Finset U₂ := RU \ X.image cs.ιU
    let fW : U₂ → W₂ := fun u ↦
      if hu : u ∉ Set.range cs.ιU then (cs.M_rest ⟨u, hu⟩).val else cs.ιW y₀
    have hnbr_sub : nbrs G RU ⊆ (nbrs K X).image cs.ιW ∪ outU.image fW := by
      intro w hw
      rcases mem_nbrs.mp hw with ⟨u, hu, hadj⟩
      by_cases hrange : w ∈ Set.range cs.ιW
      · rcases hrange with ⟨y, rfl⟩
        have hy_mem : y ∈ nbrs K X := by
          by_contra hny
          exact hhit u hu y hny hadj
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy_mem)
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ?_)
        let u_m := cs.M_rest.symm ⟨w, hrange⟩
        have hu_m_adj : G.adj u (cs.M_rest u_m).val := by
          simpa [u_m] using hadj
        have hu_m_RU : u_m.val ∈ RU := by
          rw [← hN]
          simp only [altReachU, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Or.inr ⟨u_m.prop, u, hu, hu_m_adj⟩
        have hu_m_notX : u_m.val ∉ X.image cs.ιU := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
          exact u_m.prop ⟨x, hx⟩
        refine ⟨u_m.val, Finset.mem_sdiff.mpr ⟨hu_m_RU, hu_m_notX⟩, ?_⟩
        dsimp only [fW]
        split_ifs with h
        · exact (u_m.prop h).elim
        · exact congrArg Subtype.val (cs.M_rest.apply_symm_apply ⟨w, hrange⟩)
    have hcard_nbr : (nbrs G RU).card ≤ RU.card + 1 := by
      calc (nbrs G RU).card
          ≤ ((nbrs K X).image cs.ιW ∪ outU.image fW).card := Finset.card_le_card hnbr_sub
        _ ≤ ((nbrs K X).image cs.ιW).card + (outU.image fW).card := Finset.card_union_le _ _
        _ ≤ (nbrs K X).card + outU.card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ ≤ (X.card + 1) + (RU.card - (X.image cs.ιU).card) := by
            rw [Finset.card_sdiff_of_subset hXsub]
            exact Nat.add_le_add_right hXcard _
        _ = (X.card + 1) + (RU.card - X.card) := by
            rw [Finset.card_image_of_injective _ cs.ιU.injective]
        _ = RU.card + 1 := by
            have hXle : X.card ≤ RU.card := by
              rw [← Finset.card_image_of_injective X cs.ιU.injective]
              exact Finset.card_le_card hXsub
            omega
    by_cases hle2 : RU.card + 2 ≤ Fintype.card U₂
    · have hbr_exp := hbr.2 RU hRU_ne hle2
      change RU.card + 2 ≤ (nbrs G RU).card at hbr_exp
      omega
    · have hdegW : 3 ≤ (Finset.univ.filter fun u : U₂ ↦ G.adj u (cs.ιW y₀)).card := by
        have h3W : 3 ≤ Fintype.card W₂ := by rw [← hbr.1]; exact h3
        exact degU_ge_three_of_isBrace (isBrace_dual hbr) h3W (cs.ιW y₀)
      have hsub_compl : (Finset.univ.filter fun u : U₂ ↦ G.adj u (cs.ιW y₀)) ⊆ RUᶜ := by
        intro u hu
        rw [Finset.mem_compl]
        intro huRU
        exact hy₀_not_nbr (mem_nbrs.mpr ⟨u, huRU, (Finset.mem_filter.mp hu).2⟩)
      have hle_compl : (Finset.univ.filter fun u : U₂ ↦ G.adj u (cs.ιW y₀)).card ≤ (RUᶜ).card :=
        Finset.card_le_card hsub_compl
      rw [Finset.card_compl] at hle_compl
      omega

/-- Graph obtained by adding an alternating path of internal length len between x ∈ U₁ and y ∈ W₁
to K. -/
def addAltPathGraph {U₁ W₁ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    (K : BipGraph U₁ W₁) (x : U₁) (y : W₁) (len : ℕ) :
    BipGraph (U₁ ⊕ Fin len) (W₁ ⊕ Fin len) where
  adj a b := match a, b with
    | Sum.inl u, Sum.inl w => K.adj u w ∨ (len = 0 ∧ u = x ∧ w = y)
    | Sum.inl u, Sum.inr j => u = x ∧ j.val = 0
    | Sum.inr i, Sum.inl w => i.val + 1 = len ∧ w = y
    | Sum.inr i, Sum.inr j => i.val = j.val ∨ i.val + 1 = j.val
  decAdj := fun a b ↦ by letI := K.decAdj; cases a <;> cases b <;> infer_instance

/-- Adding an AltPath to a conformal subgraph K of G yields a conformal subgraph of G. -/
noncomputable def conformalSubgraph_addAltPath {U₁ W₁ U₂ W₂ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {K : BipGraph U₁ W₁} {G : BipGraph U₂ W₂}
    (cs : ConformalSubgraph K G) {x : U₁} {y : W₁} (P : AltPath cs x y) :
    ConformalSubgraph (addAltPathGraph K x y P.len) G := by
  classical
  let ιU : (U₁ ⊕ Fin P.len) ↪ U₂ :=
    ⟨Sum.elim cs.ιU (fun i ↦ (P.us i).val), by
      rintro (u₁ | i₁) (u₂ | i₂) h
      · exact congrArg Sum.inl (cs.ιU.injective h)
      · exact ((P.us i₂).prop ⟨u₁, h⟩).elim
      · exact ((P.us i₁).prop ⟨u₂, h.symm⟩).elim
      · exact congrArg Sum.inr (P.us_inj (Subtype.ext h))⟩
  let ιW : (W₁ ⊕ Fin P.len) ↪ W₂ :=
    ⟨Sum.elim cs.ιW (fun j ↦ (cs.M_rest (P.us j)).val), by
      rintro (w₁ | j₁) (w₂ | j₂) h
      · exact congrArg Sum.inl (cs.ιW.injective h)
      · exact ((cs.M_rest (P.us j₂)).prop ⟨w₁, h⟩).elim
      · exact ((cs.M_rest (P.us j₁)).prop ⟨w₂, h.symm⟩).elim
      · exact congrArg Sum.inr (P.us_inj (cs.M_rest.injective (Subtype.ext h)))⟩
  have hnotU : ∀ u : U₂, u ∉ Set.range ιU → u ∉ Set.range cs.ιU :=
    fun u hu ⟨u₁, h⟩ ↦ hu ⟨Sum.inl u₁, h⟩
  have hnotW : ∀ w : W₂, w ∉ Set.range ιW → w ∉ Set.range cs.ιW :=
    fun w hw ⟨w₁, h⟩ ↦ hw ⟨Sum.inl w₁, h⟩
  refine
    { ιU := ιU
      ιW := ιW
      map_adj := fun a b hab ↦ ?_
      M_rest :=
        { toFun := fun ⟨u, hu⟩ ↦
            ⟨(cs.M_rest ⟨u, hnotU u hu⟩).val, by
              rintro ⟨w₁ | j, hw⟩
              · exact (cs.M_rest ⟨u, hnotU u hu⟩).prop ⟨w₁, hw⟩
              · have heq : P.us j = ⟨u, hnotU u hu⟩ := cs.M_rest.injective (Subtype.ext hw)
                exact hu ⟨Sum.inr j, congrArg Subtype.val heq⟩⟩
          invFun := fun ⟨w, hw⟩ ↦
            ⟨(cs.M_rest.symm ⟨w, hnotW w hw⟩).val, by
              rintro ⟨u₁ | i, hu⟩
              · exact (cs.M_rest.symm ⟨w, hnotW w hw⟩).prop ⟨u₁, hu⟩
              · have heq : cs.M_rest (P.us i) = ⟨w, hnotW w hw⟩ := by
                  have h1 : P.us i = cs.M_rest.symm ⟨w, hnotW w hw⟩ := Subtype.ext hu
                  rw [h1, Equiv.apply_symm_apply]
                exact hw ⟨Sum.inr i, congrArg Subtype.val heq⟩⟩
          left_inv := fun ⟨u, hu⟩ ↦ Subtype.ext (by simp)
          right_inv := fun ⟨w, hw⟩ ↦ Subtype.ext (by simp) }
      M_rest_adj := fun ⟨u, hu⟩ ↦ cs.M_rest_adj ⟨u, hnotU u hu⟩ }
  rcases a with u | i <;> rcases b with w | j
  · rcases hab with h | ⟨hlen, rfl, rfl⟩
    · exact cs.map_adj u w h
    · change G.adj (cs.ιU u) (cs.ιW w); have := P.adj_first; simpa [hlen] using this
  · rcases hab with ⟨rfl, hj0⟩
    have hlen : P.len ≠ 0 := by omega
    have h0 : j = ⟨0, Nat.pos_of_ne_zero hlen⟩ := Fin.ext hj0
    rw [h0]
    change G.adj (cs.ιU u) (cs.M_rest (P.us ⟨0, Nat.pos_of_ne_zero hlen⟩)).val
    have := P.adj_first; simpa [hlen] using this
  · rcases hab with ⟨hi, rfl⟩
    have hpos : 0 < P.len := by omega
    have hlast : i = ⟨P.len - 1, Nat.sub_lt hpos Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
    rw [hlast]
    exact P.adj_last hpos
  · rcases hab with heq | hsucc
    · have : i = j := Fin.ext heq
      subst this
      exact cs.M_rest_adj (P.us i)
    · have hlt : i.val + 1 < P.len := by omega
      have hj : j = ⟨i.val + 1, hlt⟩ := Fin.ext hsucc.symm
      rw [hj]
      exact P.adj_mid i hlt

/-- addEdge K x y is a bisubdivision of addAltPathGraph K x y len when ¬ K.adj x y. -/
theorem isBisubdivision_addAltPathGraph {U₁ W₁ : Type}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    (K : BipGraph U₁ W₁) (x : U₁) (y : W₁) (hnadj : ¬ K.adj x y) :
    ∀ len : ℕ, IsBisubdivision (addEdge K x y) (addAltPathGraph K x y len) := by
  intro len
  induction len with
  | zero =>
    refine IsBisubdivision.iso
      { eU := (Equiv.sumEmpty U₁ (Fin 0)).symm
        eW := (Equiv.sumEmpty W₁ (Fin 0)).symm
        map_adj := fun u w ↦ by
          change (K.adj u w ∨ (0 = 0 ∧ u = x ∧ w = y)) ↔ (K.adj u w ∨ (u = x ∧ w = y))
          simp }
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn
      have hadj0 : (addAltPathGraph K x y 0).adj (Sum.inl x) (Sum.inl y) := Or.inr ⟨rfl, rfl, rfl⟩
      refine IsBisubdivision.trans ih (IsBisubdivision.trans
        (IsBisubdivision.bisubdivide (addAltPathGraph K x y 0) (Sum.inl x) (Sum.inl y) hadj0)
        (IsBisubdivision.iso ?_))
      refine
        { eU :=
            { toFun := fun o ↦ match o with
                | none => Sum.inr 0
                | some (Sum.inl u) => Sum.inl u
                | some (Sum.inr i) => i.elim0
              invFun := fun s ↦ match s with
                | Sum.inl u => some (Sum.inl u)
                | Sum.inr _ => none
              left_inv := by rintro (_ | u | i); rfl; rfl; exact i.elim0
              right_inv := by rintro (u | i); rfl; exact congrArg Sum.inr (Fin.ext (by have := i.isLt; omega)) }
          eW :=
            { toFun := fun o ↦ match o with
                | none => Sum.inr 0
                | some (Sum.inl w) => Sum.inl w
                | some (Sum.inr j) => j.elim0
              invFun := fun s ↦ match s with
                | Sum.inl w => some (Sum.inl w)
                | Sum.inr _ => none
              left_inv := by rintro (_ | w | j); rfl; rfl; exact j.elim0
              right_inv := by rintro (w | j); rfl; exact congrArg Sum.inr (Fin.ext (by have := j.isLt; omega)) }
          map_adj := fun a b ↦ by
            rcases a with _ | u | i <;> rcases b with _ | w | j
            · simp [edgeBisubdivide, addAltPathGraph]
            · simp [edgeBisubdivide, addAltPathGraph]
            · exact j.elim0
            · simp [edgeBisubdivide, addAltPathGraph]
            · simp only [edgeBisubdivide, addAltPathGraph, true_and,
                Nat.succ_ne_zero, false_and, or_false, Sum.inl.injEq]
              constructor
              · intro h
                refine ⟨Or.inl h, ?_⟩
                rintro ⟨rfl, rfl⟩
                exact hnadj h
              · rintro ⟨h | ⟨rfl, rfl⟩, hne⟩
                · exact h
                · exact (hne ⟨rfl, rfl⟩).elim
            · exact j.elim0
            · exact i.elim0
            · exact i.elim0
            · exact i.elim0 }
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn
      let last : Fin n := ⟨n - 1, Nat.sub_lt hpos Nat.one_pos⟩
      have hadjn : (addAltPathGraph K x y n).adj (Sum.inr last) (Sum.inl y) :=
        ⟨by simp only [last]; omega, rfl⟩
      refine IsBisubdivision.trans ih (IsBisubdivision.trans
        (IsBisubdivision.bisubdivide (addAltPathGraph K x y n) (Sum.inr last) (Sum.inl y) hadjn)
        (IsBisubdivision.iso ?_))
      refine
        { eU :=
            { toFun := fun o ↦ match o with
                | none => Sum.inr (Fin.last n)
                | some (Sum.inl u) => Sum.inl u
                | some (Sum.inr i) => Sum.inr i.castSucc
              invFun := fun s ↦ match s with
                | Sum.inl u => some (Sum.inl u)
                | Sum.inr i => if hi : i.val < n then some (Sum.inr ⟨i.val, hi⟩) else none
              left_inv := by
                rintro (_ | u | i)
                · simp [Fin.last]
                · rfl
                · simp [i.isLt]
              right_inv := by
                rintro (u | i)
                · rfl
                · by_cases hi : i.val < n
                  · simp [hi]
                  · simp only [hi, ↓reduceDIte]
                    exact congrArg Sum.inr (Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega)) }
          eW :=
            { toFun := fun o ↦ match o with
                | none => Sum.inr (Fin.last n)
                | some (Sum.inl w) => Sum.inl w
                | some (Sum.inr j) => Sum.inr j.castSucc
              invFun := fun s ↦ match s with
                | Sum.inl w => some (Sum.inl w)
                | Sum.inr j => if hj : j.val < n then some (Sum.inr ⟨j.val, hj⟩) else none
              left_inv := by
                rintro (_ | w | j)
                · simp [Fin.last]
                · rfl
                · simp [j.isLt]
              right_inv := by
                rintro (w | j)
                · rfl
                · by_cases hj : j.val < n
                  · simp [hj]
                  · simp only [hj, ↓reduceDIte]
                    exact congrArg Sum.inr (Fin.ext (by simp only [Fin.val_last]; have := j.isLt; omega)) }
          map_adj := fun a b ↦ by
            rcases a with _ | u | i <;> rcases b with _ | w | j
            · simp [edgeBisubdivide, addAltPathGraph]
            · simp [edgeBisubdivide, addAltPathGraph, Fin.last]
            · simp only [Equiv.coe_fn_mk, edgeBisubdivide, addAltPathGraph, Fin.val_last, Fin.val_castSucc]
              have := j.isLt
              constructor
              · rintro (h | h) <;> omega
              · intro h; cases h
            · simp [edgeBisubdivide, addAltPathGraph, hn]
            · simp [edgeBisubdivide, addAltPathGraph, hn]
            · simp [edgeBisubdivide, addAltPathGraph]
            · change (i.val = n ∨ i.val + 1 = n) ↔ (Sum.inr i = Sum.inr last)
              simp only [Sum.inr.injEq, Fin.ext_iff, last]
              have := i.isLt; omega
            · simp only [Equiv.coe_fn_mk, edgeBisubdivide, addAltPathGraph, Fin.val_castSucc, Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff, last]
              have := i.isLt
              constructor
              · rintro ⟨hi, rfl⟩; omega
              · rintro ⟨⟨hi, rfl⟩, hne⟩; exact (hne ⟨by omega, rfl⟩).elim
            · simp [edgeBisubdivide, addAltPathGraph] }

theorem hasMatchingMinor_addEdge_of_altPath {U₁ W₁ U₂ W₂ : Type}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {K : BipGraph U₁ W₁} {G : BipGraph U₂ W₂}
    (cs : ConformalSubgraph K G) {x : U₁} {y : W₁} (hnadj : ¬ K.adj x y)
    (P : AltPath cs x y) :
    HasMatchingMinor (addEdge K x y) G :=
  HasMatchingMinor.trans
    (hasMatchingMinor_of_isBisubdivision (isBisubdivision_addAltPathGraph K x y hnadj P.len))
    (HasMatchingMinor.conformal (conformalSubgraph_addAltPath cs P))

/-- Replacing an edge (x, y) of K by an AltPath of length ≥ 1 gives a bisubdivision of K. -/
theorem isBisubdivision_replaceEdge_altPath {U₁ W₁ : Type}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    (K : BipGraph U₁ W₁) (x : U₁) (y : W₁) (hadj : K.adj x y) (len : ℕ) :
    IsBisubdivision K (addAltPathGraph (deleteEdge K x y) x y len) := by
  have h1 : IsBisubdivision (addEdge (deleteEdge K x y) x y)
      (addAltPathGraph (deleteEdge K x y) x y len) :=
    isBisubdivision_addAltPathGraph (deleteEdge K x y) x y (fun h ↦ h.2 ⟨rfl, rfl⟩) len
  have hiso : BipGraph.Iso K (addEdge (deleteEdge K x y) x y) :=
    { eU := Equiv.refl U₁
      eW := Equiv.refl W₁
      map_adj := fun u w ↦ by
        change ((K.adj u w ∧ ¬(u = x ∧ w = y)) ∨ (u = x ∧ w = y)) ↔ K.adj u w
        by_cases h : u = x ∧ w = y
        · rcases h with ⟨rfl, rfl⟩; simp [hadj]
        · simp [h] }
  exact IsBisubdivision.trans (IsBisubdivision.iso hiso) h1

/-- Every brace with 3 ≤ |U| is matching-covered (1-extendable). -/
theorem isMatchingCovered_of_isBrace {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {G : BipGraph U W} (hbr : G.IsBrace) (h3 : 3 ≤ Fintype.card U) :
    G.IsMatchingCovered := by
  intro u₀ w₀ hadj
  let U' := {u : U // u ≠ u₀}
  let W' := {w : W // w ≠ w₀}
  have hcard' : Fintype.card U' = Fintype.card W' := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq,
        Fintype.card_subtype_compl, Fintype.card_subtype_eq, hbr.1]
  let t : U' → Finset W' := fun u ↦ Finset.univ.filter fun w : W' ↦ G.adj u.val w.val
  have hhall : ∀ s : Finset U', s.card ≤ (s.biUnion t).card := by
    intro s
    by_cases hs : s.Nonempty
    · let S : Finset U := s.image Subtype.val
      have hScard : S.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
      have hSne : S.Nonempty := hs.image _
      by_cases hle2 : S.card + 2 ≤ Fintype.card U
      · have hexp := hbr.2 S hSne hle2
        have hsub : (nbrs G S).erase w₀ ⊆ (s.biUnion t).image Subtype.val := by
          intro w hw
          rcases Finset.mem_erase.mp hw with ⟨hwne, hwn⟩
          rcases mem_nbrs.mp hwn with ⟨u, huS, hadjuw⟩
          rcases Finset.mem_image.mp huS with ⟨u', hu's, rfl⟩
          exact Finset.mem_image.mpr ⟨⟨w, hwne⟩,
            Finset.mem_biUnion.mpr ⟨u', hu's, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadjuw⟩⟩, rfl⟩
        have h1 : ((nbrs G S).erase w₀).card ≤ (s.biUnion t).card := by
          calc ((nbrs G S).erase w₀).card
              ≤ ((s.biUnion t).image Subtype.val).card := Finset.card_le_card hsub
            _ = (s.biUnion t).card := Finset.card_image_of_injective _ Subtype.val_injective
        have h2 : (nbrs G S).card - 1 ≤ ((nbrs G S).erase w₀).card := Finset.pred_card_le_card_erase
        change S.card + 2 ≤ (nbrs G S).card at hexp
        omega
      · have hs_eq : s = Finset.univ := by
          apply Finset.eq_univ_of_card
          have hcardU' : Fintype.card U' = Fintype.card U - 1 := by
            rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
          have hle_univ : s.card ≤ Fintype.card U' := Finset.card_le_univ s
          omega
        have hbi_eq : s.biUnion t = Finset.univ := by
          rw [hs_eq, Finset.eq_univ_iff_forall]
          intro w
          have hdegW : 3 ≤ (Finset.univ.filter fun u : U ↦ G.adj u w.val).card := by
            have h3W : 3 ≤ Fintype.card W := by rw [← hbr.1]; exact h3
            exact degU_ge_three_of_isBrace (isBrace_dual hbr) h3W w.val
          have hex : ∃ u : U, u ≠ u₀ ∧ G.adj u w.val := by
            by_contra hall
            push Not at hall
            have hsub : (Finset.univ.filter fun u : U ↦ G.adj u w.val) ⊆ {u₀} := by
              intro u hu
              rw [Finset.mem_singleton]
              by_contra hne
              exact hall u hne (Finset.mem_filter.mp hu).2
            have hle1 : (Finset.univ.filter fun u : U ↦ G.adj u w.val).card ≤ 1 :=
              (Finset.card_le_card hsub).trans (by simp)
            omega
          rcases hex with ⟨u, hune, hadjuw⟩
          exact Finset.mem_biUnion.mpr ⟨⟨u, hune⟩, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadjuw⟩⟩
        rw [hbi_eq, hs_eq, Finset.card_univ, Finset.card_univ, hcard']
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp
  rcases (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall with ⟨f, hfinj, hfmem⟩
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard'⟩
  let e' : U' ≃ W' := Equiv.ofBijective f hfbij
  let M : U ≃ W :=
    { toFun := fun u ↦ if hu : u = u₀ then w₀ else (e' ⟨u, hu⟩).val
      invFun := fun w ↦ if hw : w = w₀ then u₀ else (e'.symm ⟨w, hw⟩).val
      left_inv := fun u ↦ by
        by_cases hu : u = u₀
        · simp [hu]
        · simp [hu, (e' ⟨u, hu⟩).prop]
      right_inv := fun w ↦ by
        by_cases hw : w = w₀
        · simp [hw]
        · simp [hw, (e'.symm ⟨w, hw⟩).prop] }
  refine ⟨M, fun u ↦ ?_, by simp [M]⟩
  by_cases hu : u = u₀
  · simp [M, hu, hadj]
  · simpa [M, e', hu] using (Finset.mem_filter.mp (hfmem ⟨u, hu⟩)).2

/-- If K is a strict conformal subgraph of a brace G (0 < |U₁| < |U₂|, 3 ≤ |U₂|),
then there exists an M_rest-alternating K-path of positive length (len ≥ 1) in G. -/
theorem exists_altPath_pos_of_strict_conformalSubgraph {U₁ W₁ U₂ W₂ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {K : BipGraph U₁ W₁} {G : BipGraph U₂ W₂}
    (hbr : G.IsBrace) (h3 : 3 ≤ Fintype.card U₂)
    (cs : ConformalSubgraph K G)
    (hne : Nonempty U₁) (hlt : Fintype.card U₁ < Fintype.card U₂) :
    ∃ x : U₁, ∃ y : W₁, ∃ P : AltPath cs x y, 1 ≤ P.len := by
  let SU : Finset U₂ := Finset.univ.image cs.ιU
  have hSU_card : SU.card = Fintype.card U₁ := by
    rw [Finset.card_image_of_injective _ cs.ιU.injective, Finset.card_univ]
  have hSU_ne : SU.Nonempty := (Finset.univ_nonempty_iff.mpr hne).image cs.ιU
  have hex_edge : ∃ x : U₁, ∃ w : W₂, w ∉ Set.range cs.ιW ∧ G.adj (cs.ιU x) w := by
    by_contra hno
    push Not at hno
    have hsub : nbrs G SU ⊆ Finset.univ.image cs.ιW := by
      intro w hw
      rcases mem_nbrs.mp hw with ⟨u, hu, hadj⟩
      rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
      by_contra hnw
      have hnr : w ∉ Set.range cs.ιW := fun ⟨y, hy⟩ ↦
        hnw (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, hy⟩)
      exact hno x w hnr hadj
    have hnbr_le : (nbrs G SU).card ≤ Fintype.card W₁ := by
      calc (nbrs G SU).card ≤ (Finset.univ.image cs.ιW).card := Finset.card_le_card hsub
        _ = Fintype.card W₁ := by
          rw [Finset.card_image_of_injective _ cs.ιW.injective, Finset.card_univ]
    have hcard_eq : Fintype.card U₁ = Fintype.card W₁ := by
      have hcomp := Fintype.card_congr cs.M_rest
      have hU : Fintype.card {u : U₂ // u ∉ Set.range cs.ιU} = Fintype.card U₂ - Fintype.card U₁ := by
        rw [Fintype.card_subtype_compl, Set.card_range_of_injective cs.ιU.injective]
      have hW : Fintype.card {w : W₂ // w ∉ Set.range cs.ιW} = Fintype.card W₂ - Fintype.card W₁ := by
        rw [Fintype.card_subtype_compl, Set.card_range_of_injective cs.ιW.injective]
      have hleU : Fintype.card U₁ ≤ Fintype.card U₂ := Fintype.card_le_of_injective cs.ιU cs.ιU.injective
      have hleW : Fintype.card W₁ ≤ Fintype.card W₂ := Fintype.card_le_of_injective cs.ιW cs.ιW.injective
      have := hbr.1
      omega
    by_cases hle2 : SU.card + 2 ≤ Fintype.card U₂
    · have hexp := hbr.2 SU hSU_ne hle2
      change SU.card + 2 ≤ (nbrs G SU).card at hexp
      omega
    · have hexW : ∃ w₀ : W₂, w₀ ∉ Set.range cs.ιW := by
        by_contra hall
        push Not at hall
        have := Fintype.card_le_of_surjective cs.ιW hall
        have := hbr.1
        omega
      rcases hexW with ⟨w₀, hw₀⟩
      have hdegW : 3 ≤ (Finset.univ.filter fun u : U₂ ↦ G.adj u w₀).card := by
        have h3W : 3 ≤ Fintype.card W₂ := by rw [← hbr.1]; exact h3
        exact degU_ge_three_of_isBrace (isBrace_dual hbr) h3W w₀
      have hsub_compl : (Finset.univ.filter fun u : U₂ ↦ G.adj u w₀) ⊆ SUᶜ := by
        intro u hu
        rw [Finset.mem_compl]
        intro huSU
        rcases Finset.mem_image.mp huSU with ⟨x, _, rfl⟩
        exact hno x w₀ hw₀ (Finset.mem_filter.mp hu).2
      have hle_compl : (Finset.univ.filter fun u : U₂ ↦ G.adj u w₀).card ≤ (SUᶜ).card :=
        Finset.card_le_card hsub_compl
      rw [Finset.card_compl] at hle_compl
      omega
  rcases hex_edge with ⟨x, w₀, hw₀_nr, hadj0⟩
  rcases isMatchingCovered_of_isBrace hbr h3 (cs.ιU x) w₀ hadj0 with ⟨M', hM'_adj, hM'_x⟩
  let OutU := {u : U₂ // u ∉ Set.range cs.ιU}
  let u₀ : OutU := cs.M_rest.symm ⟨w₀, hw₀_nr⟩
  classical
  let orbit : ℕ → Finset OutU := Nat.rec {u₀} fun _ prev ↦
    prev ∪ Finset.univ.filter fun u : OutU ↦ ∃ u' ∈ prev, M' u'.val = (cs.M_rest u).val
  have horbit_mono : Monotone orbit := by
    intro a b hab
    induction hab with
    | refl => exact Subset.rfl
    | @step m _ ih => exact ih.trans Finset.subset_union_left
  have horbit_stab : ∃ N, orbit (N + 1) = orbit N := by
    by_contra h
    push Not at h
    have hlt : ∀ n, (orbit n).card < (orbit (n + 1)).card := fun n ↦
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨horbit_mono (Nat.le_succ n), (h n).symm⟩)
    have hle : ∀ n, n ≤ (orbit n).card := by
      intro n; induction n with
      | zero => exact Nat.zero_le _
      | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hlt n))
    have h1 := hle (Fintype.card OutU + 1)
    have h2 : (orbit (Fintype.card OutU + 1)).card ≤ Fintype.card OutU := Finset.card_le_univ _
    omega
  rcases horbit_stab with ⟨N, hN⟩
  have hhit : ∃ u ∈ orbit N, M' u.val ∈ Set.range cs.ιW := by
    by_contra hno
    push Not at hno
    let f : {u : OutU // u ∈ orbit N} → {u : OutU // u ∈ orbit N} := fun ⟨u, hu⟩ ↦
      ⟨cs.M_rest.symm ⟨M' u.val, hno u hu⟩, by
        rw [← hN]
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, by simp⟩)⟩
    have hfinj : Function.Injective f := by
      rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ hEq
      have h1 : cs.M_rest.symm ⟨M' u₁.val, hno u₁ hu₁⟩ = cs.M_rest.symm ⟨M' u₂.val, hno u₂ hu₂⟩ :=
        congrArg Subtype.val hEq
      have h2 : M' u₁.val = M' u₂.val := congrArg Subtype.val (cs.M_rest.symm.injective h1)
      exact Subtype.ext (Subtype.ext (M'.injective h2))
    have hfsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hfinj
    have hu0_mem : u₀ ∈ orbit N := horbit_mono (Nat.zero_le N) (Finset.mem_singleton_self u₀)
    rcases hfsurj ⟨u₀, hu0_mem⟩ with ⟨⟨u', hu'⟩, hfu'⟩
    have h1 : cs.M_rest.symm ⟨M' u'.val, hno u' hu'⟩ = u₀ := congrArg Subtype.val hfu'
    have h2 : M' u'.val = w₀ := by
      have := congrArg (fun z ↦ (cs.M_rest z).val) h1
      simpa [u₀] using this
    have h3 : u'.val = cs.ιU x := M'.injective (h2.trans hM'_x.symm)
    exact u'.prop ⟨x, h3.symm⟩
  rcases hhit with ⟨u_end, hu_end, ⟨y, hy⟩⟩
  have hex_chain : ∀ n (u : OutU), u ∈ orbit n →
      ∃ (m : ℕ) (us : Fin (m + 1) → OutU),
        Function.Injective us ∧
        us 0 = u₀ ∧
        us (Fin.last m) = u ∧
        (∀ (i : Fin (m + 1)) (hi : i.val + 1 < m + 1),
          G.adj (us i).val (cs.M_rest (us ⟨i.val + 1, hi⟩)).val) := by
    intro n
    induction n with
    | zero =>
      intro u hu
      have hu_eq : u = u₀ := Finset.mem_singleton.mp hu
      subst hu_eq
      exact ⟨0, fun _ ↦ u₀, fun a b _ ↦ Fin.ext (by have := a.isLt; have := b.isLt; omega), rfl, rfl,
        fun i hi ↦ by have := i.isLt; omega⟩
    | succ n ih =>
      intro u hu
      rcases Finset.mem_union.mp hu with hu' | hu'
      · exact ih u hu'
      · rcases (Finset.mem_filter.mp hu').2 with ⟨u', hu'_mem, hMeq⟩
        rcases ih u' hu'_mem with ⟨m, us, hinj, h0, hlast, hmid⟩
        by_cases hmem : ∃ j : Fin (m + 1), us j = u
        · rcases hmem with ⟨j, hj⟩
          let us' : Fin (j.val + 1) → OutU :=
            fun i ↦ us ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt j.isLt)⟩
          refine ⟨j.val, us', ?_, h0, hj, ?_⟩
          · intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val (hinj hab))
          · intro i hi
            exact hmid ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt j.isLt)⟩
              (lt_of_lt_of_le hi (Nat.succ_le_of_lt j.isLt))
        · push Not at hmem
          let us' : Fin (m + 2) → OutU := Fin.snoc us u
          refine ⟨m + 1, us', ?_, ?_, by simp [us'], ?_⟩
          · intro a b hab
            by_cases ha : a.val < m + 1 <;> by_cases hb : b.val < m + 1
            · have ha' : us' a = us ⟨a.val, ha⟩ := by simp [us', Fin.snoc, ha]; rfl
              have hb' : us' b = us ⟨b.val, hb⟩ := by simp [us', Fin.snoc, hb]; rfl
              rw [ha', hb'] at hab
              exact Fin.ext (by simpa using congrArg Fin.val (hinj hab))
            · have hb_eq : b = Fin.last (m + 1) := Fin.ext (by simp [Fin.val_last]; have := b.isLt; omega)
              have ha' : us' a = us ⟨a.val, ha⟩ := by simp [us', Fin.snoc, ha]; rfl
              rw [ha', hb_eq] at hab; simp [us'] at hab
              exact (hmem ⟨a.val, ha⟩ hab).elim
            · have ha_eq : a = Fin.last (m + 1) := Fin.ext (by simp [Fin.val_last]; have := a.isLt; omega)
              have hb' : us' b = us ⟨b.val, hb⟩ := by simp [us', Fin.snoc, hb]; rfl
              rw [hb', ha_eq] at hab; simp [us'] at hab
              exact (hmem ⟨b.val, hb⟩ hab.symm).elim
            · exact Fin.ext (by omega)
          · change us' ⟨0, Nat.succ_pos _⟩ = u₀
            have : us' ⟨0, Nat.succ_pos _⟩ = us 0 := by simp [us']
            rw [this, h0]
          · intro i hi
            by_cases him : i.val + 1 < m + 1
            · have hi_lt : i.val < m + 1 := by omega
              have h1 : us' i = us ⟨i.val, hi_lt⟩ := by simp [us', Fin.snoc, hi_lt]; rfl
              have h2 : us' ⟨i.val + 1, hi⟩ = us ⟨i.val + 1, him⟩ := by simp [us', Fin.snoc, him]
              rw [h1, h2]
              exact hmid ⟨i.val, hi_lt⟩ him
            · have hi_eq : i.val = m := by omega
              have hi_lt : i.val < m + 1 := by omega
              have h1 : us' i = us (Fin.last m) := by
                have : us' i = us ⟨i.val, hi_lt⟩ := by simp [us', Fin.snoc, hi_lt]; rfl
                rw [this]; congr 1; exact Fin.ext hi_eq
              have h2 : us' ⟨i.val + 1, hi⟩ = u := by
                have : (⟨i.val + 1, hi⟩ : Fin (m + 2)) = Fin.last (m + 1) := Fin.ext (by simp [Fin.val_last]; omega)
                rw [this]; simp [us']
              rw [h1, h2, hlast, ← hMeq]
              exact hM'_adj u'.val
  rcases hex_chain N u_end hu_end with ⟨m, us, hinj, h0, hlast, hmid⟩
  refine ⟨x, y, ⟨m + 1, us, hinj, ?_, hmid, ?_⟩, Nat.succ_pos m⟩
  · simp only [Nat.succ_ne_zero, ↓reduceDIte]
    change G.adj (cs.ιU x) (cs.M_rest (us 0)).val
    rw [h0]
    simpa [u₀] using hadj0
  · intro _
    change G.adj (us (Fin.last m)).val (cs.ιW y)
    rw [hlast, hy]
    exact hM'_adj u_end.val

/-- If IsBisubdivision H K and |U₁| < |U₂|, then K is a bisubdivision of edgeBisubdivide H u w
for some edge (u, w) of H. -/
theorem exists_edgeBisubdivide_of_isBisubdivision_lt {U₁ W₁ U₂ W₂ : Type}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H : BipGraph U₁ W₁} {K : BipGraph U₂ W₂}
    (hb : IsBisubdivision H K) (hlt : Fintype.card U₁ < Fintype.card U₂) :
    ∃ u : U₁, ∃ w : W₁, H.adj u w ∧ IsBisubdivision (edgeBisubdivide H u w) K := by
  induction hb with
  | iso e =>
    have := Fintype.card_congr e.eU
    omega
  | bisubdivide H u₀ w₀ hadj =>
    exact ⟨u₀, w₀, hadj, IsBisubdivision.iso (bipGraphIso_refl _)⟩
  | @trans U₁ W₁ U₂ W₂ U₃ W₃ _ _ _ _ _ _ _ _ _ _ _ _ H K₁ K₂ hb₁ hb₂ ih₁ ih₂ =>
    have hle₁ : Fintype.card U₁ ≤ Fintype.card U₂ := card_le_of_isBisubdivision hb₁
    by_cases hlt₁ : Fintype.card U₁ < Fintype.card U₂
    · rcases ih₁ hlt₁ with ⟨u, w, hadj, hsub⟩
      exact ⟨u, w, hadj, IsBisubdivision.trans hsub hb₂⟩
    · have heq₁ : Fintype.card U₁ = Fintype.card U₂ := by omega
      have hlt₂ : Fintype.card U₂ < Fintype.card U₃ := by omega
      rcases iso_of_isBisubdivision_of_card_eq hb₁ heq₁ with ⟨e⟩
      rcases ih₂ hlt₂ with ⟨u', w', hadj', hsub'⟩
      let u := e.eU.symm u'
      let w := e.eW.symm w'
      have hadj : H.adj u w := by
        exact (e.map_adj u w).mp (by simpa [u, w] using hadj')
      have hiso : BipGraph.Iso (edgeBisubdivide H u w) (edgeBisubdivide K₁ u' w') :=
        { eU := Equiv.optionCongr e.eU
          eW := Equiv.optionCongr e.eW
          map_adj := fun a b ↦ by
            rcases a with _ | a <;> rcases b with _ | b
            · simp [edgeBisubdivide]
            · simp [edgeBisubdivide, w, Equiv.eq_symm_apply]
            · simp [edgeBisubdivide, u, Equiv.eq_symm_apply]
            · simp [edgeBisubdivide, e.map_adj, u, w, Equiv.eq_symm_apply] }
      exact ⟨u, w, hadj, IsBisubdivision.trans (IsBisubdivision.iso hiso) hsub'⟩

/-- **Theorem 5.1 (Case 1 of RST 6.6):**
If G is a Pfaffian brace containing Heawood as a matching minor and G ≇ Heawood, then G contains
a conformal bisubdivision of edgeBisubdivide HeawoodGraph.toBipGraph u w for some edge (u, w). -/
theorem exists_bisub_heawood_of_not_iso {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {G : BipGraph U W} (hbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hm : HasMatchingMinor HeawoodGraph.toBipGraph G)
    (hni : ¬ Nonempty (HeawoodGraph.toBipGraph.Iso G)) :
    ∃ u w : Fin 7, HeawoodGraph.adj u w ∧
      HasConformalBisubdivision (edgeBisubdivide HeawoodGraph.toBipGraph u w) G := by
  have hcb0 : HasConformalBisubdivision HeawoodGraph.toBipGraph G :=
    hasConformalBisubdivision_of_hasMatchingMinor heawoodGraph_hasMaxDegLeThree hm
  let P : ℕ → Prop := fun n ↦
    ∃ (U' W' : Type) (_ : Fintype U') (_ : Fintype W') (_ : DecidableEq U') (_ : DecidableEq W')
      (K : BipGraph U' W'),
      Fintype.card U' = n ∧ IsBisubdivision HeawoodGraph.toBipGraph K ∧
        Nonempty (ConformalSubgraph K G)
  have hP_bdd : ∀ n, P n → n ≤ Fintype.card U := by
    rintro n ⟨_, _, _, _, _, _, K, rfl, _, ⟨cs⟩⟩
    exact Fintype.card_le_of_injective cs.ιU cs.ιU.injective
  have hP_ex : ∃ n, P n := by
    rcases hcb0 with ⟨U', W', _, _, _, _, K, hb, hcs⟩
    exact ⟨Fintype.card U', U', W', inferInstance, inferInstance, inferInstance, inferInstance,
      K, rfl, hb, hcs⟩
  classical
  let S : Finset ℕ := (Finset.range (Fintype.card U + 1)).filter P
  have hSne : S.Nonempty := by
    rcases hP_ex with ⟨n, hPn⟩
    exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hP_bdd n hPn)), hPn⟩⟩
  let nMax := S.max' hSne
  have hnMax_mem : P nMax := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hnMax_ge : ∀ n, P n → n ≤ nMax := fun n hPn ↦
    Finset.le_max' S n (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hP_bdd n hPn)), hPn⟩)
  rcases hnMax_mem with ⟨U', W', _, _, _, _, K, hcardK, hbK, ⟨csK⟩⟩
  have h7leK : 7 ≤ Fintype.card U' := by
    have := card_le_of_isBisubdivision hbK
    simpa [Fintype.card_fin] using this
  have h7leG : 7 ≤ Fintype.card U := by
    have := Fintype.card_le_of_injective csK.ιU csK.ιU.injective
    omega
  by_cases hKeq7 : Fintype.card U' = 7
  · have hGne7 : Fintype.card U ≠ 7 := fun hG7 ↦
      hni (iso_heawood_of_card_eq_seven_of_hasMatchingMinor G hG7 (hbr.1.symm.trans hG7) hpf hm)
    have hltKG : Fintype.card U' < Fintype.card U := by omega
    have hneU' : Nonempty U' := Fintype.card_pos_iff.mp (by omega)
    rcases exists_altPath_pos_of_strict_conformalSubgraph hbr (by omega) csK hneU' hltKG with
      ⟨x, y, path, hlen⟩
    by_cases hadj : K.adj x y
    · have hb' : IsBisubdivision HeawoodGraph.toBipGraph
          (addAltPathGraph (deleteEdge K x y) x y path.len) :=
        IsBisubdivision.trans hbK (isBisubdivision_replaceEdge_altPath K x y hadj path.len)
      let csDel : ConformalSubgraph (deleteEdge K x y) G :=
        { ιU := csK.ιU
          ιW := csK.ιW
          map_adj := fun u w h ↦ csK.map_adj u w h.1
          M_rest := csK.M_rest
          M_rest_adj := csK.M_rest_adj }
      let pathDel : AltPath csDel x y :=
        { len := path.len
          us := path.us
          us_inj := path.us_inj
          adj_first := path.adj_first
          adj_mid := path.adj_mid
          adj_last := path.adj_last }
      have cs' : ConformalSubgraph (addAltPathGraph (deleteEdge K x y) x y path.len) G :=
        conformalSubgraph_addAltPath csDel pathDel
      have hP' : P (Fintype.card (U' ⊕ Fin path.len)) :=
        ⟨U' ⊕ Fin path.len, W' ⊕ Fin path.len, inferInstance, inferInstance,
          inferInstance, inferInstance, _, rfl, hb', ⟨cs'⟩⟩
      have hle := hnMax_ge _ hP'
      rw [Fintype.card_sum, Fintype.card_fin] at hle
      omega
    · have hm_add : HasMatchingMinor (addEdge K x y) G :=
        hasMatchingMinor_addEdge_of_altPath csK hadj path
      have hpf_add : HasBipartitePfaffianSigning (addEdge K x y) :=
        hasBipartitePfaffianSigning_of_matchingMinor hm_add hpf
      rcases iso_of_isBisubdivision_of_card_eq hbK (by simpa [Fintype.card_fin] using hKeq7.symm) with ⟨e⟩
      exact (not_pfaffian_addEdge_of_iso_heawood e hadj hpf_add).elim
  · have hlt7 : Fintype.card (Fin 7) < Fintype.card U' := by
      simp only [Fintype.card_fin]; omega
    rcases exists_edgeBisubdivide_of_isBisubdivision_lt hbK hlt7 with ⟨u, w, hadj, hb_sub⟩
    exact ⟨u, w, hadj, U', W', inferInstance, inferInstance, inferInstance, inferInstance,
      K, hb_sub, ⟨csK⟩⟩



open Finset MathLean.Erdos151.C3 MathLean.Erdos151.C4 MathLean.Erdos151.D1 MathLean.Erdos151.D3 MathLean.Erdos151.D4

/-- The type of edges of a bipartite graph H. -/
abbrev Edge {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] (H : BipGraph U W) :=
  { p : U × W // H.adj p.1 p.2 }

/-- Explicit edge-length bisubdivision model: each edge e = (u, w) of H is replaced by a path
    of 2 * (len e) + 1 edges:
    u -- w_{e,0} -- u_{e,0} -- w_{e,1} -- u_{e,1} -- ... -- w_{e,l-1} -- u_{e,l-1} -- w.
    When len e = 0, u is directly adjacent to w. -/
noncomputable def BisubGraph {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (len : Edge H → ℕ) :
    BipGraph (U ⊕ Σ e : Edge H, Fin (len e)) (W ⊕ Σ e : Edge H, Fin (len e)) where
  adj a b := match a, b with
    | Sum.inl u, Sum.inl w => ∃ h : H.adj u w, len ⟨(u, w), h⟩ = 0
    | Sum.inl u, Sum.inr ⟨e, j⟩ => e.1.1 = u ∧ j.val = 0
    | Sum.inr ⟨e, i⟩, Sum.inl w => e.1.2 = w ∧ i.val + 1 = len e
    | Sum.inr ⟨e₁, i⟩, Sum.inr ⟨e₂, j⟩ => e₁ = e₂ ∧ (i.val = j.val ∨ i.val + 1 = j.val)
  decAdj := by classical infer_instance

/-- BisubGraph H (fun _ => 0) is isomorphic to H. -/
noncomputable def bisubGraph_zero_iso {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (H : BipGraph U W) :
    BipGraph.Iso H (BisubGraph H (fun _ ↦ 0)) where
  eU := {
    toFun := Sum.inl
    invFun := fun s ↦ match s with
      | Sum.inl u => u
      | Sum.inr ⟨_, i⟩ => Fin.elim0 i
    left_inv := fun _ ↦ rfl
    right_inv := fun s ↦ match s with
      | Sum.inl _ => rfl
      | Sum.inr ⟨_, i⟩ => Fin.elim0 i
  }
  eW := {
    toFun := Sum.inl
    invFun := fun s ↦ match s with
      | Sum.inl w => w
      | Sum.inr ⟨_, i⟩ => Fin.elim0 i
    left_inv := fun _ ↦ rfl
    right_inv := fun s ↦ match s with
      | Sum.inl _ => rfl
      | Sum.inr ⟨_, i⟩ => Fin.elim0 i
  }
  map_adj u w := by simp [BisubGraph]

/-- Insert one new index at position k (0 ≤ k ≤ len e₀) into the sigma type
    Σ e, Fin (len e) at e₀. -/
noncomputable def bisubInsertSig {ι : Type*} [DecidableEq ι]
    (len : ι → ℕ) (e₀ : ι) (k : ℕ) (hk : k ≤ len e₀) :
    Option (Σ e : ι, Fin (len e)) ≃ Σ e : ι, Fin (Function.update len e₀ (len e₀ + 1) e) where
  toFun o := match o with
    | none => ⟨e₀, ⟨k, by simp; omega⟩⟩
    | some ⟨e, i⟩ =>
      ⟨e, if he : e = e₀ then
        ⟨if i.val < k then i.val else i.val + 1, by
          subst e; simp only [Function.update_self]; split_ifs <;> have := i.isLt <;> omega⟩
      else
        ⟨i.val, by rw [Function.update_of_ne he]; exact i.isLt⟩⟩
  invFun s := match s with
    | ⟨e, i⟩ =>
      if he : e = e₀ then
        if hlt : i.val < k then
          some ⟨e₀, ⟨i.val, by omega⟩⟩
        else if heq : i.val = k then
          none
        else
          some ⟨e₀, ⟨i.val - 1, by
            subst e; have hi : i.val < len e₀ + 1 := by simpa using i.isLt
            omega⟩⟩
      else
        some ⟨e, ⟨i.val, by simpa [he] using i.isLt⟩⟩
  left_inv := by
    rintro (_ | ⟨e, i⟩)
    · simp
    · by_cases he : e = e₀
      · subst e
        by_cases hi : i.val < k
        · simp [hi]
        · have h1 : ¬ i.val + 1 < k := by omega
          have h2 : i.val + 1 ≠ k := by omega
          simp [hi, h1, h2]
      · simp [he]
  right_inv := by
    rintro ⟨e, i⟩
    by_cases he : e = e₀
    · subst e
      by_cases hlt : i.val < k
      · simp [hlt]
      · by_cases heq : i.val = k
        · simp [hlt, heq]; exact Fin.ext heq.symm
        · have h1 : ¬ i.val - 1 < k := by omega
          have hi' : i.val < len e₀ + 1 := by simpa using i.isLt
          simp [hlt, heq, h1]; exact Fin.ext (by dsimp; omega)
    · simp [he]

noncomputable def bisubInsertSide {α ι : Type*} [DecidableEq ι]
    (len : ι → ℕ) (e₀ : ι) (k : ℕ) (hk : k ≤ len e₀) :
    Option (α ⊕ Σ e : ι, Fin (len e)) ≃
      (α ⊕ Σ e : ι, Fin (Function.update len e₀ (len e₀ + 1) e)) where
  toFun o := match o with
    | none => Sum.inr (bisubInsertSig len e₀ k hk none)
    | some (Sum.inl a) => Sum.inl a
    | some (Sum.inr x) => Sum.inr (bisubInsertSig len e₀ k hk (some x))
  invFun s := match s with
    | Sum.inl a => some (Sum.inl a)
    | Sum.inr y => Option.map Sum.inr ((bisubInsertSig len e₀ k hk).symm y)
  left_inv := by
    rintro (_ | a | x)
    · simp [Equiv.symm_apply_apply]
    · rfl
    · simp [Equiv.symm_apply_apply]
  right_inv := by
    rintro (a | y)
    · rfl
    · cases h : (bisubInsertSig len e₀ k hk).symm y with
      | none =>
        have : y = bisubInsertSig len e₀ k hk none := by rw [← h, Equiv.apply_symm_apply]
        simp [this]
      | some x =>
        have : y = bisubInsertSig len e₀ k hk (some x) := by rw [← h, Equiv.apply_symm_apply]
        simp [this]

lemma bisubInsertSig_fst_none {ι : Type*} [DecidableEq ι]
    (len : ι → ℕ) (e₀ : ι) (k : ℕ) (hk : k ≤ len e₀) :
    (bisubInsertSig len e₀ k hk none).1 = e₀ := rfl

lemma bisubInsertSig_val_none {ι : Type*} [DecidableEq ι]
    (len : ι → ℕ) (e₀ : ι) (k : ℕ) (hk : k ≤ len e₀) :
    (bisubInsertSig len e₀ k hk none).2.val = k := rfl

lemma bisubInsertSig_fst_some {ι : Type*} [DecidableEq ι]
    (len : ι → ℕ) (e₀ : ι) (k : ℕ) (hk : k ≤ len e₀) (e : ι) (i : Fin (len e)) :
    (bisubInsertSig len e₀ k hk (some ⟨e, i⟩)).1 = e := by
  rfl

lemma bisubInsertSig_val_some {ι : Type*} [DecidableEq ι]
    (len : ι → ℕ) (e₀ : ι) (k : ℕ) (hk : k ≤ len e₀) (e : ι) (i : Fin (len e)) :
    (bisubInsertSig len e₀ k hk (some ⟨e, i⟩)).2.val =
      if e = e₀ then (if i.val < k then i.val else i.val + 1) else i.val := by
  dsimp only [bisubInsertSig, Equiv.coe_fn_mk]
  by_cases he : e = e₀
  · subst e; simp
  · simp [he]

lemma bisubGraph_adj_inr_inr {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (len : Edge H → ℕ)
    (x y : Σ e : Edge H, Fin (len e)) :
    (BisubGraph H len).adj (Sum.inr x) (Sum.inr y) ↔
      x.1 = y.1 ∧ (x.2.val = y.2.val ∨ x.2.val + 1 = y.2.val) := Iff.rfl

lemma bisubGraph_adj_inl_inr {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (len : Edge H → ℕ) (u : U) (y : Σ e : Edge H, Fin (len e)) :
    (BisubGraph H len).adj (Sum.inl u) (Sum.inr y) ↔ y.1.1.1 = u ∧ y.2.val = 0 := Iff.rfl

lemma bisubGraph_adj_inr_inl {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (len : Edge H → ℕ) (x : Σ e : Edge H, Fin (len e)) (w : W) :
    (BisubGraph H len).adj (Sum.inr x) (Sum.inl w) ↔ x.1.1.2 = w ∧ x.2.val + 1 = len x.1 := Iff.rfl

/-- Bisubdividing the initial edge of e₀ in BisubGraph H len increments len at e₀. -/
theorem edgeBisubdivide_bisubGraph_iso_first {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (len : Edge H → ℕ) (e₀ : Edge H) :
    (len e₀ = 0 → Nonempty (BipGraph.Iso
      (edgeBisubdivide (BisubGraph H len) (Sum.inl e₀.1.1) (Sum.inl e₀.1.2))
      (BisubGraph H (Function.update len e₀ (len e₀ + 1))))) ∧
    (∀ hpos : 0 < len e₀, Nonempty (BipGraph.Iso
      (edgeBisubdivide (BisubGraph H len) (Sum.inl e₀.1.1) (Sum.inr ⟨e₀, ⟨0, hpos⟩⟩))
      (BisubGraph H (Function.update len e₀ (len e₀ + 1))))) := by
  constructor
  · intro hlen0
    refine ⟨⟨bisubInsertSide len e₀ 0 (Nat.zero_le _), bisubInsertSide len e₀ 0 (Nat.zero_le _), fun x y ↦ ?_⟩⟩
    rcases x with _ | u' | ⟨e', i'⟩ <;> rcases y with _ | w' | ⟨e'', j'⟩
    · simp [bisubInsertSide, bisubGraph_adj_inr_inr, bisubInsertSig_fst_none, bisubInsertSig_val_none, edgeBisubdivide]
    · simp [bisubInsertSide, bisubGraph_adj_inr_inl, bisubInsertSig_fst_none, bisubInsertSig_val_none,
        edgeBisubdivide, hlen0, eq_comm]
    · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inr_inr, bisubInsertSig_fst_none,
        bisubInsertSig_val_none, bisubInsertSig_fst_some, bisubInsertSig_val_some, edgeBisubdivide]
      by_cases he'' : e'' = e₀
      · subst he''; have := j'.isLt; omega
      · simp [he'', Ne.symm he'']
    · simp [bisubInsertSide, bisubGraph_adj_inl_inr, bisubInsertSig_fst_none, bisubInsertSig_val_none,
        edgeBisubdivide, eq_comm]
    · simp only [bisubInsertSide, Equiv.coe_fn_mk, BisubGraph, edgeBisubdivide, Sum.inl.injEq]
      constructor
      · rintro ⟨h, hup⟩
        have hne : (⟨(u', w'), h⟩ : Edge H) ≠ e₀ := by
          intro heq; rw [heq, Function.update_self] at hup; omega
        refine ⟨⟨h, by rwa [Function.update_of_ne hne] at hup⟩, fun ⟨hu, hw⟩ ↦ hne (Subtype.ext (Prod.ext hu hw))⟩
      · rintro ⟨⟨h, hl⟩, hne⟩
        have hne' : (⟨(u', w'), h⟩ : Edge H) ≠ e₀ := fun heq ↦
          hne ⟨congrArg (fun p : Edge H ↦ p.1.1) heq, congrArg (fun p : Edge H ↦ p.1.2) heq⟩
        exact ⟨h, by rwa [Function.update_of_ne hne']⟩
    · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inl_inr, bisubInsertSig_fst_some,
        bisubInsertSig_val_some, edgeBisubdivide]
      by_cases he'' : e'' = e₀
      · subst he''; have := j'.isLt; omega
      · simp [he'', BisubGraph]
    · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inr_inr, bisubInsertSig_fst_none,
        bisubInsertSig_val_none, bisubInsertSig_fst_some, bisubInsertSig_val_some, edgeBisubdivide]
      by_cases he' : e' = e₀
      · subst he'; have := i'.isLt; omega
      · simp [he']
    · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inr_inl, bisubInsertSig_fst_some,
        bisubInsertSig_val_some, edgeBisubdivide]
      by_cases he' : e' = e₀
      · subst he'; have := i'.isLt; omega
      · simp [he', Function.update_of_ne he', BisubGraph]
    · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inr_inr, bisubInsertSig_fst_some,
        bisubInsertSig_val_some, edgeBisubdivide]
      by_cases he' : e' = e₀
      · subst he'; have := i'.isLt; omega
      · by_cases he'' : e'' = e₀
        · subst he''; have := j'.isLt; omega
        · simp [he', he'', BisubGraph]
  · intro hpos
    refine ⟨⟨bisubInsertSide len e₀ 0 (Nat.zero_le _), bisubInsertSide len e₀ 0 (Nat.zero_le _), fun x y ↦ ?_⟩⟩
    rcases x with _ | u' | ⟨e', i'⟩ <;> rcases y with _ | w' | ⟨e'', j'⟩
    · simp [bisubInsertSide, bisubGraph_adj_inr_inr, bisubInsertSig_fst_none, bisubInsertSig_val_none, edgeBisubdivide]
    · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inr_inl, bisubInsertSig_fst_none,
        bisubInsertSig_val_none, Function.update_self, edgeBisubdivide]
      constructor
      · rintro ⟨_, h1⟩; omega
      · intro h; cases h
    · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inr_inr, bisubInsertSig_fst_none,
        bisubInsertSig_val_none, bisubInsertSig_fst_some, bisubInsertSig_val_some, edgeBisubdivide]
      by_cases he'' : e'' = e₀
      · subst he''
        simp only [ite_true, Nat.not_lt_zero, ite_false, zero_add, Nat.add_right_cancel_iff,
          Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
        constructor
        · rintro (h | h)
          · omega
          · exact Fin.ext (by dsimp; omega)
        · intro h; right; have := congrArg Fin.val h; dsimp at this; omega
      · simp [he'', Ne.symm he'']
    · simp [bisubInsertSide, bisubGraph_adj_inl_inr, bisubInsertSig_fst_none, bisubInsertSig_val_none,
        edgeBisubdivide, eq_comm]
    · simp only [bisubInsertSide, Equiv.coe_fn_mk, BisubGraph, edgeBisubdivide]
      constructor
      · rintro ⟨h, hup⟩
        have hne : (⟨(u', w'), h⟩ : Edge H) ≠ e₀ := by
          intro heq; rw [heq, Function.update_self] at hup; omega
        exact ⟨⟨h, by rwa [Function.update_of_ne hne] at hup⟩, fun ⟨_, h2⟩ ↦ by cases h2⟩
      · rintro ⟨⟨h, hl⟩, _⟩
        have hne : (⟨(u', w'), h⟩ : Edge H) ≠ e₀ := by intro heq; rw [heq] at hl; omega
        exact ⟨h, by rwa [Function.update_of_ne hne]⟩
    · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inl_inr, bisubInsertSig_fst_some,
        bisubInsertSig_val_some, edgeBisubdivide]
      by_cases he'' : e'' = e₀
      · subst he''
        simp only [ite_true, Nat.not_lt_zero, ite_false, BisubGraph, Sum.inl.injEq, Sum.inr.injEq,
          Sigma.mk.inj_iff, heq_eq_eq, true_and]
        constructor
        · rintro ⟨_, h1⟩; omega
        · rintro ⟨⟨hu, hj⟩, hne⟩; exact (hne ⟨hu.symm, Fin.ext hj⟩).elim
      · simp [he'', BisubGraph]
    · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inr_inr, bisubInsertSig_fst_none,
        bisubInsertSig_val_none, bisubInsertSig_fst_some, bisubInsertSig_val_some, edgeBisubdivide]
      by_cases he' : e' = e₀
      · subst he'; simp only [ite_true, Nat.not_lt_zero, ite_false]; constructor
        · rintro ⟨_, h | h⟩ <;> omega
        · intro h; cases h
      · simp [he']
    · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inr_inl, bisubInsertSig_fst_some,
        bisubInsertSig_val_some, edgeBisubdivide]
      by_cases he' : e' = e₀
      · subst he'; simp [Function.update_self, BisubGraph]
      · simp [he', Function.update_of_ne he', BisubGraph]
    · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inr_inr, bisubInsertSig_fst_some,
        bisubInsertSig_val_some, edgeBisubdivide]
      by_cases he' : e' = e₀ <;> by_cases he'' : e'' = e₀
      · subst he'; subst he''; simp [BisubGraph]
      · subst he'; simp [he'', Ne.symm he'', BisubGraph]
      · subst he''; simp [he', Ne.symm he', BisubGraph]
      · simp [he', he'', BisubGraph]

/-- Bisubdividing any edge of BisubGraph H len yields a graph isomorphic to
    BisubGraph H (Function.update len e₀ (len e₀ + 1)) for some edge e₀ of H. -/
theorem edgeBisubdivide_bisubGraph_iso {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (len : Edge H → ℕ)
    (a : U ⊕ Σ e : Edge H, Fin (len e))
    (b : W ⊕ Σ e : Edge H, Fin (len e))
    (hab : (BisubGraph H len).adj a b) :
    ∃ e₀ : Edge H, Nonempty (BipGraph.Iso
      (edgeBisubdivide (BisubGraph H len) a b)
      (BisubGraph H (Function.update len e₀ (len e₀ + 1)))) := by
  have hinl_inl : ∀ (e₀ : Edge H) (u' : U) (w' : W),
      ¬ (Sum.inl u' = a ∧ Sum.inl w' = b) →
      (∀ (h : H.adj u' w'), (⟨(u', w'), h⟩ : Edge H) = e₀ → len e₀ ≠ 0) →
      ((BisubGraph H (Function.update len e₀ (len e₀ + 1))).adj (Sum.inl u') (Sum.inl w') ↔
        (edgeBisubdivide (BisubGraph H len) a b).adj (some (Sum.inl u')) (some (Sum.inl w'))) := by
    intro e₀ u' w' hne_ab hne0
    simp only [BisubGraph, edgeBisubdivide]
    constructor
    · rintro ⟨h, hup⟩
      have hne : (⟨(u', w'), h⟩ : Edge H) ≠ e₀ := by
        intro heq; rw [heq, Function.update_self] at hup; omega
      exact ⟨⟨h, by rwa [Function.update_of_ne hne] at hup⟩, hne_ab⟩
    · rintro ⟨⟨h, hl⟩, _⟩
      have hne : (⟨(u', w'), h⟩ : Edge H) ≠ e₀ := fun heq ↦ hne0 h heq (by rwa [← heq])
      exact ⟨h, by rwa [Function.update_of_ne hne]⟩
  rcases a with u | ⟨e₁, i⟩ <;> rcases b with w | ⟨e₂, j⟩
  · -- Case 1: direct edge (Sum.inl u, Sum.inl w)
    rcases hab with ⟨hadj, hlen0⟩
    exact ⟨⟨(u, w), hadj⟩, (edgeBisubdivide_bisubGraph_iso_first H len ⟨(u, w), hadj⟩).1 hlen0⟩
  · -- Case 2: first edge (Sum.inl u, Sum.inr ⟨e₂, j⟩)
    rcases hab with ⟨hu, hj0⟩
    have hj_eq : j = ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt⟩ := Fin.ext hj0
    subst hu; rw [hj_eq]
    exact ⟨e₂, (edgeBisubdivide_bisubGraph_iso_first H len e₂).2 (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩
  · -- Case 3: last edge (Sum.inr ⟨e₁, i⟩, Sum.inl w)
    rcases hab with ⟨hw, hi_last⟩
    refine ⟨e₁, ⟨⟨bisubInsertSide len e₁ (len e₁) le_rfl, bisubInsertSide len e₁ (len e₁) le_rfl, fun x y ↦ ?_⟩⟩⟩
    rcases x with _ | u' | ⟨e', i'⟩ <;> rcases y with _ | w' | ⟨e'', j'⟩
    · simp [bisubInsertSide, bisubGraph_adj_inr_inr, bisubInsertSig_fst_none, bisubInsertSig_val_none, edgeBisubdivide]
    · simp [bisubInsertSide, bisubGraph_adj_inr_inl, bisubInsertSig_fst_none, bisubInsertSig_val_none,
        Function.update_self, edgeBisubdivide, hw, eq_comm]
    · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inr_inr, bisubInsertSig_fst_none,
        bisubInsertSig_val_none, bisubInsertSig_fst_some, bisubInsertSig_val_some, edgeBisubdivide]
      by_cases he'' : e'' = e₁
      · subst he''; simp only [ite_true, j'.isLt, ite_true]
        constructor
        · rintro ⟨_, h | h⟩ <;> omega
        · intro h; cases h
      · simp [he'', Ne.symm he'']
    · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inl_inr, bisubInsertSig_fst_none,
        bisubInsertSig_val_none, edgeBisubdivide]
      constructor
      · rintro ⟨_, h0⟩; omega
      · intro h; cases h
    · exact hinl_inl e₁ u' w' (fun ⟨h1, _⟩ ↦ by cases h1) (fun _ _ h0 ↦ by omega)
    · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inl_inr, bisubInsertSig_fst_some,
        bisubInsertSig_val_some, edgeBisubdivide]
      by_cases he'' : e'' = e₁
      · subst he''; simp [j'.isLt, BisubGraph]
      · simp [he'', BisubGraph]
    · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inr_inr, bisubInsertSig_fst_none,
        bisubInsertSig_val_none, bisubInsertSig_fst_some, bisubInsertSig_val_some, edgeBisubdivide]
      by_cases he' : e' = e₁
      · subst he'
        simp only [ite_true, i'.isLt, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
        constructor
        · rintro (h | h)
          · omega
          · exact Fin.ext (by omega)
        · intro h; right; rw [h]; exact hi_last
      · simp [he']
    · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inr_inl, bisubInsertSig_fst_some,
        bisubInsertSig_val_some, edgeBisubdivide]
      by_cases he' : e' = e₁
      · subst he'
        simp only [ite_true, i'.isLt, Function.update_self, BisubGraph, Sum.inr.injEq,
          Sum.inl.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
        constructor
        · rintro ⟨_, h1⟩; omega
        · rintro ⟨⟨hw', hi'⟩, hne⟩; exact (hne ⟨Fin.ext (by omega), hw'.symm.trans hw⟩).elim
      · simp [he', Function.update_of_ne he', BisubGraph]
    · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inr_inr, bisubInsertSig_fst_some,
        bisubInsertSig_val_some, edgeBisubdivide]
      by_cases he' : e' = e₁ <;> by_cases he'' : e'' = e₁
      · subst he'; subst he''; simp [i'.isLt, j'.isLt, BisubGraph]
      · subst he'; simp [he'', Ne.symm he'', BisubGraph]
      · subst he''; simp [he', Ne.symm he', BisubGraph]
      · simp [he', he'', BisubGraph]
  · -- Case 4: internal edge (Sum.inr ⟨e₁, i⟩, Sum.inr ⟨e₂, j⟩)
    rcases hab with ⟨he, hij_eq | hij_succ⟩
    · -- Case 4a: matching edge i.val = j.val -> insert none_U at i.val, none_W at i.val + 1
      subst he
      have hi_le : i.val ≤ len e₁ := le_of_lt i.isLt
      have hi1_le : i.val + 1 ≤ len e₁ := Nat.succ_le_of_lt i.isLt
      refine ⟨e₁, ⟨⟨bisubInsertSide len e₁ i.val hi_le,
                    bisubInsertSide len e₁ (i.val + 1) hi1_le, fun x y ↦ ?_⟩⟩⟩
      rcases x with _ | u' | ⟨e', i'⟩ <;> rcases y with _ | w' | ⟨e'', j'⟩
      · simp [bisubInsertSide, bisubGraph_adj_inr_inr, bisubInsertSig_fst_none, bisubInsertSig_val_none, edgeBisubdivide]
      · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inr_inl, bisubInsertSig_fst_none,
          bisubInsertSig_val_none, Function.update_self, edgeBisubdivide]
        have := i.isLt; constructor
        · rintro ⟨_, h1⟩; omega
        · intro h; cases h
      · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inr_inr, bisubInsertSig_fst_none,
          bisubInsertSig_val_none, bisubInsertSig_fst_some, bisubInsertSig_val_some, edgeBisubdivide]
        by_cases he'' : e'' = e₁
        · subst he''
          simp only [ite_true, true_and, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq]
          have hj_iff : j' = j ↔ j'.val = i.val := ⟨fun h ↦ by subst h; exact hij_eq.symm, fun h ↦ Fin.ext (by omega)⟩
          rw [hj_iff]; split_ifs <;> constructor <;> intro h <;> first | (rcases h with h | h <;> omega) | omega
        · simp [he'', Ne.symm he'']
      · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inl_inr, bisubInsertSig_fst_none,
          bisubInsertSig_val_none, edgeBisubdivide]
        constructor
        · rintro ⟨_, h0⟩; omega
        · intro h; cases h
      · exact hinl_inl e₁ u' w' (fun ⟨h1, _⟩ ↦ by cases h1) (fun _ _ h0 ↦ by omega)
      · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inl_inr, bisubInsertSig_fst_some,
          bisubInsertSig_val_some, edgeBisubdivide]
        by_cases he'' : e'' = e₁
        · subst he''; simp only [ite_true, BisubGraph]
          by_cases hjlt : j'.val < i.val + 1
          · simp only [hjlt, ite_true]; constructor
            · intro h; exact ⟨h, fun ⟨h1, _⟩ ↦ by cases h1⟩
            · exact fun h ↦ h.1
          · simp only [hjlt, ite_false]; constructor
            · rintro ⟨_, h0⟩; omega
            · rintro ⟨⟨_, h0⟩, _⟩; omega
        · simp [he'', BisubGraph]
      · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inr_inr, bisubInsertSig_fst_none,
          bisubInsertSig_val_none, bisubInsertSig_fst_some, bisubInsertSig_val_some, edgeBisubdivide]
        by_cases he' : e' = e₁
        · subst he'
          simp only [ite_true, true_and, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq]
          have hi_iff : i' = i ↔ i'.val = i.val := ⟨congrArg Fin.val, Fin.ext⟩
          rw [hi_iff]; split_ifs <;> constructor <;> intro h <;> first | (rcases h with h | h <;> omega) | omega
        · simp [he']
      · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inr_inl, bisubInsertSig_fst_some,
          bisubInsertSig_val_some, edgeBisubdivide]
        by_cases he' : e' = e₁
        · subst he'; simp only [ite_true, Function.update_self, BisubGraph]
          have := i.isLt
          split_ifs
          · constructor
            · rintro ⟨_, h1⟩; omega
            · rintro ⟨⟨_, h1⟩, _⟩; omega
          · constructor
            · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, fun ⟨_, h'⟩ ↦ by cases h'⟩
            · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨h1, by omega⟩
        · simp [he', Function.update_of_ne he', BisubGraph]
      · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inr_inr, bisubInsertSig_fst_some,
          bisubInsertSig_val_some, edgeBisubdivide]
        by_cases he' : e' = e₁ <;> by_cases he'' : e'' = e₁
        · subst he'; subst he''
          simp only [ite_true, true_and, BisubGraph, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq]
          have hi_iff : i' = i ↔ i'.val = i.val := ⟨congrArg Fin.val, Fin.ext⟩
          have hj_iff : j' = j ↔ j'.val = i.val := ⟨fun h ↦ by subst h; exact hij_eq.symm, fun h ↦ Fin.ext (by omega)⟩
          rw [hi_iff, hj_iff]
          split_ifs <;> constructor <;> intro h
          all_goals first | (rcases h with h | h <;> exact ⟨by omega, fun ⟨h1, h2⟩ ↦ by omega⟩) | (rcases h with ⟨h | h, hne⟩ <;> omega) | omega
        · subst he'; simp [he'', Ne.symm he'', BisubGraph]
        · subst he''; simp [he', Ne.symm he', BisubGraph]
        · simp only [he', he'', ite_false, BisubGraph]
          constructor
          · intro h; exact ⟨h, fun ⟨h1, _⟩ ↦ he' (congrArg Sigma.fst (Sum.inr.inj h1))⟩
          · exact fun h ↦ h.1
    · -- Case 4b: non-matching edge i.val + 1 = j.val -> insert none_U at i.val + 1, none_W at i.val + 1
      subst he
      have hi1_le : i.val + 1 ≤ len e₁ := Nat.succ_le_of_lt i.isLt
      refine ⟨e₁, ⟨⟨bisubInsertSide len e₁ (i.val + 1) hi1_le,
                    bisubInsertSide len e₁ (i.val + 1) hi1_le, fun x y ↦ ?_⟩⟩⟩
      rcases x with _ | u' | ⟨e', i'⟩ <;> rcases y with _ | w' | ⟨e'', j'⟩
      · simp [bisubInsertSide, bisubGraph_adj_inr_inr, bisubInsertSig_fst_none, bisubInsertSig_val_none, edgeBisubdivide]
      · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inr_inl, bisubInsertSig_fst_none,
          bisubInsertSig_val_none, Function.update_self, edgeBisubdivide]
        have := j.isLt; constructor
        · rintro ⟨_, h1⟩; omega
        · intro h; cases h
      · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inr_inr, bisubInsertSig_fst_none,
          bisubInsertSig_val_none, bisubInsertSig_fst_some, bisubInsertSig_val_some, edgeBisubdivide]
        by_cases he'' : e'' = e₁
        · subst he''
          simp only [ite_true, true_and, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq]
          have hj_iff : j' = j ↔ j'.val = i.val + 1 := ⟨fun h ↦ by subst h; exact hij_succ.symm, fun h ↦ Fin.ext (by omega)⟩
          rw [hj_iff]; split_ifs <;> constructor <;> intro h <;> first | (rcases h with h | h <;> omega) | omega
        · simp [he'', Ne.symm he'']
      · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inl_inr, bisubInsertSig_fst_none,
          bisubInsertSig_val_none, edgeBisubdivide]
        constructor
        · rintro ⟨_, h0⟩; omega
        · intro h; cases h
      · exact hinl_inl e₁ u' w' (fun ⟨h1, _⟩ ↦ by cases h1) (fun _ _ h0 ↦ by omega)
      · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inl_inr, bisubInsertSig_fst_some,
          bisubInsertSig_val_some, edgeBisubdivide]
        by_cases he'' : e'' = e₁
        · subst he''; simp only [ite_true, BisubGraph]
          by_cases hjlt : j'.val < i.val + 1
          · simp only [hjlt, ite_true]; constructor
            · intro h; exact ⟨h, fun ⟨h1, _⟩ ↦ by cases h1⟩
            · exact fun h ↦ h.1
          · simp only [hjlt, ite_false]; constructor
            · rintro ⟨_, h0⟩; omega
            · rintro ⟨⟨_, h0⟩, _⟩; omega
        · simp [he'', BisubGraph]
      · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inr_inr, bisubInsertSig_fst_none,
          bisubInsertSig_val_none, bisubInsertSig_fst_some, bisubInsertSig_val_some, edgeBisubdivide]
        by_cases he' : e' = e₁
        · subst he'
          simp only [ite_true, true_and, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq]
          have hi_iff : i' = i ↔ i'.val = i.val := ⟨congrArg Fin.val, Fin.ext⟩
          rw [hi_iff]; split_ifs <;> constructor <;> intro h <;> first | (rcases h with h | h <;> omega) | omega
        · simp [he']
      · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inr_inl, bisubInsertSig_fst_some,
          bisubInsertSig_val_some, edgeBisubdivide]
        by_cases he' : e' = e₁
        · subst he'; simp only [ite_true, Function.update_self, BisubGraph]
          have := j.isLt
          split_ifs
          · constructor
            · rintro ⟨_, h1⟩; omega
            · rintro ⟨⟨_, h1⟩, _⟩; omega
          · constructor
            · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, fun ⟨_, h'⟩ ↦ by cases h'⟩
            · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨h1, by omega⟩
        · simp [he', Function.update_of_ne he', BisubGraph]
      · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inr_inr, bisubInsertSig_fst_some,
          bisubInsertSig_val_some, edgeBisubdivide]
        by_cases he' : e' = e₁ <;> by_cases he'' : e'' = e₁
        · subst he'; subst he''
          simp only [ite_true, true_and, BisubGraph, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq]
          have hi_iff : i' = i ↔ i'.val = i.val := ⟨congrArg Fin.val, Fin.ext⟩
          have hj_iff : j' = j ↔ j'.val = i.val + 1 := ⟨fun h ↦ by subst h; exact hij_succ.symm, fun h ↦ Fin.ext (by omega)⟩
          rw [hi_iff, hj_iff]
          split_ifs <;> constructor <;> intro h
          all_goals first | (rcases h with h | h <;> exact ⟨by omega, fun ⟨h1, h2⟩ ↦ by omega⟩) | (rcases h with ⟨h | h, hne⟩ <;> omega) | omega
        · subst he'; simp [he'', Ne.symm he'', BisubGraph]
        · subst he''; simp [he', Ne.symm he', BisubGraph]
        · simp only [he', he'', ite_false, BisubGraph]
          constructor
          · intro h; exact ⟨h, fun ⟨h1, _⟩ ↦ he' (congrArg Sigma.fst (Sum.inr.inj h1))⟩
          · exact fun h ↦ h.1

/-- Pulling edgeBisubdivide across an isomorphism. -/
def edgeBisubdivide_iso_of_iso {U₁ W₁ U₂ W₂ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H₁ : BipGraph U₁ W₁} {H₂ : BipGraph U₂ W₂}
    (e : BipGraph.Iso H₁ H₂) (u : U₁) (w : W₁) :
    BipGraph.Iso (edgeBisubdivide H₁ u w) (edgeBisubdivide H₂ (e.eU u) (e.eW w)) where
  eU := Equiv.optionCongr e.eU
  eW := Equiv.optionCongr e.eW
  map_adj a b := by
    rcases a with _ | a <;> rcases b with _ | b
    · simp [edgeBisubdivide]
    · simp [edgeBisubdivide]
    · simp [edgeBisubdivide]
    · simp [edgeBisubdivide, e.map_adj]

/-- Every bisubdivision of BisubGraph H len is isomorphic to BisubGraph H len' for some len'. -/
theorem exists_bisubGraph_iso_of_isBisubdivision_bisubGraph {U₁ W₁ U₂ W₂ : Type}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {K₁ : BipGraph U₁ W₁} {K₂ : BipGraph U₂ W₂}
    (hb : IsBisubdivision K₁ K₂) :
    ∀ {U₀ W₀ : Type} [Fintype U₀] [Fintype W₀] [DecidableEq U₀] [DecidableEq W₀]
      (H : BipGraph U₀ W₀) (len : Edge H → ℕ),
      Nonempty (BipGraph.Iso K₁ (BisubGraph H len)) →
      ∃ len' : Edge H → ℕ, Nonempty (BipGraph.Iso K₂ (BisubGraph H len')) := by
  induction hb with
  | iso e =>
    intro U₀ W₀ _ _ _ _ H len ⟨e₁⟩
    exact ⟨len, ⟨bipGraphIso_trans (bipGraphIso_symm e) e₁⟩⟩
  | bisubdivide K a b hab =>
    intro U₀ W₀ _ _ _ _ H len ⟨e₁⟩
    have hab' : (BisubGraph H len).adj (e₁.eU a) (e₁.eW b) := (e₁.map_adj a b).mpr hab
    rcases edgeBisubdivide_bisubGraph_iso H len (e₁.eU a) (e₁.eW b) hab' with ⟨e₀, ⟨e₂⟩⟩
    exact ⟨Function.update len e₀ (len e₀ + 1),
      ⟨bipGraphIso_trans (edgeBisubdivide_iso_of_iso e₁ a b) e₂⟩⟩
  | trans _ _ ih₁ ih₂ =>
    intro U₀ W₀ _ _ _ _ H len he₁
    rcases ih₁ H len he₁ with ⟨len₁, he₂⟩
    exact ih₂ H len₁ he₂

/-- Every bisubdivision of H is isomorphic to BisubGraph H len for some edge-length function len. -/
theorem exists_bisubGraph_iso_of_isBisubdivision {U₁ W₁ U₂ W₂ : Type}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H : BipGraph U₁ W₁} {K : BipGraph U₂ W₂}
    (hb : IsBisubdivision H K) :
    ∃ len : Edge H → ℕ, Nonempty (BipGraph.Iso K (BisubGraph H len)) :=
  exists_bisubGraph_iso_of_isBisubdivision_bisubGraph hb H (fun _ ↦ 0) ⟨bisubGraph_zero_iso H⟩

/-- Every BisubGraph H len is a bisubdivision of H. -/
theorem isBisubdivision_bisubGraph {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (len : Edge H → ℕ) :
    IsBisubdivision H (BisubGraph H len) := by
  classical
  suffices ∀ n (l : Edge H → ℕ), (∑ e : Edge H, l e) = n → IsBisubdivision H (BisubGraph H l) by
    exact this (∑ e : Edge H, len e) len rfl
  intro n
  induction n with
  | zero =>
    intro l hl
    have hl0 : l = fun _ ↦ 0 := by
      funext e
      exact Finset.sum_eq_zero_iff.mp hl e (Finset.mem_univ e)
    subst hl0
    exact IsBisubdivision.iso (bisubGraph_zero_iso H)
  | succ n ih =>
    intro l hl
    have hex : ∃ e₀ : Edge H, 0 < l e₀ := by
      by_contra hall
      push Not at hall
      have h0 : ∑ e : Edge H, l e = 0 :=
        Finset.sum_eq_zero fun e _ ↦ Nat.eq_zero_of_le_zero (hall e)
      omega
    rcases hex with ⟨e₀, he₀⟩
    let l' : Edge H → ℕ := Function.update l e₀ (l e₀ - 1)
    have hsum' : ∑ e : Edge H, l' e = n := by
      have h1 : ∑ e : Edge H, l e = l e₀ + ∑ e ∈ Finset.univ.erase e₀, l e :=
        (Finset.add_sum_erase Finset.univ l (Finset.mem_univ e₀)).symm
      have h2 : ∑ e : Edge H, l' e = l' e₀ + ∑ e ∈ Finset.univ.erase e₀, l' e :=
        (Finset.add_sum_erase Finset.univ l' (Finset.mem_univ e₀)).symm
      have h3 : ∑ e ∈ Finset.univ.erase e₀, l' e = ∑ e ∈ Finset.univ.erase e₀, l e :=
        Finset.sum_congr rfl fun e he ↦ Function.update_of_ne (Finset.ne_of_mem_erase he) _ _
      rw [show l' e₀ = l e₀ - 1 from Function.update_self e₀ _ l] at h2
      omega
    have ih' : IsBisubdivision H (BisubGraph H l') := ih l' hsum'
    have hupd : Function.update l' e₀ (l' e₀ + 1) = l := by
      funext e
      by_cases he : e = e₀
      · subst he; simp only [l', Function.update_self]; omega
      · simp [l', he]
    by_cases h0 : l' e₀ = 0
    · have hadj : (BisubGraph H l').adj (Sum.inl e₀.1.1) (Sum.inl e₀.1.2) := ⟨e₀.2, h0⟩
      rcases (edgeBisubdivide_bisubGraph_iso_first H l' e₀).1 h0 with ⟨iso⟩
      rw [← hupd]
      exact IsBisubdivision.trans ih' (IsBisubdivision.trans
        (IsBisubdivision.bisubdivide (BisubGraph H l') _ _ hadj) (IsBisubdivision.iso iso))
    · have hpos : 0 < l' e₀ := Nat.pos_of_ne_zero h0
      have hadj : (BisubGraph H l').adj (Sum.inl e₀.1.1) (Sum.inr ⟨e₀, ⟨0, hpos⟩⟩) := ⟨rfl, rfl⟩
      rcases (edgeBisubdivide_bisubGraph_iso_first H l' e₀).2 hpos with ⟨iso⟩
      rw [← hupd]
      exact IsBisubdivision.trans ih' (IsBisubdivision.trans
        (IsBisubdivision.bisubdivide (BisubGraph H l') _ _ hadj) (IsBisubdivision.iso iso))


/-! ### Part 5B': Bipartite side-flip symmetry -/

/-- Flipping the two sides U and W of a BipGraph. -/
def flipBipGraph {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) : BipGraph W U where
  adj w u := H.adj u w
  decAdj w u := H.decAdj u w

/-- Double flip is isomorphic to the original graph. -/
def flipFlipIso {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) : BipGraph.Iso (flipBipGraph (flipBipGraph H)) H where
  eU := Equiv.refl U
  eW := Equiv.refl W
  map_adj _ _ := Iff.rfl

/-- Flip preserves BipGraph.Iso. -/
def bipGraphIso_flip {U₁ W₁ U₂ W₂ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H₁ : BipGraph U₁ W₁} {H₂ : BipGraph U₂ W₂}
    (e : BipGraph.Iso H₁ H₂) : BipGraph.Iso (flipBipGraph H₁) (flipBipGraph H₂) where
  eU := e.eW
  eW := e.eU
  map_adj w u := e.map_adj u w

/-- Flip preserves IsBrace. -/
theorem isBrace_flip {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {G : BipGraph U W} (hbr : G.IsBrace) : (flipBipGraph G).IsBrace := by
  refine ⟨hbr.1.symm, fun T hT hTcard ↦ ?_⟩
  have hcard : Fintype.card U = Fintype.card W := hbr.1
  by_contra hlt
  push Not at hlt
  let N := Finset.univ.filter (fun u : U ↦ ∃ w ∈ T, G.adj u w)
  have hN_lt : N.card < T.card + 2 := hlt
  have hN_le : N.card ≤ Fintype.card U := Finset.card_le_univ N
  have hT_le : T.card ≤ Fintype.card W := Finset.card_le_univ T
  let S := Finset.univ \ N
  have hScard : S.card = Fintype.card U - N.card := by
    simp [S, Finset.card_sdiff]
  have hS_disj : ∀ u ∈ S, ∀ w ∈ T, ¬ G.adj u w := by
    intro u hu w hw hadj
    have huN : u ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ u, w, hw, hadj⟩
    exact (Finset.mem_sdiff.mp hu).2 huN
  have hNG_bound : ∀ S' ⊆ S,
      (Finset.univ.filter (fun w : W ↦ ∃ u ∈ S', G.adj u w)).card ≤ Fintype.card W - T.card := by
    intro S' hS'
    have hsub : Finset.univ.filter (fun w : W ↦ ∃ u ∈ S', G.adj u w) ⊆ Finset.univ \ T := by
      intro w hw
      rcases (Finset.mem_filter.mp hw).2 with ⟨u, hu, hadj⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwT ↦ hS_disj u (hS' hu) w hwT hadj⟩
    calc (Finset.univ.filter (fun w : W ↦ ∃ u ∈ S', G.adj u w)).card
        ≤ (Finset.univ \ T).card := Finset.card_le_card hsub
      _ = Fintype.card W - T.card := by
          simp [Finset.card_sdiff]
  by_cases hSle : S.card + 2 ≤ Fintype.card U
  · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have h1 := hbr.2 S hSne hSle
    have h2 := hNG_bound S (Finset.Subset.refl S)
    omega
  · have hk : Fintype.card U - 2 ≤ S.card := by omega
    rcases Finset.exists_subset_card_eq hk with ⟨S', hS'sub, hS'card⟩
    have hTpos : 0 < T.card := Finset.card_pos.mpr hT
    have hS'ne : S'.Nonempty := Finset.card_pos.mp (by omega)
    have h1 := hbr.2 S' hS'ne (by omega)
    have h2 := hNG_bound S' hS'sub
    omega

/-- Flip preserves ConformalSubgraph. -/
noncomputable def conformalSubgraph_flip {U₁ W₁ U₂ W₂ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H : BipGraph U₁ W₁} {G : BipGraph U₂ W₂}
    (cs : ConformalSubgraph H G) : ConformalSubgraph (flipBipGraph H) (flipBipGraph G) where
  ιU := cs.ιW
  ιW := cs.ιU
  map_adj w u h := cs.map_adj u w h
  M_rest := cs.M_rest.symm
  M_rest_adj w := by
    have h := cs.M_rest_adj (cs.M_rest.symm w)
    simpa [flipBipGraph] using h

/-- Flip preserves edgeBisubdivide up to isomorphism. -/
def edgeBisubdivide_flip_iso {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (u : U) (w : W) :
    BipGraph.Iso (flipBipGraph (edgeBisubdivide H u w)) (edgeBisubdivide (flipBipGraph H) w u) where
  eU := Equiv.refl (Option W)
  eW := Equiv.refl (Option U)
  map_adj a b := by
    rcases a with _ | a <;> rcases b with _ | b <;> simp [edgeBisubdivide, flipBipGraph, and_comm]

/-- Flip preserves addEdge. -/
def addEdge_flip_iso {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (u : U) (w : W) :
    BipGraph.Iso (flipBipGraph (addEdge H u w)) (addEdge (flipBipGraph H) w u) where
  eU := Equiv.refl W
  eW := Equiv.refl U
  map_adj a b := by simp [addEdge, flipBipGraph, and_comm]

/-- Flip preserves IsBisubdivision. -/
theorem isBisubdivision_flip {U₁ W₁ U₂ W₂ : Type}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H : BipGraph U₁ W₁} {K : BipGraph U₂ W₂}
    (hb : IsBisubdivision H K) : IsBisubdivision (flipBipGraph H) (flipBipGraph K) := by
  induction hb with
  | iso e => exact IsBisubdivision.iso (bipGraphIso_flip e)
  | bisubdivide K u w huw =>
    exact IsBisubdivision.trans
      (IsBisubdivision.bisubdivide (flipBipGraph K) w u huw)
      (IsBisubdivision.iso (bipGraphIso_symm (edgeBisubdivide_flip_iso K u w)))
  | trans _ _ ih₁ ih₂ => exact IsBisubdivision.trans ih₁ ih₂

/-- Flip preserves HasConformalBisubdivision. -/
theorem hasConformalBisubdivision_flip {U₁ W₁ U₂ W₂ : Type}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H : BipGraph U₁ W₁} {G : BipGraph U₂ W₂}
    (h : HasConformalBisubdivision H G) :
    HasConformalBisubdivision (flipBipGraph H) (flipBipGraph G) := by
  rcases h with ⟨UK, WK, _, _, _, _, K, hb, ⟨cs⟩⟩
  exact ⟨WK, UK, inferInstance, inferInstance, inferInstance, inferInstance, flipBipGraph K,
    isBisubdivision_flip hb, ⟨conformalSubgraph_flip cs⟩⟩

/-! ## Section 5C: RST (4.3) X-Augmentation Machinery -/

/-! ### 1. Basic helpers: IterOption, addEdgesList, nbhdU, PhiEdge -/

abbrev IterOption : ℕ → Type → Type
  | 0, α => α
  | n + 1, α => Option (IterOption n α)

instance instFintypeIterOption (n : ℕ) (α : Type) [Fintype α] : Fintype (IterOption n α) := by
  induction n with
  | zero => exact ‹Fintype α›
  | succ n ih => letI := ih; exact inferInstanceAs (Fintype (Option (IterOption n α)))

instance instDecidableEqIterOption (n : ℕ) (α : Type) [DecidableEq α] :
    DecidableEq (IterOption n α) := by
  induction n with
  | zero => exact ‹DecidableEq α›
  | succ n ih => letI := ih; exact inferInstanceAs (DecidableEq (Option (IterOption n α)))

def embedIter {α : Type} : (n : ℕ) → α → IterOption n α
  | 0, a => a
  | n + 1, a => some (embedIter n a)

def addEdgesList {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (K : BipGraph U W) : List (U × W) → BipGraph U W
  | [] => K
  | (u, w) :: ps => addEdge (addEdgesList K ps) u w

noncomputable def nbhdU {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (X : Finset U) : Finset W := by
  classical exact Finset.univ.filter (fun w ↦ ∃ u ∈ X, H.adj u w)

def PhiEdge {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (X : Finset U) (e : Edge H) : Prop :=
  e.1.1 ∉ X ∧ e.1.2 ∈ nbhdU H X

/-! ### 2. Partial X-augmentation graphs -/

structure PartialXAugState {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (n : ℕ) where
  graph : BipGraph (IterOption n U) (IterOption n W)
  cur : IterOption n U
  lastEdge : Edge H → IterOption n U × IterOption n W

noncomputable def buildPartialXAug {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (a₀ : U) : (es : List (Edge H)) → PartialXAugState H es.length
  | [] =>
    { graph := H
      cur := a₀
      lastEdge := fun e ↦ e.1 }
  | e :: es =>
    let st := buildPartialXAug H a₀ es
    let (ue, we) := st.lastEdge e
    { graph := addEdge (edgeBisubdivide st.graph ue we) (some st.cur) none
      cur := none
      lastEdge := fun e' ↦
        if e' = e then (some ue, none)
        else (some (st.lastEdge e').1, some (st.lastEdge e').2) }

noncomputable def xAugGraph {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (a₀ : U) (es : List (Edge H)) (v : W) :
    BipGraph (IterOption es.length U) (IterOption es.length W) :=
  let st := buildPartialXAug H a₀ es
  addEdge st.graph st.cur (embedIter es.length v)

/-! ### 3. Adding multiple pairwise disjoint AltPaths -/

noncomputable def liftAltPath {U₁ W₁ U₂ W₂ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {K : BipGraph U₁ W₁} {G : BipGraph U₂ W₂}
    {cs : ConformalSubgraph K G} {x₁ x₂ : U₁} {y₁ y₂ : W₁}
    (P₁ : AltPath cs x₁ y₁) (P₂ : AltPath cs x₂ y₂)
    (hdisj : ∀ a b, P₁.us a ≠ P₂.us b) :
    AltPath (conformalSubgraph_addAltPath cs P₁) (Sum.inl x₂) (Sum.inl y₂) where
  len := P₂.len
  us i := ⟨(P₂.us i).val, by
    rintro ⟨u | j, hu⟩
    · exact (P₂.us i).prop ⟨u, hu⟩
    · exact hdisj j i (Subtype.ext hu)⟩
  us_inj i₁ i₂ h := P₂.us_inj (Subtype.ext (Subtype.mk.inj h))
  adj_first := by
    by_cases h0 : P₂.len = 0
    · simpa [h0, conformalSubgraph_addAltPath] using P₂.adj_first
    · simp only [h0, dite_false]
      change G.adj (cs.ιU x₂) (cs.M_rest (P₂.us ⟨0, Nat.pos_of_ne_zero h0⟩)).val
      have h1 := P₂.adj_first
      simpa [h0] using h1
  adj_mid i hi := by
    change G.adj (P₂.us i).val (cs.M_rest (P₂.us ⟨i.val + 1, hi⟩)).val
    exact P₂.adj_mid i hi
  adj_last hpos := by
    change G.adj (P₂.us ⟨P₂.len - 1, _⟩).val (cs.ιW y₂)
    exact P₂.adj_last hpos

private lemma addAltPathGraph_addEdgesList_iff {U₁ W₁ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    (K : BipGraph U₁ W₁) (x : U₁) (y : W₁) (m : ℕ) :
    ∀ (ps : List (U₁ × W₁)) (a : U₁ ⊕ Fin m) (b : W₁ ⊕ Fin m),
      (addEdgesList (addAltPathGraph K x y m)
        (ps.map (fun p ↦ (Sum.inl p.1, Sum.inl p.2)))).adj a b ↔
      (addAltPathGraph (addEdgesList K ps) x y m).adj a b
  | [], _, _ => Iff.rfl
  | (u, w) :: ps, Sum.inl u', Sum.inl w' => by
    have ih := addAltPathGraph_addEdgesList_iff K x y m ps (Sum.inl u') (Sum.inl w')
    change ((addEdgesList (addAltPathGraph K x y m)
        (ps.map (fun p ↦ (Sum.inl p.1, Sum.inl p.2)))).adj (Sum.inl u') (Sum.inl w') ∨
        (Sum.inl u' = (Sum.inl u : U₁ ⊕ Fin m) ∧ Sum.inl w' = (Sum.inl w : W₁ ⊕ Fin m))) ↔
      (((addEdgesList K ps).adj u' w' ∨ (u' = u ∧ w' = w)) ∨ (m = 0 ∧ u' = x ∧ w' = y))
    change _ ↔ ((addEdgesList K ps).adj u' w' ∨ (m = 0 ∧ u' = x ∧ w' = y)) at ih
    simp only [Sum.inl.injEq]
    tauto
  | (u, w) :: ps, Sum.inl u', Sum.inr j => by
    have ih := addAltPathGraph_addEdgesList_iff K x y m ps (Sum.inl u') (Sum.inr j)
    change ((addEdgesList (addAltPathGraph K x y m)
        (ps.map (fun p ↦ (Sum.inl p.1, Sum.inl p.2)))).adj (Sum.inl u') (Sum.inr j) ∨
        (Sum.inl u' = (Sum.inl u : U₁ ⊕ Fin m) ∧ Sum.inr j = (Sum.inl w : W₁ ⊕ Fin m))) ↔
      (u' = x ∧ j.val = 0)
    simpa [addAltPathGraph] using ih
  | (u, w) :: ps, Sum.inr i, Sum.inl w' => by
    have ih := addAltPathGraph_addEdgesList_iff K x y m ps (Sum.inr i) (Sum.inl w')
    change ((addEdgesList (addAltPathGraph K x y m)
        (ps.map (fun p ↦ (Sum.inl p.1, Sum.inl p.2)))).adj (Sum.inr i) (Sum.inl w') ∨
        (Sum.inr i = (Sum.inl u : U₁ ⊕ Fin m) ∧ Sum.inl w' = (Sum.inl w : W₁ ⊕ Fin m))) ↔
      (i.val + 1 = m ∧ w' = y)
    simpa [addAltPathGraph] using ih
  | (u, w) :: ps, Sum.inr i, Sum.inr j => by
    have ih := addAltPathGraph_addEdgesList_iff K x y m ps (Sum.inr i) (Sum.inr j)
    change ((addEdgesList (addAltPathGraph K x y m)
        (ps.map (fun p ↦ (Sum.inl p.1, Sum.inl p.2)))).adj (Sum.inr i) (Sum.inr j) ∨
        (Sum.inr i = (Sum.inl u : U₁ ⊕ Fin m) ∧ Sum.inr j = (Sum.inl w : W₁ ⊕ Fin m))) ↔
      (i.val = j.val ∨ i.val + 1 = j.val)
    simpa [addAltPathGraph] using ih

theorem hasMatchingMinor_addEdgesList_of_altPaths {U₁ W₁ U₂ W₂ : Type}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {K : BipGraph U₁ W₁} {G : BipGraph U₂ W₂}
    (cs : ConformalSubgraph K G)
    (n : ℕ) (xs : Fin n → U₁) (ys : Fin n → W₁)
    (Ps : ∀ i : Fin n, AltPath cs (xs i) (ys i))
    (hdisj : ∀ i j : Fin n, i ≠ j → ∀ a b, (Ps i).us a ≠ (Ps j).us b) :
    HasMatchingMinor (addEdgesList K (List.ofFn (fun i : Fin n ↦ (xs i, ys i)))) G := by
  induction n generalizing U₁ W₁ K with
  | zero =>
    simpa [addEdgesList] using HasMatchingMinor.conformal cs
  | succ n ih =>
    let P0 := Ps 0
    let cs' := conformalSubgraph_addAltPath cs P0
    let xs' : Fin n → U₁ ⊕ Fin P0.len := fun i ↦ Sum.inl (xs i.succ)
    let ys' : Fin n → W₁ ⊕ Fin P0.len := fun i ↦ Sum.inl (ys i.succ)
    let Ps' : ∀ i : Fin n, AltPath cs' (xs' i) (ys' i) := fun i ↦
      liftAltPath P0 (Ps i.succ) (hdisj 0 i.succ (Fin.succ_ne_zero i).symm)
    have hdisj' : ∀ i j : Fin n, i ≠ j → ∀ a b, (Ps' i).us a ≠ (Ps' j).us b := by
      intro i j hij a b h
      exact hdisj i.succ j.succ (fun h' ↦ hij (Fin.succ_injective _ h')) a b
        (Subtype.ext (Subtype.mk.inj h))
    have hm1 := ih cs' xs' ys' Ps' hdisj'
    let K_rest := addEdgesList K (List.ofFn (fun i : Fin n ↦ (xs i.succ, ys i.succ)))
    have hiso : BipGraph.Iso (addAltPathGraph K_rest (xs 0) (ys 0) P0.len)
        (addEdgesList (addAltPathGraph K (xs 0) (ys 0) P0.len)
          (List.ofFn (fun i : Fin n ↦ (xs' i, ys' i)))) := by
      refine ⟨Equiv.refl _, Equiv.refl _, fun a b ↦ ?_⟩
      have hmap : List.ofFn (fun i : Fin n ↦ (xs' i, ys' i)) =
          (List.ofFn (fun i : Fin n ↦ (xs i.succ, ys i.succ))).map
            (fun p ↦ (Sum.inl p.1, Sum.inl p.2)) := by
        simp [List.map_ofFn, xs', ys', Function.comp_def]
      rw [hmap]
      exact addAltPathGraph_addEdgesList_iff K (xs 0) (ys 0) P0.len _ a b
    have hm2 : HasMatchingMinor (addAltPathGraph K_rest (xs 0) (ys 0) P0.len) G :=
      HasMatchingMinor.trans (HasMatchingMinor.iso hiso) hm1
    have hcons : addEdgesList K (List.ofFn (fun i : Fin (n + 1) ↦ (xs i, ys i))) =
        addEdge K_rest (xs 0) (ys 0) := by
      simp [List.ofFn_succ, addEdgesList, K_rest]
    rw [hcons]
    by_cases hadj : K_rest.adj (xs 0) (ys 0)
    · have hcs_sub : ConformalSubgraph K_rest (addAltPathGraph K_rest (xs 0) (ys 0) P0.len) :=
        { ιU := Function.Embedding.inl
          ιW := Function.Embedding.inl
          map_adj := fun u w h ↦ Or.inl h
          M_rest :=
            { toFun := fun ⟨u, hu⟩ ↦
                match u with
                | Sum.inl u₁ => (hu ⟨u₁, rfl⟩).elim
                | Sum.inr i => ⟨Sum.inr i, by rintro ⟨w₁, hw⟩; cases hw⟩
              invFun := fun ⟨w, hw⟩ ↦
                match w with
                | Sum.inl w₁ => (hw ⟨w₁, rfl⟩).elim
                | Sum.inr j => ⟨Sum.inr j, by rintro ⟨u₁, hu⟩; cases hu⟩
              left_inv := fun ⟨u, hu⟩ ↦ by cases u with | inl u₁ => exact (hu ⟨u₁, rfl⟩).elim | inr i => rfl
              right_inv := fun ⟨w, hw⟩ ↦ by cases w with | inl w₁ => exact (hw ⟨w₁, rfl⟩).elim | inr j => rfl }
          M_rest_adj := fun ⟨u, hu⟩ ↦ by
            cases u with
            | inl u₁ => exact (hu ⟨u₁, rfl⟩).elim
            | inr i => exact Or.inl rfl }
      have hiso_add : BipGraph.Iso (addEdge K_rest (xs 0) (ys 0)) K_rest :=
        { eU := Equiv.refl _
          eW := Equiv.refl _
          map_adj := fun u w ↦ by
            simp only [addEdge, Equiv.refl_apply]
            constructor
            · exact Or.inl
            · rintro (h | ⟨rfl, rfl⟩); exact h; exact hadj }
      exact HasMatchingMinor.trans (HasMatchingMinor.iso hiso_add)
        (HasMatchingMinor.trans (HasMatchingMinor.conformal hcs_sub) hm2)
    · exact HasMatchingMinor.trans
        (hasMatchingMinor_of_isBisubdivision (isBisubdivision_addAltPathGraph K_rest (xs 0) (ys 0) hadj P0.len))
        hm2

/-! ### 4. AltPath splicing + PartialChain + RST (4.3) chain existence -/

/-- Splice two AltPaths P₁ (x₁ → y₁) and P₂ (x₂ → y₂) when they share an internal U₂-vertex,
    obtaining a simple AltPath from x₁ to y₂ whose internal U₂-vertices are a subset of
    range P₁.us ∪ range P₂.us. -/
noncomputable def spliceAltPath {U₁ W₁ U₂ W₂ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {K : BipGraph U₁ W₁} {G : BipGraph U₂ W₂}
    {cs : ConformalSubgraph K G} {x₁ x₂ : U₁} {y₁ y₂ : W₁}
    (P₁ : AltPath cs x₁ y₁) (P₂ : AltPath cs x₂ y₂)
    (hmeet : ∃ a b, P₁.us a = P₂.us b) :
    { Q : AltPath cs x₁ y₂ //
      ∀ i, (∃ a, Q.us i = P₁.us a) ∨ (∃ b, Q.us i = P₂.us b) } := by
  classical
  let S : Finset (Fin P₂.len) := Finset.univ.filter (fun b ↦ ∃ a, P₁.us a = P₂.us b)
  have hSne : S.Nonempty := by
    rcases hmeet with ⟨a, b, hab⟩
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, a, hab⟩⟩
  let bMax : Fin P₂.len := S.max' hSne
  have hbMax_mem : bMax ∈ S := Finset.max'_mem S hSne
  have hbMax_ex : ∃ a, P₁.us a = P₂.us bMax := (Finset.mem_filter.mp hbMax_mem).2
  let aHit : Fin P₁.len := Classical.choose hbMax_ex
  have hHit : P₁.us aHit = P₂.us bMax := Classical.choose_spec hbMax_ex
  have hgt_disj : ∀ (b : Fin P₂.len), bMax.val < b.val → ∀ a, P₁.us a ≠ P₂.us b := by
    intro b hgt a heq
    have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ b, a, heq⟩
    have hle : b ≤ bMax := Finset.le_max' S b hbS
    exact absurd hgt (not_lt.mpr hle)
  let newLen : ℕ := aHit.val + (P₂.len - bMax.val)
  have hnewPos : 0 < newLen := by have := bMax.isLt; omega
  let usFun : Fin newLen → {u : U₂ // u ∉ Set.range cs.ιU} := fun i ↦
    if hi : i.val ≤ aHit.val then
      P₁.us ⟨i.val, by have := aHit.isLt; omega⟩
    else
      P₂.us ⟨bMax.val + (i.val - aHit.val), by have := i.isLt; have := bMax.isLt; omega⟩
  refine ⟨{
    len := newLen
    us := usFun
    us_inj := fun i j hij ↦ by
      dsimp only [usFun] at hij
      by_cases hi : i.val ≤ aHit.val <;> by_cases hj : j.val ≤ aHit.val
      · simp only [hi, hj, dite_true] at hij
        have := P₁.us_inj hij
        exact Fin.ext (by simpa using congrArg Fin.val this)
      · simp only [hi, hj, dite_true, dite_false] at hij
        exfalso
        exact hgt_disj ⟨bMax.val + (j.val - aHit.val), by have := j.isLt; have := bMax.isLt; omega⟩
          (by dsimp; omega) ⟨i.val, by have := aHit.isLt; omega⟩ hij
      · simp only [hi, hj, dite_true, dite_false] at hij
        exfalso
        exact hgt_disj ⟨bMax.val + (i.val - aHit.val), by have := i.isLt; have := bMax.isLt; omega⟩
          (by dsimp; omega) ⟨j.val, by have := aHit.isLt; omega⟩ hij.symm
      · simp only [hi, hj, dite_false] at hij
        have := P₂.us_inj hij
        have hv : bMax.val + (i.val - aHit.val) = bMax.val + (j.val - aHit.val) :=
          congrArg Fin.val this
        exact Fin.ext (by omega)
    adj_first := by
      have hne0 : newLen ≠ 0 := Nat.ne_of_gt hnewPos
      simp only [hne0, dite_false, usFun]
      have h0le : (0 : ℕ) ≤ aHit.val := Nat.zero_le _
      simp only [h0le, dite_true]
      have hP1ne0 : P₁.len ≠ 0 := by have := aHit.isLt; omega
      have h1 := P₁.adj_first
      simpa [hP1ne0] using h1
    adj_mid := fun i hi ↦ by
      dsimp only [usFun]
      by_cases hlt : i.val < aHit.val
      · have h1 : i.val ≤ aHit.val := Nat.le_of_lt hlt
        have h2 : i.val + 1 ≤ aHit.val := hlt
        simp only [h1, h2, dite_true]
        exact P₁.adj_mid ⟨i.val, by have := aHit.isLt; omega⟩ (by have := aHit.isLt; dsimp; omega)
      · by_cases heq : i.val = aHit.val
        · have h1 : i.val ≤ aHit.val := le_of_eq heq
          have h2 : ¬ i.val + 1 ≤ aHit.val := by omega
          simp only [h1, h2, dite_true, dite_false]
          have hsub : (⟨i.val, by have := aHit.isLt; omega⟩ : Fin P₁.len) = aHit := Fin.ext heq
          rw [hsub, hHit]
          have hstep : bMax.val + (i.val + 1 - aHit.val) = bMax.val + 1 := by omega
          have hb1 : bMax.val + 1 < P₂.len := by have := bMax.isLt; omega
          have hidx : (⟨bMax.val + (i.val + 1 - aHit.val), by have := bMax.isLt; omega⟩ : Fin P₂.len) =
              ⟨bMax.val + 1, hb1⟩ := Fin.ext hstep
          rw [hidx]
          exact P₂.adj_mid bMax hb1
        · have h1 : ¬ i.val ≤ aHit.val := by omega
          have h2 : ¬ i.val + 1 ≤ aHit.val := by omega
          simp only [h1, h2, dite_false]
          have hstep : bMax.val + (i.val + 1 - aHit.val) = (bMax.val + (i.val - aHit.val)) + 1 := by omega
          have hlt2 : bMax.val + (i.val - aHit.val) + 1 < P₂.len := by have := bMax.isLt; omega
          have hidx : (⟨bMax.val + (i.val + 1 - aHit.val), by have := bMax.isLt; omega⟩ : Fin P₂.len) =
              ⟨bMax.val + (i.val - aHit.val) + 1, hlt2⟩ := Fin.ext hstep
          rw [hidx]
          exact P₂.adj_mid ⟨bMax.val + (i.val - aHit.val), by omega⟩ hlt2
    adj_last := fun _ ↦ by
      dsimp only [usFun]
      by_cases hlast : newLen - 1 ≤ aHit.val
      · -- Then P₂.len - bMax.val = 1, so bMax.val = P₂.len - 1 and newLen - 1 = aHit.val
        have heq : newLen - 1 = aHit.val := by have := bMax.isLt; omega
        have hb : bMax.val = P₂.len - 1 := by have := bMax.isLt; omega
        simp only [hlast, dite_true]
        have hsub : (⟨newLen - 1, by have := aHit.isLt; omega⟩ : Fin P₁.len) = aHit := Fin.ext heq
        rw [hsub, hHit]
        have hP2pos : 0 < P₂.len := by have := bMax.isLt; omega
        have hbsub : bMax = ⟨P₂.len - 1, Nat.sub_lt hP2pos Nat.one_pos⟩ := Fin.ext hb
        rw [hbsub]
        exact P₂.adj_last hP2pos
      · simp only [hlast, dite_false]
        have hP2pos : 0 < P₂.len := by have := bMax.isLt; omega
        have hb : bMax.val + (newLen - 1 - aHit.val) = P₂.len - 1 := by have := bMax.isLt; omega
        have hsub : (⟨bMax.val + (newLen - 1 - aHit.val), by have := bMax.isLt; omega⟩ : Fin P₂.len) =
            ⟨P₂.len - 1, Nat.sub_lt hP2pos Nat.one_pos⟩ := Fin.ext hb
        rw [hsub]
        exact P₂.adj_last hP2pos
  }, fun i ↦ by
    dsimp only [usFun]
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩⟩

/-! ### 5. PartialChain, X₁', X₂', and RST (4.3) chain existence -/

noncomputable def bisubX1 {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (len : Edge H → ℕ) (X : Finset U) :
    Finset (U ⊕ Σ e : Edge H, Fin (len e)) := by
  classical
  exact Finset.univ.filter (fun u ↦
    match u with
    | Sum.inl u₀ => u₀ ∈ X
    | Sum.inr ⟨e, _⟩ => e.1.1 ∈ X)

structure PartialChain {U₁ W₁ U₂ W₂ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H : BipGraph U₁ W₁} {len : Edge H → ℕ} {G : BipGraph U₂ W₂}
    (cs : ConformalSubgraph (BisubGraph H len) G) (X : Finset U₁) where
  k : ℕ
  xs : Fin k → U₁ ⊕ Σ e : Edge H, Fin (len e)
  ys : Fin k → W₁ ⊕ Σ e : Edge H, Fin (len e)
  Ps : ∀ i : Fin k, AltPath cs (xs i) (ys i)
  disj : ∀ i j : Fin k, i ≠ j → ∀ a b, (Ps i).us a ≠ (Ps j).us b
  edges : Fin k → Edge H
  js : Fin k → ℕ
  hjs : ∀ i : Fin k, js i < len (edges i)
  j's : Fin k → ℕ
  hj's : ∀ i : Fin k, js i ≤ j's i ∧ j's i < len (edges i)
  hPhi : ∀ i : Fin k, PhiEdge H X (edges i)
  hy : ∀ i : Fin k, ys i = Sum.inr ⟨edges i, ⟨js i, hjs i⟩⟩
  hx0 : ∀ hk : 0 < k, xs ⟨0, hk⟩ ∈ bisubX1 H len X
  hx_succ : ∀ (i : ℕ) (hi : i + 1 < k),
    xs ⟨i + 1, hi⟩ = Sum.inr ⟨edges ⟨i, by omega⟩, ⟨j's ⟨i, by omega⟩, (hj's ⟨i, by omega⟩).2⟩⟩
  hdec : ∀ i₁ i₂ : Fin k, i₁ < i₂ → edges i₁ = edges i₂ → j's i₂ < js i₁

def PartialChain.take {U₁ W₁ U₂ W₂ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H : BipGraph U₁ W₁} {len : Edge H → ℕ} {G : BipGraph U₂ W₂}
    {cs : ConformalSubgraph (BisubGraph H len) G} {X : Finset U₁}
    (C : PartialChain cs X) (m : ℕ) (hm : m ≤ C.k) : PartialChain cs X where
  k := m
  xs i := C.xs ⟨i.val, by omega⟩
  ys i := C.ys ⟨i.val, by omega⟩
  Ps i := C.Ps ⟨i.val, by omega⟩
  disj i j hij := C.disj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (fun h ↦ hij (Fin.ext (Fin.mk.inj h)))
  edges i := C.edges ⟨i.val, by omega⟩
  js i := C.js ⟨i.val, by omega⟩
  hjs i := C.hjs ⟨i.val, by omega⟩
  j's i := C.j's ⟨i.val, by omega⟩
  hj's i := C.hj's ⟨i.val, by omega⟩
  hPhi i := C.hPhi ⟨i.val, by omega⟩
  hy i := C.hy ⟨i.val, by omega⟩
  hx0 h0 := C.hx0 (by omega)
  hx_succ i hi := C.hx_succ i (by omega)
  hdec i₁ i₂ hlt heq := C.hdec ⟨i₁.val, by omega⟩ ⟨i₂.val, by omega⟩ hlt heq

noncomputable def bisubX2 {U₁ W₁ U₂ W₂ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H : BipGraph U₁ W₁} {len : Edge H → ℕ} {G : BipGraph U₂ W₂}
    (cs : ConformalSubgraph (BisubGraph H len) G) (X : Finset U₁) :
    Finset (U₁ ⊕ Σ e : Edge H, Fin (len e)) := by
  classical
  exact Finset.univ.filter (fun u ↦
    match u with
    | Sum.inl _ => False
    | Sum.inr ⟨e, i⟩ =>
      ∃ (C : PartialChain cs X) (hk : 0 < C.k),
        C.edges ⟨C.k - 1, by omega⟩ = e ∧ C.j's ⟨C.k - 1, by omega⟩ = i.val)

lemma bisubX2_step {U₁ W₁ U₂ W₂ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H : BipGraph U₁ W₁} {len : Edge H → ℕ} {G : BipGraph U₂ W₂}
    (cs : ConformalSubgraph (BisubGraph H len) G) (X : Finset U₁)
    (e : Edge H) (i : Fin (len e)) (hi : i.val + 1 < len e)
    (hmem : Sum.inr ⟨e, i⟩ ∈ bisubX2 cs X) :
    Sum.inr ⟨e, ⟨i.val + 1, hi⟩⟩ ∈ bisubX2 cs X := by
  classical
  rw [bisubX2, Finset.mem_filter] at hmem ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  rcases hmem.2 with ⟨C, hk, he, hj'⟩
  by_cases hhit : ∃ r : Fin C.k, r.val < C.k - 1 ∧ C.edges r = e ∧ C.js r = i.val + 1
  · rcases hhit with ⟨r, hrlt, hre, hrj⟩
    let C0 := C.take (r.val + 1) (by omega)
    let C1 : PartialChain cs X :=
      { C0 with
        j's := fun s ↦ if s.val = r.val then C.js r else C0.j's s
        hj's := fun s ↦ by
          by_cases hs : s.val = r.val
          · simp only [hs, ite_true]
            have hsr : (⟨s.val, by omega⟩ : Fin C.k) = r := Fin.ext hs
            exact ⟨by simp [C0, PartialChain.take, hsr], by simp [C0, PartialChain.take, hsr]; exact C.hjs r⟩
          · simp only [hs, ite_false]; exact C0.hj's s
        hx_succ := fun s hs ↦ by
          have hsne : s ≠ r.val := by change s + 1 < r.val + 1 at hs; omega
          simpa [hsne] using C0.hx_succ s hs
        hdec := fun s₁ s₂ hlt heq ↦ by
          by_cases hs2 : s₂.val = r.val
          · simp only [hs2, ite_true]
            have h2r : (⟨s₂.val, by omega⟩ : Fin C.k) = r := Fin.ext hs2
            have hlt' : (⟨s₁.val, by omega⟩ : Fin C.k) < r := by
              change s₁.val < r.val; have : s₁.val < s₂.val := hlt; omega
            have heq' : C.edges ⟨s₁.val, by omega⟩ = C.edges r := by simpa [C0, PartialChain.take, h2r] using heq
            have h1 := C.hdec ⟨s₁.val, by omega⟩ r hlt' heq'
            have h2 := (C.hj's r).1
            change C.js r < C.js ⟨s₁.val, by omega⟩
            omega
          · simp only [hs2, ite_false]; exact C0.hdec s₁ s₂ hlt heq }
    refine ⟨C1, by dsimp [C1, C0, PartialChain.take]; omega, ?_, ?_⟩
    · dsimp [C1, C0, PartialChain.take]
      exact hre
    · dsimp [C1, C0, PartialChain.take]
      simp [hrj]
  · let C1 : PartialChain cs X :=
      { C with
        j's := fun s ↦ if s.val = C.k - 1 then i.val + 1 else C.j's s
        hj's := fun s ↦ by
          by_cases hs : s.val = C.k - 1
          · simp only [hs, ite_true]
            have hsk : s = ⟨C.k - 1, by omega⟩ := Fin.ext hs
            rw [hsk, he]
            have hle := (C.hj's ⟨C.k - 1, by omega⟩).1
            rw [hj'] at hle
            exact ⟨by omega, hi⟩
          · simp only [hs, ite_false]; exact C.hj's s
        hx_succ := fun s hs ↦ by
          have hsne : s ≠ C.k - 1 := by omega
          simpa [hsne] using C.hx_succ s hs
        hdec := fun s₁ s₂ hlt heq ↦ by
          by_cases hs2 : s₂.val = C.k - 1
          · simp only [hs2, ite_true]
            have hsk : s₂ = ⟨C.k - 1, by omega⟩ := Fin.ext hs2
            rw [hsk] at hlt heq
            have hlt_prev := C.hdec s₁ ⟨C.k - 1, by omega⟩ hlt heq
            rw [hj'] at hlt_prev
            have hne : C.js s₁ ≠ i.val + 1 := fun heqj ↦
              hhit ⟨s₁, hlt, heq.trans he, heqj⟩
            omega
          · simp only [hs2, ite_false]; exact C.hdec s₁ s₂ hlt heq }
    exact ⟨C1, hk, he, by simp [C1]⟩

lemma bisubX2_ge {U₁ W₁ U₂ W₂ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H : BipGraph U₁ W₁} {len : Edge H → ℕ} {G : BipGraph U₂ W₂}
    (cs : ConformalSubgraph (BisubGraph H len) G) (X : Finset U₁)
    (e : Edge H) (i j : Fin (len e)) (hle : i.val ≤ j.val)
    (hmem : Sum.inr ⟨e, i⟩ ∈ bisubX2 cs X) :
    Sum.inr ⟨e, j⟩ ∈ bisubX2 cs X := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  induction d generalizing j with
  | zero =>
    have : i = j := Fin.ext (by omega)
    subst this; exact hmem
  | succ d ih =>
    have hlt : i.val + d < len e := by have := j.isLt; omega
    have hprev := ih ⟨i.val + d, hlt⟩ (by dsimp; omega) rfl
    have hstep := bisubX2_step cs X e ⟨i.val + d, hlt⟩ (by have := j.isLt; dsimp; omega) hprev
    have hj : (⟨i.val + d + 1, by have := j.isLt; omega⟩ : Fin (len e)) = j := Fin.ext (by dsimp; omega)
    rwa [hj] at hstep

lemma bisubX2_phi {U₁ W₁ U₂ W₂ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H : BipGraph U₁ W₁} {len : Edge H → ℕ} {G : BipGraph U₂ W₂}
    (cs : ConformalSubgraph (BisubGraph H len) G) (X : Finset U₁)
    (e : Edge H) (i : Fin (len e)) (hmem : Sum.inr ⟨e, i⟩ ∈ bisubX2 cs X) :
    PhiEdge H X e := by
  classical
  rw [bisubX2, Finset.mem_filter] at hmem
  rcases hmem.2 with ⟨C, hk, he, _⟩
  rw [← he]
  exact C.hPhi ⟨C.k - 1, by omega⟩

lemma card_nbhd_bisubX1_union_X2 {U₁ W₁ U₂ W₂ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H : BipGraph U₁ W₁} {len : Edge H → ℕ} {G : BipGraph U₂ W₂}
    (cs : ConformalSubgraph (BisubGraph H len) G) (X : Finset U₁)
    (hcard : (nbhdU H X).card ≤ X.card + 1) :
    (Finset.univ.filter (fun w : W₁ ⊕ Σ e : Edge H, Fin (len e) ↦
      ∃ u ∈ bisubX1 H len X ∪ bisubX2 cs X, (BisubGraph H len).adj u w)).card ≤
    (bisubX1 H len X ∪ bisubX2 cs X).card + 1 := by
  classical
  let S := bisubX1 H len X ∪ bisubX2 cs X
  let N_K := Finset.univ.filter (fun w : W₁ ⊕ Σ e : Edge H, Fin (len e) ↦
      ∃ u ∈ S, (BisubGraph H len).adj u w)
  let R : Finset (W₁ ⊕ Σ e : Edge H, Fin (len e)) :=
    Finset.univ.filter (fun w ↦
      match w with
      | Sum.inl w₀ => w₀ ∈ nbhdU H X
      | Sum.inr p => Sum.inr p ∈ S)
  have hsub : N_K ⊆ R := by
    intro w hw
    rw [Finset.mem_filter] at hw
    rcases hw.2 with ⟨u, huS, hadj⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    cases w with
    | inl w₀ =>
      cases u with
      | inl u₀ =>
        rcases hadj with ⟨hH, _⟩
        have huX : u₀ ∈ X := by
          rcases Finset.mem_union.mp huS with h1 | h2
          · rw [bisubX1, Finset.mem_filter] at h1; exact h1.2
          · rw [bisubX2, Finset.mem_filter] at h2; exact h2.2.elim
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₀, huX, hH⟩
      | inr p =>
        rcases p with ⟨e, i⟩
        rcases hadj with ⟨rfl, _⟩
        rcases Finset.mem_union.mp huS with h1 | h2
        · rw [bisubX1, Finset.mem_filter] at h1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.1.1, h1.2, e.2⟩
        · exact (bisubX2_phi cs X e i h2).2
    | inr q =>
      rcases q with ⟨e₂, j⟩
      cases u with
      | inl u₀ =>
        rcases hadj with ⟨he2, _⟩
        have huX : u₀ ∈ X := by
          rcases Finset.mem_union.mp huS with h1 | h2
          · rw [bisubX1, Finset.mem_filter] at h1; exact h1.2
          · rw [bisubX2, Finset.mem_filter] at h2; exact h2.2.elim
        refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        change e₂.1.1 ∈ X
        rw [he2]; exact huX
      | inr p =>
        rcases p with ⟨e₁, i⟩
        rcases hadj with ⟨rfl, hij | hij⟩
        · have : i = j := Fin.ext hij
          subst this; exact huS
        · rcases Finset.mem_union.mp huS with h1 | h2
          · rw [bisubX1, Finset.mem_filter] at h1
            exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.2⟩)
          · have hlt : i.val + 1 < len e₁ := by have := j.isLt; omega
            have hj : j = ⟨i.val + 1, hlt⟩ := Fin.ext hij.symm
            rw [hj]
            exact Finset.mem_union_right _ (bisubX2_step cs X e₁ i hlt h2)
  let P : Finset (Σ e : Edge H, Fin (len e)) := Finset.univ.filter (fun p ↦ Sum.inr p ∈ S)
  have hReq : R = (nbhdU H X).image Sum.inl ∪ P.image Sum.inr := by
    ext w; cases w with
    | inl w₀ => simp [R, P]
    | inr p => simp [R, P]
  have hSeq : S = X.image Sum.inl ∪ P.image Sum.inr := by
    ext u; cases u with
    | inl u₀ =>
      simp only [S, P, Finset.mem_union, Finset.mem_image, Sum.inl.injEq, exists_eq_right,
        reduceCtorEq, and_false, exists_false, or_false]
      constructor
      · rintro (h1 | h2)
        · rw [bisubX1, Finset.mem_filter] at h1; exact h1.2
        · rw [bisubX2, Finset.mem_filter] at h2; exact h2.2.elim
      · intro hu; left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
    | inr p =>
      simp [P]
  have hRdisj : Disjoint ((nbhdU H X).image Sum.inl) (P.image Sum.inr) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
  have hSdisj : Disjoint (X.image Sum.inl) (P.image Sum.inr) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
  have hRcard : R.card = (nbhdU H X).card + P.card := by
    rw [hReq, Finset.card_union_of_disjoint hRdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective]
  have hScard : S.card = X.card + P.card := by
    rw [hSeq, Finset.card_union_of_disjoint hSdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective]
  have hle : N_K.card ≤ R.card := Finset.card_le_card hsub
  change N_K.card ≤ S.card + 1
  omega

/-- **RST (4.3) Chain Existence Theorem:**
    Given a brace G, a conformal subgraph cs of BisubGraph H len in G, and a nonempty X ⊆ U₁ with
    |N_H(X)| ≤ |X| + 1 and N_H(X) ≠ univ, there exists a PartialChain C and a final AltPath Q
    (internally disjoint from C) from the end of C (or from X₁' if C.k = 0) to some y ∈ W_K
    which is NOT in N_K(X₁' ∪ X₂') and NOT on any edge of Φ_H(X). -/
theorem exists_fullChain_of_brace {U₁ W₁ U₂ W₂ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H : BipGraph U₁ W₁} {len : Edge H → ℕ} {G : BipGraph U₂ W₂}
    (hbr : G.IsBrace) (h3 : 3 ≤ Fintype.card U₂)
    (cs : ConformalSubgraph (BisubGraph H len) G)
    (X : Finset U₁) (hXne : X.Nonempty)
    (hXcard : (nbhdU H X).card ≤ X.card + 1)
    (hXfull : nbhdU H X ≠ Finset.univ) :
    ∃ (C : PartialChain cs X)
      (x_last : U₁ ⊕ Σ e : Edge H, Fin (len e))
      (y_last : W₁ ⊕ Σ e : Edge H, Fin (len e))
      (Q : AltPath cs x_last y_last),
      (∀ i : Fin C.k, ∀ a b, (C.Ps i).us a ≠ Q.us b) ∧
      (if h : 0 < C.k then
        x_last = Sum.inr ⟨C.edges ⟨C.k - 1, by omega⟩, ⟨C.j's ⟨C.k - 1, by omega⟩, (C.hj's ⟨C.k - 1, by omega⟩).2⟩⟩
      else x_last ∈ bisubX1 H len X) ∧
      (match y_last with
       | Sum.inl v => v ∉ nbhdU H X
       | Sum.inr ⟨e, _⟩ => e.1.2 ∉ nbhdU H X) := by
  classical
  let K := BisubGraph H len
  let S := bisubX1 H len X ∪ bisubX2 cs X
  have hSne : S.Nonempty := by
    rcases hXne with ⟨u₀, hu₀⟩
    exact ⟨Sum.inl u₀, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀⟩)⟩
  have hNbound : (nbrs K S).card ≤ S.card + 1 := by
    have h := card_nbhd_bisubX1_union_X2 cs X hXcard
    have heq : nbrs K S = Finset.univ.filter (fun w ↦ ∃ u ∈ bisubX1 H len X ∪ bisubX2 cs X, (BisubGraph H len).adj u w) := by
      ext w; simp [nbrs, K, S]
    rw [heq]; exact h
  have hex_w0 : ∃ w₀ : W₁, w₀ ∉ nbhdU H X := by
    by_contra h
    push Not at h
    apply hXfull
    ext w; simp [h w]
  rcases hex_w0 with ⟨w₀, hw₀⟩
  have hw0_notN : Sum.inl w₀ ∉ nbrs K S := by
    intro hmem
    rw [nbrs, Finset.mem_filter] at hmem
    rcases hmem.2 with ⟨u, huS, hadj⟩
    apply hw₀
    cases u with
    | inl u₀ =>
      rcases hadj with ⟨hH, _⟩
      have huX : u₀ ∈ X := by
        rcases Finset.mem_union.mp huS with h1 | h2
        · rw [bisubX1, Finset.mem_filter] at h1; exact h1.2
        · rw [bisubX2, Finset.mem_filter] at h2; exact h2.2.elim
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₀, huX, hH⟩
    | inr p =>
      rcases p with ⟨e, i⟩
      rcases hadj with ⟨rfl, _⟩
      rcases Finset.mem_union.mp huS with h1 | h2
      · rw [bisubX1, Finset.mem_filter] at h1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.1.1, h1.2, e.2⟩
      · exact (bisubX2_phi cs X e i h2).2
  have hNne : nbrs K S ≠ Finset.univ := fun h ↦ hw0_notN (h.symm ▸ Finset.mem_univ _)
  rcases exists_altPath_of_brace hbr h3 cs S hSne hNbound hNne with ⟨x, hxS, y, hyNotN, ⟨Q0⟩⟩
  -- Build (C, x_last, Q) by either empty chain (if x ∈ X₁') or splicing Q0 into the chain witnessing x ∈ X₂'
  have hex_chain : ∃ (C : PartialChain cs X) (x_last : U₁ ⊕ Σ e : Edge H, Fin (len e))
      (Q : AltPath cs x_last y),
      (∀ i : Fin C.k, ∀ a b, (C.Ps i).us a ≠ Q.us b) ∧
      (if h : 0 < C.k then
        x_last = Sum.inr ⟨C.edges ⟨C.k - 1, by omega⟩, ⟨C.j's ⟨C.k - 1, by omega⟩, (C.hj's ⟨C.k - 1, by omega⟩).2⟩⟩
      else x_last ∈ bisubX1 H len X) := by
    rcases Finset.mem_union.mp hxS with hx1 | hx2
    · let Cempty : PartialChain cs X :=
        { k := 0
          xs := Fin.elim0
          ys := Fin.elim0
          Ps := fun i ↦ Fin.elim0 i
          disj := fun i ↦ Fin.elim0 i
          edges := Fin.elim0
          js := Fin.elim0
          hjs := fun i ↦ Fin.elim0 i
          j's := Fin.elim0
          hj's := fun i ↦ Fin.elim0 i
          hPhi := fun i ↦ Fin.elim0 i
          hy := fun i ↦ Fin.elim0 i
          hx0 := fun h ↦ (Nat.not_lt_zero 0 h).elim
          hx_succ := fun _ h ↦ (Nat.not_lt_zero _ h).elim
          hdec := fun i ↦ Fin.elim0 i }
      exact ⟨Cempty, x, Q0, fun i ↦ Fin.elim0 i, by simpa [Cempty] using hx1⟩
    · cases hx : x with
      | inl u₀ =>
        rw [hx, bisubX2, Finset.mem_filter] at hx2; exact hx2.2.elim
      | inr p =>
        rcases p with ⟨e_x, i_x⟩
        rw [hx, bisubX2, Finset.mem_filter] at hx2
        rcases hx2.2 with ⟨C, hk, he_x, hi_x⟩
        subst hx
        -- Check whether Q0 meets any C.Ps i
        by_cases hmeet : ∃ i : Fin C.k, ∃ a b, (C.Ps i).us a = Q0.us b
        · let M : Finset (Fin C.k) := Finset.univ.filter (fun i ↦ ∃ a b, (C.Ps i).us a = Q0.us b)
          have hMne : M.Nonempty := by
            rcases hmeet with ⟨i, hi⟩
            exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
          let t : Fin C.k := M.min' hMne
          have ht_mem : t ∈ M := Finset.min'_mem M hMne
          have ht_meet : ∃ a b, (C.Ps t).us a = Q0.us b := (Finset.mem_filter.mp ht_mem).2
          have ht_min : ∀ i : Fin C.k, i < t → ∀ a b, (C.Ps i).us a ≠ Q0.us b := by
            intro i hilt a b heq
            have hiM : i ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ i, a, b, heq⟩
            exact absurd hilt (not_lt.mpr (Finset.min'_le M i hiM))
          rcases spliceAltPath (C.Ps t) Q0 ht_meet with ⟨Q', hQ'sub⟩
          let C' := C.take t.val (Nat.le_of_lt t.isLt)
          refine ⟨C', C.xs t, Q', ?_, ?_⟩
          · intro i a b heq
            have hi_lt : i.val < C.k := Nat.lt_trans i.isLt t.isLt
            have hilt : (⟨i.val, hi_lt⟩ : Fin C.k) < t := i.isLt
            rcases hQ'sub b with ⟨a', ha'⟩ | ⟨b', hb'⟩
            · rw [ha'] at heq
              exact C.disj ⟨i.val, hi_lt⟩ t (ne_of_lt hilt) a a' heq
            · rw [hb'] at heq
              exact ht_min ⟨i.val, hi_lt⟩ hilt a b' heq
          · by_cases ht0 : 0 < t.val
            · simp only [C', PartialChain.take, ht0, dite_true]
              have hstep := C.hx_succ (t.val - 1) (by omega)
              have ht_eq : (⟨t.val - 1 + 1, by omega⟩ : Fin C.k) = t := Fin.ext (by dsimp; omega)
              rw [ht_eq] at hstep
              exact hstep
            · simp only [C', PartialChain.take, ht0, dite_false]
              have ht_zero : t = ⟨0, hk⟩ := Fin.ext (by dsimp; omega)
              rw [ht_zero]
              exact C.hx0 hk
        · push Not at hmeet
          refine ⟨C, Sum.inr ⟨e_x, i_x⟩, Q0, hmeet, ?_⟩
          simp only [hk, dite_true]
          subst he_x
          congr 1
          exact Sigma.ext rfl (heq_of_eq (Fin.ext hi_x.symm))
  rcases hex_chain with ⟨C, x_last, Q, hdisj, hx_last⟩
  refine ⟨C, x_last, y, Q, hdisj, hx_last, ?_⟩
  revert Q hdisj hyNotN
  rcases y with v | ⟨e, j⟩ <;> intro hyNotN Q hdisj
  · intro hv
    apply hyNotN
    rw [nbrs, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [nbhdU, Finset.mem_filter] at hv
    rcases hv.2 with ⟨u₀, hu₀X, hH⟩
    let e0 : Edge H := ⟨(u₀, v), hH⟩
    by_cases hlen0 : len e0 = 0
    · exact ⟨Sum.inl u₀, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀X⟩), ⟨hH, hlen0⟩⟩
    · refine ⟨Sum.inr ⟨e0, ⟨len e0 - 1, by omega⟩⟩,
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀X⟩),
        rfl, by dsimp; omega⟩
  · intro he2
    by_cases he1 : e.1.1 ∈ X
    · apply hyNotN
      rw [nbrs, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Sum.inr ⟨e, j⟩,
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he1⟩), rfl, Or.inl rfl⟩
    · -- Then e ∈ Φ_H(X)! Show j < C.js r for all r < C.k with C.edges r = e, then append Q to C
      -- to get Sum.inr ⟨e, j⟩ ∈ bisubX2, contradicting hyNotN!
      have hphi : PhiEdge H X e := ⟨he1, he2⟩
      have hj_lt : ∀ r : Fin C.k, C.edges r = e → j.val < C.js r := by
        intro r hre
        by_contra hge
        push Not at hge
        -- Truncate C to r+1 with j's r = C.js r to show Sum.inr ⟨e, C.js r⟩ ∈ bisubX2
        let C0 := C.take (r.val + 1) (by omega)
        let C1 : PartialChain cs X :=
          { C0 with
            j's := fun s ↦ if s.val = r.val then C.js r else C0.j's s
            hj's := fun s ↦ by
              by_cases hs : s.val = r.val
              · simp only [hs, ite_true]
                have hsr : (⟨s.val, by omega⟩ : Fin C.k) = r := Fin.ext hs
                exact ⟨by simp [C0, PartialChain.take, hsr], by simp [C0, PartialChain.take, hsr]; exact C.hjs r⟩
              · simp only [hs, ite_false]; exact C0.hj's s
            hx_succ := fun s hs ↦ by
              have hsne : s ≠ r.val := by change s + 1 < r.val + 1 at hs; omega
              simpa [hsne] using C0.hx_succ s hs
            hdec := fun s₁ s₂ hlt heq ↦ by
              by_cases hs2 : s₂.val = r.val
              · simp only [hs2, ite_true]
                have h2r : (⟨s₂.val, by omega⟩ : Fin C.k) = r := Fin.ext hs2
                have hlt' : (⟨s₁.val, by omega⟩ : Fin C.k) < r := by
                  change s₁.val < r.val; have : s₁.val < s₂.val := hlt; omega
                have heq' : C.edges ⟨s₁.val, by omega⟩ = C.edges r := by simpa [C0, PartialChain.take, h2r] using heq
                have h1 := C.hdec ⟨s₁.val, by omega⟩ r hlt' heq'
                have h2 := (C.hj's r).1
                change C.js r < C.js ⟨s₁.val, by omega⟩
                omega
              · simp only [hs2, ite_false]; exact C0.hdec s₁ s₂ hlt heq }
        have hmem_r : Sum.inr ⟨e, ⟨C.js r, hre ▸ C.hjs r⟩⟩ ∈ bisubX2 cs X := by
          rw [bisubX2, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, C1, by dsimp [C1, C0, PartialChain.take]; omega, hre, by simp [C1, C0, PartialChain.take]⟩
        have hmem_j : Sum.inr ⟨e, j⟩ ∈ bisubX2 cs X :=
          bisubX2_ge cs X e ⟨C.js r, hre ▸ C.hjs r⟩ j hge hmem_r
        apply hyNotN
        rw [nbrs, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Sum.inr ⟨e, j⟩, Finset.mem_union_right _ hmem_j, rfl, Or.inl rfl⟩
      let xs_ext : Fin (C.k + 1) → U₁ ⊕ Σ e : Edge H, Fin (len e) :=
        fun s ↦ if hs : s.val < C.k then C.xs ⟨s.val, hs⟩ else x_last
      let ys_ext : Fin (C.k + 1) → W₁ ⊕ Σ e : Edge H, Fin (len e) :=
        fun s ↦ if hs : s.val < C.k then C.ys ⟨s.val, hs⟩ else Sum.inr ⟨e, j⟩
      let castAP : ∀ {a₁ a₂ b₁ b₂}, a₁ = a₂ → b₁ = b₂ → AltPath cs a₁ b₁ → AltPath cs a₂ b₂ :=
        fun ha hb P ↦ ha ▸ hb ▸ P
      let Ps_ext : ∀ s : Fin (C.k + 1), AltPath cs (xs_ext s) (ys_ext s) := fun s ↦
        if hs : s.val < C.k then
          castAP (by simp [xs_ext, hs]) (by simp [ys_ext, hs]) (C.Ps ⟨s.val, hs⟩)
        else
          castAP (by simp [xs_ext, hs]) (by simp [ys_ext, hs]) Q
      let Cext : PartialChain cs X :=
        { k := C.k + 1
          xs := xs_ext
          ys := ys_ext
          Ps := Ps_ext
          disj := fun s₁ s₂ hne a b ↦ by
            have hcast : ∀ {a₁ a₂ b₁ b₂} (ha : a₁ = a₂) (hb : b₁ = b₂) (P : AltPath cs a₁ b₁)
                (i : Fin (castAP ha hb P).len), ∃ i', (castAP ha hb P).us i = P.us i' := by
              rintro a₁ _ b₁ _ rfl rfl P i; exact ⟨i, rfl⟩
            have hPs_lt : ∀ (s : Fin (C.k + 1)) (hs : s.val < C.k) (i : Fin (Ps_ext s).len),
                ∃ i', (Ps_ext s).us i = (C.Ps ⟨s.val, hs⟩).us i' := by
              intro s hs
              have heq : Ps_ext s = castAP (by simp [xs_ext, hs]) (by simp [ys_ext, hs]) (C.Ps ⟨s.val, hs⟩) := by
                dsimp [Ps_ext]; simp [hs]
              rw [heq]; exact hcast _ _ _
            have hPs_ge : ∀ (s : Fin (C.k + 1)) (hs : ¬ s.val < C.k) (i : Fin (Ps_ext s).len),
                ∃ i', (Ps_ext s).us i = Q.us i' := by
              intro s hs
              have heq : Ps_ext s = castAP (by simp [xs_ext, hs]) (by simp [ys_ext, hs]) Q := by
                dsimp [Ps_ext]; simp [hs]
              rw [heq]; exact hcast _ _ _
            by_cases h1 : s₁.val < C.k <;> by_cases h2 : s₂.val < C.k
            · rcases hPs_lt s₁ h1 a with ⟨a', ha'⟩
              rcases hPs_lt s₂ h2 b with ⟨b', hb'⟩
              rw [ha', hb']
              exact C.disj ⟨s₁.val, h1⟩ ⟨s₂.val, h2⟩ (fun h ↦ hne (Fin.ext (Fin.mk.inj h))) a' b'
            · rcases hPs_lt s₁ h1 a with ⟨a', ha'⟩
              rcases hPs_ge s₂ h2 b with ⟨b', hb'⟩
              rw [ha', hb']
              exact hdisj ⟨s₁.val, h1⟩ a' b'
            · rcases hPs_ge s₁ h1 a with ⟨a', ha'⟩
              rcases hPs_lt s₂ h2 b with ⟨b', hb'⟩
              rw [ha', hb']
              exact fun h ↦ hdisj ⟨s₂.val, h2⟩ b' a' h.symm
            · exfalso; apply hne; exact Fin.ext (by omega)
          edges := fun s ↦ if hs : s.val < C.k then C.edges ⟨s.val, hs⟩ else e
          js := fun s ↦ if hs : s.val < C.k then C.js ⟨s.val, hs⟩ else j.val
          hjs := fun s ↦ by
            by_cases hs : s.val < C.k
            · simp only [hs, dite_true]; exact C.hjs ⟨s.val, hs⟩
            · simp only [hs, dite_false]; exact j.isLt
          j's := fun s ↦ if hs : s.val < C.k then C.j's ⟨s.val, hs⟩ else j.val
          hj's := fun s ↦ by
            by_cases hs : s.val < C.k
            · simp only [hs, dite_true]; exact C.hj's ⟨s.val, hs⟩
            · simp only [hs, dite_false]; exact ⟨le_refl _, j.isLt⟩
          hPhi := fun s ↦ by
            by_cases hs : s.val < C.k
            · simp only [hs, dite_true]; exact C.hPhi ⟨s.val, hs⟩
            · simp only [hs, dite_false]; exact hphi
          hy := fun s ↦ by
            by_cases hs : s.val < C.k
            · simp [ys_ext, hs, C.hy ⟨s.val, hs⟩]; exact (Fin.heq_ext_iff (by simp [hs])).mpr rfl
            · simp [ys_ext, hs]; exact (Fin.heq_ext_iff (by simp [hs])).mpr rfl
          hx0 := fun _ ↦ by
            by_cases hk0 : 0 < C.k
            · simp only [xs_ext, hk0, dite_true]; exact C.hx0 hk0
            · simp only [xs_ext, hk0, dite_false]; simpa [hk0] using hx_last
          hx_succ := fun s hs ↦ by
            by_cases hs1 : s + 1 < C.k
            · have hs0 : s < C.k := by omega
              simp [xs_ext, hs1, hs0, C.hx_succ s hs1]; exact (Fin.heq_ext_iff (by simp [hs0])).mpr rfl
            · have hs0 : s < C.k := by omega
              have hsk : s = C.k - 1 := by omega
              have hkpos : 0 < C.k := by omega
              simp only [hkpos, dite_true] at hx_last
              subst hsk
              simp [xs_ext, hs1, hs0, hx_last]; exact (Fin.heq_ext_iff (by simp [hs0])).mpr rfl
          hdec := fun s₁ s₂ hlt heq ↦ by
            by_cases h2 : s₂.val < C.k
            · have h1 : s₁.val < C.k := by have : s₁.val < s₂.val := hlt; omega
              simp only [h1, h2, dite_true] at heq ⊢
              exact C.hdec ⟨s₁.val, h1⟩ ⟨s₂.val, h2⟩ hlt heq
            · have h1 : s₁.val < C.k := by have : s₁.val < s₂.val := hlt; omega
              simp only [h1, h2, dite_true, dite_false] at heq ⊢
              exact hj_lt ⟨s₁.val, h1⟩ heq }
      have hmem_j : Sum.inr ⟨e, j⟩ ∈ bisubX2 cs X := by
        rw [bisubX2, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Cext, Nat.succ_pos _, ?_, ?_⟩
        · dsimp [Cext]; simp
        · dsimp [Cext]; simp
      apply hyNotN
      rw [nbrs, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Sum.inr ⟨e, j⟩, Finset.mem_union_right _ hmem_j, rfl, Or.inl rfl⟩

/-! ### 6. Shrinking unused internal W-vertices and U-vertices of BisubGraph H len + ps -/

noncomputable def bisubDelSig {ι : Type*} [DecidableEq ι]
    (len : ι → ℕ) (e₀ : ι) (k : ℕ) (hk : k < len e₀) :
    { p : Σ e : ι, Fin (len e) // p ≠ ⟨e₀, ⟨k, hk⟩⟩ } ≃
      Σ e : ι, Fin (Function.update len e₀ (len e₀ - 1) e) where
  toFun p := match p with
    | ⟨⟨e, i⟩, hne⟩ =>
      ⟨e, if he : e = e₀ then
        ⟨if i.val < k then i.val else i.val - 1, by
          subst he; simp only [Function.update_self]
          have hi : i.val < len e := i.isLt
          have hneq : i.val ≠ k := fun h ↦ hne (Sigma.ext rfl (heq_of_eq (Fin.ext h)))
          split_ifs <;> omega⟩
      else
        ⟨i.val, by rw [Function.update_of_ne he]; exact i.isLt⟩⟩
  invFun s := match s with
    | ⟨e, i⟩ =>
      ⟨⟨e, if he : e = e₀ then
        ⟨if i.val < k then i.val else i.val + 1, by
          subst he; have hi : i.val < len e - 1 := by simpa using i.isLt
          split_ifs <;> omega⟩
      else
        ⟨i.val, by simpa [he] using i.isLt⟩⟩, by
        intro h
        have he : e = e₀ := congrArg Sigma.fst h
        subst he
        have h2 : (if i.val < k then i.val else i.val + 1) = k := by
          have := congrArg (fun z : Σ e : ι, Fin (len e) ↦ z.2.val) h
          simpa using this
        split_ifs at h2 <;> omega⟩
  left_inv := by
    rintro ⟨⟨e, i⟩, hne⟩
    apply Subtype.ext
    by_cases he : e = e₀
    · subst he
      have hneq : i.val ≠ k := fun h ↦ hne (Sigma.ext rfl (heq_of_eq (Fin.ext h)))
      by_cases hlt : i.val < k
      · simp [hlt]
      · have h1 : ¬ i.val - 1 < k := by omega
        simp only [dite_true, hlt, ite_false, h1]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
    · simp [he]
  right_inv := by
    rintro ⟨e, i⟩
    by_cases he : e = e₀
    · subst he
      by_cases hlt : i.val < k
      · simp [hlt]
      · have h1 : ¬ i.val + 1 < k := by omega
        simp only [dite_true, hlt, ite_false, h1]
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp)))
    · simp [he]

lemma bisubDelSig_symm_fst {ι : Type*} [DecidableEq ι]
    (len : ι → ℕ) (e₀ : ι) (k : ℕ) (hk : k < len e₀)
    (e : ι) (i : Fin (Function.update len e₀ (len e₀ - 1) e)) :
    ((bisubDelSig len e₀ k hk).symm ⟨e, i⟩).val.1 = e := rfl

lemma bisubDelSig_symm_val {ι : Type*} [DecidableEq ι]
    (len : ι → ℕ) (e₀ : ι) (k : ℕ) (hk : k < len e₀)
    (e : ι) (i : Fin (Function.update len e₀ (len e₀ - 1) e)) :
    ((bisubDelSig len e₀ k hk).symm ⟨e, i⟩).val.2.val =
      if e = e₀ then (if i.val < k then i.val else i.val + 1) else i.val := by
  dsimp [bisubDelSig]; split_ifs <;> rfl

noncomputable def bisubDelSide {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (len : ι → ℕ) (e₀ : ι) (k : ℕ) (hk : k < len e₀) :
    { x : α ⊕ Σ e : ι, Fin (len e) // x ≠ Sum.inr ⟨e₀, ⟨k, hk⟩⟩ } ≃
      (α ⊕ Σ e : ι, Fin (Function.update len e₀ (len e₀ - 1) e)) where
  toFun x := match x with
    | ⟨Sum.inl a, _⟩ => Sum.inl a
    | ⟨Sum.inr p, hp⟩ => Sum.inr (bisubDelSig len e₀ k hk ⟨p, fun h ↦ hp (congrArg Sum.inr h)⟩)
  invFun s := match s with
    | Sum.inl a => ⟨Sum.inl a, by simp⟩
    | Sum.inr q =>
      let p := (bisubDelSig len e₀ k hk).symm q
      ⟨Sum.inr p.val, fun h ↦ p.prop (Sum.inr.inj h)⟩
  left_inv := by
    rintro ⟨a | p, hp⟩
    · rfl
    · apply Subtype.ext; dsimp only; congr 1
      exact congrArg Subtype.val ((bisubDelSig len e₀ k hk).left_inv ⟨p, fun h ↦ hp (congrArg Sum.inr h)⟩)
  right_inv := by
    rintro (a | q)
    · rfl
    · dsimp only; congr 1
      exact (bisubDelSig len e₀ k hk).right_inv q

noncomputable def collapseU {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (len : Edge H → ℕ) (e₀ : Edge H) (k : ℕ) (hk : k < len e₀)
    (x : U ⊕ Σ e : Edge H, Fin (len e)) :
    U ⊕ Σ e : Edge H, Fin (Function.update len e₀ (len e₀ - 1) e) :=
  if hx : x = Sum.inr ⟨e₀, ⟨k, hk⟩⟩ then
    if hk0 : k = 0 then Sum.inl e₀.1.1
    else Sum.inr ⟨e₀, ⟨k - 1, by simp only [Function.update_self]; omega⟩⟩
  else
    bisubDelSide len e₀ k hk ⟨x, hx⟩

noncomputable def collapseW {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (len : Edge H → ℕ) (e₀ : Edge H) (k : ℕ) (hk : k < len e₀)
    (y : W ⊕ Σ e : Edge H, Fin (len e)) :
    W ⊕ Σ e : Edge H, Fin (Function.update len e₀ (len e₀ - 1) e) :=
  if hy : y = Sum.inr ⟨e₀, ⟨k, hk⟩⟩ then
    if hkl : k + 1 = len e₀ then Sum.inl e₀.1.2
    else Sum.inr ⟨e₀, ⟨k, by simp only [Function.update_self]; omega⟩⟩
  else
    bisubDelSide len e₀ k hk ⟨y, hy⟩

lemma addEdgesList_adj_iff {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (K : BipGraph U W) (ps : List (U × W)) (u : U) (w : W) :
    (addEdgesList K ps).adj u w ↔ K.adj u w ∨ (u, w) ∈ ps := by
  induction ps with
  | nil => simp [addEdgesList]
  | cons p ps ih =>
    rcases p with ⟨u₀, w₀⟩
    simp only [addEdgesList, addEdge, List.mem_cons, Prod.mk.injEq, ih]
    tauto

theorem hasMatchingMinor_shrinkW {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (len : Edge H → ℕ)
    (ps : List ((U ⊕ Σ e : Edge H, Fin (len e)) × (W ⊕ Σ e : Edge H, Fin (len e))))
    (e₀ : Edge H) (k : ℕ) (hk : k < len e₀)
    (hnotW : ∀ p ∈ ps, p.2 ≠ Sum.inr ⟨e₀, ⟨k, hk⟩⟩) :
    HasMatchingMinor
      (addEdgesList (BisubGraph H (Function.update len e₀ (len e₀ - 1)))
        (ps.map (fun p ↦ (collapseU H len e₀ k hk p.1,
          if hy : p.2 = Sum.inr ⟨e₀, ⟨k, hk⟩⟩ then Sum.inl e₀.1.2 else bisubDelSide len e₀ k hk ⟨p.2, hy⟩))))
      (addEdgesList (BisubGraph H len) ps) := by
  let K := addEdgesList (BisubGraph H len) ps
  let w₀ : W ⊕ Σ e : Edge H, Fin (len e) := Sum.inr ⟨e₀, ⟨k, hk⟩⟩
  let u₁ : U ⊕ Σ e : Edge H, Fin (len e) :=
    if hk0 : k = 0 then Sum.inl e₀.1.1 else Sum.inr ⟨e₀, ⟨k - 1, by omega⟩⟩
  let u₂ : U ⊕ Σ e : Edge H, Fin (len e) := Sum.inr ⟨e₀, ⟨k, hk⟩⟩
  have hne : u₁ ≠ u₂ := by
    dsimp [u₁, u₂]; split_ifs with hk0
    · simp
    · intro h
      have h2 := congrArg (fun x ↦ match x with | Sum.inl _ => 0 | Sum.inr p => p.2.val) h
      dsimp at h2; omega
  have hdeg : HasDegTwoW K w₀ u₁ u₂ := by
    refine ⟨hne, fun u ↦ ?_⟩
    rw [addEdgesList_adj_iff]
    have hnot : (u, w₀) ∉ ps := fun hmem ↦ hnotW (u, w₀) hmem rfl
    simp only [hnot, or_false]
    cases u with
    | inl u' =>
      dsimp [BisubGraph, w₀, u₁, u₂]
      split_ifs with hk0
      · simp [hk0, eq_comm]
      · simp [hk0]
    | inr p =>
      rcases p with ⟨e, i⟩
      dsimp [BisubGraph, w₀, u₁, u₂]
      split_ifs with hk0
      · constructor
        · rintro ⟨rfl, h | h⟩
          · right; congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext h))
          · omega
        · rintro (h | h)
          · cases h
          · cases h; exact ⟨rfl, Or.inl rfl⟩
      · constructor
        · rintro ⟨rfl, h | h⟩
          · right; congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext h))
          · left; congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
        · rintro (h | h)
          · rcases Sum.inr.inj h with hsig
            have he : e = e₀ := congrArg Sigma.fst hsig
            subst he
            have hi : i.val = k - 1 := by
              have := congrArg (fun z : Σ e : Edge H, Fin (len e) ↦ z.2.val) hsig
              simpa using this
            exact ⟨rfl, Or.inr (by omega)⟩
          · rcases Sum.inr.inj h with hsig
            have he : e = e₀ := congrArg Sigma.fst hsig
            subst he
            have hi : i.val = k := by
              have := congrArg (fun z : Σ e : Edge H, Fin (len e) ↦ z.2.val) hsig
              simpa using this
            exact ⟨rfl, Or.inl hi⟩
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.bicontractW K w₀ u₁ u₂ hdeg)
  refine ⟨(bisubDelSide len e₀ k hk).symm, (bisubDelSide len e₀ k hk).symm, fun a b ↦ ?_⟩
  dsimp only [bicontractW, K]
  set x := (bisubDelSide len e₀ k hk).symm a with hx_def
  set y := (bisubDelSide len e₀ k hk).symm b with hy_def
  have hx_eq : bisubDelSide len e₀ k hk x = a := (bisubDelSide len e₀ k hk).apply_symm_apply a
  have hy_eq : bisubDelSide len e₀ k hk y = b := (bisubDelSide len e₀ k hk).apply_symm_apply b
  have hps_iff : (if x.val = u₁ then (u₁, y.val) ∈ ps ∨ (u₂, y.val) ∈ ps else (x.val, y.val) ∈ ps) ↔
      (a, b) ∈ ps.map (fun p ↦ (collapseU H len e₀ k hk p.1,
        if hy : p.2 = w₀ then Sum.inl e₀.1.2 else bisubDelSide len e₀ k hk ⟨p.2, hy⟩)) := by
    have hmapU : ∀ u, collapseU H len e₀ k hk u = a ↔ (if x.val = u₁ then u = u₁ ∨ u = u₂ else u = x.val) := by
      intro u
      have hu1_img : bisubDelSide len e₀ k hk ⟨u₁, hne⟩ =
          (if hk0 : k = 0 then Sum.inl e₀.1.1
           else Sum.inr ⟨e₀, ⟨k - 1, by simp only [Function.update_self]; omega⟩⟩) := by
        by_cases hk0 : k = 0
        · simp [u₁, hk0, bisubDelSide]
        · have hlt : k - 1 < k := by omega
          simp [u₁, hk0, bisubDelSide, bisubDelSig, hlt]
      by_cases hu2 : u = u₂
      · subst hu2
        have hcol : collapseU H len e₀ k hk u₂ = bisubDelSide len e₀ k hk ⟨u₁, hne⟩ := by
          dsimp [collapseU, u₂]; simp [hu1_img]
        rw [hcol, ← hx_eq]
        constructor
        · intro h
          have heq : (⟨u₁, hne⟩ : {z // z ≠ u₂}) = x := (bisubDelSide len e₀ k hk).injective h
          have hxv : x.val = u₁ := (congrArg Subtype.val heq).symm
          simp [hxv]
        · intro h
          split_ifs at h with hxv
          · have : x = ⟨u₁, hne⟩ := Subtype.ext hxv
            rw [this]
          · exact (x.prop h.symm).elim
      · have hcol : collapseU H len e₀ k hk u = bisubDelSide len e₀ k hk ⟨u, hu2⟩ := by
          change (if hx : u = u₂ then _ else _) = _
          simp only [hu2, dite_false]
        rw [hcol, ← hx_eq]
        constructor
        · intro h
          have heq : (⟨u, hu2⟩ : {z // z ≠ u₂}) = x := (bisubDelSide len e₀ k hk).injective h
          have huv : u = x.val := congrArg Subtype.val heq
          split_ifs with hxv
          · left; exact huv.trans hxv
          · exact huv
        · intro h
          split_ifs at h with hxv
          · rcases h with rfl | rfl
            · congr 1; exact Subtype.ext hxv.symm
            · exact (hu2 rfl).elim
          · subst h; rfl
    rw [List.mem_map]
    constructor
    · intro h
      have hyne : y.val ≠ w₀ := y.prop
      split_ifs at h with hxv
      · rcases h with h1 | h2
        · refine ⟨(u₁, y.val), h1, Prod.ext ((hmapU u₁).mpr (by simp [hxv])) ?_⟩
          simp only [hyne, dite_false]; exact hy_eq
        · refine ⟨(u₂, y.val), h2, Prod.ext ((hmapU u₂).mpr (by simp [hxv])) ?_⟩
          simp only [hyne, dite_false]; exact hy_eq
      · refine ⟨(x.val, y.val), h, Prod.ext ((hmapU x.val).mpr (by simp [hxv])) ?_⟩
        simp only [hyne, dite_false]; exact hy_eq
    · rintro ⟨⟨pu, pw⟩, hmem, heq⟩
      have hpu : collapseU H len e₀ k hk pu = a := congrArg Prod.fst heq
      have hpw : (if hy : pw = w₀ then Sum.inl e₀.1.2 else bisubDelSide len e₀ k hk ⟨pw, hy⟩) = b :=
        congrArg Prod.snd heq
      have hpwn : pw ≠ w₀ := hnotW (pu, pw) hmem
      simp only [hpwn, dite_false] at hpw
      rw [← hy_eq] at hpw
      have hpwy : pw = y.val := congrArg Subtype.val ((bisubDelSide len e₀ k hk).injective hpw)
      subst hpwy
      have hpu' := (hmapU pu).mp hpu
      split_ifs at hpu' ⊢ with hxv
      · rcases hpu' with rfl | rfl
        · exact Or.inl hmem
        · exact Or.inr hmem
      · subst hpu'; exact hmem
  have hbisub_iff :
      (if x.val = u₁ then (BisubGraph H len).adj u₁ y.val ∨ (BisubGraph H len).adj u₂ y.val
       else (BisubGraph H len).adj x.val y.val) ↔
      (BisubGraph H (Function.update len e₀ (len e₀ - 1))).adj a b := by
    cases a with
    | inl ua =>
      cases b with
      | inl wb =>
        have hxval : x.val = Sum.inl ua := rfl
        have hyval : y.val = Sum.inl wb := rfl
        rw [hxval, hyval]
        by_cases hxu1 : (Sum.inl ua : U ⊕ Σ e : Edge H, Fin (len e)) = u₁
        · have hk0 : k = 0 := by dsimp [u₁] at hxu1; split_ifs at hxu1 with h; exact h
          have hua : ua = e₀.1.1 := by dsimp [u₁] at hxu1; simp [hk0] at hxu1; exact hxu1
          subst hua
          simp only [hxu1, ite_true]
          dsimp only [BisubGraph, u₁, u₂]
          simp only [hk0, dite_true]
          constructor
          · rintro (⟨hH, hlen0⟩ | ⟨hwb, hlen1⟩)
            · refine ⟨hH, ?_⟩
              by_cases heq : (⟨(e₀.1.1, wb), hH⟩ : Edge H) = e₀
              · rw [heq] at hlen0; omega
              · simp [Function.update_of_ne heq, hlen0]
            · subst hwb
              refine ⟨e₀.2, ?_⟩
              have heq : (⟨(e₀.1.1, e₀.1.2), e₀.2⟩ : Edge H) = e₀ := Subtype.ext rfl
              rw [heq]; simp only [Function.update_self]; omega
          · rintro ⟨hH, hupd⟩
            by_cases heq : (⟨(e₀.1.1, wb), hH⟩ : Edge H) = e₀
            · right
              have hwb : e₀.1.2 = wb := (congrArg (fun z : Edge H ↦ z.1.2) heq).symm
              rw [heq, Function.update_self] at hupd
              exact ⟨hwb, by omega⟩
            · left
              rw [Function.update_of_ne heq] at hupd
              exact ⟨hH, hupd⟩
        · simp only [hxu1, ite_false, BisubGraph]
          constructor
          · rintro ⟨hH, hlen0⟩
            refine ⟨hH, ?_⟩
            by_cases heq : (⟨(ua, wb), hH⟩ : Edge H) = e₀
            · rw [heq] at hlen0; omega
            · rw [Function.update_of_ne heq]; exact hlen0
          · rintro ⟨hH, hupd⟩
            refine ⟨hH, ?_⟩
            by_cases heq : (⟨(ua, wb), hH⟩ : Edge H) = e₀
            · exfalso
              have hua : ua = e₀.1.1 := congrArg (fun z : Edge H ↦ z.1.1) heq
              rw [heq, Function.update_self] at hupd
              have hk0 : k = 0 := by omega
              apply hxu1; dsimp [u₁]; simp [hk0, hua]
            · rwa [Function.update_of_ne heq] at hupd
      | inr qb =>
        rcases qb with ⟨eb, jb⟩
        have hxval : x.val = Sum.inl ua := rfl
        have hyval : y.val = Sum.inr ((bisubDelSig len e₀ k hk).symm ⟨eb, jb⟩).val := rfl
        have hfst := bisubDelSig_symm_fst len e₀ k hk eb jb
        have hval := bisubDelSig_symm_val len e₀ k hk eb jb
        rw [hxval, hyval]
        by_cases hxu1 : (Sum.inl ua : U ⊕ Σ e : Edge H, Fin (len e)) = u₁
        · have hk0 : k = 0 := by dsimp [u₁] at hxu1; split_ifs at hxu1 with h; exact h
          have hua : ua = e₀.1.1 := by dsimp [u₁] at hxu1; simp [hk0] at hxu1; exact hxu1
          subst hua
          simp only [hxu1, ite_true]
          dsimp only [BisubGraph, u₁, u₂]
          simp only [hk0, dite_true, hfst, hval]
          by_cases heb : eb = e₀
          · subst heb
            have h0 : ¬ jb.val < 0 := by omega
            simp only [ite_true, h0, ite_false]
            constructor
            · rintro (⟨_, h⟩ | ⟨_, h | h⟩) <;> simp at * <;> omega
            · intro ⟨_, h⟩; right; simp [h]
          · simp only [heb, ite_false]
            constructor
            · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
              · exact ⟨h1, h2⟩
              · exact (heb h1.symm).elim
            · rintro ⟨h1, h2⟩; left; exact ⟨h1, h2⟩
        · simp only [hxu1, ite_false, BisubGraph, hfst, hval]
          by_cases heb : eb = e₀
          · subst heb
            simp only [ite_true]
            by_cases hk0 : k = 0
            · have hua : ua ≠ eb.1.1 := fun h ↦ hxu1 (by dsimp [u₁]; simp [hk0, h])
              simp [hua, eq_comm]
            · by_cases hlt : jb.val < k
              · simp [hlt]
              · simp only [hlt, ite_false]
                constructor <;> rintro ⟨h1, h2⟩ <;> omega
          · simp [heb]
    | inr pa =>
      rcases pa with ⟨ea, ia⟩
      have hxval : x.val = Sum.inr ((bisubDelSig len e₀ k hk).symm ⟨ea, ia⟩).val := rfl
      have hfst_a := bisubDelSig_symm_fst len e₀ k hk ea ia
      have hval_a := bisubDelSig_symm_val len e₀ k hk ea ia
      cases b with
      | inl wb =>
        have hyval : y.val = Sum.inl wb := rfl
        rw [hxval, hyval]
        by_cases hxu1 : (Sum.inr ((bisubDelSig len e₀ k hk).symm ⟨ea, ia⟩).val : U ⊕ Σ e : Edge H, Fin (len e)) = u₁
        · have hk0 : k ≠ 0 := by intro h; dsimp [u₁] at hxu1; simp [h] at hxu1
          have hea : ea = e₀ := by
            have := congrArg (fun z ↦ match z with | Sum.inl _ => e₀ | Sum.inr p => p.1) hxu1
            dsimp [u₁] at this; simp [hk0, hfst_a] at this; exact this
          subst hea
          have hia : ia.val = k - 1 := by
            have := congrArg (fun z ↦ match z with | Sum.inl _ => 0 | Sum.inr p => p.2.val) hxu1
            dsimp only [u₁] at this; simp only [hk0, dite_false, hval_a, ite_true] at this
            split_ifs at this <;> omega
          simp only [hxu1, ite_true]; dsimp only [BisubGraph, u₁, u₂]
          simp only [hk0, dite_false, Function.update_self]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
          · rintro ⟨h1, h2⟩; right; exact ⟨h1, by omega⟩
        · simp only [hxu1, ite_false, BisubGraph, hfst_a, hval_a]
          by_cases hea : ea = e₀
          · subst hea
            simp only [ite_true, Function.update_self]
            have hne_prev : ¬ (k ≠ 0 ∧ ia.val = k - 1) := by
              rintro ⟨hk0, hia⟩
              apply hxu1; dsimp only [u₁]; simp only [hk0, dite_false]
              congr 1; apply Sigma.ext hfst_a
              apply (Fin.heq_ext_iff (by rw [hfst_a])).mpr
              rw [hval_a]; simp only [ite_true]
              have hlt : ia.val < k := by omega
              simp [hlt, hia, hk0]
            split_ifs with hlt
            · constructor <;> rintro ⟨h1, h2⟩ <;> omega
            · constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
          · simp [hea]
      | inr qb =>
        rcases qb with ⟨eb, jb⟩
        have hyval : y.val = Sum.inr ((bisubDelSig len e₀ k hk).symm ⟨eb, jb⟩).val := rfl
        have hfst_b := bisubDelSig_symm_fst len e₀ k hk eb jb
        have hval_b := bisubDelSig_symm_val len e₀ k hk eb jb
        rw [hxval, hyval]
        by_cases hxu1 : (Sum.inr ((bisubDelSig len e₀ k hk).symm ⟨ea, ia⟩).val : U ⊕ Σ e : Edge H, Fin (len e)) = u₁
        · have hk0 : k ≠ 0 := by intro h; dsimp [u₁] at hxu1; simp [h] at hxu1
          have hea : ea = e₀ := by
            have := congrArg (fun z ↦ match z with | Sum.inl _ => e₀ | Sum.inr p => p.1) hxu1
            dsimp [u₁] at this; simp [hk0, hfst_a] at this; exact this
          subst hea
          have hia : ia.val = k - 1 := by
            have := congrArg (fun z ↦ match z with | Sum.inl _ => 0 | Sum.inr p => p.2.val) hxu1
            dsimp only [u₁] at this; simp only [hk0, dite_false, hval_a, ite_true] at this
            split_ifs at this <;> omega
          simp only [hxu1, ite_true]; dsimp only [BisubGraph, u₁, u₂]
          simp only [hk0, dite_false, hfst_b, hval_b]
          by_cases heb : eb = ea
          · subst heb
            simp only [ite_true, true_and]
            split_ifs with hlt <;> omega
          · simp [Ne.symm heb]
        · simp only [hxu1, ite_false, BisubGraph, hfst_a, hfst_b, hval_a, hval_b]
          by_cases hea : ea = e₀
          · subst hea
            by_cases heb : eb = ea
            · subst heb
              simp only [ite_true, true_and]
              have hne_prev : ¬ (k ≠ 0 ∧ ia.val = k - 1) := by
                rintro ⟨hk0, hia⟩
                apply hxu1; dsimp only [u₁]; simp only [hk0, dite_false]
                congr 1; apply Sigma.ext hfst_a
                apply (Fin.heq_ext_iff (by rw [hfst_a])).mpr
                rw [hval_a]; simp only [ite_true]
                have hlt : ia.val < k := by omega
                simp [hlt, hia, hk0]
              split_ifs <;> omega
            · simp [Ne.symm heb]
          · by_cases heb : eb = e₀
            · subst heb; simp [hea]
            · simp [hea, heb]
  rw [addEdgesList_adj_iff]
  split_ifs with hxv
  · simp only [addEdgesList_adj_iff]
    simp only [hxv, ite_true] at hps_iff hbisub_iff
    tauto
  · simp only [addEdgesList_adj_iff]
    simp only [hxv, ite_false] at hps_iff hbisub_iff
    tauto

/-- Shrinking an unused internal U-vertex u_{e₀, 0} when len e₀ = 1 via HasMatchingMinor.bicontractU. -/
theorem hasMatchingMinor_shrinkU_one {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (len : Edge H → ℕ)
    (ps : List ((U ⊕ Σ e : Edge H, Fin (len e)) × (W ⊕ Σ e : Edge H, Fin (len e))))
    (e₀ : Edge H) (hlen1 : len e₀ = 1)
    (hnotU : ∀ p ∈ ps, p.1 ≠ Sum.inr ⟨e₀, ⟨0, by omega⟩⟩) :
    HasMatchingMinor
      (addEdgesList (BisubGraph H (Function.update len e₀ (len e₀ - 1)))
        (ps.map (fun p ↦
          (if hx : p.1 = Sum.inr ⟨e₀, ⟨0, by omega⟩⟩ then Sum.inl e₀.1.1
           else bisubDelSide len e₀ 0 (by omega) ⟨p.1, hx⟩,
           if hy : p.2 = Sum.inr ⟨e₀, ⟨0, by omega⟩⟩ then Sum.inl e₀.1.2
           else bisubDelSide len e₀ 0 (by omega) ⟨p.2, hy⟩))))
      (addEdgesList (BisubGraph H len) ps) := by
  have hk : 0 < len e₀ := by omega

  let K := addEdgesList (BisubGraph H len) ps
  let u₀ : U ⊕ Σ e : Edge H, Fin (len e) := Sum.inr ⟨e₀, ⟨0, hk⟩⟩
  let w₁ : W ⊕ Σ e : Edge H, Fin (len e) := Sum.inl e₀.1.2
  let w₂ : W ⊕ Σ e : Edge H, Fin (len e) := Sum.inr ⟨e₀, ⟨0, hk⟩⟩
  have hne : w₁ ≠ w₂ := by simp [w₁, w₂]
  have hdeg : HasDegTwoU K u₀ w₁ w₂ := by
    refine ⟨hne, fun w ↦ ?_⟩
    rw [addEdgesList_adj_iff]
    have hnot : (u₀, w) ∉ ps := fun hmem ↦ hnotU (u₀, w) hmem rfl
    simp only [hnot, or_false]
    cases w with
    | inl w' =>
      dsimp [BisubGraph, u₀, w₁, w₂]
      simp [hlen1, eq_comm]
    | inr q =>
      rcases q with ⟨e, j⟩
      dsimp [BisubGraph, u₀, w₁, w₂]
      constructor
      · rintro ⟨rfl, hj | hj⟩
        · right; congr 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext hj.symm))
        · have := j.isLt; omega
      · rintro (h | h)
        · cases h
        · cases h; exact ⟨rfl, Or.inl rfl⟩
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.bicontractU K u₀ w₁ w₂ hdeg)
  refine ⟨(bisubDelSide len e₀ 0 hk).symm, (bisubDelSide len e₀ 0 hk).symm, fun a b ↦ ?_⟩
  dsimp only [bicontractU, bicontractW, BipGraph.dual, K]
  set x := (bisubDelSide len e₀ 0 hk).symm a with hx_def
  set y := (bisubDelSide len e₀ 0 hk).symm b with hy_def
  have hx_eq : bisubDelSide len e₀ 0 hk x = a := (bisubDelSide len e₀ 0 hk).apply_symm_apply a
  have hy_eq : bisubDelSide len e₀ 0 hk y = b := (bisubDelSide len e₀ 0 hk).apply_symm_apply b
  have hps_iff : (if y.val = w₁ then (x.val, w₁) ∈ ps ∨ (x.val, w₂) ∈ ps else (x.val, y.val) ∈ ps) ↔
      (a, b) ∈ ps.map (fun p ↦
        (if hx : p.1 = u₀ then Sum.inl e₀.1.1 else bisubDelSide len e₀ 0 hk ⟨p.1, hx⟩,
         if hy : p.2 = w₂ then Sum.inl e₀.1.2 else bisubDelSide len e₀ 0 hk ⟨p.2, hy⟩)) := by
    have hmapW : ∀ w, (if hy : w = w₂ then Sum.inl e₀.1.2 else bisubDelSide len e₀ 0 hk ⟨w, hy⟩) = b ↔
        (if y.val = w₁ then w = w₁ ∨ w = w₂ else w = y.val) := by
      intro w
      by_cases hw2 : w = w₂
      · subst hw2
        have hcol : (if hy : w₂ = w₂ then Sum.inl e₀.1.2 else bisubDelSide len e₀ 0 hk ⟨w₂, hy⟩) =
            bisubDelSide len e₀ 0 hk ⟨w₁, hne⟩ := by simp [w₁, bisubDelSide]
        rw [hcol, ← hy_eq]
        constructor
        · intro h
          have heq : (⟨w₁, hne⟩ : {z // z ≠ w₂}) = y := (bisubDelSide len e₀ 0 hk).injective h
          have hyv : y.val = w₁ := (congrArg Subtype.val heq).symm
          simp [hyv]
        · intro h
          split_ifs at h with hyv
          · have : y = ⟨w₁, hne⟩ := Subtype.ext hyv; rw [this]
          · exact (y.prop h.symm).elim
      · simp only [hw2, dite_false]
        rw [← hy_eq]
        constructor
        · intro h
          have heq : (⟨w, hw2⟩ : {z // z ≠ w₂}) = y := (bisubDelSide len e₀ 0 hk).injective h
          have hwv : w = y.val := congrArg Subtype.val heq
          split_ifs with hyv
          · left; exact hwv.trans hyv
          · exact hwv
        · intro h
          split_ifs at h with hyv
          · rcases h with rfl | h2
            · congr 1; exact Subtype.ext hyv.symm
            · exact h2.elim
          · subst h; rfl
    rw [List.mem_map]
    constructor
    · intro h
      have hxne : x.val ≠ u₀ := x.prop
      split_ifs at h with hyv
      · rcases h with h1 | h2
        · refine ⟨(x.val, w₁), h1, Prod.ext ?_ ((hmapW w₁).mpr (by simp [hyv]))⟩
          simp only [hxne, dite_false]; exact hx_eq
        · refine ⟨(x.val, w₂), h2, Prod.ext ?_ ((hmapW w₂).mpr (by simp [hyv]))⟩
          simp only [hxne, dite_false]; exact hx_eq
      · refine ⟨(x.val, y.val), h, Prod.ext ?_ ((hmapW y.val).mpr (by simp [hyv]))⟩
        simp only [hxne, dite_false]; exact hx_eq
    · rintro ⟨⟨pu, pw⟩, hmem, heq⟩
      have hpu : (if hx : pu = u₀ then Sum.inl e₀.1.1 else bisubDelSide len e₀ 0 hk ⟨pu, hx⟩) = a :=
        congrArg Prod.fst heq
      have hpw : (if hy : pw = w₂ then Sum.inl e₀.1.2 else bisubDelSide len e₀ 0 hk ⟨pw, hy⟩) = b :=
        congrArg Prod.snd heq
      have hpun : pu ≠ u₀ := hnotU (pu, pw) hmem
      simp only [hpun, dite_false] at hpu
      rw [← hx_eq] at hpu
      have hpux : pu = x.val := congrArg Subtype.val ((bisubDelSide len e₀ 0 hk).injective hpu)
      subst hpux
      have hpw' := (hmapW pw).mp hpw
      split_ifs at hpw' ⊢ with hyv
      · rcases hpw' with rfl | rfl
        · exact Or.inl hmem
        · exact Or.inr hmem
      · subst hpw'; exact hmem
  have hbisub_iff :
      (if y.val = w₁ then (BisubGraph H len).adj x.val w₁ ∨ (BisubGraph H len).adj x.val w₂
       else (BisubGraph H len).adj x.val y.val) ↔
      (BisubGraph H (Function.update len e₀ (len e₀ - 1))).adj a b := by
    cases a with
    | inl ua =>
      cases b with
      | inl wb =>
        have hxval : x.val = Sum.inl ua := rfl
        have hyval : y.val = Sum.inl wb := rfl
        rw [hxval, hyval]
        by_cases hyw1 : (Sum.inl wb : W ⊕ Σ e : Edge H, Fin (len e)) = w₁
        · have hwb : wb = e₀.1.2 := Sum.inl.inj hyw1
          subst hwb
          simp only [hyw1, ite_true, BisubGraph, w₁, w₂]
          constructor
          · rintro (⟨hH, hlen0⟩ | ⟨hua, _⟩)
            · refine ⟨hH, ?_⟩
              by_cases heq : (⟨(ua, e₀.1.2), hH⟩ : Edge H) = e₀
              · rw [heq] at hlen0; omega
              · rw [Function.update_of_ne heq]; exact hlen0
            · subst hua
              refine ⟨e₀.2, ?_⟩
              have heq : (⟨(e₀.1.1, e₀.1.2), e₀.2⟩ : Edge H) = e₀ := Subtype.ext rfl
              rw [heq, Function.update_self]; omega
          · rintro ⟨hH, hupd'⟩
            by_cases heq : (⟨(ua, e₀.1.2), hH⟩ : Edge H) = e₀
            · right
              have hua : e₀.1.1 = ua := (congrArg (fun z : Edge H ↦ z.1.1) heq).symm
              exact ⟨hua, trivial⟩
            · left; rw [Function.update_of_ne heq] at hupd'; exact ⟨hH, hupd'⟩
        · simp only [hyw1, ite_false, BisubGraph]
          constructor
          · rintro ⟨hH, hlen0⟩
            refine ⟨hH, ?_⟩
            by_cases heq : (⟨(ua, wb), hH⟩ : Edge H) = e₀
            · rw [heq] at hlen0; omega
            · rw [Function.update_of_ne heq]; exact hlen0
          · rintro ⟨hH, hupd'⟩
            refine ⟨hH, ?_⟩
            by_cases heq : (⟨(ua, wb), hH⟩ : Edge H) = e₀
            · exfalso; apply hyw1
              have hwb : wb = e₀.1.2 := congrArg (fun z : Edge H ↦ z.1.2) heq
              simp [w₁, hwb]
            · rwa [Function.update_of_ne heq] at hupd'
      | inr qb =>
        rcases qb with ⟨eb, jb⟩
        have hne_eb : eb ≠ e₀ := by intro h; subst h; have := jb.isLt; simp [hlen1] at this
        have hxval : x.val = Sum.inl ua := rfl
        have hyval : y.val = Sum.inr ((bisubDelSig len e₀ 0 hk).symm ⟨eb, jb⟩).val := rfl
        have hfst := bisubDelSig_symm_fst len e₀ 0 hk eb jb
        have hval := bisubDelSig_symm_val len e₀ 0 hk eb jb
        have hyw1 : y.val ≠ w₁ := by rw [hyval]; simp [w₁]
        rw [ite_eq_right hyw1, hxval, hyval]
        simp [BisubGraph, hfst, hval, hne_eb]
    | inr pa =>
      rcases pa with ⟨ea, ia⟩
      have hne_ea : ea ≠ e₀ := by intro h; subst h; have := ia.isLt; simp [hlen1] at this
      have hxval : x.val = Sum.inr ((bisubDelSig len e₀ 0 hk).symm ⟨ea, ia⟩).val := rfl
      have hfst_a := bisubDelSig_symm_fst len e₀ 0 hk ea ia
      have hval_a := bisubDelSig_symm_val len e₀ 0 hk ea ia
      cases b with
      | inl wb =>
        have hyval : y.val = Sum.inl wb := rfl
        rw [hxval, hyval]
        by_cases hyw1 : (Sum.inl wb : W ⊕ Σ e : Edge H, Fin (len e)) = w₁
        · have hwb : wb = e₀.1.2 := Sum.inl.inj hyw1
          subst hwb
          simp only [hyw1, ite_true, BisubGraph, w₁, w₂, hfst_a, hval_a, hne_ea, ite_false,
            Function.update_of_ne hne_ea, false_and, or_false]
        · simp only [hyw1, ite_false, BisubGraph, hfst_a, hval_a, hne_ea, ite_false,
            Function.update_of_ne hne_ea]
      | inr qb =>
        rcases qb with ⟨eb, jb⟩
        have hne_eb : eb ≠ e₀ := by intro h; subst h; have := jb.isLt; simp [hlen1] at this
        have hyval : y.val = Sum.inr ((bisubDelSig len e₀ 0 hk).symm ⟨eb, jb⟩).val := rfl
        have hfst_b := bisubDelSig_symm_fst len e₀ 0 hk eb jb
        have hval_b := bisubDelSig_symm_val len e₀ 0 hk eb jb
        have hyw1 : y.val ≠ w₁ := by rw [hyval]; simp [w₁]
        rw [ite_eq_right hyw1, hxval, hyval]
        simp [BisubGraph, hfst_a, hfst_b, hval_a, hval_b, hne_ea, hne_eb]
  rw [addEdgesList_adj_iff]
  split_ifs with hyv
  · simp only [addEdgesList_adj_iff]
    simp only [hyv, ite_true] at hps_iff hbisub_iff
    tauto
  · simp only [addEdgesList_adj_iff]
    simp only [hyv, ite_false] at hps_iff hbisub_iff
    tauto

/-! ### 7. Base-case isomorphism between xAugGraph and minimal BisubGraph + chain edges -/

/-! ### 7. Minimal ChainConfig → xAugGraph isomorphism & RST (4.3) -/

/-- Pure combinatorial configuration of a chain on BisubGraph H len. -/
structure ChainConfig {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (X : Finset U) (len : Edge H → ℕ) where
  k : ℕ
  x0 : U ⊕ Σ e : Edge H, Fin (len e)
  hx0 : x0 ∈ bisubX1 H len X
  y_last : W ⊕ Σ e : Edge H, Fin (len e)
  hy_last : match y_last with
    | Sum.inl v => v ∉ nbhdU H X
    | Sum.inr ⟨e, _⟩ => e.1.2 ∉ nbhdU H X
  edges : Fin k → Edge H
  hPhi : ∀ i : Fin k, PhiEdge H X (edges i)
  js : Fin k → ℕ
  hjs : ∀ i : Fin k, js i < len (edges i)
  j's : Fin k → ℕ
  hj's : ∀ i : Fin k, js i ≤ j's i ∧ j's i < len (edges i)
  hdec : ∀ i₁ i₂ : Fin k, i₁ < i₂ → edges i₁ = edges i₂ → j's i₂ < js i₁

/-- The list of k + 1 edges (x_i, y_i) determined by a ChainConfig. -/
def ChainConfig.edgeList {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {H : BipGraph U W} {X : Finset U} {len : Edge H → ℕ}
    (C : ChainConfig H X len) :
    List ((U ⊕ Σ e : Edge H, Fin (len e)) × (W ⊕ Σ e : Edge H, Fin (len e))) :=
  List.ofFn (fun i : Fin (C.k + 1) ↦
    (if hi : i.val = 0 then C.x0
     else Sum.inr ⟨C.edges ⟨i.val - 1, by omega⟩, ⟨C.j's ⟨i.val - 1, by omega⟩, (C.hj's ⟨i.val - 1, by omega⟩).2⟩⟩,
     if hi : i.val < C.k then
       Sum.inr ⟨C.edges ⟨i.val, hi⟩, ⟨C.js ⟨i.val, hi⟩, C.hjs ⟨i.val, hi⟩⟩⟩
     else C.y_last))

/-- Helper: bisubdividing the initial edge of e₀ in BisubGraph H len via bisubInsertSide 0. -/
lemma bisubInsertSide_zero_adj {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (len : Edge H → ℕ) (e₀ : Edge H)
    (a : Option (U ⊕ Σ e : Edge H, Fin (len e)))
    (b : Option (W ⊕ Σ e : Edge H, Fin (len e))) :
    (BisubGraph H (Function.update len e₀ (len e₀ + 1))).adj
      (bisubInsertSide len e₀ 0 (Nat.zero_le _) a)
      (bisubInsertSide len e₀ 0 (Nat.zero_le _) b) ↔
    (edgeBisubdivide (BisubGraph H len) (Sum.inl e₀.1.1)
      (if h : len e₀ = 0 then Sum.inl e₀.1.2 else Sum.inr ⟨e₀, ⟨0, Nat.pos_of_ne_zero h⟩⟩)).adj a b := by
  by_cases h0 : len e₀ = 0
  · simp only [h0, dite_true]
    rcases a with _ | u' | ⟨e', i'⟩ <;> rcases b with _ | w' | ⟨e'', j'⟩
    · simp [bisubInsertSide, bisubGraph_adj_inr_inr, bisubInsertSig_fst_none, bisubInsertSig_val_none, edgeBisubdivide]
    · simp [bisubInsertSide, bisubGraph_adj_inr_inl, bisubInsertSig_fst_none, bisubInsertSig_val_none,
        edgeBisubdivide, h0, eq_comm]
    · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inr_inr, bisubInsertSig_fst_none,
        bisubInsertSig_val_none, bisubInsertSig_fst_some, bisubInsertSig_val_some, edgeBisubdivide]
      by_cases he'' : e'' = e₀
      · subst he''; have := j'.isLt; omega
      · simp [he'', Ne.symm he'']
    · simp [bisubInsertSide, bisubGraph_adj_inl_inr, bisubInsertSig_fst_none, bisubInsertSig_val_none,
        edgeBisubdivide, eq_comm]
    · simp only [bisubInsertSide, Equiv.coe_fn_mk, BisubGraph, edgeBisubdivide, Sum.inl.injEq]
      constructor
      · rintro ⟨h, hup⟩
        have hne : (⟨(u', w'), h⟩ : Edge H) ≠ e₀ := by
          intro heq; rw [heq, Function.update_self] at hup; omega
        refine ⟨⟨h, by rwa [Function.update_of_ne hne] at hup⟩, fun ⟨hu, hw⟩ ↦ hne (Subtype.ext (Prod.ext hu hw))⟩
      · rintro ⟨⟨h, hl⟩, hne⟩
        have hne' : (⟨(u', w'), h⟩ : Edge H) ≠ e₀ := fun heq ↦
          hne ⟨congrArg (fun p : Edge H ↦ p.1.1) heq, congrArg (fun p : Edge H ↦ p.1.2) heq⟩
        exact ⟨h, by rwa [Function.update_of_ne hne']⟩
    · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inl_inr, bisubInsertSig_fst_some,
        bisubInsertSig_val_some, edgeBisubdivide]
      by_cases he'' : e'' = e₀
      · subst he''; have := j'.isLt; omega
      · simp [he'', BisubGraph]
    · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inr_inr, bisubInsertSig_fst_none,
        bisubInsertSig_val_none, bisubInsertSig_fst_some, bisubInsertSig_val_some, edgeBisubdivide]
      by_cases he' : e' = e₀
      · subst he'; have := i'.isLt; omega
      · simp [he']
    · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inr_inl, bisubInsertSig_fst_some,
        bisubInsertSig_val_some, edgeBisubdivide]
      by_cases he' : e' = e₀
      · subst he'; have := i'.isLt; omega
      · simp [he', Function.update_of_ne he', BisubGraph]
    · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inr_inr, bisubInsertSig_fst_some,
        bisubInsertSig_val_some, edgeBisubdivide]
      by_cases he' : e' = e₀
      · subst he'; have := i'.isLt; omega
      · by_cases he'' : e'' = e₀
        · subst he''; have := j'.isLt; omega
        · simp [he', he'', BisubGraph]
  · simp only [h0, dite_false]
    rcases a with _ | u' | ⟨e', i'⟩ <;> rcases b with _ | w' | ⟨e'', j'⟩
    · simp [bisubInsertSide, bisubGraph_adj_inr_inr, bisubInsertSig_fst_none, bisubInsertSig_val_none, edgeBisubdivide]
    · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inr_inl, bisubInsertSig_fst_none,
        bisubInsertSig_val_none, edgeBisubdivide, Function.update_self]
      constructor
      · intro ⟨_, h⟩; dsimp at h; omega
      · intro h; cases h
    · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inr_inr, bisubInsertSig_fst_none,
        bisubInsertSig_val_none, bisubInsertSig_fst_some, bisubInsertSig_val_some, edgeBisubdivide]
      by_cases he'' : e'' = e₀
      · subst he''
        have hnot : ¬ j'.val < 0 := by omega
        simp only [ite_true, hnot, ite_false, Sum.inr.injEq, Sigma.mk.injEq, true_and, heq_eq_eq]
        constructor
        · rintro (h | h)
          · simp at h
          · exact Fin.ext (by simp at h; exact h)
        · intro h; right; rw [h]
      · simp [he'', Ne.symm he'']
    · simp [bisubInsertSide, bisubGraph_adj_inl_inr, bisubInsertSig_fst_none, bisubInsertSig_val_none,
        edgeBisubdivide, eq_comm]
    · simp only [bisubInsertSide, Equiv.coe_fn_mk, BisubGraph, edgeBisubdivide]
      constructor
      · rintro ⟨h, hup⟩
        have hne : (⟨(u', w'), h⟩ : Edge H) ≠ e₀ := by
          intro heq; rw [heq, Function.update_self] at hup; omega
        exact ⟨⟨h, by rwa [Function.update_of_ne hne] at hup⟩, by simp⟩
      · rintro ⟨⟨h, hl⟩, _⟩
        have hne : (⟨(u', w'), h⟩ : Edge H) ≠ e₀ := by
          intro heq; rw [heq] at hl; exact h0 hl
        exact ⟨h, by rwa [Function.update_of_ne hne]⟩
    · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inl_inr, bisubInsertSig_fst_some,
        bisubInsertSig_val_some, edgeBisubdivide, BisubGraph, Sum.inl.injEq, Sum.inr.injEq]
      by_cases he'' : e'' = e₀
      · subst he''
        have hnot : ¬ j'.val < 0 := by omega
        simp only [ite_true, hnot, ite_false]
        constructor
        · intro ⟨_, h⟩; omega
        · rintro ⟨⟨hu, hj0⟩, hne⟩
          exfalso; apply hne; exact ⟨hu.symm, Sigma.ext rfl (heq_of_eq (Fin.ext hj0))⟩
      · simp [he'']
    · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inr_inr, bisubInsertSig_fst_none,
        bisubInsertSig_val_none, bisubInsertSig_fst_some, bisubInsertSig_val_some, edgeBisubdivide]
      by_cases he' : e' = e₀
      · subst he'
        have hnot : ¬ i'.val < 0 := by omega
        simp only [ite_true, hnot, ite_false]
        constructor
        · rintro ⟨_, h | h⟩ <;> omega
        · intro h; cases h
      · simp [he']
    · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inr_inl, bisubInsertSig_fst_some,
        bisubInsertSig_val_some, edgeBisubdivide, BisubGraph]
      by_cases he' : e' = e₀
      · subst he'
        have hnot : ¬ i'.val < 0 := by omega
        simp only [ite_true, hnot, ite_false, Function.update_self]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, by simp⟩
        · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨h1, by omega⟩
      · simp [he', Function.update_of_ne he']
    · simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubGraph_adj_inr_inr, bisubInsertSig_fst_some,
        bisubInsertSig_val_some, edgeBisubdivide, BisubGraph]
      by_cases he' : e' = e₀
      · subst he'
        by_cases he'' : e'' = e'
        · subst he''
          have h1 : ¬ i'.val < 0 := by omega
          have h2 : ¬ j'.val < 0 := by omega
          simp only [ite_true, h1, h2, ite_false]
          constructor
          · rintro ⟨_, h | h⟩
            · exact ⟨⟨trivial, Or.inl (by omega)⟩, by simp⟩
            · exact ⟨⟨trivial, Or.inr (by omega)⟩, by simp⟩
          · rintro ⟨⟨_, h | h⟩, _⟩
            · exact ⟨trivial, Or.inl (by omega)⟩
            · exact ⟨trivial, Or.inr (by omega)⟩
        · simp [he'', Ne.symm he'']
      · by_cases he'' : e'' = e₀
        · subst he''; simp [he']
        · simp [he', he'']

/-- Base-case isomorphism directly on a minimal ChainConfig (by induction on k)! -/
lemma minimal_chainConfig_iso_xAug {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (X : Finset U) (a₀ : U) (ha₀ : a₀ ∈ X) :
    ∀ (k : ℕ) (len : Edge H → ℕ)
      (edges : Fin k → Edge H) (hPhi : ∀ i : Fin k, PhiEdge H X (edges i))
      (js : Fin k → ℕ) (hjs : ∀ i : Fin k, js i < len (edges i))
      (hdec : ∀ i₁ i₂ : Fin k, i₁ < i₂ → edges i₁ = edges i₂ → js i₂ < js i₁)
      (hsurj : ∀ (e : Edge H) (i : Fin (len e)), ∃ r : Fin k, edges r = e ∧ js r = i.val),
      let es : List (Edge H) := (List.ofFn edges).reverse
      let st := buildPartialXAug H a₀ es
      ∃ (eU : IterOption es.length U ≃ (U ⊕ Σ e : Edge H, Fin (len e)))
        (eW : IterOption es.length W ≃ (W ⊕ Σ e : Edge H, Fin (len e))),
        (∀ u, eU (embedIter es.length u) = Sum.inl u) ∧
        (∀ w, eW (embedIter es.length w) = Sum.inl w) ∧
        (∀ e : Edge H,
          eU (st.lastEdge e).1 = Sum.inl e.1.1 ∧
          eW (st.lastEdge e).2 =
            if h : len e = 0 then Sum.inl e.1.2 else Sum.inr ⟨e, ⟨0, Nat.pos_of_ne_zero h⟩⟩) ∧
        (eU st.cur = if hk : k = 0 then Sum.inl a₀
          else Sum.inr ⟨edges ⟨k - 1, by omega⟩, ⟨js ⟨k - 1, by omega⟩, hjs ⟨k - 1, by omega⟩⟩⟩) ∧
        (∀ a b,
          (addEdgesList (BisubGraph H len)
            (List.ofFn (fun i : Fin k ↦
              (if hi : i.val = 0 then Sum.inl a₀
               else Sum.inr ⟨edges ⟨i.val - 1, by omega⟩, ⟨js ⟨i.val - 1, by omega⟩, hjs ⟨i.val - 1, by omega⟩⟩⟩,
               Sum.inr ⟨edges i, ⟨js i, hjs i⟩⟩)))).adj (eU a) (eW b) ↔ st.graph.adj a b) := by
  intro k
  induction k with
  | zero =>
    intro len edges _ _ _ _ hsurj
    have hlen0 : len = fun _ ↦ 0 := by
      ext e
      by_contra hne
      rcases hsurj e ⟨0, Nat.pos_of_ne_zero hne⟩ with ⟨r, _⟩
      exact Fin.elim0 r
    subst hlen0
    have hnil : (List.ofFn edges).reverse = [] := by simp
    dsimp only
    rw [hnil]
    refine ⟨(bisubGraph_zero_iso H).eU, (bisubGraph_zero_iso H).eW,
      fun _ ↦ rfl, fun _ ↦ rfl, fun e ↦ ⟨rfl, rfl⟩,
      rfl, fun a b ↦ ?_⟩
    change (addEdgesList (BisubGraph H (fun _ ↦ 0)) []).adj ((bisubGraph_zero_iso H).eU a) ((bisubGraph_zero_iso H).eW b) ↔ H.adj a b
    simp only [addEdgesList]
    exact (bisubGraph_zero_iso H).map_adj a b
  | succ m ih =>
    intro len edges hPhi js hjs hdec hsurj
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let e₀ : Edge H := edges last
    have hjs_last : js last = 0 := by
      have hpos : 0 < len e₀ := lt_of_le_of_lt (Nat.zero_le _) (hjs last)
      rcases hsurj e₀ ⟨0, hpos⟩ with ⟨r, hre, hr0⟩
      by_cases hrm : r = last
      · rw [← hrm]; exact hr0
      · have hrlt : r < last := lt_of_le_of_ne (Fin.le_last r) hrm
        have hlt := hdec r last hrlt hre
        dsimp at hr0; omega
    have hjs_pos : ∀ (i : Fin m), edges i.castSucc = e₀ → 0 < js i.castSucc := by
      intro i hi
      have hlt := hdec i.castSucc last (by exact i.isLt) hi
      omega
    have hex_len' : ∃ len' : Edge H → ℕ, len = Function.update len' e₀ (len' e₀ + 1) := by
      refine ⟨Function.update len e₀ (len e₀ - 1), ?_⟩
      ext e; by_cases he : e = e₀
      · subst he; have hpos : 0 < len e₀ := lt_of_le_of_lt (Nat.zero_le _) (hjs last); simp; omega
      · simp [Function.update_of_ne he]
    rcases hex_len' with ⟨len', rfl⟩
    let edges' : Fin m → Edge H := fun i ↦ edges i.castSucc
    let js' : Fin m → ℕ := fun i ↦ if edges' i = e₀ then js i.castSucc - 1 else js i.castSucc
    have hjs' : ∀ i : Fin m, js' i < len' (edges' i) := by
      intro i; dsimp only [js', edges']
      by_cases he : edges i.castSucc = e₀
      · simp only [he, ite_true]
        have h1 := hjs i.castSucc; rw [he, Function.update_self] at h1
        have h2 := hjs_pos i he
        omega
      · simp only [he, ite_false]
        have h1 := hjs i.castSucc; rwa [Function.update_of_ne he] at h1
    have hdec' : ∀ i₁ i₂ : Fin m, i₁ < i₂ → edges' i₁ = edges' i₂ → js' i₂ < js' i₁ := by
      intro i₁ i₂ hlt heq
      have h1 := hdec i₁.castSucc i₂.castSucc hlt heq
      dsimp only [js']
      by_cases he : edges' i₁ = e₀
      · have he2 : edges' i₂ = e₀ := heq.symm.trans he
        have hp1 := hjs_pos i₁ he
        have hp2 := hjs_pos i₂ he2
        simp only [he, he2, ite_true]; omega
      · have he2 : edges' i₂ ≠ e₀ := fun h ↦ he (heq.trans h)
        simp only [he, he2, ite_false]; exact h1
    have hsurj' : ∀ (e : Edge H) (i : Fin (len' e)), ∃ r : Fin m, edges' r = e ∧ js' r = i.val := by
      intro e i
      by_cases he : e = e₀
      · subst he
        have hi : i.val + 1 < Function.update len' e₀ (len' e₀ + 1) e₀ := by simp
        rcases hsurj e₀ ⟨i.val + 1, hi⟩ with ⟨r, hre, hrj⟩
        have hrne : r ≠ last := by intro h; rw [h, hjs_last] at hrj; dsimp at hrj; omega
        have hrlt : r.val < m := by have := r.isLt; have : r.val ≠ m := fun h ↦ hrne (Fin.ext h); omega
        refine ⟨⟨r.val, hrlt⟩, hre, ?_⟩
        have hcast : (⟨r.val, hrlt⟩ : Fin m).castSucc = r := Fin.ext rfl
        show (if edges (⟨r.val, hrlt⟩ : Fin m).castSucc = e₀ then js (⟨r.val, hrlt⟩ : Fin m).castSucc - 1 else js (⟨r.val, hrlt⟩ : Fin m).castSucc) = i.val
        rw [hcast, hre]; simp only [ite_true]; rw [hrj]; rfl
      · have hi : i.val < Function.update len' e₀ (len' e₀ + 1) e := by
          rw [Function.update_of_ne he]; exact i.isLt
        rcases hsurj e ⟨i.val, hi⟩ with ⟨r, hre, hrj⟩
        have hrne : r ≠ last := fun h ↦ he (by rw [← hre, h])
        have hrlt : r.val < m := by have := r.isLt; have : r.val ≠ m := fun h ↦ hrne (Fin.ext h); omega
        refine ⟨⟨r.val, hrlt⟩, hre, ?_⟩
        have hcast : (⟨r.val, hrlt⟩ : Fin m).castSucc = r := Fin.ext rfl
        show (if edges (⟨r.val, hrlt⟩ : Fin m).castSucc = e₀ then js (⟨r.val, hrlt⟩ : Fin m).castSucc - 1 else js (⟨r.val, hrlt⟩ : Fin m).castSucc) = i.val
        rw [hcast, hre]; simp only [he, ite_false]; exact hrj
    rcases ih len' edges' (fun i ↦ hPhi i.castSucc) js' hjs' hdec' hsurj' with
      ⟨eU', eW', hEmbU, hEmbW, hLast, hCur, hAdj⟩
    have hes_eq : (List.ofFn edges).reverse = e₀ :: (List.ofFn edges').reverse := by
      rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append]; rfl
    -- Rewrite goal along hes_eq!
    dsimp only
    rw [hes_eq]
    let es' := (List.ofFn edges').reverse
    let st' := buildPartialXAug H a₀ es'
    let insU := bisubInsertSide (α := U) len' e₀ 0 (Nat.zero_le _)
    let insW := bisubInsertSide (α := W) len' e₀ 0 (Nat.zero_le _)
    let eU : IterOption (e₀ :: es').length U ≃
        (U ⊕ Σ e : Edge H, Fin (Function.update len' e₀ (len' e₀ + 1) e)) :=
      (Equiv.optionCongr eU').trans insU
    let eW : IterOption (e₀ :: es').length W ≃
        (W ⊕ Σ e : Edge H, Fin (Function.update len' e₀ (len' e₀ + 1) e)) :=
      (Equiv.optionCongr eW').trans insW
    have heU_some : ∀ x, eU (some x) = insU (some (eU' x)) := fun _ ↦ rfl
    have heW_some : ∀ x, eW (some x) = insW (some (eW' x)) := fun _ ↦ rfl
    have heU_none : eU none = insU none := rfl
    have heW_none : eW none = insW none := rfl
    have hins_pt : ∀ (α : Type) (i : Fin m),
        bisubInsertSide (α := α) len' e₀ 0 (Nat.zero_le _) (some (Sum.inr ⟨edges' i, ⟨js' i, hjs' i⟩⟩)) =
        Sum.inr ⟨edges i.castSucc, ⟨js i.castSucc, hjs i.castSucc⟩⟩ := by
      intro α i
      simp only [bisubInsertSide, Equiv.coe_fn_mk, bisubInsertSig]
      congr 1; refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
      dsimp only [js', edges']
      by_cases he : edges i.castSucc = e₀
      · have hp := hjs_pos i he
        have hnot : ¬ (js i.castSucc - 1) < 0 := by omega
        simp only [he, dite_true, ite_true, hnot, ite_false]; omega
      · simp [he]
    refine ⟨eU, eW, ?_, ?_, ?_, ?_, ?_⟩
    · intro u
      simp only [eU, Equiv.trans_apply, Equiv.optionCongr_apply, embedIter, List.length_cons, Option.map_some]
      rw [hEmbU]; rfl
    · intro w
      simp only [eW, Equiv.trans_apply, Equiv.optionCongr_apply, embedIter, List.length_cons, Option.map_some]
      rw [hEmbW]; rfl
    · intro e
      by_cases he : e = e₀
      · subst he
        refine ⟨?_, ?_⟩
        · simp only [buildPartialXAug, ite_true]
          rw [heU_some, (hLast e₀).1]; rfl
        · simp only [buildPartialXAug, ite_true, Function.update_self, Nat.add_eq_zero_iff, one_ne_zero, and_false, dite_false]
          rw [heW_none]; rfl
      · refine ⟨?_, ?_⟩
        · simp only [buildPartialXAug, he, ite_false]
          rw [heU_some, (hLast e).1]; rfl
        · simp only [buildPartialXAug, he, ite_false]
          rw [heW_some, (hLast e).2]
          by_cases hl : len' e = 0
          · simp [hl, Function.update_of_ne he, insW, bisubInsertSide]
          · simp [hl, he, Function.update_of_ne he, insW, bisubInsertSide, bisubInsertSig]
    · change insU none = Sum.inr ⟨e₀, ⟨js last, hjs last⟩⟩
      simp only [insU, bisubInsertSide, Equiv.coe_fn_mk, bisubInsertSig]
      congr 1; refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
      exact hjs_last.symm
    · intro a b
      rw [addEdgesList_adj_iff]
      let ps_big : List ((U ⊕ Σ e : Edge H, Fin (Function.update len' e₀ (len' e₀ + 1) e)) ×
          (W ⊕ Σ e : Edge H, Fin (Function.update len' e₀ (len' e₀ + 1) e))) :=
        List.ofFn (fun i : Fin (m + 1) ↦
          (if hi : i.val = 0 then Sum.inl a₀
           else Sum.inr ⟨edges ⟨i.val - 1, by omega⟩, ⟨js ⟨i.val - 1, by omega⟩, hjs ⟨i.val - 1, by omega⟩⟩⟩,
           Sum.inr ⟨edges i, ⟨js i, hjs i⟩⟩))
      let ps_small : List ((U ⊕ Σ e : Edge H, Fin (len' e)) × (W ⊕ Σ e : Edge H, Fin (len' e))) := List.ofFn (fun i : Fin m ↦
        (if hi : i.val = 0 then Sum.inl a₀
         else Sum.inr ⟨edges' ⟨i.val - 1, by omega⟩, ⟨js' ⟨i.val - 1, by omega⟩, hjs' ⟨i.val - 1, by omega⟩⟩⟩,
         Sum.inr ⟨edges' i, ⟨js' i, hjs' i⟩⟩))
      have hmem_iff : (eU a, eW b) ∈ ps_big ↔
          (a = some st'.cur ∧ b = none) ∨
          (∃ a' b', a = some a' ∧ b = some b' ∧ (eU' a', eW' b') ∈ ps_small) := by
        rw [List.mem_ofFn]
        constructor
        · rintro ⟨i, hi⟩
          by_cases hlast : i = last
          · subst hlast; left
            have h1 := congrArg Prod.fst hi
            have h2 := congrArg Prod.snd hi
            dsimp only at h1 h2
            have hb_eq : eW b = eW none := by
              rw [← h2]
              simp only [eW, insW, bisubInsertSide, bisubInsertSig, Equiv.trans_apply,
                Equiv.optionCongr_apply, Option.map_none, Equiv.coe_fn_mk]
              congr 1; refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
              exact hjs_last
            have ha_eq : eU a = eU (some st'.cur) := by
              rw [← h1]
              rw [heU_some, hCur]
              by_cases hm0 : m = 0
              · subst hm0; simp [last, insU, bisubInsertSide]
              · simp only [last, hm0, dite_false]
                exact (hins_pt U ⟨m - 1, by omega⟩).symm
            exact ⟨eU.injective ha_eq, eW.injective hb_eq⟩
          · right
            have hilt : i.val < m := by
              have := i.isLt; have : i.val ≠ m := fun h ↦ hlast (Fin.ext h); omega
            let j : Fin m := ⟨i.val, hilt⟩
            have hj_eq : j.castSucc = i := Fin.ext rfl
            have h1 := congrArg Prod.fst hi
            have h2 := congrArg Prod.snd hi
            dsimp only at h1 h2
            let u_j : U ⊕ Σ e : Edge H, Fin (len' e) :=
              if hj0 : j.val = 0 then Sum.inl a₀
              else Sum.inr ⟨edges' ⟨j.val - 1, by omega⟩, ⟨js' ⟨j.val - 1, by omega⟩, hjs' ⟨j.val - 1, by omega⟩⟩⟩
            let w_j : W ⊕ Σ e : Edge H, Fin (len' e) := Sum.inr ⟨edges' j, ⟨js' j, hjs' j⟩⟩
            have ha_img : eU a = insU (some u_j) := by
              rw [← h1]
              by_cases hi0 : i.val = 0
              · simp [u_j, j, hi0, insU, bisubInsertSide]
              · simp only [u_j, j, hi0, dite_false]
                exact (hins_pt U ⟨i.val - 1, by omega⟩).symm
            have hb_img : eW b = insW (some w_j) := by
              rw [← h2]; dsimp only [w_j]; rw [← hj_eq]; exact (hins_pt W j).symm
            refine ⟨eU'.symm u_j, eW'.symm w_j, ?_, ?_, ?_⟩
            · apply eU.injective; rw [ha_img]; simp [eU, insU]
            · apply eW.injective; rw [hb_img]; simp [eW, insW]
            · simp only [Equiv.apply_symm_apply]
              rw [List.mem_ofFn]; exact ⟨j, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨a', b', rfl, rfl, hmem⟩)
          · refine ⟨last, Prod.ext ?_ ?_⟩
            · rw [heU_some, hCur]
              by_cases hm0 : m = 0
              · subst hm0; simp [last, insU, bisubInsertSide]
              · simp only [last, hm0, dite_false]
                exact (hins_pt U ⟨m - 1, by omega⟩).symm
            · rw [heW_none]
              simp only [insW, bisubInsertSide, bisubInsertSig, Equiv.coe_fn_mk]
              congr 1; refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
              exact hjs_last
          · rw [List.mem_ofFn] at hmem
            rcases hmem with ⟨j, hj⟩
            have hj1 := congrArg Prod.fst hj
            have hj2 := congrArg Prod.snd hj
            dsimp only at hj1 hj2
            refine ⟨j.castSucc, Prod.ext ?_ ?_⟩
            · rw [heU_some, ← hj1]
              by_cases hj0 : j.val = 0
              · simp [hj0, insU, bisubInsertSide]
              · simp only [hj0, dite_false, Fin.val_castSucc]
                exact (hins_pt U ⟨j.val - 1, by omega⟩).symm
            · rw [heW_some, ← hj2]
              exact (hins_pt W j).symm
      have hbisub := bisubInsertSide_zero_adj H len' e₀ (Option.map eU' a) (Option.map eW' b)
      have hbisub' : (BisubGraph H (Function.update len' e₀ (len' e₀ + 1))).adj (eU a) (eW b) ↔
          (edgeBisubdivide (BisubGraph H len') (Sum.inl e₀.1.1)
            (if h : len' e₀ = 0 then Sum.inl e₀.1.2 else Sum.inr ⟨e₀, ⟨0, Nat.pos_of_ne_zero h⟩⟩)).adj
            (Option.map eU' a) (Option.map eW' b) := hbisub
      change (BisubGraph H _).adj (eU a) (eW b) ∨ (eU a, eW b) ∈ ps_big ↔
        (addEdge (edgeBisubdivide st'.graph (st'.lastEdge e₀).1 (st'.lastEdge e₀).2) (some st'.cur) none).adj a b
      rw [hbisub', hmem_iff]
      have hnot_last : (eU' (st'.lastEdge e₀).1, eW' (st'.lastEdge e₀).2) ∉ ps_small := by
        rw [List.mem_ofFn]
        rintro ⟨j, hj⟩
        have h1 := congrArg Prod.fst hj
        dsimp only at h1
        rw [(hLast e₀).1] at h1
        by_cases hj0 : j.val = 0
        · simp only [hj0, dite_true, Sum.inl.injEq] at h1
          exact (hPhi last).1 (h1 ▸ ha₀)
        · simp only [hj0, dite_false] at h1; cases h1
      cases a with
      | none =>
        cases b with
        | none => simp [edgeBisubdivide, addEdge]
        | some b' =>
          simp only [Option.map_none, Option.map_some, edgeBisubdivide, addEdge,
            reduceCtorEq, false_and, exists_false, or_false]
          rw [← (hLast e₀).2]
          constructor
          · intro h; exact eW'.injective h
          · intro h; rw [h]
      | some a' =>
        cases b with
        | none =>
          simp only [Option.map_some, Option.map_none, edgeBisubdivide, addEdge,
            and_true, and_false, reduceCtorEq, false_and, exists_false, or_false]
          rw [← (hLast e₀).1]
          constructor
          · rintro (h | h)
            · exact Or.inl (eU'.injective h)
            · cases h; exact Or.inr rfl
          · rintro (rfl | h)
            · exact Or.inl rfl
            · cases h; exact Or.inr rfl
        | some b' =>
          simp only [Option.map_some, edgeBisubdivide, addEdge, reduceCtorEq, and_false, false_or, or_false]
          rw [← hAdj a' b', addEdgesList_adj_iff]
          constructor
          · rintro (⟨h1, hne⟩ | ⟨a'', b'', ha'', hb'', h2⟩)
            · refine ⟨Or.inl h1, ?_⟩
              rintro ⟨rfl, rfl⟩; exact hne ⟨(hLast e₀).1, (hLast e₀).2⟩
            · cases ha''; cases hb''
              refine ⟨Or.inr h2, ?_⟩
              rintro ⟨rfl, rfl⟩; exact hnot_last h2
          · rintro ⟨h1 | h2, hne⟩
            · left; refine ⟨h1, ?_⟩
              rintro ⟨hu, hw⟩
              exact hne ⟨eU'.injective (hu.trans (hLast e₀).1.symm), eW'.injective (hw.trans (hLast e₀).2.symm)⟩
            · right; exact ⟨a', b', rfl, rfl, h2⟩

private lemma sigma_fin_ext {ι : Type*} {f : ι → ℕ} {e₁ e₂ : ι}
    {i₁ : Fin (f e₁)} {i₂ : Fin (f e₂)} (he : e₁ = e₂) (hi : i₁.val = i₂.val) :
    (⟨e₁, i₁⟩ : Σ e : ι, Fin (f e)) = ⟨e₂, i₂⟩ := by
  subst he
  exact Sigma.ext rfl (heq_of_eq (Fin.ext hi))

/-- Helper: shrinking a ChainConfig when some W-vertex (e₀, k) is not hit by C.edgeList. -/
private lemma chainConfig_shrinkW {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {H : BipGraph U W} {X : Finset U} {len : Edge H → ℕ}
    (C : ChainConfig H X len) (e₀ : Edge H) (k : ℕ) (hk : k < len e₀)
    (hnotW : ∀ p ∈ C.edgeList, p.2 ≠ Sum.inr ⟨e₀, ⟨k, hk⟩⟩) :
    ∃ (C' : ChainConfig H X (Function.update len e₀ (len e₀ - 1))),
      C'.edgeList = C.edgeList.map (fun p ↦
        (collapseU H len e₀ k hk p.1,
         if hy : p.2 = Sum.inr ⟨e₀, ⟨k, hk⟩⟩ then Sum.inl e₀.1.2
         else bisubDelSide len e₀ k hk ⟨p.2, hy⟩)) := by
  let len' := Function.update len e₀ (len e₀ - 1)
  have hjs_ne : ∀ i : Fin C.k, C.edges i = e₀ → C.js i ≠ k := by
    intro i hi hjk
    have hmem : (if hi0 : i.val = 0 then C.x0
      else Sum.inr ⟨C.edges ⟨i.val - 1, by omega⟩, ⟨C.j's ⟨i.val - 1, by omega⟩, (C.hj's ⟨i.val - 1, by omega⟩).2⟩⟩,
      Sum.inr ⟨C.edges i, ⟨C.js i, C.hjs i⟩⟩) ∈ C.edgeList := by
      rw [ChainConfig.edgeList, List.mem_ofFn]
      refine ⟨⟨i.val, by omega⟩, Prod.ext rfl ?_⟩
      simp [i.isLt]
    have hne := hnotW _ hmem
    dsimp only at hne
    exact hne (congrArg Sum.inr (sigma_fin_ext hi hjk))
  have hylast_ne : C.y_last ≠ Sum.inr ⟨e₀, ⟨k, hk⟩⟩ := by
    have hmem : (if hi0 : C.k = 0 then C.x0
      else Sum.inr ⟨C.edges ⟨C.k - 1, by omega⟩, ⟨C.j's ⟨C.k - 1, by omega⟩, (C.hj's ⟨C.k - 1, by omega⟩).2⟩⟩,
      C.y_last) ∈ C.edgeList := by
      rw [ChainConfig.edgeList, List.mem_ofFn]
      refine ⟨⟨C.k, Nat.lt_succ_self C.k⟩, Prod.ext rfl ?_⟩
      simp
    exact hnotW _ hmem
  have hx0' : collapseU H len e₀ k hk C.x0 ∈ bisubX1 H len' X := by
    have hx := C.hx0
    simp only [bisubX1, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases hx0_eq : C.x0 with u | ⟨e, j⟩
    · rw [hx0_eq] at hx
      simp [collapseU, bisubDelSide, hx]
    · rw [hx0_eq] at hx
      dsimp only [collapseU]
      split_ifs with h1 hk0
      · have he : e = e₀ := congrArg Sigma.fst (Sum.inr.inj h1)
        subst he; exact hx
      · have he : e = e₀ := congrArg Sigma.fst (Sum.inr.inj h1)
        subst he; exact hx
      · simp only [bisubDelSide, Equiv.coe_fn_mk, bisubDelSig]
        by_cases he : e = e₀
        · subst he; simp [hx]
        · simp [he, hx]
  let y_last' : W ⊕ Σ e : Edge H, Fin (len' e) :=
    bisubDelSide len e₀ k hk ⟨C.y_last, hylast_ne⟩
  have hylast' : match y_last' with
      | Sum.inl v => v ∉ nbhdU H X
      | Sum.inr ⟨e, _⟩ => e.1.2 ∉ nbhdU H X := by
    have hgen : ∀ (y : W ⊕ Σ e : Edge H, Fin (len e)),
        (match y with | Sum.inl v => v ∉ nbhdU H X | Sum.inr ⟨e, _⟩ => e.1.2 ∉ nbhdU H X) →
        ∀ (hne : y ≠ Sum.inr ⟨e₀, ⟨k, hk⟩⟩),
        (match bisubDelSide len e₀ k hk ⟨y, hne⟩ with
          | Sum.inl v => v ∉ nbhdU H X | Sum.inr ⟨e, _⟩ => e.1.2 ∉ nbhdU H X) := by
      rintro (v | ⟨e, j⟩) hy hne
      · simpa [bisubDelSide] using hy
      · simp only [bisubDelSide, Equiv.coe_fn_mk, bisubDelSig]
        by_cases he : e = e₀
        · subst he; simpa using hy
        · simpa [he] using hy
    have h := hgen C.y_last C.hy_last hylast_ne
    dsimp only [y_last'] at ⊢
    generalize hy_eq : (bisubDelSide len e₀ k hk ⟨C.y_last, hylast_ne⟩) = y' at h ⊢
    cases y' <;> exact h
  let js' : Fin C.k → ℕ := fun i ↦
    if C.edges i = e₀ then (if C.js i < k then C.js i else C.js i - 1) else C.js i
  let j's' : Fin C.k → ℕ := fun i ↦
    if C.edges i = e₀ then (if C.j's i < k then C.j's i else C.j's i - 1) else C.j's i
  have hjs' : ∀ i : Fin C.k, js' i < len' (C.edges i) := by
    intro i; dsimp only [js', len']
    by_cases he : C.edges i = e₀
    · rw [he, Function.update_self]; simp only [ite_true]
      have h1 := C.hjs i; rw [he] at h1
      have hne := hjs_ne i he
      split_ifs <;> omega
    · rw [Function.update_of_ne he]; simp only [he, ite_false]; exact C.hjs i
  have hj's' : ∀ i : Fin C.k, js' i ≤ j's' i ∧ j's' i < len' (C.edges i) := by
    intro i; dsimp only [js', j's', len']
    by_cases he : C.edges i = e₀
    · rw [he, Function.update_self]; simp only [ite_true]
      have h1 := C.hj's i; rw [he] at h1
      have hne := hjs_ne i he
      split_ifs <;> omega
    · rw [Function.update_of_ne he]; simp only [he, ite_false]; exact C.hj's i
  have hdec' : ∀ i₁ i₂ : Fin C.k, i₁ < i₂ → C.edges i₁ = C.edges i₂ → j's' i₂ < js' i₁ := by
    intro i₁ i₂ hlt heq
    have hd := C.hdec i₁ i₂ hlt heq
    dsimp only [js', j's']
    by_cases he : C.edges i₁ = e₀
    · have he₂ : C.edges i₂ = e₀ := heq.symm.trans he
      have hne₁ := hjs_ne i₁ he
      have hne₂ := hjs_ne i₂ he₂
      have hle₂ := (C.hj's i₂).1
      simp only [he, he₂, ite_true]
      split_ifs <;> omega
    · have he₂ : C.edges i₂ ≠ e₀ := fun h ↦ he (heq.trans h)
      simp only [he, he₂, ite_false]; exact hd
  refine ⟨{
    k := C.k
    x0 := collapseU H len e₀ k hk C.x0
    hx0 := hx0'
    y_last := y_last'
    hy_last := hylast'
    edges := C.edges
    hPhi := C.hPhi
    js := js'
    hjs := hjs'
    j's := j's'
    hj's := hj's'
    hdec := hdec'
  }, ?_⟩
  rw [ChainConfig.edgeList, ChainConfig.edgeList, List.map_ofFn]
  congr 1; funext i
  have hi_lt : i.val < C.k + 1 := i.isLt
  dsimp only [Function.comp_def]
  apply Prod.ext
  · dsimp only
    by_cases hi0 : i.val = 0
    · simp only [hi0, dite_true]
    · simp only [hi0, dite_false]
      let r : Fin C.k := ⟨i.val - 1, by omega⟩
      dsimp only [collapseU]
      by_cases he : C.edges r = e₀
      · have hne_js := hjs_ne r he
        have hle := (C.hj's r).1
        by_cases hjk : C.j's r = k
        · have hkpos : k ≠ 0 := by omega
          have hmatch : (Sum.inr ⟨C.edges r, ⟨C.j's r, (C.hj's r).2⟩⟩ : U ⊕ Σ e : Edge H, Fin (len e)) =
              Sum.inr ⟨e₀, ⟨k, hk⟩⟩ := congrArg Sum.inr (sigma_fin_ext he hjk)
          rw [dite_eq_left_of_eq_true (eq_true hmatch), dite_eq_right_of_eq_false (eq_false hkpos)]
          exact congrArg Sum.inr (sigma_fin_ext he (by
            have hj_eq : C.j's ⟨i.val - 1, by omega⟩ = k := hjk
            simp only [j's', r, he, ite_true, hj_eq, lt_irrefl, ite_false]))
        · have hnot : (Sum.inr ⟨C.edges r, ⟨C.j's r, (C.hj's r).2⟩⟩ : U ⊕ Σ e : Edge H, Fin (len e)) ≠
              Sum.inr ⟨e₀, ⟨k, hk⟩⟩ := by
            intro h
            have := congrArg (fun z : Σ e : Edge H, Fin (len e) ↦ z.2.val) (Sum.inr.inj h)
            exact hjk this
          rw [dite_eq_right_of_eq_false (eq_false hnot)]
          simp only [bisubDelSide, Equiv.coe_fn_mk, bisubDelSig]
          exact congrArg Sum.inr (sigma_fin_ext rfl (by
            have he' : C.edges ⟨i.val - 1, by omega⟩ = e₀ := he; simp only [j's', he', ite_true, dite_true]))
      · have hnot : (Sum.inr ⟨C.edges r, ⟨C.j's r, (C.hj's r).2⟩⟩ : U ⊕ Σ e : Edge H, Fin (len e)) ≠
            Sum.inr ⟨e₀, ⟨k, hk⟩⟩ := fun h ↦ he (congrArg Sigma.fst (Sum.inr.inj h))
        rw [dite_eq_right_of_eq_false (eq_false hnot)]
        simp only [bisubDelSide, Equiv.coe_fn_mk, bisubDelSig]
        exact congrArg Sum.inr (sigma_fin_ext rfl (by
          have he' : C.edges ⟨i.val - 1, by omega⟩ ≠ e₀ := he; simp only [j's', he', ite_false, dite_false]))
  · dsimp only
    by_cases hik : i.val < C.k
    · simp only [hik, dite_true]
      let r : Fin C.k := ⟨i.val, hik⟩
      have hnot : (Sum.inr ⟨C.edges r, ⟨C.js r, C.hjs r⟩⟩ : W ⊕ Σ e : Edge H, Fin (len e)) ≠
          Sum.inr ⟨e₀, ⟨k, hk⟩⟩ := by
        intro h
        have he : C.edges r = e₀ := congrArg Sigma.fst (Sum.inr.inj h)
        have hv : C.js r = k := by
          have := congrArg (fun z : Σ e : Edge H, Fin (len e) ↦ z.2.val) (Sum.inr.inj h)
          exact this
        exact hjs_ne r he hv
      rw [dite_eq_right_of_eq_false (eq_false hnot)]
      simp only [bisubDelSide, Equiv.coe_fn_mk, bisubDelSig]
      by_cases he : C.edges r = e₀
      · exact congrArg Sum.inr (sigma_fin_ext rfl (by
          have he' : C.edges ⟨i.val, hik⟩ = e₀ := he; simp only [js', he', ite_true, dite_true]))
      · exact congrArg Sum.inr (sigma_fin_ext rfl (by
          have he' : C.edges ⟨i.val, hik⟩ ≠ e₀ := he; simp only [js', he', ite_false, dite_false]))
    · simp only [hik, dite_false]
      rw [dite_eq_right_of_eq_false (eq_false hylast_ne)]

/-- Helper: shrinking a ChainConfig when y_last = Sum.inr ⟨e_last, 0⟩ with len e_last = 1. -/
private lemma chainConfig_shrinkU_ylast {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {H : BipGraph U W} {X : Finset U} {len : Edge H → ℕ}
    (C : ChainConfig H X len) (e₀ : Edge H) (hlen1 : len e₀ = 1)
    (hylast_eq : C.y_last = Sum.inr ⟨e₀, ⟨0, by omega⟩⟩) :
    (∀ p ∈ C.edgeList, p.1 ≠ Sum.inr ⟨e₀, ⟨0, by omega⟩⟩) ∧
    ∃ (C' : ChainConfig H X (Function.update len e₀ (len e₀ - 1))),
      C'.edgeList = C.edgeList.map (fun p ↦
        (if hx : p.1 = Sum.inr ⟨e₀, ⟨0, by omega⟩⟩ then Sum.inl e₀.1.1
         else bisubDelSide len e₀ 0 (by omega) ⟨p.1, hx⟩,
         if hy : p.2 = Sum.inr ⟨e₀, ⟨0, by omega⟩⟩ then Sum.inl e₀.1.2
         else bisubDelSide len e₀ 0 (by omega) ⟨p.2, hy⟩)) := by
  have he0_notN : e₀.1.2 ∉ nbhdU H X := by
    have hy := C.hy_last; rw [hylast_eq] at hy; exact hy
  have he0_notX : e₀.1.1 ∉ X := by
    intro hmem
    apply he0_notN
    simp only [nbhdU, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨e₀.1.1, hmem, e₀.2⟩
  have he0_ne_edges : ∀ i : Fin C.k, C.edges i ≠ e₀ := by
    intro i he
    exact he0_notN (he ▸ (C.hPhi i).2)
  have hx0_ne : C.x0 ≠ Sum.inr ⟨e₀, ⟨0, by omega⟩⟩ := by
    intro h
    have hx := C.hx0; rw [h] at hx
    simp only [bisubX1, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact he0_notX hx
  have hnotU : ∀ p ∈ C.edgeList, p.1 ≠ Sum.inr ⟨e₀, ⟨0, by omega⟩⟩ := by
    intro p hp
    rw [ChainConfig.edgeList, List.mem_ofFn] at hp
    rcases hp with ⟨i, rfl⟩
    dsimp only
    split_ifs with hi0
    · exact hx0_ne
    · intro h; exact he0_ne_edges ⟨i.val - 1, by omega⟩ (congrArg Sigma.fst (Sum.inr.inj h))
  refine ⟨hnotU, ?_⟩
  let len' := Function.update len e₀ (len e₀ - 1)
  have hx0' : bisubDelSide len e₀ 0 (by omega) ⟨C.x0, hx0_ne⟩ ∈ bisubX1 H len' X := by
    have hgen : ∀ (x : U ⊕ Σ e : Edge H, Fin (len e)),
        x ∈ bisubX1 H len X → ∀ (hne : x ≠ Sum.inr ⟨e₀, ⟨0, by omega⟩⟩),
        bisubDelSide len e₀ 0 (by omega) ⟨x, hne⟩ ∈ bisubX1 H len' X := by
      rintro (u | ⟨e, j⟩) hx hne
      · simp only [bisubX1, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        simpa [bisubDelSide] using hx
      · simp only [bisubX1, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        have hne_e : e ≠ e₀ := fun he ↦ he0_notX (he ▸ hx)
        simp [bisubDelSide, bisubDelSig, hne_e, hx]
    exact hgen C.x0 C.hx0 hx0_ne
  refine ⟨{
    k := C.k
    x0 := bisubDelSide len e₀ 0 (by omega) ⟨C.x0, hx0_ne⟩
    hx0 := hx0'
    y_last := Sum.inl e₀.1.2
    hy_last := he0_notN
    edges := C.edges
    hPhi := C.hPhi
    js := C.js
    hjs := fun i ↦ by rw [Function.update_of_ne (he0_ne_edges i)]; exact C.hjs i
    j's := C.j's
    hj's := fun i ↦ by rw [Function.update_of_ne (he0_ne_edges i)]; exact C.hj's i
    hdec := C.hdec
  }, ?_⟩
  rw [ChainConfig.edgeList, ChainConfig.edgeList, List.map_ofFn]
  congr 1; funext i
  have hi_lt : i.val < C.k + 1 := i.isLt
  dsimp only [Function.comp_def]
  apply Prod.ext
  · dsimp only
    by_cases hi0 : i.val = 0
    · simp only [hi0, dite_true]
      rw [dite_eq_right_of_eq_false (eq_false hx0_ne)]
    · simp only [hi0, dite_false]
      let r : Fin C.k := ⟨i.val - 1, by omega⟩
      have hne := he0_ne_edges r
      have hnot : (Sum.inr ⟨C.edges r, ⟨C.j's r, (C.hj's r).2⟩⟩ : U ⊕ Σ e : Edge H, Fin (len e)) ≠
          Sum.inr ⟨e₀, ⟨0, by omega⟩⟩ := fun h ↦ hne (congrArg Sigma.fst (Sum.inr.inj h))
      rw [dite_eq_right_of_eq_false (eq_false hnot)]
      simp only [bisubDelSide, Equiv.coe_fn_mk, bisubDelSig]
      exact congrArg Sum.inr (sigma_fin_ext rfl (by rw [dite_eq_right_of_eq_false (eq_false hne)]))
  · dsimp only
    by_cases hik : i.val < C.k
    · simp only [hik, dite_true]
      let r : Fin C.k := ⟨i.val, hik⟩
      have hne := he0_ne_edges r
      have hnot : (Sum.inr ⟨C.edges r, ⟨C.js r, C.hjs r⟩⟩ : W ⊕ Σ e : Edge H, Fin (len e)) ≠
          Sum.inr ⟨e₀, ⟨0, by omega⟩⟩ := fun h ↦ hne (congrArg Sigma.fst (Sum.inr.inj h))
      rw [dite_eq_right_of_eq_false (eq_false hnot)]
      simp only [bisubDelSide, Equiv.coe_fn_mk, bisubDelSig]
      exact congrArg Sum.inr (sigma_fin_ext rfl (by rw [dite_eq_right_of_eq_false (eq_false hne)]))
    · simp only [hik, dite_false]
      rw [dite_eq_left_of_eq_true (eq_true hylast_eq)]

/-- Any ChainConfig reduces via matching-minor operations to an xAugGraph H a₀ es v! -/
theorem chainConfig_to_xAug {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (X : Finset U) :
    ∀ (N : ℕ) (len : Edge H → ℕ), (∑ e : Edge H, len e) = N →
      ∀ (C : ChainConfig H X len),
      ∃ (a₀ : U) (es : List (Edge H)) (v : W),
        a₀ ∈ X ∧ (∀ e ∈ es, PhiEdge H X e) ∧ v ∉ nbhdU H X ∧
        HasMatchingMinor (xAugGraph H a₀ es v) (addEdgesList (BisubGraph H len) C.edgeList) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro len hsum C
    by_cases hex : ∃ (e₀ : Edge H) (k : ℕ) (hk : k < len e₀),
        ∀ p ∈ C.edgeList, p.2 ≠ Sum.inr ⟨e₀, ⟨k, hk⟩⟩
    · rcases hex with ⟨e₀, k, hk, hnotW⟩
      rcases chainConfig_shrinkW C e₀ k hk hnotW with ⟨C', hlist⟩
      have hlt : (∑ e : Edge H, Function.update len e₀ (len e₀ - 1) e) < N := by
        rw [← hsum]
        have hsum_upd : ∑ e : Edge H, Function.update len e₀ (len e₀ - 1) e + len e₀ =
            (∑ e : Edge H, len e) + (len e₀ - 1) := by
          have h1 := Finset.add_sum_erase Finset.univ (Function.update len e₀ (len e₀ - 1)) (Finset.mem_univ e₀)
          have h2 := Finset.add_sum_erase Finset.univ len (Finset.mem_univ e₀)
          have heq : ∑ e ∈ Finset.univ.erase e₀, Function.update len e₀ (len e₀ - 1) e =
              ∑ e ∈ Finset.univ.erase e₀, len e :=
            Finset.sum_congr rfl (fun e he ↦ Function.update_of_ne (Finset.ne_of_mem_erase he) _ _)
          rw [Function.update_self, heq] at h1
          omega
        omega
      rcases ih _ hlt _ rfl C' with ⟨a₀, es, v, ha₀, hPhi, hv, hm⟩
      refine ⟨a₀, es, v, ha₀, hPhi, hv, HasMatchingMinor.trans hm ?_⟩
      rw [hlist]
      exact hasMatchingMinor_shrinkW H len C.edgeList e₀ k hk hnotW
    · push Not at hex
      rcases hylast_eq : C.y_last with v | ⟨e_last, j_last⟩
      · have hv : v ∉ nbhdU H X := by
          have hy := C.hy_last; rw [hylast_eq] at hy; exact hy
        have hsurj : ∀ (e : Edge H) (i : Fin (len e)), ∃ r : Fin C.k, C.edges r = e ∧ C.js r = i.val := by
          intro e i
          rcases hex e i.val i.isLt with ⟨p, hp, hp2⟩
          rw [ChainConfig.edgeList, List.mem_ofFn] at hp
          rcases hp with ⟨idx, rfl⟩
          dsimp only at hp2
          split_ifs at hp2 with hlt
          · refine ⟨⟨idx.val, hlt⟩, ?_, ?_⟩
            · exact congrArg Sigma.fst (Sum.inr.inj hp2)
            · have := congrArg (fun z : Σ e : Edge H, Fin (len e) ↦ z.2.val) (Sum.inr.inj hp2)
              exact this
          · rw [hylast_eq] at hp2; cases hp2
        have hx0_inl : ∃ a₀ : U, C.x0 = Sum.inl a₀ ∧ a₀ ∈ X := by
          have hx := C.hx0
          simp only [bisubX1, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          rcases hx0_eq : C.x0 with a₀ | ⟨e, j⟩
          · rw [hx0_eq] at hx; exact ⟨a₀, rfl, hx⟩
          · rw [hx0_eq] at hx
            rcases hsurj e j with ⟨r, hre, _⟩
            exact absurd hx (hre ▸ (C.hPhi r).1)
        rcases hx0_inl with ⟨a₀, hx0_eq, ha₀⟩
        have hjs_eq : ∀ i : Fin C.k, C.j's i = C.js i := by
          intro i
          have hle := (C.hj's i).1
          by_contra hne
          have hlt : C.js i < C.j's i := lt_of_le_of_ne hle (Ne.symm hne)
          rcases hsurj (C.edges i) ⟨C.j's i, (C.hj's i).2⟩ with ⟨r, hre, hrj⟩
          dsimp only at hrj
          rcases lt_trichotomy r i with hri | rfl | hir
          · have hd := C.hdec r i hri hre
            omega
          · omega
          · have hd := C.hdec i r hir hre.symm
            have hle_r := (C.hj's r).1
            omega
        have hdec_js : ∀ i₁ i₂ : Fin C.k, i₁ < i₂ → C.edges i₁ = C.edges i₂ → C.js i₂ < C.js i₁ := by
          intro i₁ i₂ hlt heq
          rw [← hjs_eq i₂]; exact C.hdec i₁ i₂ hlt heq
        let es : List (Edge H) := (List.ofFn C.edges).reverse
        have hPhi_es : ∀ e ∈ es, PhiEdge H X e := by
          intro e he
          rw [List.mem_reverse, List.mem_ofFn] at he
          rcases he with ⟨i, rfl⟩; exact C.hPhi i
        rcases minimal_chainConfig_iso_xAug H X a₀ ha₀ C.k len C.edges C.hPhi C.js C.hjs hdec_js hsurj with
          ⟨eU, eW, _, hEmbW, _, hCur, hAdj⟩
        refine ⟨a₀, es, v, ha₀, hPhi_es, hv, HasMatchingMinor.iso {
          eU := eU
          eW := eW
          map_adj := fun a b ↦ ?_
        }⟩
        dsimp only [xAugGraph]
        change (addEdgesList (BisubGraph H len) C.edgeList).adj (eU a) (eW b) ↔
            (buildPartialXAug H a₀ es).graph.adj a b ∨
            (a = (buildPartialXAug H a₀ es).cur ∧ b = embedIter es.length v)
        rw [← hAdj a b, addEdgesList_adj_iff, addEdgesList_adj_iff]
        have hlist_split : ∀ p, p ∈ C.edgeList ↔
            p ∈ List.ofFn (fun i : Fin C.k ↦
              (if hi : i.val = 0 then Sum.inl a₀
               else Sum.inr ⟨C.edges ⟨i.val - 1, by omega⟩, ⟨C.js ⟨i.val - 1, by omega⟩, C.hjs ⟨i.val - 1, by omega⟩⟩⟩,
               Sum.inr ⟨C.edges i, ⟨C.js i, C.hjs i⟩⟩)) ∨
            p = (if hk : C.k = 0 then Sum.inl a₀
                 else Sum.inr ⟨C.edges ⟨C.k - 1, by omega⟩, ⟨C.js ⟨C.k - 1, by omega⟩, C.hjs ⟨C.k - 1, by omega⟩⟩⟩,
                 Sum.inl v) := by
          intro p
          rw [ChainConfig.edgeList, List.mem_ofFn, List.mem_ofFn]
          constructor
          · rintro ⟨idx, rfl⟩
            by_cases hlt : idx.val < C.k
            · left; refine ⟨⟨idx.val, hlt⟩, Prod.ext ?_ ?_⟩
              · dsimp only; by_cases hi0 : idx.val = 0
                · simp only [hi0, dite_true]; exact hx0_eq.symm
                · simp only [hi0, dite_false]
                  exact congrArg Sum.inr (sigma_fin_ext rfl (hjs_eq ⟨idx.val - 1, by omega⟩).symm)
              · simp [hlt]
            · have hidx : idx.val = C.k := by have := idx.isLt; omega
              right; apply Prod.ext
              · dsimp only
                by_cases hk0 : C.k = 0
                · simp only [hidx, hk0, dite_true]; exact hx0_eq
                · have hne0 : idx.val ≠ 0 := by omega
                  simp only [hne0, hk0, dite_false]
                  have hck : 0 < C.k := Nat.pos_of_ne_zero hk0
                  have hfeq : (⟨idx.val - 1, by omega⟩ : Fin C.k) = ⟨C.k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                  exact congrArg Sum.inr (sigma_fin_ext (congrArg C.edges hfeq) (by
                    show C.j's ⟨idx.val - 1, by omega⟩ = C.js ⟨C.k - 1, by omega⟩
                    rw [hfeq]; exact hjs_eq ⟨C.k - 1, by omega⟩))
              · simp [hlt, hylast_eq]
          · rintro (⟨i, rfl⟩ | rfl)
            · refine ⟨⟨i.val, by omega⟩, Prod.ext ?_ ?_⟩
              · dsimp only; by_cases hi0 : i.val = 0
                · simp only [hi0, dite_true]; exact hx0_eq
                · simp only [hi0, dite_false]
                  exact congrArg Sum.inr (sigma_fin_ext rfl (hjs_eq ⟨i.val - 1, by omega⟩))
              · simp [i.isLt]
            · refine ⟨⟨C.k, Nat.lt_succ_self C.k⟩, Prod.ext ?_ ?_⟩
              · dsimp only; by_cases hk0 : C.k = 0
                · simp only [hk0, dite_true]; exact hx0_eq
                · simp only [hk0, dite_false]
                  exact congrArg Sum.inr (sigma_fin_ext rfl (hjs_eq ⟨C.k - 1, by omega⟩))
              · simp [hylast_eq]
        rw [hlist_split, ← hCur, ← hEmbW v]
        constructor
        · rintro (h1 | (h2 | h3))
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr h2)
          · exact Or.inr ⟨eU.injective (congrArg Prod.fst h3), eW.injective (congrArg Prod.snd h3)⟩
        · rintro ((h1 | h2) | ⟨rfl, rfl⟩)
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr rfl)
      · have he_notN : e_last.1.2 ∉ nbhdU H X := by
          have hy := C.hy_last; rw [hylast_eq] at hy; exact hy
        have hlen1 : len e_last = 1 := by
          have hpos : 0 < len e_last := lt_of_le_of_lt (Nat.zero_le _) j_last.isLt
          by_contra hne1
          have h2 : 2 ≤ len e_last := by omega
          let k_other : ℕ := if j_last.val = 0 then 1 else 0
          have hk_lt : k_other < len e_last := by dsimp [k_other]; split_ifs <;> omega
          have hk_ne : k_other ≠ j_last.val := by dsimp [k_other]; split_ifs <;> omega
          rcases hex e_last k_other hk_lt with ⟨p, hp, hp2⟩
          rw [ChainConfig.edgeList, List.mem_ofFn] at hp
          rcases hp with ⟨idx, rfl⟩
          dsimp only at hp2
          split_ifs at hp2 with hlt
          · have heq : C.edges ⟨idx.val, hlt⟩ = e_last := congrArg Sigma.fst (Sum.inr.inj hp2)
            exact he_notN (heq ▸ (C.hPhi ⟨idx.val, hlt⟩).2)
          · rw [hylast_eq] at hp2
            have hv := congrArg (fun z : Σ e : Edge H, Fin (len e) ↦ z.2.val) (Sum.inr.inj hp2)
            exact hk_ne hv.symm
        have hj0 : j_last = ⟨0, by omega⟩ := Fin.ext (by have := j_last.isLt; omega)
        rw [hj0] at hylast_eq
        rcases chainConfig_shrinkU_ylast C e_last hlen1 hylast_eq with ⟨hnotU, C', hlist⟩
        have hlt : (∑ e : Edge H, Function.update len e_last (len e_last - 1) e) < N := by
          rw [← hsum]
          have hsum_upd : ∑ e : Edge H, Function.update len e_last (len e_last - 1) e + len e_last =
              (∑ e : Edge H, len e) + (len e_last - 1) := by
            have h1 := Finset.add_sum_erase Finset.univ (Function.update len e_last (len e_last - 1)) (Finset.mem_univ e_last)
            have h2 := Finset.add_sum_erase Finset.univ len (Finset.mem_univ e_last)
            have heq : ∑ e ∈ Finset.univ.erase e_last, Function.update len e_last (len e_last - 1) e =
                ∑ e ∈ Finset.univ.erase e_last, len e :=
              Finset.sum_congr rfl (fun e he ↦ Function.update_of_ne (Finset.ne_of_mem_erase he) _ _)
            rw [Function.update_self, heq] at h1
            omega
          omega
        rcases ih _ hlt _ rfl C' with ⟨a₀, es, v, ha₀, hPhi, hv, hm⟩
        refine ⟨a₀, es, v, ha₀, hPhi, hv, HasMatchingMinor.trans hm ?_⟩
        rw [hlist]
        exact hasMatchingMinor_shrinkU_one H len C.edgeList e_last hlen1 hnotU

/-- **RST (4.3) — X-Augmentation Matching Minor Theorem:**
If G is a brace (|U₂| ≥ 3) containing a conformal bisubdivision of H, and X ⊆ U₁ is nonempty
with |N_H(X)| ≤ |X| + 1 and N_H(X) ≠ W₁, then some X-augmentation xAugGraph H a₀ es v
(with a₀ ∈ X, all edges in es in PhiEdge H X, v ∉ N_H(X)) is a matching minor of G. -/
theorem exists_xAug_matchingMinor_of_brace
    {U₁ W₁ U₂ W₂ : Type}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H : BipGraph U₁ W₁} {G : BipGraph U₂ W₂}
    (hbr : G.IsBrace) (h3 : 3 ≤ Fintype.card U₂)
    (hcb : HasConformalBisubdivision H G)
    (X : Finset U₁) (hXne : X.Nonempty)
    (hXcard : (nbhdU H X).card ≤ X.card + 1)
    (hXfull : nbhdU H X ≠ Finset.univ) :
    ∃ (a₀ : U₁) (es : List (Edge H)) (v : W₁),
      a₀ ∈ X ∧ (∀ e ∈ es, PhiEdge H X e) ∧ v ∉ nbhdU H X ∧
      HasMatchingMinor (xAugGraph H a₀ es v) G := by
  rcases hcb with ⟨UK, WK, _, _, _, _, K, hb, ⟨csK⟩⟩
  rcases exists_bisubGraph_iso_of_isBisubdivision hb with ⟨len, ⟨eBK⟩⟩
  let cs : ConformalSubgraph (BisubGraph H len) G :=
    conformalSubgraph_trans (conformalSubgraph_of_iso (bipGraphIso_symm eBK)) csK
  rcases exists_fullChain_of_brace hbr h3 cs X hXne hXcard hXfull with
    ⟨C, x_last, y_last, Q, hdisjQ, hxlast, hylast⟩
  let x0 : U₁ ⊕ Σ e : Edge H, Fin (len e) :=
    if h : 0 < C.k then C.xs ⟨0, h⟩ else x_last
  have hx0 : x0 ∈ bisubX1 H len X := by
    dsimp only [x0]; split_ifs with h
    · exact C.hx0 h
    · rw [dite_eq_right_of_eq_false (eq_false h)] at hxlast; exact hxlast
  let cfg : ChainConfig H X len :=
    { k := C.k
      x0 := x0
      hx0 := hx0
      y_last := y_last
      hy_last := by revert Q hylast; rcases y_last with v | ⟨e, j⟩ <;> intro Q _ hylast <;> exact hylast
      edges := C.edges
      hPhi := C.hPhi
      js := C.js
      hjs := C.hjs
      j's := C.j's
      hj's := C.hj's
      hdec := C.hdec }
  have hm_list : HasMatchingMinor (addEdgesList (BisubGraph H len) cfg.edgeList) G := by
    let xs : Fin (C.k + 1) → U₁ ⊕ Σ e : Edge H, Fin (len e) := fun i ↦
      if hi : i.val = 0 then cfg.x0
      else Sum.inr ⟨C.edges ⟨i.val - 1, by omega⟩, ⟨C.j's ⟨i.val - 1, by omega⟩, (C.hj's ⟨i.val - 1, by omega⟩).2⟩⟩
    let ys : Fin (C.k + 1) → W₁ ⊕ Σ e : Edge H, Fin (len e) := fun i ↦
      if hi : i.val < C.k then Sum.inr ⟨C.edges ⟨i.val, hi⟩, ⟨C.js ⟨i.val, hi⟩, C.hjs ⟨i.val, hi⟩⟩⟩
      else y_last
    let hPs : ∀ i : Fin (C.k + 1), AltPath cs (xs i) (ys i) := fun i ↦ by
      by_cases hlt : i.val < C.k
      · have hpos : 0 < C.k := by omega
        have hxs : C.xs ⟨i.val, hlt⟩ = xs i := by
          dsimp only [xs, cfg, x0]
          by_cases hi0 : i.val = 0
          · simp only [hi0, dite_true, hpos]
          · simp only [hi0, dite_false]
            have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi0
            have hidx : (⟨i.val, hlt⟩ : Fin C.k) = ⟨(i.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hidx]
            exact C.hx_succ (i.val - 1) (by omega)
        have hys : C.ys ⟨i.val, hlt⟩ = ys i := by
          dsimp only [ys]; rw [dite_eq_left_of_eq_true (eq_true hlt)]; exact C.hy ⟨i.val, hlt⟩
        exact hxs ▸ hys ▸ C.Ps ⟨i.val, hlt⟩
      · have hi_eq : i.val = C.k := by have := i.isLt; omega
        have hxs : x_last = xs i := by
          dsimp only [xs, cfg, x0]
          by_cases hk0 : C.k = 0
          · simp [hi_eq, hk0]
          · have hpos : 0 < C.k := Nat.pos_of_ne_zero hk0
            rw [dite_eq_right_of_eq_false (eq_false (by omega))]
            rw [dite_eq_left_of_eq_true (eq_true hpos)] at hxlast
            have hidx : (⟨i.val - 1, by omega⟩ : Fin C.k) = ⟨C.k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hidx]; exact hxlast
        have hys : y_last = ys i := by dsimp only [ys]; rw [dite_eq_right_of_eq_false (eq_false hlt)]
        exact hxs ▸ hys ▸ Q
    have hdisj_all : ∀ i₁ i₂ : Fin (C.k + 1), i₁ ≠ i₂ → ∀ a b, (hPs i₁).us a ≠ (hPs i₂).us b := by
      have hcast_us : ∀ {x₁ x₂ : U₁ ⊕ Σ e : Edge H, Fin (len e)}
          {y₁ y₂ : W₁ ⊕ Σ e : Edge H, Fin (len e)}
          (hx : x₁ = x₂) (hy : y₁ = y₂) (P : AltPath cs x₁ y₁) (a : Fin (hx ▸ hy ▸ P).len),
          ∃ a' : Fin P.len, (hx ▸ hy ▸ P).us a = P.us a' := by
        intro x₁ x₂ y₁ y₂ hx hy P a; subst hx; subst hy; exact ⟨a, rfl⟩
      have hPs_lt : ∀ (i : Fin (C.k + 1)) (h : i.val < C.k) (a : Fin (hPs i).len),
          ∃ a' : Fin (C.Ps ⟨i.val, h⟩).len, (hPs i).us a = (C.Ps ⟨i.val, h⟩).us a' := by
        intro i h a
        have hPeq : hPs i = (by
            have hxs : C.xs ⟨i.val, h⟩ = xs i := by
              dsimp only [xs, cfg, x0]
              by_cases hi0 : i.val = 0
              · simp only [hi0, dite_true, (by omega : 0 < C.k)]
              · simp only [hi0, dite_false]
                have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi0
                have hidx : (⟨i.val, h⟩ : Fin C.k) = ⟨(i.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hidx]; exact C.hx_succ (i.val - 1) (by omega)
            have hys : C.ys ⟨i.val, h⟩ = ys i := by
              dsimp only [ys]; rw [dite_eq_left_of_eq_true (eq_true h)]; exact C.hy ⟨i.val, h⟩
            exact hxs ▸ hys ▸ C.Ps ⟨i.val, h⟩) := by
          dsimp only [hPs]; rw [dite_eq_left_of_eq_true (eq_true h)]
        revert a; rw [hPeq]; intro a; exact hcast_us _ _ (C.Ps ⟨i.val, h⟩) a
      have hPs_ge : ∀ (i : Fin (C.k + 1)) (h : ¬ i.val < C.k) (a : Fin (hPs i).len),
          ∃ a' : Fin Q.len, (hPs i).us a = Q.us a' := by
        intro i h a
        have hPeq : hPs i = (by
            have hi_eq : i.val = C.k := by have := i.isLt; omega
            have hxs : x_last = xs i := by
              dsimp only [xs, cfg, x0]
              by_cases hk0 : C.k = 0
              · simp [hi_eq, hk0]
              · have hpos : 0 < C.k := Nat.pos_of_ne_zero hk0
                rw [dite_eq_right_of_eq_false (eq_false (by omega))]
                rw [dite_eq_left_of_eq_true (eq_true hpos)] at hxlast
                have hidx : (⟨i.val - 1, by omega⟩ : Fin C.k) = ⟨C.k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hidx]; exact hxlast
            have hys : y_last = ys i := by dsimp only [ys]; rw [dite_eq_right_of_eq_false (eq_false h)]
            exact hxs ▸ hys ▸ Q) := by
          dsimp only [hPs]; rw [dite_eq_right_of_eq_false (eq_false h)]
        revert a; rw [hPeq]; intro a; exact hcast_us _ _ Q a
      intro i₁ i₂ hne a b
      by_cases h1 : i₁.val < C.k <;> by_cases h2 : i₂.val < C.k
      · have hne' : (⟨i₁.val, h1⟩ : Fin C.k) ≠ ⟨i₂.val, h2⟩ := fun h ↦ hne (Fin.ext (Fin.mk.inj h))
        rcases hPs_lt i₁ h1 a with ⟨a', ha'⟩
        rcases hPs_lt i₂ h2 b with ⟨b', hb'⟩
        rw [ha', hb']; exact C.disj ⟨i₁.val, h1⟩ ⟨i₂.val, h2⟩ hne' a' b'
      · rcases hPs_lt i₁ h1 a with ⟨a', ha'⟩
        rcases hPs_ge i₂ h2 b with ⟨b', hb'⟩
        rw [ha', hb']; exact hdisjQ ⟨i₁.val, h1⟩ a' b'
      · rcases hPs_ge i₁ h1 a with ⟨a', ha'⟩
        rcases hPs_lt i₂ h2 b with ⟨b', hb'⟩
        rw [ha', hb']; exact Ne.symm (hdisjQ ⟨i₂.val, h2⟩ b' a')
      · exfalso; apply hne; apply Fin.ext; have := i₁.isLt; have := i₂.isLt; omega
    have hlist_eq : cfg.edgeList = List.ofFn (fun i : Fin (C.k + 1) ↦ (xs i, ys i)) := rfl
    rw [hlist_eq]
    exact hasMatchingMinor_addEdgesList_of_altPaths cs (C.k + 1) xs ys hPs hdisj_all
  rcases chainConfig_to_xAug H X (∑ e : Edge H, len e) len rfl cfg with
    ⟨a₀, es, v, ha₀, hPhi, hv, hm_cfg⟩
  exact ⟨a₀, es, v, ha₀, hPhi, hv, HasMatchingMinor.trans hm_cfg hm_list⟩

/-- Minimum-length version of RST (4.3). -/
theorem exists_min_xAug_matchingMinor_of_brace
    {U₁ W₁ U₂ W₂ : Type}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H : BipGraph U₁ W₁} {G : BipGraph U₂ W₂}
    (hbr : G.IsBrace) (h3 : 3 ≤ Fintype.card U₂)
    (hcb : HasConformalBisubdivision H G)
    (X : Finset U₁) (hXne : X.Nonempty)
    (hXcard : (nbhdU H X).card ≤ X.card + 1)
    (hXfull : nbhdU H X ≠ Finset.univ) :
    ∃ (a₀ : U₁) (es : List (Edge H)) (v : W₁),
      a₀ ∈ X ∧ (∀ e ∈ es, PhiEdge H X e) ∧ v ∉ nbhdU H X ∧
      HasMatchingMinor (xAugGraph H a₀ es v) G ∧
      (∀ (a₀' : U₁) (es' : List (Edge H)) (v' : W₁),
        a₀' ∈ X → (∀ e ∈ es', PhiEdge H X e) → v' ∉ nbhdU H X →
        HasMatchingMinor (xAugGraph H a₀' es' v') G → es.length ≤ es'.length) := by
  classical
  let P : ℕ → Prop := fun n ↦
    ∃ (a₀ : U₁) (es : List (Edge H)) (v : W₁),
      es.length = n ∧ a₀ ∈ X ∧ (∀ e ∈ es, PhiEdge H X e) ∧ v ∉ nbhdU H X ∧
      HasMatchingMinor (xAugGraph H a₀ es v) G
  have hex : ∃ n, P n := by
    rcases exists_xAug_matchingMinor_of_brace hbr h3 hcb X hXne hXcard hXfull with
      ⟨a₀, es, v, ha₀, hPhi, hv, hm⟩
    exact ⟨es.length, a₀, es, v, rfl, ha₀, hPhi, hv, hm⟩
  rcases Nat.find_spec hex with ⟨a₀, es, v, hlen, ha₀, hPhi, hv, hm⟩
  refine ⟨a₀, es, v, ha₀, hPhi, hv, hm, fun a₀' es' v' ha₀' hPhi' hv' hm' ↦ ?_⟩
  rw [hlen]
  exact Nat.find_min' hex ⟨a₀', es', v', rfl, ha₀', hPhi', hv', hm'⟩

/-- Deleting an added edge gives a conformal subgraph (hence matching minor). -/
lemma hasMatchingMinor_addEdge_base
    {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (u : U) (w : W) :
    HasMatchingMinor H (addEdge H u w) := by
  have : IsEmpty { x : U // x ∉ Set.range (Function.Embedding.refl U) } :=
    ⟨fun x ↦ x.prop ⟨x.val, rfl⟩⟩
  have : IsEmpty { y : W // y ∉ Set.range (Function.Embedding.refl W) } :=
    ⟨fun y ↦ y.prop ⟨y.val, rfl⟩⟩
  exact HasMatchingMinor.conformal
    { ιU := Function.Embedding.refl _, ιW := Function.Embedding.refl _,
      map_adj := fun a b h ↦ Or.inl h,
      M_rest := Equiv.equivOfIsEmpty _ _,
      M_rest_adj := fun u ↦ (IsEmpty.false u).elim }

/-- Deleting an added edge and bicontracting a bisubdivided edge recovers the base graph as a matching minor. -/
lemma hasMatchingMinor_of_addEdge_edgeBisubdivide
    {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (ue : U) (we : W) (hadj : H.adj ue we) (x : U) :
    HasMatchingMinor H (addEdge (edgeBisubdivide H ue we) (some x) none) :=
  HasMatchingMinor.trans (HasMatchingMinor.bisubdivide H ue we hadj)
    (hasMatchingMinor_addEdge_base (edgeBisubdivide H ue we) (some x) none)

lemma buildPartialXAug_lastEdge_ne {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (a₀ : U) (es : List (Edge H)) {e₁ e₂ : Edge H} (hne : e₁ ≠ e₂) :
    (buildPartialXAug H a₀ es).lastEdge e₁ ≠ (buildPartialXAug H a₀ es).lastEdge e₂ := by
  induction es with
  | nil =>
    intro h; exact hne (Subtype.ext h)
  | cons e₀ es ih =>
    dsimp only [buildPartialXAug]
    split_ifs with h1 h2
    · exact absurd (h1.trans h2.symm) hne
    · intro h; cases (congrArg Prod.snd h)
    · intro h; cases (congrArg Prod.snd h)
    · intro h
      exact ih (Prod.ext (Option.some.inj (congrArg Prod.fst h)) (Option.some.inj (congrArg Prod.snd h)))

lemma buildPartialXAug_lastEdge_adj {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (a₀ : U) (es : List (Edge H)) (e : Edge H) :
    (buildPartialXAug H a₀ es).graph.adj ((buildPartialXAug H a₀ es).lastEdge e).1
      ((buildPartialXAug H a₀ es).lastEdge e).2 := by
  induction es with
  | nil => exact e.2
  | cons e₀ es ih =>
    dsimp only [buildPartialXAug]
    by_cases he : e = e₀
    · subst he; simp [addEdge, edgeBisubdivide]
    · simp only [he, ite_false]
      left
      refine ⟨ih, fun ⟨h1, h2⟩ ↦ buildPartialXAug_lastEdge_ne H a₀ es he (Prod.ext h1 h2)⟩

/-- Any suffix of buildPartialXAug is a matching minor of xAugGraph. -/
theorem hasMatchingMinor_partialXAug_suffix
    {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (a₀ : U) (es₁ es₂ : List (Edge H)) (v : W) :
    HasMatchingMinor (buildPartialXAug H a₀ es₂).graph (xAugGraph H a₀ (es₁ ++ es₂) v) := by
  have h2 : HasMatchingMinor (buildPartialXAug H a₀ es₂).graph
      (buildPartialXAug H a₀ (es₁ ++ es₂)).graph := by
    induction es₁ with
    | nil => exact HasMatchingMinor.iso (bipGraphIso_refl _)
    | cons e₀ es₁ ih =>
      refine HasMatchingMinor.trans ih ?_
      exact hasMatchingMinor_of_addEdge_edgeBisubdivide
        (buildPartialXAug H a₀ (es₁ ++ es₂)).graph
        ((buildPartialXAug H a₀ (es₁ ++ es₂)).lastEdge e₀).1
        ((buildPartialXAug H a₀ (es₁ ++ es₂)).lastEdge e₀).2
        (buildPartialXAug_lastEdge_adj H a₀ (es₁ ++ es₂) e₀)
        (buildPartialXAug H a₀ (es₁ ++ es₂)).cur
  exact HasMatchingMinor.trans h2 (hasMatchingMinor_addEdge_base _ _ _)


/-! ## Section 6: X-augmentation state commutation and reductions R1–R4 -/

/-! ### 1. Generalized X-augmentation state and append isomorphism -/

structure XState {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (U' W' : Type) [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W'] where
  graph : BipGraph U' W'
  cur : U'
  lastEdge : Edge H → U' × W'
  target : W'

noncomputable def runXStateAux {U W U' W' : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
    {H : BipGraph U W} (st : XState H U' W') :
    (es : List (Edge H)) → XState H (IterOption es.length U') (IterOption es.length W')
  | [] => st
  | e :: es =>
    let st' := runXStateAux st es
    { graph := addEdge (edgeBisubdivide st'.graph (st'.lastEdge e).1 (st'.lastEdge e).2) (some st'.cur) none
      cur := none
      lastEdge := fun e' ↦
        if e' = e then (some (st'.lastEdge e).1, none)
        else (some (st'.lastEdge e').1, some (st'.lastEdge e').2)
      target := some st'.target }

noncomputable def runXState {U W U' W' : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
    {H : BipGraph U W} (st : XState H U' W') (es : List (Edge H)) :
    BipGraph (IterOption es.length U') (IterOption es.length W') :=
  let st' := runXStateAux st es
  addEdge st'.graph st'.cur st'.target

noncomputable def xStateOfPartial {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (a₀ : U) (es : List (Edge H)) (v : W) :
    XState H (IterOption es.length U) (IterOption es.length W) where
  graph := (buildPartialXAug H a₀ es).graph
  cur := (buildPartialXAug H a₀ es).cur
  lastEdge := (buildPartialXAug H a₀ es).lastEdge
  target := embedIter es.length v

/-- Exact isomorphism between xAugGraph H a₀ (es₁ ++ es₂) v and runXState (xStateOfPartial H a₀ es₂ v) es₁. -/
lemma runXStateAux_append_iso {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (a₀ : U) (es₁ es₂ : List (Edge H)) (v : W) :
    ∃ (eU : IterOption (es₁ ++ es₂).length U ≃ IterOption es₁.length (IterOption es₂.length U))
      (eW : IterOption (es₁ ++ es₂).length W ≃ IterOption es₁.length (IterOption es₂.length W)),
      eU (buildPartialXAug H a₀ (es₁ ++ es₂)).cur =
        (runXStateAux (xStateOfPartial H a₀ es₂ v) es₁).cur ∧
      eW (embedIter (es₁ ++ es₂).length v) =
        (runXStateAux (xStateOfPartial H a₀ es₂ v) es₁).target ∧
      (∀ e : Edge H,
        eU ((buildPartialXAug H a₀ (es₁ ++ es₂)).lastEdge e).1 =
          ((runXStateAux (xStateOfPartial H a₀ es₂ v) es₁).lastEdge e).1 ∧
        eW ((buildPartialXAug H a₀ (es₁ ++ es₂)).lastEdge e).2 =
          ((runXStateAux (xStateOfPartial H a₀ es₂ v) es₁).lastEdge e).2) ∧
      (∀ a b, (runXStateAux (xStateOfPartial H a₀ es₂ v) es₁).graph.adj (eU a) (eW b) ↔
        (buildPartialXAug H a₀ (es₁ ++ es₂)).graph.adj a b) := by
  induction es₁ with
  | nil =>
    refine ⟨Equiv.refl _, Equiv.refl _, rfl, rfl, fun _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ Iff.rfl⟩
  | cons e es₁ ih =>
    rcases ih with ⟨eU, eW, hcur, htgt, hlast, hadj⟩
    have hU_none : Equiv.optionCongr eU none = none := rfl
    have hU_some : ∀ x, Equiv.optionCongr eU (some x) = some (eU x) := fun _ ↦ rfl
    have hW_none : Equiv.optionCongr eW none = none := rfl
    have hW_some : ∀ y, Equiv.optionCongr eW (some y) = some (eW y) := fun _ ↦ rfl
    refine ⟨Equiv.optionCongr eU, Equiv.optionCongr eW, rfl, ?_, ?_, ?_⟩
    · change some (eW (embedIter (es₁ ++ es₂).length v)) = some (runXStateAux (xStateOfPartial H a₀ es₂ v) es₁).target
      rw [htgt]
    · intro e'
      simp only [List.cons_append, buildPartialXAug, runXStateAux]
      by_cases he : e' = e
      · subst he; simp only [ite_true]; exact ⟨(hU_some _).trans (congrArg some (hlast e').1), rfl⟩
      · simp only [he, ite_false]
        exact ⟨(hU_some _).trans (congrArg some (hlast e').1), (hW_some _).trans (congrArg some (hlast e').2)⟩
    · intro a b
      simp only [List.cons_append, buildPartialXAug, runXStateAux]
      cases a with
      | none =>
        cases b with
        | none => rw [hU_none, hW_none]; simp [addEdge, edgeBisubdivide]
        | some b' =>
          rw [hU_none, hW_some]
          simp only [addEdge, edgeBisubdivide, reduceCtorEq, false_and, or_false]
          rw [← (hlast e).2]; exact eW.injective.eq_iff
      | some a' =>
        cases b with
        | none =>
          rw [hU_some, hW_none]
          simp only [addEdge, edgeBisubdivide, and_true, reduceCtorEq, false_and, or_false]
          rw [← (hlast e).1, ← hcur]
          constructor
          · rintro (h | h); exact Or.inl (eU.injective h); exact Or.inr (congrArg some (eU.injective (Option.some.inj h)))
          · rintro (rfl | h); exact Or.inl rfl; cases Option.some.inj h; exact Or.inr rfl
        | some b' =>
          rw [hU_some, hW_some]
          simp only [addEdge, edgeBisubdivide, reduceCtorEq, and_false, or_false]
          rw [hadj a' b', ← (hlast e).1, ← (hlast e).2]
          simp [eU.injective.eq_iff, eW.injective.eq_iff]

theorem xAugGraph_append_iso {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (a₀ : U) (es₁ es₂ : List (Edge H)) (v : W) :
    Nonempty ((xAugGraph H a₀ (es₁ ++ es₂) v).Iso (runXState (xStateOfPartial H a₀ es₂ v) es₁)) := by
  rcases runXStateAux_append_iso H a₀ es₁ es₂ v with ⟨eU, eW, hcur, htgt, _, hadj⟩
  refine ⟨{ eU := eU, eW := eW, map_adj := fun a b ↦ ?_ }⟩
  dsimp only [xAugGraph, runXState, addEdge]
  rw [hadj a b, ← hcur, ← htgt]
  simp [eU.injective.eq_iff, eW.injective.eq_iff]

/-! ### 2. Commutation of runXState with Iso, Subgraph (delEdge), bicontractW, bicontractU -/

/-- Iso commutation for runXState. -/
theorem runXState_iso {U W U₁ W₁ U₂ W₂ : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H : BipGraph U W} (st₁ : XState H U₁ W₁) (st₂ : XState H U₂ W₂)
    (es : List (Edge H))
    (iso : st₁.graph.Iso st₂.graph)
    (hcur : iso.eU st₁.cur = st₂.cur)
    (htgt : iso.eW st₁.target = st₂.target)
    (hlast : ∀ e ∈ es, iso.eU (st₁.lastEdge e).1 = (st₂.lastEdge e).1 ∧
      iso.eW (st₁.lastEdge e).2 = (st₂.lastEdge e).2) :
    Nonempty ((runXState st₁ es).Iso (runXState st₂ es)) := by
  have haux : ∀ (es : List (Edge H)),
      (∀ e ∈ es, iso.eU (st₁.lastEdge e).1 = (st₂.lastEdge e).1 ∧
        iso.eW (st₁.lastEdge e).2 = (st₂.lastEdge e).2) →
      ∃ (eU : IterOption es.length U₁ ≃ IterOption es.length U₂)
        (eW : IterOption es.length W₁ ≃ IterOption es.length W₂),
        eU (runXStateAux st₁ es).cur = (runXStateAux st₂ es).cur ∧
        eW (runXStateAux st₁ es).target = (runXStateAux st₂ es).target ∧
        (∀ e, iso.eU (st₁.lastEdge e).1 = (st₂.lastEdge e).1 →
          iso.eW (st₁.lastEdge e).2 = (st₂.lastEdge e).2 →
          eU ((runXStateAux st₁ es).lastEdge e).1 = ((runXStateAux st₂ es).lastEdge e).1 ∧
          eW ((runXStateAux st₁ es).lastEdge e).2 = ((runXStateAux st₂ es).lastEdge e).2) ∧
        (∀ a b, (runXStateAux st₂ es).graph.adj (eU a) (eW b) ↔ (runXStateAux st₁ es).graph.adj a b) := by
    intro es'
    induction es' with
    | nil =>
      intro _
      exact ⟨iso.eU, iso.eW, hcur, htgt, fun _ h1 h2 ↦ ⟨h1, h2⟩, iso.map_adj⟩
    | cons e es' ih =>
      intro hlast'
      have hlast_tail : ∀ e' ∈ es', iso.eU (st₁.lastEdge e').1 = (st₂.lastEdge e').1 ∧
          iso.eW (st₁.lastEdge e').2 = (st₂.lastEdge e').2 :=
        fun e' he' ↦ hlast' e' (List.mem_cons_of_mem e he')
      rcases ih hlast_tail with ⟨eU, eW, hcur', htgt', hlast_all, hadj'⟩
      have he_eq := hlast_all e (hlast' e List.mem_cons_self).1 (hlast' e List.mem_cons_self).2
      have hU_none : Equiv.optionCongr eU none = none := rfl
      have hU_some : ∀ x, Equiv.optionCongr eU (some x) = some (eU x) := fun _ ↦ rfl
      have hW_none : Equiv.optionCongr eW none = none := rfl
      have hW_some : ∀ y, Equiv.optionCongr eW (some y) = some (eW y) := fun _ ↦ rfl
      refine ⟨Equiv.optionCongr eU, Equiv.optionCongr eW, rfl, congrArg some htgt', ?_, ?_⟩
      · intro e' h1 h2
        dsimp only [runXStateAux]
        by_cases h : e' = e
        · subst h; simp only [ite_true]; exact ⟨congrArg some he_eq.1, rfl⟩
        · simp only [h, ite_false]
          exact ⟨congrArg some (hlast_all e' h1 h2).1, congrArg some (hlast_all e' h1 h2).2⟩
      · intro a b
        dsimp only [runXStateAux]
        cases a with
        | none =>
          cases b with
          | none => rw [hU_none, hW_none]; simp [addEdge, edgeBisubdivide]
          | some b' =>
            rw [hU_none, hW_some]
            simp only [addEdge, edgeBisubdivide, reduceCtorEq, false_and, or_false]
            rw [← he_eq.2]; exact eW.injective.eq_iff
        | some a' =>
          cases b with
          | none =>
            rw [hU_some, hW_none]
            simp only [addEdge, edgeBisubdivide, Option.some.injEq, and_true, reduceCtorEq, false_and, or_false]
            rw [← he_eq.1, ← hcur']; simp [eU.injective.eq_iff]
          | some b' =>
            rw [hU_some, hW_some]
            simp only [addEdge, edgeBisubdivide, reduceCtorEq, and_false, or_false]
            rw [hadj' a' b', ← he_eq.1, ← he_eq.2]; simp [eU.injective.eq_iff, eW.injective.eq_iff]
  rcases haux es hlast with ⟨eU, eW, hcur', htgt', _, hadj'⟩
  refine ⟨{ eU := eU, eW := eW, map_adj := fun a b ↦ ?_ }⟩
  dsimp only [runXState, addEdge]
  rw [hadj' a b, ← hcur', ← htgt']; simp [eU.injective.eq_iff, eW.injective.eq_iff]

/-- Spanning subgraph (edge deletion) commutation for runXState. -/
theorem runXState_subgraph {U W U' W' : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
    {H : BipGraph U W} (st₁ st₂ : XState H U' W') (es : List (Edge H))
    (hsub : ∀ u w, st₁.graph.adj u w → st₂.graph.adj u w)
    (hcur : st₁.cur = st₂.cur) (htgt : st₁.target = st₂.target)
    (hlast : ∀ e ∈ es, st₁.lastEdge e = st₂.lastEdge e) :
    HasMatchingMinor (runXState st₁ es) (runXState st₂ es) := by
  have haux : ∀ (es : List (Edge H)),
      (∀ e ∈ es, st₁.lastEdge e = st₂.lastEdge e) →
      (runXStateAux st₁ es).cur = (runXStateAux st₂ es).cur ∧
      (runXStateAux st₁ es).target = (runXStateAux st₂ es).target ∧
      (∀ e, st₁.lastEdge e = st₂.lastEdge e → (runXStateAux st₁ es).lastEdge e = (runXStateAux st₂ es).lastEdge e) ∧
      (∀ a b, (runXStateAux st₁ es).graph.adj a b → (runXStateAux st₂ es).graph.adj a b) := by
    intro es'
    induction es' with
    | nil => intro _; exact ⟨hcur, htgt, fun _ h ↦ h, hsub⟩
    | cons e es' ih =>
      intro hl
      rcases ih (fun e' he' ↦ hl e' (List.mem_cons_of_mem e he')) with ⟨hc, ht, hla, hs⟩
      have he_eq := hla e (hl e List.mem_cons_self)
      refine ⟨rfl, congrArg some ht, fun e' he' ↦ ?_, fun a b hab ↦ ?_⟩
      · dsimp only [runXStateAux]; split_ifs with h
        · rw [he_eq]
        · rw [hla e' he']
      · dsimp only [runXStateAux] at hab ⊢
        rw [← he_eq, ← hc]
        cases a with
        | none => cases b <;> exact hab
        | some a' =>
          cases b with
          | none => exact hab
          | some b' =>
            rcases hab with ⟨h1, h2⟩ | h3
            · exact Or.inl ⟨hs a' b' h1, h2⟩
            · exact Or.inr h3
  rcases haux es hlast with ⟨hc, ht, _, hs⟩
  have : IsEmpty { x : IterOption es.length U' // x ∉ Set.range (Function.Embedding.refl _) } :=
    ⟨fun x ↦ x.prop ⟨x.val, rfl⟩⟩
  have : IsEmpty { y : IterOption es.length W' // y ∉ Set.range (Function.Embedding.refl _) } :=
    ⟨fun y ↦ y.prop ⟨y.val, rfl⟩⟩
  exact HasMatchingMinor.conformal
    { ιU := Function.Embedding.refl _, ιW := Function.Embedding.refl _,
      map_adj := fun a b hab ↦ by
        dsimp only [runXState, addEdge] at hab ⊢
        rcases hab with h1 | ⟨rfl, rfl⟩
        · exact Or.inl (hs a b h1)
        · exact Or.inr ⟨hc, ht⟩,
      M_rest := Equiv.equivOfIsEmpty _ _,
      M_rest_adj := fun u ↦ (IsEmpty.false u).elim }

/-- Lifting Option {x // x ≠ a} ≃ {x : Option α // x ≠ some a}. -/
def optionSubtypeNeEquiv {α : Type*} [DecidableEq α] (a : α) :
    Option { x : α // x ≠ a } ≃ { x : Option α // x ≠ some a } where
  toFun
    | none => ⟨none, by simp⟩
    | some ⟨x, hx⟩ => ⟨some x, fun h ↦ hx (Option.some.inj h)⟩
  invFun
    | ⟨none, _⟩ => none
    | ⟨some x, hx⟩ => some ⟨x, fun h ↦ hx (congrArg some h)⟩
  left_inv := by rintro (⟨⟩ | ⟨x, hx⟩) <;> rfl
  right_inv := by rintro ⟨none | x, hx⟩ <;> rfl

lemma optionSubtypeNeEquiv_none {α : Type*} [DecidableEq α] (a : α) :
    optionSubtypeNeEquiv a none = ⟨none, by simp⟩ := rfl

lemma optionSubtypeNeEquiv_some {α : Type*} [DecidableEq α] (a : α) (x : { x : α // x ≠ a }) :
    optionSubtypeNeEquiv a (some x) = ⟨some x.val, fun h ↦ x.prop (Option.some.inj h)⟩ := rfl

/-- Helper: mapU for bicontractW u₁ u₂ sends u₂ ↦ u₁. -/
def mapBicW {U : Type*} [DecidableEq U] (u₁ u₂ : U) (hne : u₁ ≠ u₂) (u : U) : { x : U // x ≠ u₂ } :=
  if hu : u = u₂ then ⟨u₁, hne⟩ else ⟨u, hu⟩

/-- bicontractW commutation for runXState: if w₀ has degree 2 in st.graph (neighbors u₁, u₂),
    w₀ ≠ st.target, and ∀ e ∈ es, (st.lastEdge e).2 ≠ w₀, then runXState commutes with bicontractW! -/
theorem runXState_bicontractW {U W U' W' : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
    {H : BipGraph U W} (st : XState H U' W') (es : List (Edge H))
    (w₀ : W') (u₁ u₂ : U') (hdeg : HasDegTwoW st.graph w₀ u₁ u₂)
    (htgt : st.target ≠ w₀)
    (hlast : ∀ e ∈ es, (st.lastEdge e).2 ≠ w₀) :
    let st' : XState H { x : U' // x ≠ u₂ } { y : W' // y ≠ w₀ } :=
      { graph := bicontractW st.graph w₀ u₁ u₂
        cur := mapBicW u₁ u₂ hdeg.1 st.cur
        target := ⟨st.target, htgt⟩
        lastEdge := fun e ↦
          (mapBicW u₁ u₂ hdeg.1 (st.lastEdge e).1,
           if hw : (st.lastEdge e).2 = w₀ then ⟨st.target, htgt⟩ else ⟨(st.lastEdge e).2, hw⟩) }
    HasMatchingMinor (runXState st' es) (runXState st es) := by
  intro st'
  have haux : ∀ (es : List (Edge H)),
      (∀ e ∈ es, (st.lastEdge e).2 ≠ w₀) →
      ∃ (hdegE : HasDegTwoW (runXStateAux st es).graph
          (embedIter es.length w₀) (embedIter es.length u₁) (embedIter es.length u₂))
        (eU : IterOption es.length { x : U' // x ≠ u₂ } ≃
          { x : IterOption es.length U' // x ≠ embedIter es.length u₂ })
        (eW : IterOption es.length { y : W' // y ≠ w₀ } ≃
          { y : IterOption es.length W' // y ≠ embedIter es.length w₀ }),
        (runXStateAux st es).target ≠ embedIter es.length w₀ ∧
        eU (runXStateAux st' es).cur =
          mapBicW (embedIter es.length u₁) (embedIter es.length u₂) hdegE.1 (runXStateAux st es).cur ∧
        (eW (runXStateAux st' es).target).val = (runXStateAux st es).target ∧
        (∀ e, (st.lastEdge e).2 ≠ w₀ →
          ((runXStateAux st es).lastEdge e).2 ≠ embedIter es.length w₀ ∧
          eU ((runXStateAux st' es).lastEdge e).1 =
            mapBicW (embedIter es.length u₁) (embedIter es.length u₂) hdegE.1 ((runXStateAux st es).lastEdge e).1 ∧
          (eW ((runXStateAux st' es).lastEdge e).2).val = ((runXStateAux st es).lastEdge e).2) ∧
        (∀ a b, (runXStateAux st' es).graph.adj a b →
          (bicontractW (runXStateAux st es).graph (embedIter es.length w₀)
            (embedIter es.length u₁) (embedIter es.length u₂)).adj (eU a) (eW b)) := by
    intro es'
    induction es' with
    | nil =>
      intro _
      refine ⟨hdeg, Equiv.refl _, Equiv.refl _, htgt, rfl, rfl, fun e he ↦ ?_, fun _ _ h ↦ h⟩
      exact ⟨he, rfl, by dsimp only [st', runXStateAux]; rw [dite_eq_right_of_eq_false (eq_false he)]; rfl⟩
    | cons e es' ih =>
      intro hl
      rcases ih (fun e' he' ↦ hl e' (List.mem_cons_of_mem e he')) with
        ⟨hdegE, eU, eW, htgtE, hcurE, htgtEq, hlastE, hadjE⟩
      have he_ne := hlastE e (hl e List.mem_cons_self)
      have hdegS : HasDegTwoW (runXStateAux st (e :: es')).graph
          (some (embedIter es'.length w₀)) (some (embedIter es'.length u₁)) (some (embedIter es'.length u₂)) := by
        refine ⟨fun h ↦ hdegE.1 (Option.some.inj h), fun u ↦ ?_⟩
        dsimp only [runXStateAux, addEdge, edgeBisubdivide]
        cases u with
        | none =>
          simp only [reduceCtorEq, false_and, or_false, iff_false]
          exact he_ne.1.symm
        | some u' =>
          simp only [reduceCtorEq, and_false, or_false, Option.some.injEq]
          constructor
          · rintro ⟨h1, _⟩; exact ((hdegE.2 u').mp h1).imp (congrArg some) (congrArg some)
          · intro h; refine ⟨(hdegE.2 u').mpr (h.imp Option.some.inj Option.some.inj), fun ⟨_, hw⟩ ↦ he_ne.1 hw.symm⟩
      let eUS : Option (IterOption es'.length { x : U' // x ≠ u₂ }) ≃
          { x : Option (IterOption es'.length U') // x ≠ some (embedIter es'.length u₂) } :=
        (Equiv.optionCongr eU).trans (optionSubtypeNeEquiv (embedIter es'.length u₂))
      let eWS : Option (IterOption es'.length { y : W' // y ≠ w₀ }) ≃
          { y : Option (IterOption es'.length W') // y ≠ some (embedIter es'.length w₀) } :=
        (Equiv.optionCongr eW).trans (optionSubtypeNeEquiv (embedIter es'.length w₀))
      have heUS_none : eUS none = ⟨none, by simp⟩ := rfl
      have heUS_some : ∀ x, eUS (some x) = ⟨some (eU x).val, fun h ↦ (eU x).prop (Option.some.inj h)⟩ := fun _ ↦ rfl
      have heWS_none : eWS none = ⟨none, by simp⟩ := rfl
      have heWS_some : ∀ y, eWS (some y) = ⟨some (eW y).val, fun h ↦ (eW y).prop (Option.some.inj h)⟩ := fun _ ↦ rfl
      refine ⟨hdegS, eUS, eWS, fun h ↦ htgtE (Option.some.inj h), ?_, ?_, ?_, ?_⟩
      · apply Subtype.ext; change (eUS none).val = _; simp only [eUS, eWS, Equiv.trans_apply, Equiv.optionCongr_apply, Option.map_none, Option.map_some, optionSubtypeNeEquiv_none, optionSubtypeNeEquiv_some, List.length_cons, embedIter]; rfl
      · change (eWS (some (runXStateAux st' es').target)).val = some (runXStateAux st es').target
        simp only [eUS, eWS, Equiv.trans_apply, Equiv.optionCongr_apply, Option.map_none, Option.map_some, optionSubtypeNeEquiv_none, optionSubtypeNeEquiv_some, List.length_cons, embedIter]; exact congrArg some htgtEq
      · intro e' he'
        dsimp only [runXStateAux]
        by_cases h : e' = e
        · subst h
          simp only [ite_true]
          refine ⟨by simp [embedIter], ?_, ?_⟩
          · apply Subtype.ext
            simp only [eUS, eWS, Equiv.trans_apply, Equiv.optionCongr_apply, Option.map_none, Option.map_some, optionSubtypeNeEquiv_none, optionSubtypeNeEquiv_some, List.length_cons, embedIter]
            have h1 := congrArg Subtype.val he_ne.2.1
            dsimp only [mapBicW] at h1 ⊢
            by_cases h2 : ((runXStateAux st es').lastEdge e').1 = embedIter es'.length u₂
            · have h2s : some ((runXStateAux st es').lastEdge e').1 = some (embedIter es'.length u₂) := congrArg some h2
              rw [dite_eq_left_of_eq_true (eq_true h2)] at h1
              rw [dite_eq_left_of_eq_true (eq_true h2s)]
              exact congrArg some h1
            · have h2s : some ((runXStateAux st es').lastEdge e').1 ≠ some (embedIter es'.length u₂) :=
                fun hc ↦ h2 (Option.some.inj hc)
              rw [dite_eq_right_of_eq_false (eq_false h2)] at h1
              rw [dite_eq_right_of_eq_false (eq_false h2s)]
              exact congrArg some h1
          · simp only [eUS, eWS, Equiv.trans_apply, Equiv.optionCongr_apply, Option.map_none, Option.map_some, optionSubtypeNeEquiv_none, optionSubtypeNeEquiv_some, List.length_cons, embedIter]; rfl
        · simp only [h, ite_false]
          have he'_info := hlastE e' he'
          refine ⟨fun h0 ↦ he'_info.1 (Option.some.inj h0), ?_, ?_⟩
          · apply Subtype.ext
            simp only [eUS, eWS, Equiv.trans_apply, Equiv.optionCongr_apply, Option.map_none, Option.map_some, optionSubtypeNeEquiv_none, optionSubtypeNeEquiv_some, List.length_cons, embedIter]
            have h1 := congrArg Subtype.val he'_info.2.1
            dsimp only [mapBicW] at h1 ⊢
            by_cases h2 : ((runXStateAux st es').lastEdge e').1 = embedIter es'.length u₂
            · have h2s : some ((runXStateAux st es').lastEdge e').1 = some (embedIter es'.length u₂) := congrArg some h2
              rw [dite_eq_left_of_eq_true (eq_true h2)] at h1
              rw [dite_eq_left_of_eq_true (eq_true h2s)]
              exact congrArg some h1
            · have h2s : some ((runXStateAux st es').lastEdge e').1 ≠ some (embedIter es'.length u₂) :=
                fun hc ↦ h2 (Option.some.inj hc)
              rw [dite_eq_right_of_eq_false (eq_false h2)] at h1
              rw [dite_eq_right_of_eq_false (eq_false h2s)]
              exact congrArg some h1
          · simp only [eUS, eWS, Equiv.trans_apply, Equiv.optionCongr_apply, Option.map_none, Option.map_some, optionSubtypeNeEquiv_none, optionSubtypeNeEquiv_some, List.length_cons, embedIter]; exact congrArg some he'_info.2.2
      · intro a b
        cases a with
        | none =>
          cases b with
          | none =>
            change (runXStateAux st' (e :: es')).graph.adj none none →
              (bicontractW (runXStateAux st (e :: es')).graph
                (some (embedIter es'.length w₀)) (some (embedIter es'.length u₁)) (some (embedIter es'.length u₂))).adj
                ⟨none, by simp⟩ ⟨none, by simp⟩
            apply Iff.mpr
            simp [bicontractW, runXStateAux, addEdge, edgeBisubdivide]
          | some b' =>
            change (runXStateAux st' (e :: es')).graph.adj none (some b') →
              (bicontractW (runXStateAux st (e :: es')).graph
                (some (embedIter es'.length w₀)) (some (embedIter es'.length u₁)) (some (embedIter es'.length u₂))).adj
                ⟨none, by simp⟩ ⟨some (eW b').val, fun h ↦ (eW b').prop (Option.some.inj h)⟩
            apply Iff.mpr
            simp only [bicontractW, runXStateAux, addEdge, edgeBisubdivide,
              reduceCtorEq, false_and, or_false, ite_false]
            constructor
            · intro h; exact eW.injective (Subtype.ext (h.trans he_ne.2.2.symm))
            · intro h; rw [h, he_ne.2.2]
        | some a' =>
          cases b with
          | none =>
            change (runXStateAux st' (e :: es')).graph.adj (some a') none →
              (bicontractW (runXStateAux st (e :: es')).graph
                (some (embedIter es'.length w₀)) (some (embedIter es'.length u₁)) (some (embedIter es'.length u₂))).adj
                ⟨some (eU a').val, fun h ↦ (eU a').prop (Option.some.inj h)⟩ ⟨none, by simp⟩
            apply Iff.mpr
            simp only [bicontractW, runXStateAux, addEdge, edgeBisubdivide,
              Option.some.injEq, and_true, reduceCtorEq, false_and, or_false]
            have ha1_iff : (some (eU a').val = some (embedIter es'.length u₁)) ↔ (eU a').val = embedIter es'.length u₁ := by simp
            by_cases ha1 : (eU a').val = embedIter es'.length u₁
            · simp only [ha1_iff, ha1, ite_true]
              have ha1' : eU a' = ⟨embedIter es'.length u₁, hdegE.1⟩ := Subtype.ext ha1
              constructor
              · rintro ((h1 | h2) | (h3 | h4))
                · left; apply eU.injective; rw [ha1', he_ne.2.1]; dsimp [mapBicW]
                  rw [dite_eq_right_of_eq_false (eq_false (fun hc ↦ hdegE.1 (h1.trans hc)))]; exact Subtype.ext h1
                · have h2' := Option.some.inj h2
                  right; apply congrArg some; apply eU.injective; rw [ha1', hcurE]; dsimp [mapBicW]
                  rw [dite_eq_right_of_eq_false (eq_false (fun hc ↦ hdegE.1 (h2'.trans hc)))]; exact Subtype.ext h2'
                · left; apply eU.injective; rw [ha1', he_ne.2.1]; dsimp [mapBicW]
                  rw [dite_eq_left_of_eq_true (eq_true h3.symm)]
                · have h4' := Option.some.inj h4
                  right; apply congrArg some; apply eU.injective; rw [ha1', hcurE]; dsimp [mapBicW]
                  rw [dite_eq_left_of_eq_true (eq_true h4'.symm)]
              · rintro (rfl | h)
                · rw [he_ne.2.1] at ha1'; dsimp [mapBicW] at ha1'
                  by_cases h : ((runXStateAux st es').lastEdge e).1 = embedIter es'.length u₂
                  · exact Or.inr (Or.inl h.symm)
                  · rw [dite_eq_right_of_eq_false (eq_false h)] at ha1'
                    exact Or.inl (Or.inl (congrArg Subtype.val ha1').symm)
                · cases Option.some.inj h; rw [hcurE] at ha1'; dsimp [mapBicW] at ha1'
                  by_cases h : (runXStateAux st es').cur = embedIter es'.length u₂
                  · exact Or.inr (Or.inr (congrArg some h.symm))
                  · rw [dite_eq_right_of_eq_false (eq_false h)] at ha1'
                    exact Or.inl (Or.inr (congrArg some (congrArg Subtype.val ha1').symm))
            · simp only [ha1_iff, ha1, ite_false]
              constructor
              · rintro (h1 | h2)
                · left; apply eU.injective; rw [he_ne.2.1]; dsimp [mapBicW]
                  rw [dite_eq_right_of_eq_false (eq_false (fun hc ↦ (eU a').prop (h1.trans hc)))]; exact Subtype.ext h1
                · have h2' := Option.some.inj h2
                  right; apply congrArg some; apply eU.injective; rw [hcurE]; dsimp [mapBicW]
                  rw [dite_eq_right_of_eq_false (eq_false (fun hc ↦ (eU a').prop (h2'.trans hc)))]; exact Subtype.ext h2'
              · rintro (rfl | h)
                · rw [he_ne.2.1] at ha1 ⊢; dsimp [mapBicW] at ha1 ⊢
                  by_cases h : ((runXStateAux st es').lastEdge e).1 = embedIter es'.length u₂
                  · rw [dite_eq_left_of_eq_true (eq_true h)] at ha1; exact absurd rfl ha1
                  · rw [dite_eq_right_of_eq_false (eq_false h)]; exact Or.inl rfl
                · cases Option.some.inj h; rw [hcurE] at ha1 ⊢; dsimp [mapBicW] at ha1 ⊢
                  by_cases h : (runXStateAux st es').cur = embedIter es'.length u₂
                  · rw [dite_eq_left_of_eq_true (eq_true h)] at ha1; exact absurd rfl ha1
                  · rw [dite_eq_right_of_eq_false (eq_false h)]; exact Or.inr rfl
          | some b' =>
            change (runXStateAux st' (e :: es')).graph.adj (some a') (some b') →
              (bicontractW (runXStateAux st (e :: es')).graph
                (some (embedIter es'.length w₀)) (some (embedIter es'.length u₁)) (some (embedIter es'.length u₂))).adj
                ⟨some (eU a').val, fun h ↦ (eU a').prop (Option.some.inj h)⟩
                ⟨some (eW b').val, fun h ↦ (eW b').prop (Option.some.inj h)⟩
            simp only [bicontractW, runXStateAux, addEdge, edgeBisubdivide,
              Option.some.injEq, reduceCtorEq, and_false, or_false]
            have hadj_raw := hadjE a' b'
            dsimp only [bicontractW] at hadj_raw
            have ha1_iff : (some (eU a').val = some (embedIter es'.length u₁)) ↔ (eU a').val = embedIter es'.length u₁ := by simp
            by_cases ha1 : (eU a').val = embedIter es'.length u₁
            · simp only [ha1_iff, ha1, ite_true] at hadj_raw ⊢
              have ha1' : eU a' = ⟨embedIter es'.length u₁, hdegE.1⟩ := Subtype.ext ha1
              rintro ⟨hadj', hne⟩
              rcases hadj_raw hadj' with h1 | h2
              · left; refine ⟨h1, ?_⟩
                rintro ⟨hu, hw⟩
                apply hne; refine ⟨eU.injective ?_, eW.injective (Subtype.ext (hw.trans he_ne.2.2.symm))⟩
                rw [ha1', he_ne.2.1]; dsimp [mapBicW]
                rw [dite_eq_right_of_eq_false (eq_false (fun hc ↦ hdegE.1 (hu.trans hc)))]; exact Subtype.ext hu
              · right; refine ⟨h2, ?_⟩
                rintro ⟨hu, hw⟩
                apply hne; refine ⟨eU.injective ?_, eW.injective (Subtype.ext (hw.trans he_ne.2.2.symm))⟩
                rw [ha1', he_ne.2.1]; dsimp [mapBicW]
                rw [dite_eq_left_of_eq_true (eq_true hu.symm)]
            · simp only [ha1_iff, ha1, ite_false] at hadj_raw ⊢
              rintro ⟨hadj', hne⟩
              refine ⟨hadj_raw hadj', ?_⟩
              rintro ⟨hu, hw⟩
              apply hne; refine ⟨eU.injective ?_, eW.injective (Subtype.ext (hw.trans he_ne.2.2.symm))⟩
              rw [he_ne.2.1]; dsimp [mapBicW]
              rw [dite_eq_right_of_eq_false (eq_false (fun hc ↦ (eU a').prop (hu.trans hc)))]; exact Subtype.ext hu
  rcases haux es hlast with ⟨hdegE, eU, eW, htgtE, hcurE, htgtEq, _, hadjE⟩
  have hdegFinal : HasDegTwoW (runXState st es)
      (embedIter es.length w₀) (embedIter es.length u₁) (embedIter es.length u₂) := by
    refine ⟨hdegE.1, fun u ↦ ?_⟩
    dsimp only [runXState, addEdge]
    simp only [htgtE.symm, and_false, or_false]
    exact hdegE.2 u
  have : IsEmpty { x : { x : IterOption es.length U' // x ≠ embedIter es.length u₂ } //
      x ∉ Set.range eU.toEmbedding } := ⟨fun x ↦ x.prop ⟨eU.symm x.val, eU.apply_symm_apply _⟩⟩
  have : IsEmpty { y : { y : IterOption es.length W' // y ≠ embedIter es.length w₀ } //
      y ∉ Set.range eW.toEmbedding } := ⟨fun y ↦ y.prop ⟨eW.symm y.val, eW.apply_symm_apply _⟩⟩
  refine HasMatchingMinor.trans (HasMatchingMinor.conformal
    { ιU := eU.toEmbedding, ιW := eW.toEmbedding,
      map_adj := fun a b hab ↦ ?_,
      M_rest := Equiv.equivOfIsEmpty _ _,
      M_rest_adj := fun u ↦ (IsEmpty.false u).elim })
    (HasMatchingMinor.bicontractW (runXState st es) (embedIter es.length w₀)
      (embedIter es.length u₁) (embedIter es.length u₂) hdegFinal)
  have hadj_raw := hadjE a b
  dsimp only [Equiv.toEmbedding_apply, bicontractW, runXState, addEdge] at hab hadj_raw ⊢
  by_cases ha1 : (eU a).val = embedIter es.length u₁
  · simp only [ha1, ite_true] at hadj_raw ⊢
    have ha1' : eU a = ⟨embedIter es.length u₁, hdegE.1⟩ := Subtype.ext ha1
    rcases hab with h1 | ⟨rfl, rfl⟩
    · rcases hadj_raw h1 with h1a | h1b
      · exact Or.inl (Or.inl h1a)
      · exact Or.inr (Or.inl h1b)
    · rw [hcurE] at ha1'; dsimp [mapBicW] at ha1'
      by_cases h : (runXStateAux st es).cur = embedIter es.length u₂
      · exact Or.inr (Or.inr ⟨h.symm, htgtEq⟩)
      · rw [dite_eq_right_of_eq_false (eq_false h)] at ha1'
        exact Or.inl (Or.inr ⟨(congrArg Subtype.val ha1').symm, htgtEq⟩)
  · simp only [ha1, ite_false] at hadj_raw ⊢
    rcases hab with h1 | ⟨rfl, rfl⟩
    · exact Or.inl (hadj_raw h1)
    · rw [hcurE] at ha1 ⊢; dsimp [mapBicW] at ha1 ⊢
      by_cases h : (runXStateAux st es).cur = embedIter es.length u₂
      · rw [dite_eq_left_of_eq_true (eq_true h)] at ha1; exact absurd rfl ha1
      · rw [dite_eq_right_of_eq_false (eq_false h)]; exact Or.inr ⟨rfl, htgtEq⟩

/-- bicontractU commutation for runXState: if u₀ has degree 2 in st.graph (neighbors w₁, w₂),
    u₀ ≠ st.cur, and ∀ e ∈ es, (st.lastEdge e).1 ≠ u₀, then runXState commutes with bicontractU! -/
theorem runXState_bicontractU {U W U' W' : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
    {H : BipGraph U W} (st : XState H U' W') (es : List (Edge H))
    (u₀ : U') (w₁ w₂ : W') (hdeg : HasDegTwoU st.graph u₀ w₁ w₂)
    (hcur : st.cur ≠ u₀)
    (hlast : ∀ e ∈ es, (st.lastEdge e).1 ≠ u₀) :
    let st' : XState H { x : U' // x ≠ u₀ } { y : W' // y ≠ w₂ } :=
      { graph := bicontractU st.graph u₀ w₁ w₂
        cur := ⟨st.cur, hcur⟩
        target := mapBicW w₁ w₂ hdeg.1 st.target
        lastEdge := fun e ↦
          (if hu : (st.lastEdge e).1 = u₀ then ⟨st.cur, hcur⟩ else ⟨(st.lastEdge e).1, hu⟩,
           mapBicW w₁ w₂ hdeg.1 (st.lastEdge e).2) }
    HasMatchingMinor (runXState st' es) (runXState st es) := by
  intro st'
  have haux : ∀ (es : List (Edge H)),
      (∀ e ∈ es, (st.lastEdge e).1 ≠ u₀) →
      ∃ (hdegE : HasDegTwoU (runXStateAux st es).graph
          (embedIter es.length u₀) (embedIter es.length w₁) (embedIter es.length w₂))
        (eU : IterOption es.length { x : U' // x ≠ u₀ } ≃
          { x : IterOption es.length U' // x ≠ embedIter es.length u₀ })
        (eW : IterOption es.length { y : W' // y ≠ w₂ } ≃
          { y : IterOption es.length W' // y ≠ embedIter es.length w₂ }),
        (runXStateAux st es).cur ≠ embedIter es.length u₀ ∧
        (eU (runXStateAux st' es).cur).val = (runXStateAux st es).cur ∧
        eW (runXStateAux st' es).target =
          mapBicW (embedIter es.length w₁) (embedIter es.length w₂) hdegE.1 (runXStateAux st es).target ∧
        (∀ e, (st.lastEdge e).1 ≠ u₀ →
          ((runXStateAux st es).lastEdge e).1 ≠ embedIter es.length u₀ ∧
          (eU ((runXStateAux st' es).lastEdge e).1).val = ((runXStateAux st es).lastEdge e).1 ∧
          eW ((runXStateAux st' es).lastEdge e).2 =
            mapBicW (embedIter es.length w₁) (embedIter es.length w₂) hdegE.1 ((runXStateAux st es).lastEdge e).2) ∧
        (∀ a b, (runXStateAux st' es).graph.adj a b →
          (bicontractU (runXStateAux st es).graph (embedIter es.length u₀)
            (embedIter es.length w₁) (embedIter es.length w₂)).adj (eU a) (eW b)) := by
    intro es'
    induction es' with
    | nil =>
      intro _
      refine ⟨hdeg, Equiv.refl _, Equiv.refl _, hcur, rfl, rfl, fun e he ↦ ?_, fun _ _ h ↦ h⟩
      exact ⟨he, by dsimp only [st', runXStateAux]; rw [dite_eq_right_of_eq_false (eq_false he)]; rfl, rfl⟩
    | cons e es' ih =>
      intro hl
      rcases ih (fun e' he' ↦ hl e' (List.mem_cons_of_mem e he')) with
        ⟨hdegE, eU, eW, hcurE, hcurEq, htgtE, hlastE, hadjE⟩
      have he_ne := hlastE e (hl e List.mem_cons_self)
      have hdegS : HasDegTwoU (runXStateAux st (e :: es')).graph
          (some (embedIter es'.length u₀)) (some (embedIter es'.length w₁)) (some (embedIter es'.length w₂)) := by
        refine ⟨fun h ↦ hdegE.1 (Option.some.inj h), fun w ↦ ?_⟩
        dsimp only [runXStateAux, addEdge, edgeBisubdivide]
        cases w with
        | none =>
          simp only [and_true, reduceCtorEq, false_and, or_false, iff_false]
          rintro (h1 | h2)
          · exact he_ne.1 h1.symm
          · exact hcurE (Option.some.inj h2).symm
        | some w' =>
          simp only [reduceCtorEq, and_false, or_false, Option.some.injEq]
          constructor
          · rintro ⟨h1, _⟩; exact ((hdegE.2 w').mp h1).imp (congrArg some) (congrArg some)
          · intro h; refine ⟨(hdegE.2 w').mpr (h.imp Option.some.inj Option.some.inj), fun ⟨hu, _⟩ ↦ he_ne.1 hu.symm⟩
      let eUS : Option (IterOption es'.length { x : U' // x ≠ u₀ }) ≃
          { x : Option (IterOption es'.length U') // x ≠ some (embedIter es'.length u₀) } :=
        (Equiv.optionCongr eU).trans (optionSubtypeNeEquiv (embedIter es'.length u₀))
      let eWS : Option (IterOption es'.length { y : W' // y ≠ w₂ }) ≃
          { y : Option (IterOption es'.length W') // y ≠ some (embedIter es'.length w₂) } :=
        (Equiv.optionCongr eW).trans (optionSubtypeNeEquiv (embedIter es'.length w₂))
      have heUS_none : eUS none = ⟨none, by simp⟩ := rfl
      have heUS_some : ∀ x, eUS (some x) = ⟨some (eU x).val, fun h ↦ (eU x).prop (Option.some.inj h)⟩ := fun _ ↦ rfl
      have heWS_none : eWS none = ⟨none, by simp⟩ := rfl
      have heWS_some : ∀ y, eWS (some y) = ⟨some (eW y).val, fun h ↦ (eW y).prop (Option.some.inj h)⟩ := fun _ ↦ rfl
      refine ⟨hdegS, eUS, eWS, by simp [runXStateAux, embedIter], ?_, ?_, ?_, ?_⟩
      · simp only [eUS, eWS, Equiv.trans_apply, Equiv.optionCongr_apply, Option.map_none, Option.map_some, optionSubtypeNeEquiv_none, optionSubtypeNeEquiv_some, List.length_cons, embedIter]; rfl
      · apply Subtype.ext
        change (eWS (some (runXStateAux st' es').target)).val = _
        simp only [eUS, eWS, Equiv.trans_apply, Equiv.optionCongr_apply, Option.map_none, Option.map_some, optionSubtypeNeEquiv_none, optionSubtypeNeEquiv_some, List.length_cons, embedIter]
        have h1 := congrArg Subtype.val htgtE
        dsimp only [runXStateAux, mapBicW] at h1 ⊢
        by_cases h2 : (runXStateAux st es').target = embedIter es'.length w₂
        · have h2s : some (runXStateAux st es').target = some (embedIter es'.length w₂) := congrArg some h2
          rw [dite_eq_left_of_eq_true (eq_true h2)] at h1
          rw [dite_eq_left_of_eq_true (eq_true h2s)]
          exact congrArg some h1
        · have h2s : some (runXStateAux st es').target ≠ some (embedIter es'.length w₂) :=
            fun hc ↦ h2 (Option.some.inj hc)
          rw [dite_eq_right_of_eq_false (eq_false h2)] at h1
          rw [dite_eq_right_of_eq_false (eq_false h2s)]
          exact congrArg some h1
      · intro e' he'
        dsimp only [runXStateAux]
        by_cases h : e' = e
        · subst h
          simp only [ite_true]
          refine ⟨fun h0 ↦ he_ne.1 (Option.some.inj h0), ?_, ?_⟩
          · simp only [eUS, eWS, Equiv.trans_apply, Equiv.optionCongr_apply, Option.map_none, Option.map_some, optionSubtypeNeEquiv_none, optionSubtypeNeEquiv_some, List.length_cons, embedIter]; exact congrArg some he_ne.2.1
          · apply Subtype.ext; simp only [eUS, eWS, Equiv.trans_apply, Equiv.optionCongr_apply, Option.map_none, Option.map_some, optionSubtypeNeEquiv_none, optionSubtypeNeEquiv_some, List.length_cons, embedIter]; rfl
        · simp only [h, ite_false]
          have he'_info := hlastE e' he'
          refine ⟨fun h0 ↦ he'_info.1 (Option.some.inj h0), ?_, ?_⟩
          · simp only [eUS, eWS, Equiv.trans_apply, Equiv.optionCongr_apply, Option.map_none, Option.map_some, optionSubtypeNeEquiv_none, optionSubtypeNeEquiv_some, List.length_cons, embedIter]; exact congrArg some he'_info.2.1
          · apply Subtype.ext
            simp only [eUS, eWS, Equiv.trans_apply, Equiv.optionCongr_apply, Option.map_none, Option.map_some, optionSubtypeNeEquiv_none, optionSubtypeNeEquiv_some, List.length_cons, embedIter]
            have h1 := congrArg Subtype.val he'_info.2.2
            dsimp only [mapBicW] at h1 ⊢
            by_cases h2 : ((runXStateAux st es').lastEdge e').2 = embedIter es'.length w₂
            · have h2s : some ((runXStateAux st es').lastEdge e').2 = some (embedIter es'.length w₂) := congrArg some h2
              rw [dite_eq_left_of_eq_true (eq_true h2)] at h1
              rw [dite_eq_left_of_eq_true (eq_true h2s)]
              exact congrArg some h1
            · have h2s : some ((runXStateAux st es').lastEdge e').2 ≠ some (embedIter es'.length w₂) :=
                fun hc ↦ h2 (Option.some.inj hc)
              rw [dite_eq_right_of_eq_false (eq_false h2)] at h1
              rw [dite_eq_right_of_eq_false (eq_false h2s)]
              exact congrArg some h1
      · intro a b
        cases a with
        | none =>
          cases b with
          | none =>
            change (runXStateAux st' (e :: es')).graph.adj none none →
              (bicontractU (runXStateAux st (e :: es')).graph
                (some (embedIter es'.length u₀)) (some (embedIter es'.length w₁)) (some (embedIter es'.length w₂))).adj
                ⟨none, by simp⟩ ⟨none, by simp⟩
            apply Iff.mpr
            simp [bicontractU, bicontractW, BipGraph.dual, runXStateAux, addEdge, edgeBisubdivide]
          | some b' =>
            change (runXStateAux st' (e :: es')).graph.adj none (some b') →
              (bicontractU (runXStateAux st (e :: es')).graph
                (some (embedIter es'.length u₀)) (some (embedIter es'.length w₁)) (some (embedIter es'.length w₂))).adj
                ⟨none, by simp⟩ ⟨some (eW b').val, fun h ↦ (eW b').prop (Option.some.inj h)⟩
            apply Iff.mpr
            simp only [bicontractU, bicontractW, BipGraph.dual, runXStateAux, addEdge, edgeBisubdivide,
              Option.some.injEq, reduceCtorEq, false_and, or_false]
            have hb1_iff : (some (eW b').val = some (embedIter es'.length w₁)) ↔ (eW b').val = embedIter es'.length w₁ := by simp
            by_cases hb1 : (eW b').val = embedIter es'.length w₁
            · simp only [hb1_iff, hb1, ite_true]
              have hb1' : eW b' = ⟨embedIter es'.length w₁, hdegE.1⟩ := Subtype.ext hb1
              constructor
              · rintro (h1 | h2)
                · apply eW.injective; rw [hb1', he_ne.2.2]; dsimp [mapBicW]
                  rw [dite_eq_right_of_eq_false (eq_false (fun hc ↦ hdegE.1 (h1.trans hc)))]; exact Subtype.ext h1
                · apply eW.injective; rw [hb1', he_ne.2.2]; dsimp [mapBicW]
                  rw [dite_eq_left_of_eq_true (eq_true h2.symm)]
              · rintro rfl
                rw [he_ne.2.2] at hb1'; dsimp [mapBicW] at hb1'
                by_cases h : ((runXStateAux st es').lastEdge e).2 = embedIter es'.length w₂
                · exact Or.inr h.symm
                · rw [dite_eq_right_of_eq_false (eq_false h)] at hb1'
                  exact Or.inl (congrArg Subtype.val hb1').symm
            · simp only [hb1_iff, hb1, ite_false]
              constructor
              · intro h1
                apply eW.injective; rw [he_ne.2.2]; dsimp [mapBicW]
                rw [dite_eq_right_of_eq_false (eq_false (fun hc ↦ (eW b').prop (h1.trans hc)))]; exact Subtype.ext h1
              · rintro rfl
                rw [he_ne.2.2] at hb1 ⊢; dsimp [mapBicW] at hb1 ⊢
                by_cases h : ((runXStateAux st es').lastEdge e).2 = embedIter es'.length w₂
                · rw [dite_eq_left_of_eq_true (eq_true h)] at hb1; exact absurd rfl hb1
                · rw [dite_eq_right_of_eq_false (eq_false h)]
        | some a' =>
          cases b with
          | none =>
            change (runXStateAux st' (e :: es')).graph.adj (some a') none →
              (bicontractU (runXStateAux st (e :: es')).graph
                (some (embedIter es'.length u₀)) (some (embedIter es'.length w₁)) (some (embedIter es'.length w₂))).adj
                ⟨some (eU a').val, fun h ↦ (eU a').prop (Option.some.inj h)⟩ ⟨none, by simp⟩
            apply Iff.mpr
            simp only [bicontractU, bicontractW, BipGraph.dual, runXStateAux, addEdge, edgeBisubdivide,
              Option.some.injEq, and_true, reduceCtorEq, false_and, or_false, ite_false]
            constructor
            · rintro (h1 | h2)
              · exact Or.inl (eU.injective (Subtype.ext (h1.trans he_ne.2.1.symm)))
              · exact Or.inr (congrArg some (eU.injective (Subtype.ext ((Option.some.inj h2).trans hcurEq.symm))))
            · rintro (rfl | h)
              · exact Or.inl he_ne.2.1
              · cases Option.some.inj h; exact Or.inr (congrArg some hcurEq)
          | some b' =>
            change (runXStateAux st' (e :: es')).graph.adj (some a') (some b') →
              (bicontractU (runXStateAux st (e :: es')).graph
                (some (embedIter es'.length u₀)) (some (embedIter es'.length w₁)) (some (embedIter es'.length w₂))).adj
                ⟨some (eU a').val, fun h ↦ (eU a').prop (Option.some.inj h)⟩
                ⟨some (eW b').val, fun h ↦ (eW b').prop (Option.some.inj h)⟩
            simp only [bicontractU, bicontractW, BipGraph.dual, runXStateAux, addEdge, edgeBisubdivide,
              Option.some.injEq, reduceCtorEq, and_false, or_false]
            have hadj_raw := hadjE a' b'
            dsimp only [bicontractU, bicontractW, BipGraph.dual] at hadj_raw
            have hb1_iff : (some (eW b').val = some (embedIter es'.length w₁)) ↔ (eW b').val = embedIter es'.length w₁ := by simp
            by_cases hb1 : (eW b').val = embedIter es'.length w₁
            · simp only [hb1_iff, hb1, ite_true] at hadj_raw ⊢
              have hb1' : eW b' = ⟨embedIter es'.length w₁, hdegE.1⟩ := Subtype.ext hb1
              rintro ⟨hadj', hne⟩
              rcases hadj_raw hadj' with h1 | h2
              · left; refine ⟨h1, ?_⟩
                rintro ⟨hu, hw⟩
                apply hne; refine ⟨eU.injective (Subtype.ext (hu.trans he_ne.2.1.symm)), eW.injective ?_⟩
                rw [hb1', he_ne.2.2]; dsimp [mapBicW]
                rw [dite_eq_right_of_eq_false (eq_false (fun hc ↦ hdegE.1 (hw.trans hc)))]; exact Subtype.ext hw
              · right; refine ⟨h2, ?_⟩
                rintro ⟨hu, hw⟩
                apply hne; refine ⟨eU.injective (Subtype.ext (hu.trans he_ne.2.1.symm)), eW.injective ?_⟩
                rw [hb1', he_ne.2.2]; dsimp [mapBicW]
                rw [dite_eq_left_of_eq_true (eq_true hw.symm)]
            · simp only [hb1_iff, hb1, ite_false] at hadj_raw ⊢
              rintro ⟨hadj', hne⟩
              refine ⟨hadj_raw hadj', ?_⟩
              rintro ⟨hu, hw⟩
              apply hne; refine ⟨eU.injective (Subtype.ext (hu.trans he_ne.2.1.symm)), eW.injective ?_⟩
              rw [he_ne.2.2]; dsimp [mapBicW]
              rw [dite_eq_right_of_eq_false (eq_false (fun hc ↦ (eW b').prop (hw.trans hc)))]; exact Subtype.ext hw
  rcases haux es hlast with ⟨hdegE, eU, eW, hcurE, hcurEq, htgtE, _, hadjE⟩
  have hdegFinal : HasDegTwoU (runXState st es)
      (embedIter es.length u₀) (embedIter es.length w₁) (embedIter es.length w₂) := by
    refine ⟨hdegE.1, fun w ↦ ?_⟩
    dsimp only [runXState, addEdge]
    simp only [hcurE.symm, false_and, or_false]
    exact hdegE.2 w
  have : IsEmpty { x : { x : IterOption es.length U' // x ≠ embedIter es.length u₀ } //
      x ∉ Set.range eU.toEmbedding } := ⟨fun x ↦ x.prop ⟨eU.symm x.val, eU.apply_symm_apply _⟩⟩
  have : IsEmpty { y : { y : IterOption es.length W' // y ≠ embedIter es.length w₂ } //
      y ∉ Set.range eW.toEmbedding } := ⟨fun y ↦ y.prop ⟨eW.symm y.val, eW.apply_symm_apply _⟩⟩
  refine HasMatchingMinor.trans (HasMatchingMinor.conformal
    { ιU := eU.toEmbedding, ιW := eW.toEmbedding,
      map_adj := fun a b hab ↦ ?_,
      M_rest := Equiv.equivOfIsEmpty _ _,
      M_rest_adj := fun u ↦ (IsEmpty.false u).elim })
    (HasMatchingMinor.bicontractU (runXState st es) (embedIter es.length u₀)
      (embedIter es.length w₁) (embedIter es.length w₂) hdegFinal)
  have hadj_raw := hadjE a b
  dsimp only [Equiv.toEmbedding_apply, bicontractU, bicontractW, BipGraph.dual, runXState, addEdge] at hab hadj_raw ⊢
  by_cases hb1 : (eW b).val = embedIter es.length w₁
  · simp only [hb1, ite_true] at hadj_raw ⊢
    have hb1' : eW b = ⟨embedIter es.length w₁, hdegE.1⟩ := Subtype.ext hb1
    rcases hab with h1 | ⟨rfl, rfl⟩
    · rcases hadj_raw h1 with h1a | h1b
      · exact Or.inl (Or.inl h1a)
      · exact Or.inr (Or.inl h1b)
    · rw [htgtE] at hb1'; dsimp [mapBicW] at hb1'
      by_cases h : (runXStateAux st es).target = embedIter es.length w₂
      · exact Or.inr (Or.inr ⟨hcurEq, h.symm⟩)
      · rw [dite_eq_right_of_eq_false (eq_false h)] at hb1'
        exact Or.inl (Or.inr ⟨hcurEq, (congrArg Subtype.val hb1').symm⟩)
  · simp only [hb1, ite_false] at hadj_raw ⊢
    rcases hab with h1 | ⟨rfl, rfl⟩
    · exact Or.inl (hadj_raw h1)
    · rw [htgtE] at hb1 ⊢; dsimp [mapBicW] at hb1 ⊢
      by_cases h : (runXStateAux st es).target = embedIter es.length w₂
      · rw [dite_eq_left_of_eq_true (eq_true h)] at hb1; exact absurd rfl hb1
      · rw [dite_eq_right_of_eq_false (eq_false h)]; exact Or.inr ⟨hcurEq, rfl⟩


/-! ### Part 6B: xAug_dup_reduce (es.Nodup), and RST (4.9) Reductions R3, R4 -/

/-- Equivalence between α and {x : Option α // x ≠ none}. -/
def someSubtypeEquiv (α : Type*) : α ≃ { x : Option α // x ≠ none } where
  toFun a := ⟨some a, Option.some_ne_none a⟩
  invFun x := match x with
    | ⟨some a, _⟩ => a
    | ⟨none, h⟩ => absurd rfl h
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨_ | a, h⟩
    · exact absurd rfl h
    · rfl

/-- Undoing one buildPartialXAug step (delete chord + bicontract none) inside runXState.
    Works for both cur_big = none (maps to u_e) and cur_big = some x (maps to x),
    provided e_step ∉ es_top. -/
theorem runXState_undo_step {U W U' W' : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
    {H : BipGraph U W} (G : BipGraph U' W')
    (u_e : U') (w_e : W') (hadj : G.adj u_e w_e) (c : U')
    (cur_big : Option U') (tgt_prev : W') (le_prev : Edge H → U' × W')
    (e_step : Edge H)
    (es_top : List (Edge H)) (he_not_top : e_step ∉ es_top) :
    let st_big : XState H (Option U') (Option W') :=
      { graph := addEdge (edgeBisubdivide G u_e w_e) (some c) none
        cur := cur_big
        target := some tgt_prev
        lastEdge := fun e ↦
          if e = e_step then (some u_e, none)
          else (some (le_prev e).1, some (le_prev e).2) }
    let st_small : XState H U' W' :=
      { graph := G
        cur := match cur_big with | none => u_e | some x => x
        target := tgt_prev
        lastEdge := le_prev }
    HasMatchingMinor (runXState st_small es_top) (runXState st_big es_top) := by
  intro st_big st_small
  let st_del : XState H (Option U') (Option W') :=
    { graph := edgeBisubdivide G u_e w_e
      cur := cur_big
      target := some tgt_prev
      lastEdge := st_big.lastEdge }
  have h1 : HasMatchingMinor (runXState st_del es_top) (runXState st_big es_top) :=
    runXState_subgraph st_del st_big es_top (fun _ _ h ↦ Or.inl h) rfl rfl (fun _ _ ↦ rfl)
  have hdeg : HasDegTwoW st_del.graph none (some u_e) none := by
    refine ⟨Option.some_ne_none u_e, fun x ↦ ?_⟩
    cases x with
    | none => simp [st_del, edgeBisubdivide]
    | some x' => simp [st_del, edgeBisubdivide]
  have h2 := runXState_bicontractW st_del es_top none (some u_e) none hdeg
    (Option.some_ne_none tgt_prev) (fun e he ↦ by
      have hne : e ≠ e_step := fun h ↦ he_not_top (h ▸ he)
      dsimp only [st_del, st_big]
      rw [if_neg hne]
      exact Option.some_ne_none _)
  refine HasMatchingMinor.trans (HasMatchingMinor.trans ?_ h2) h1
  refine HasMatchingMinor.iso (Nonempty.some (runXState_iso st_small _ es_top
    { eU := someSubtypeEquiv U', eW := someSubtypeEquiv W', map_adj := fun a b ↦ ?_ } ?_ ?_ ?_))
  · dsimp only [bicontractW, st_del, st_small, someSubtypeEquiv, Equiv.coe_fn_mk, edgeBisubdivide]
    by_cases ha : a = u_e
    · subst ha
      simp only [ite_true, and_true, not_and]
      constructor
      · rintro (⟨h, _⟩ | rfl)
        · exact h
        · exact hadj
      · intro hab
        by_cases hb : b = w_e
        · subst hb; exact Or.inr rfl
        · exact Or.inl ⟨hab, fun _ ↦ hb⟩
    · simp only [Option.some.injEq, ha, ite_false, false_and, not_false_eq_true, and_true]
  · cases cur_big with
    | none => simp [st_small, st_del, mapBicW, someSubtypeEquiv]
    | some x => simp [st_small, st_del, mapBicW, someSubtypeEquiv]
  · rfl
  · intro e he
    have hne : e ≠ e_step := fun h ↦ he_not_top (h ▸ he)
    dsimp only [st_small, st_del, st_big, mapBicW, someSubtypeEquiv]
    simp only [hne, ite_false, reduceCtorEq, dite_false, Prod.mk.injEq, Subtype.mk.injEq, Option.some.injEq]
    exact ⟨rfl, rfl⟩

/-- Helper: for any edge e and any list es, the U-endpoint of lastEdge e in buildPartialXAug H a₀ es
    is just embedIter es.length e.1.1! -/
theorem buildPartialXAug_lastEdge_fst {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (a₀ : U) (es : List (Edge H)) (e : Edge H) :
    ((buildPartialXAug H a₀ es).lastEdge e).1 = embedIter es.length e.1.1 := by
  induction es with
  | nil => rfl
  | cons e' es' ih =>
    dsimp only [buildPartialXAug, List.length_cons, embedIter]
    split_ifs with h
    · subst h; exact congrArg some ih
    · exact congrArg some ih

/-- Top-edge minor: for ANY non-empty X-augmentation (e_top :: es_rest),
    addEdge H e_top.1.1 v is a matching minor of xAugGraph H a₀ (e_top :: es_rest) v! -/
theorem xAug_top_edge_minor {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (a₀ : U) (v : W) (e_top : Edge H) (es_rest : List (Edge H)) :
    HasMatchingMinor (addEdge H e_top.1.1 v) (xAugGraph H a₀ (e_top :: es_rest) v) := by
  let st_rest := xStateOfPartial H a₀ es_rest v
  have hadj_top := buildPartialXAug_lastEdge_adj H a₀ es_rest e_top
  have h1 : HasMatchingMinor
      (addEdge st_rest.graph (st_rest.lastEdge e_top).1 st_rest.target)
      (xAugGraph H a₀ (e_top :: es_rest) v) :=
    runXState_undo_step st_rest.graph (st_rest.lastEdge e_top).1 (st_rest.lastEdge e_top).2
      hadj_top st_rest.cur none st_rest.target st_rest.lastEdge e_top [] (by simp)
  refine HasMatchingMinor.trans ?_ h1
  have hfst : (st_rest.lastEdge e_top).1 = embedIter es_rest.length e_top.1.1 :=
    buildPartialXAug_lastEdge_fst H a₀ es_rest e_top
  rw [hfst]
  dsimp only [st_rest, xStateOfPartial]
  clear h1 hadj_top hfst st_rest
  induction es_rest with
  | nil => exact HasMatchingMinor.iso (bipGraphIso_refl _)
  | cons e' es' ih =>
    let st' := xStateOfPartial H a₀ es' v
    have hadj' := buildPartialXAug_lastEdge_adj H a₀ es' e'
    have hstep : HasMatchingMinor
        (addEdge st'.graph (embedIter es'.length e_top.1.1) st'.target)
        (addEdge (xStateOfPartial H a₀ (e' :: es') v).graph
          (embedIter (e' :: es').length e_top.1.1)
          (xStateOfPartial H a₀ (e' :: es') v).target) :=
      runXState_undo_step st'.graph (st'.lastEdge e').1 (st'.lastEdge e').2
        hadj' st'.cur (some (embedIter es'.length e_top.1.1)) st'.target st'.lastEdge e' [] (by simp)
    exact HasMatchingMinor.trans ih hstep


/-- RST (4.7) Reduction R1: adjacent duplicate edge e :: e can be dropped whenever e.1.1 ≠ a₀!
    Works for ANY es_top and es_bot. -/
theorem xAug_R1 {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (a₀ : U) (v : W)
    (es_top es_bot : List (Edge H)) (e : Edge H) (hne_a₀ : e.1.1 ≠ a₀) :
    HasMatchingMinor
      (xAugGraph H a₀ (es_top ++ es_bot) v)
      (xAugGraph H a₀ (es_top ++ e :: e :: es_bot) v) := by
  rcases xAugGraph_append_iso H a₀ es_top es_bot v with ⟨hL⟩
  rcases xAugGraph_append_iso H a₀ es_top (e :: e :: es_bot) v with ⟨hR⟩
  refine HasMatchingMinor.trans (HasMatchingMinor.iso hL)
    (HasMatchingMinor.trans ?_ (HasMatchingMinor.iso (bipGraphIso_symm hR)))
  let st₀ := xStateOfPartial H a₀ es_bot v
  let st₂ := xStateOfPartial H a₀ (e :: e :: es_bot) v
  let u₀ := (st₀.lastEdge e).1
  let w₀ := (st₀.lastEdge e).2
  have hadj₀ : st₀.graph.adj u₀ w₀ := buildPartialXAug_lastEdge_adj H a₀ es_bot e
  have hcur_ne_u₀ : st₀.cur ≠ u₀ := by
    cases es_bot with
    | nil => exact hne_a₀.symm
    | cons _ _ =>
      dsimp only [st₀, u₀, xStateOfPartial]
      rw [buildPartialXAug_lastEdge_fst]
      dsimp only [buildPartialXAug, List.length_cons, embedIter]
      exact (Option.some_ne_none _).symm
  let st_del : XState H (Option (Option (IterOption es_bot.length U)))
                        (Option (Option (IterOption es_bot.length W))) :=
    { graph :=
        { adj := fun a b ↦ st₂.graph.adj a b ∧
            ¬(a = some none ∧ b = some none) ∧ ¬(a = none ∧ b = none)
          decAdj := fun _ _ ↦ inferInstance }
      cur := st₂.cur
      target := st₂.target
      lastEdge := st₂.lastEdge }
  have hsub : HasMatchingMinor (runXState st_del es_top) (runXState st₂ es_top) :=
    runXState_subgraph st_del st₂ es_top (fun _ _ h ↦ h.1) rfl rfl (fun _ _ ↦ rfl)
  -- Step 1: Bicontract W-vertex w₁ = some none (neighbors some (some st₀.cur) and none):
  have hdegW : HasDegTwoW st_del.graph (some none) (some (some st₀.cur)) none := by
    refine ⟨by simp, fun a ↦ ?_⟩
    dsimp only [st_del, st₂, st₀, xStateOfPartial, buildPartialXAug, addEdge, edgeBisubdivide]
    rcases a with _ | _ | a'
    · simp
    · simp
    · simp only [ite_true, Option.some.injEq, reduceCtorEq, and_false, or_false, and_true,
        not_false_eq_true, false_and, not_true_eq_false]
      constructor
      · rintro ⟨(h | h), hne⟩
        · exact absurd (congrArg some h) hne
        · exact Option.some.inj h
      · rintro rfl
        exact ⟨Or.inr rfl, fun h ↦ hcur_ne_u₀ (Option.some.inj h)⟩
  have hbicW := runXState_bicontractW st_del es_top (some none) (some (some st₀.cur)) none hdegW
    (by simp [st_del, st₂, xStateOfPartial, embedIter])
    (fun e' _ ↦ by
      dsimp only [st_del, st₂, xStateOfPartial, buildPartialXAug]
      split_ifs <;> simp)
  let hneW : (some (some st₀.cur) : Option (Option (IterOption es_bot.length U))) ≠ none := by simp
  let st_W : XState H { x : Option (Option (IterOption es_bot.length U)) // x ≠ none }
                      { y : Option (Option (IterOption es_bot.length W)) // y ≠ some none } :=
    { graph := bicontractW st_del.graph (some none) (some (some st₀.cur)) none
      cur := mapBicW (some (some st₀.cur)) none hneW st_del.cur
      target := ⟨st_del.target, by simp [st_del, st₂, xStateOfPartial, embedIter]⟩
      lastEdge := fun e' ↦
        (mapBicW (some (some st₀.cur)) none hneW (st_del.lastEdge e').1,
         if hw : (st_del.lastEdge e').2 = some none then
           ⟨st_del.target, by simp [st_del, st₂, xStateOfPartial, embedIter]⟩
         else ⟨(st_del.lastEdge e').2, hw⟩) }
  -- Step 2: Bicontract U-vertex u₁ = ⟨some none, _⟩ (neighbors ⟨some (some w₀), _⟩ and ⟨none, _⟩):
  have hdegU : HasDegTwoU st_W.graph ⟨some none, by simp⟩ ⟨some (some w₀), by simp⟩ ⟨none, by simp⟩ := by
    refine ⟨by simp, fun b ↦ ?_⟩
    rcases b with ⟨_ | _ | b', hb⟩
    · simp [st_W, bicontractW, st_del, st₂, st₀, xStateOfPartial, buildPartialXAug, addEdge, edgeBisubdivide]
    · exact absurd rfl hb
    · simp [st_W, bicontractW, st_del, st₂, st₀, xStateOfPartial, buildPartialXAug, addEdge, edgeBisubdivide, w₀]
  have hbicU := runXState_bicontractU st_W es_top ⟨some none, by simp⟩ ⟨some (some w₀), by simp⟩ ⟨none, by simp⟩ hdegU
    (by simp [st_W, st_del, st₂, xStateOfPartial, buildPartialXAug, mapBicW])
    (fun e' _ ↦ by
      dsimp only [st_W, st_del, st₂, xStateOfPartial, buildPartialXAug, mapBicW]
      split_ifs <;> simp)
  refine HasMatchingMinor.trans (HasMatchingMinor.trans (HasMatchingMinor.trans ?_ hbicU) hbicW) hsub
  let eU : IterOption es_bot.length U ≃
      { x : { x : Option (Option (IterOption es_bot.length U)) // x ≠ none } //
        x ≠ ⟨some none, by simp⟩ } :=
    { toFun := fun a ↦ ⟨⟨some (some a), by simp⟩, by simp⟩
      invFun := fun x ↦ match x with
        | ⟨⟨some (some a), _⟩, _⟩ => a
        | ⟨⟨some none, _⟩, h⟩ => absurd rfl h
        | ⟨⟨none, h⟩, _⟩ => absurd rfl h
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ by
        rcases x with ⟨⟨_ | _ | a, h1⟩, h2⟩
        · exact absurd rfl h1
        · exact absurd rfl h2
        · rfl }
  let eW : IterOption es_bot.length W ≃
      { y : { y : Option (Option (IterOption es_bot.length W)) // y ≠ some none } //
        y ≠ ⟨none, by simp⟩ } :=
    { toFun := fun b ↦ ⟨⟨some (some b), by simp⟩, by simp⟩
      invFun := fun y ↦ match y with
        | ⟨⟨some (some b), _⟩, _⟩ => b
        | ⟨⟨some none, h⟩, _⟩ => absurd rfl h
        | ⟨⟨none, _⟩, h⟩ => absurd rfl h
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ by
        rcases y with ⟨⟨_ | _ | b, h1⟩, h2⟩
        · exact absurd rfl h2
        · exact absurd rfl h1
        · rfl }
  refine HasMatchingMinor.iso (Nonempty.some (runXState_iso st₀ _ es_top
    { eU := eU, eW := eW, map_adj := fun a b ↦ ?_ } ?_ ?_ ?_))
  · show (bicontractU st_W.graph ⟨some none, by simp⟩ ⟨some (some w₀), by simp⟩ ⟨none, by simp⟩).adj (eU a) (eW b) ↔ st₀.graph.adj a b
    dsimp only [bicontractU, BipGraph.dual, st_W, bicontractW, st_del, st₂, st₀, xStateOfPartial,
      buildPartialXAug, addEdge, edgeBisubdivide, eU, eW, Equiv.coe_fn_mk, u₀, w₀]
    by_cases hb : b = ((buildPartialXAug H a₀ es_bot).lastEdge e).2
    · subst hb
      by_cases ha : a = ((buildPartialXAug H a₀ es_bot).lastEdge e).1
      · subst ha
        simp only [hadj₀, u₀, w₀, ite_true, iff_true, Option.some.injEq, reduceCtorEq,
          Subtype.mk.injEq, and_false, false_and, or_false, not_false_eq_true, and_true,
          not_true_eq_false]
        split_ifs with h
        · exact absurd h.symm hcur_ne_u₀
        · simp; exact hadj₀
      · by_cases hc : a = (buildPartialXAug H a₀ es_bot).cur
        · subst hc; simp [ha]
        · simp [ha, hc]
    · have hneW' : (⟨some (some b), by simp⟩ : { y : Option (Option (IterOption es_bot.length W)) // y ≠ some none }) ≠
          ⟨some (some ((buildPartialXAug H a₀ es_bot).lastEdge e).2), by simp⟩ :=
        fun h ↦ hb (Option.some.inj (Option.some.inj (congrArg Subtype.val h)))
      by_cases hc : a = (buildPartialXAug H a₀ es_bot).cur
      · subst hc; simp [hb, hneW']
      · simp [hc, hb, hneW']
  · simp [st₀, st_W, st_del, st₂, xStateOfPartial, buildPartialXAug, mapBicW, eU]
  · simp [st₀, st_W, st_del, st₂, xStateOfPartial, buildPartialXAug, mapBicW, eW, embedIter]
  · intro e' _
    dsimp only [st₀, st_W, st_del, st₂, xStateOfPartial, buildPartialXAug, mapBicW, eU, eW, Equiv.coe_fn_mk]
    by_cases he : e' = e
    · subst he
      simp [u₀, w₀]; rfl
    · simp [he]

/-- RST (4.9) Reduction R3: if w₁ has degree 2 in H (neighbors a₀, u₁), e₁ = (u₁, w₁),
    v ≠ w₁, and ∀ e ∈ es₁, e.val.2 ≠ w₁, then xAugGraph H a₀ es₁ v is a matching minor of
    xAugGraph H a₀ (es₁ ++ [e₁]) v. -/
theorem xAug_R3 {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (a₀ : U) (v : W) (es₁ : List (Edge H))
    (e₁ : Edge H) (u₁ : U) (w₁ : W)
    (he₁ : e₁.val = (u₁, w₁))
    (hdeg : HasDegTwoW H w₁ a₀ u₁)
    (hv : v ≠ w₁)
    (hlast : ∀ e ∈ es₁, e ≠ e₁ → e.val.2 ≠ w₁) :
    HasMatchingMinor (xAugGraph H a₀ es₁ v) (xAugGraph H a₀ (es₁ ++ [e₁]) v) := by
  rcases xAugGraph_append_iso H a₀ es₁ [e₁] v with ⟨hR⟩
  have hL' := xAugGraph_append_iso H a₀ es₁ [] v
  rw [List.append_nil] at hL'
  rcases hL' with ⟨hL⟩
  refine HasMatchingMinor.trans (HasMatchingMinor.iso hL)
    (HasMatchingMinor.trans ?_ (HasMatchingMinor.iso (bipGraphIso_symm hR)))
  let st₁ := xStateOfPartial H a₀ [e₁] v
  let st₀ := xStateOfPartial H a₀ [] v
  have hdeg₁ : HasDegTwoW st₁.graph (some w₁) (some a₀) none := by
    refine ⟨Option.some_ne_none a₀, fun u ↦ ?_⟩
    dsimp only [st₁, xStateOfPartial, buildPartialXAug, addEdge, edgeBisubdivide]
    rw [he₁]
    cases u with
    | none => simp
    | some u' =>
      simp only [Option.some.injEq, reduceCtorEq, and_false, or_false, and_true]
      constructor
      · rintro ⟨h1, hne⟩
        rcases (hdeg.2 u').mp h1 with rfl | rfl
        · rfl
        · exact absurd rfl hne
      · intro hu'
        have hu'' : u' = a₀ := Option.some.inj hu'
        rw [hu'']
        exact ⟨(hdeg.2 a₀).mpr (Or.inl rfl), hdeg.1⟩
  have hbic := runXState_bicontractW st₁ es₁ (some w₁) (some a₀) none hdeg₁
    (fun h ↦ hv (Option.some.inj h))
    (fun e he ↦ by
      dsimp only [st₁, xStateOfPartial, buildPartialXAug]
      split_ifs with heq
      · exact (Option.some_ne_none _).symm
      · exact fun h ↦ hlast e he heq (Option.some.inj h))
  refine HasMatchingMinor.trans ?_ hbic
  let eW : W ≃ { y : Option W // y ≠ some w₁ } :=
    { toFun := fun w ↦ if hw : w = w₁ then ⟨none, by simp⟩ else ⟨some w, fun h ↦ hw (Option.some.inj h)⟩
      invFun := fun y ↦ match y with
        | ⟨none, _⟩ => w₁
        | ⟨some w, _⟩ => w
      left_inv := fun w ↦ by by_cases hw : w = w₁ <;> simp [hw]
      right_inv := fun y ↦ by
        rcases y with ⟨_ | w, h⟩
        · simp
        · have hw : w ≠ w₁ := fun hw ↦ h (congrArg some hw)
          simp [hw] }
  refine HasMatchingMinor.iso (Nonempty.some (runXState_iso st₀ _ es₁
    { eU := someSubtypeEquiv U, eW := eW, map_adj := fun a b ↦ ?_ } ?_ ?_ ?_))
  · dsimp only [bicontractW, st₁, st₀, xStateOfPartial, buildPartialXAug, addEdge, edgeBisubdivide,
      someSubtypeEquiv, eW, Equiv.coe_fn_mk]
    rw [he₁]
    by_cases hb : b = w₁
    · subst hb
      simp only [dite_true]
      by_cases ha : a = a₀
      · subst ha; simp [hdeg.2]
      · simp only [Option.some.injEq, ha, ite_false, reduceCtorEq, and_false, or_false]
        rw [hdeg.2 a]; simp [ha]
    · simp only [dite_eq_right_of_eq_false (eq_false hb)]
      by_cases ha : a = a₀
      · subst ha
        simp only [ite_true, Option.some.injEq, hb, and_false, not_false_eq_true, and_true,
          reduceCtorEq, or_false]
      · simp [ha, hb]
  · simp [st₀, st₁, xStateOfPartial, buildPartialXAug, mapBicW, someSubtypeEquiv]
  · dsimp only [st₀, st₁, xStateOfPartial, buildPartialXAug, eW, Equiv.coe_fn_mk]
    simp [hv, embedIter]
  · intro e he
    by_cases heq : e = e₁
    · subst heq
      dsimp only [st₀, st₁, xStateOfPartial, buildPartialXAug, mapBicW, someSubtypeEquiv, eW, Equiv.coe_fn_mk]
      simp [he₁]
    · have hne_w : e.val.2 ≠ w₁ := hlast e he heq
      dsimp only [st₀, st₁, xStateOfPartial, buildPartialXAug, mapBicW, someSubtypeEquiv, eW, Equiv.coe_fn_mk]
      simp [heq, hne_w]

/-- RST (4.9) Reduction R4: if w₁ has degree 3 in H (neighbors a₀, x, u₁ with a₀, x, u₁ distinct),
    e₁ = (u₁, w₁), v ≠ w₁, and ∀ e ∈ es₁, e.val.2 ≠ w₁, then xAugGraph H x es₁ v is a matching minor
    of xAugGraph H a₀ (es₁ ++ [e₁]) v. -/
theorem xAug_R4 {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (a₀ x : U) (v : W) (es₁ : List (Edge H))
    (e₁ : Edge H) (u₁ : U) (w₁ : W)
    (he₁ : e₁.val = (u₁, w₁))
    (hax : a₀ ≠ x) (hxu : x ≠ u₁)
    (hdeg3 : ∀ u, H.adj u w₁ ↔ u = a₀ ∨ u = x ∨ u = u₁)
    (hv : v ≠ w₁)
    (hlast : ∀ e ∈ es₁, e ≠ e₁ → e.val.2 ≠ w₁) :
    HasMatchingMinor (xAugGraph H x es₁ v) (xAugGraph H a₀ (es₁ ++ [e₁]) v) := by
  rcases xAugGraph_append_iso H a₀ es₁ [e₁] v with ⟨hR⟩
  have hL' := xAugGraph_append_iso H x es₁ [] v
  rw [List.append_nil] at hL'
  rcases hL' with ⟨hL⟩
  refine HasMatchingMinor.trans (HasMatchingMinor.iso hL)
    (HasMatchingMinor.trans ?_ (HasMatchingMinor.iso (bipGraphIso_symm hR)))
  let st₁ := xStateOfPartial H a₀ [e₁] v
  let st₀ := xStateOfPartial H x [] v
  let st_del : XState H (Option U) (Option W) :=
    { graph := { adj := fun a b ↦ st₁.graph.adj a b ∧ ¬(a = some a₀ ∧ b = some w₁),
                 decAdj := fun _ _ ↦ inferInstance }
      cur := st₁.cur
      target := st₁.target
      lastEdge := st₁.lastEdge }
  have hsub : HasMatchingMinor (runXState st_del es₁) (runXState st₁ es₁) :=
    runXState_subgraph st_del st₁ es₁ (fun _ _ h ↦ h.1) rfl rfl (fun _ _ ↦ rfl)
  have hdeg₁ : HasDegTwoW st_del.graph (some w₁) (some x) none := by
    refine ⟨Option.some_ne_none x, fun u ↦ ?_⟩
    dsimp only [st_del, st₁, xStateOfPartial, buildPartialXAug, addEdge, edgeBisubdivide]
    rw [he₁]
    cases u with
    | none => simp
    | some u' =>
      simp only [Option.some.injEq, reduceCtorEq, and_false, or_false, and_true]
      constructor
      · rintro ⟨⟨h1, hne1⟩, hne2⟩
        rcases (hdeg3 u').mp h1 with rfl | rfl | rfl
        · exact absurd rfl hne2
        · rfl
        · exact absurd rfl hne1
      · intro hu'
        rw [hu']
        exact ⟨⟨(hdeg3 x).mpr (Or.inr (Or.inl rfl)), hxu⟩, hax.symm⟩
  have hbic := runXState_bicontractW st_del es₁ (some w₁) (some x) none hdeg₁
    (fun h ↦ hv (Option.some.inj h))
    (fun e he ↦ by
      dsimp only [st_del, st₁, xStateOfPartial, buildPartialXAug]
      split_ifs with heq
      · exact (Option.some_ne_none _).symm
      · exact fun h ↦ hlast e he heq (Option.some.inj h))
  refine HasMatchingMinor.trans (HasMatchingMinor.trans ?_ hbic) hsub
  let eW : W ≃ { y : Option W // y ≠ some w₁ } :=
    { toFun := fun w ↦ if hw : w = w₁ then ⟨none, by simp⟩ else ⟨some w, fun h ↦ hw (Option.some.inj h)⟩
      invFun := fun y ↦ match y with
        | ⟨none, _⟩ => w₁
        | ⟨some w, _⟩ => w
      left_inv := fun w ↦ by by_cases hw : w = w₁ <;> simp [hw]
      right_inv := fun y ↦ by
        rcases y with ⟨_ | w, h⟩
        · simp
        · have hw : w ≠ w₁ := fun hw ↦ h (congrArg some hw)
          simp [hw] }
  refine HasMatchingMinor.iso (Nonempty.some (runXState_iso st₀ _ es₁
    { eU := someSubtypeEquiv U, eW := eW, map_adj := fun a b ↦ ?_ } ?_ ?_ ?_))
  · dsimp only [bicontractW, st_del, st₁, st₀, xStateOfPartial, buildPartialXAug, addEdge, edgeBisubdivide,
      someSubtypeEquiv, eW, Equiv.coe_fn_mk]
    rw [he₁]
    by_cases hb : b = w₁
    · subst hb
      simp only [dite_true]
      by_cases ha : a = x
      · subst ha; simp [hdeg3]
      · simp only [Option.some.injEq, ha, ite_false, reduceCtorEq, and_false, not_false_eq_true, and_true, or_false]
        rw [hdeg3 a]
        constructor
        · rintro (h | h)
          · exact Or.inr (Or.inr h)
          · exact Or.inl (Option.some.inj h)
        · rintro (rfl | rfl | rfl)
          · exact Or.inr rfl
          · exact absurd rfl ha
          · exact Or.inl rfl
    · simp only [dite_eq_right_of_eq_false (eq_false hb)]
      by_cases ha : a = x
      · subst ha
        simp only [ite_true, Option.some.injEq, hb, and_false, not_false_eq_true, and_true,
          reduceCtorEq, or_false]
      · simp [ha, hb]
  · simp [st₀, st_del, st₁, xStateOfPartial, buildPartialXAug, mapBicW, someSubtypeEquiv]
  · dsimp only [st₀, st_del, st₁, xStateOfPartial, buildPartialXAug, eW, Equiv.coe_fn_mk]
    simp [hv, embedIter]
  · intro e he
    by_cases heq : e = e₁
    · subst heq
      dsimp only [st₀, st_del, st₁, xStateOfPartial, buildPartialXAug, mapBicW, someSubtypeEquiv, eW, Equiv.coe_fn_mk]
      simp [he₁]
    · have hne_w : e.val.2 ≠ w₁ := hlast e he heq
      dsimp only [st₀, st_del, st₁, xStateOfPartial, buildPartialXAug, mapBicW, someSubtypeEquiv, eW, Equiv.coe_fn_mk]
      simp [heq, hne_w]


/-- RST (4.7) Reduction R2 at the bottom two edges:
    if w₀ has degree 3 in H (neighbors a₀, u₁, u₂ distinct), e₁ = (u₁, w₀), e₂ = (u₂, w₀),
    v ≠ w₀, and no other edge in es_top has W-endpoint w₀ (i.e. ∀ e ∈ es_top, e ≠ e₁ → e ≠ e₂ → e.val.2 ≠ w₀),
    then xAugGraph H a₀ es_top v is a matching minor of xAugGraph H a₀ (es_top ++ [e₂, e₁]) v! -/
theorem xAug_R2 {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (a₀ : U) (v : W)
    (es_top : List (Edge H)) (e₁ e₂ : Edge H) (u₁ u₂ : U) (w₀ : W)
    (he₁ : e₁.val = (u₁, w₀)) (he₂ : e₂.val = (u₂, w₀))
    (ha1 : a₀ ≠ u₁) (ha2 : a₀ ≠ u₂) (h12 : u₁ ≠ u₂)
    (hdeg3 : ∀ u, H.adj u w₀ ↔ u = a₀ ∨ u = u₁ ∨ u = u₂)
    (hv : v ≠ w₀)
    (hlast : ∀ e ∈ es_top, e ≠ e₁ → e ≠ e₂ → e.val.2 ≠ w₀) :
    HasMatchingMinor
      (xAugGraph H a₀ es_top v)
      (xAugGraph H a₀ (es_top ++ [e₂, e₁]) v) := by
  have he12 : e₁ ≠ e₂ := fun h ↦ h12 (by have := congrArg (fun x : Edge H ↦ x.val.1) h; rw [he₁, he₂] at this; exact this)
  have hL' := xAugGraph_append_iso H a₀ es_top [] v
  rw [List.append_nil] at hL'
  rcases hL' with ⟨hL⟩
  rcases xAugGraph_append_iso H a₀ es_top [e₂, e₁] v with ⟨hR⟩
  refine HasMatchingMinor.trans (HasMatchingMinor.iso hL)
    (HasMatchingMinor.trans ?_ (HasMatchingMinor.iso (bipGraphIso_symm hR)))
  let st₀ := xStateOfPartial H a₀ [] v
  let st₂ := xStateOfPartial H a₀ [e₂, e₁] v
  -- Delete edges (some none, some (some w₀)) [i.e. (u₁', w₀)] and (some (some a₀), some none) [i.e. (a₀, w₁')]
  let st_del : XState H (Option (Option U)) (Option (Option W)) :=
    { graph :=
        { adj := fun a b ↦ st₂.graph.adj a b ∧
            ¬(a = some none ∧ b = some (some w₀)) ∧ ¬(a = some (some a₀) ∧ b = some none)
          decAdj := fun _ _ ↦ inferInstance }
      cur := st₂.cur
      target := st₂.target
      lastEdge := st₂.lastEdge }
  have hsub : HasMatchingMinor (runXState st_del es_top) (runXState st₂ es_top) :=
    runXState_subgraph st_del st₂ es_top (fun _ _ h ↦ h.1) rfl rfl (fun _ _ ↦ rfl)
  -- Step 1: Bicontract W-vertex some (some w₀) (degree 2: neighbors some (some a₀) and none)
  have hdegW : HasDegTwoW st_del.graph (some (some w₀)) (some (some a₀)) none := by
    refine ⟨by simp, fun a ↦ ?_⟩
    dsimp only [st_del, st₂, xStateOfPartial, buildPartialXAug, addEdge, edgeBisubdivide]
    simp only [he₁, he₂, he12.symm, ite_false]
    rcases a with _ | _ | a'
    · simp
    · simp
    · simp only [Option.some.injEq, reduceCtorEq, and_false, or_false, and_true,
        not_false_eq_true, false_and]
      constructor
      · rintro ⟨⟨h1, hne1⟩, hne2⟩
        rcases (hdeg3 a').mp h1 with rfl | rfl | rfl
        · rfl
        · exact absurd rfl hne1
        · exact absurd rfl hne2
      · intro ha'; rw [ha']
        exact ⟨⟨(hdeg3 a₀).mpr (Or.inl rfl), ha1⟩, fun h ↦ ha2 (Option.some.inj h)⟩
  have hbicW := runXState_bicontractW st_del es_top (some (some w₀)) (some (some a₀)) none hdegW
    (fun h ↦ hv (Option.some.inj (Option.some.inj h)))
    (fun e he ↦ by
      dsimp only [st_del, st₂, xStateOfPartial, buildPartialXAug]
      by_cases h2 : e = e₂
      · simp [h2]
      · by_cases h1 : e = e₁
        · simp [h1, h2, he12]
        · simp only [h2, h1, ite_false]
          exact fun h ↦ hlast e he h1 h2 (Option.some.inj (Option.some.inj h)))
  let hneW : (some (some a₀) : Option (Option U)) ≠ none := by simp
  let st_W : XState H { x : Option (Option U) // x ≠ none }
                      { y : Option (Option W) // y ≠ some (some w₀) } :=
    { graph := bicontractW st_del.graph (some (some w₀)) (some (some a₀)) none
      cur := mapBicW (some (some a₀)) none hneW st_del.cur
      target := ⟨st_del.target, fun h ↦ hv (Option.some.inj (Option.some.inj h))⟩
      lastEdge := fun e' ↦
        (mapBicW (some (some a₀)) none hneW (st_del.lastEdge e').1,
         if hw : (st_del.lastEdge e').2 = some (some w₀) then
           ⟨st_del.target, fun h ↦ hv (Option.some.inj (Option.some.inj h))⟩
         else ⟨(st_del.lastEdge e').2, hw⟩) }
  -- Step 2: Bicontract U-vertex ⟨some none, _⟩ (u₁', degree 2: neighbors ⟨none, _⟩ [w₂'] and ⟨some none, _⟩ [w₁'])
  have hdegU : HasDegTwoU st_W.graph ⟨some none, by simp⟩ ⟨none, by simp⟩ ⟨some none, by simp⟩ := by
    refine ⟨by simp, fun b ↦ ?_⟩
    rcases b with ⟨_ | _ | b', hb⟩
    · simp [st_W, bicontractW, st_del, st₂, xStateOfPartial, buildPartialXAug, addEdge, edgeBisubdivide, he₁, he₂, he12.symm]
    · simp [st_W, bicontractW, st_del, st₂, xStateOfPartial, buildPartialXAug, addEdge, edgeBisubdivide, he₁, he₂, he12.symm]
    · have hbw : b' ≠ w₀ := fun h ↦ hb (by rw [h])
      simp [st_W, bicontractW, st_del, st₂, xStateOfPartial, buildPartialXAug, addEdge, edgeBisubdivide, he₁, he₂, he12.symm, hbw]
  have hbicU := runXState_bicontractU st_W es_top ⟨some none, by simp⟩ ⟨none, by simp⟩ ⟨some none, by simp⟩ hdegU
    (by simp [st_W, st_del, st₂, xStateOfPartial, buildPartialXAug, mapBicW])
    (fun e' _ ↦ by
      dsimp only [st_W, st_del, st₂, xStateOfPartial, buildPartialXAug, mapBicW]
      split_ifs <;> simp)
  refine HasMatchingMinor.trans (HasMatchingMinor.trans (HasMatchingMinor.trans ?_ hbicU) hbicW) hsub
  -- Step 3: Exact isomorphism with st₀ (w₀ maps to ⟨none, _⟩ [w₂'], all other w map to ⟨some (some w), _⟩)!
  let eU : U ≃
      { x : { x : Option (Option U) // x ≠ none } //
        x ≠ ⟨some none, by simp⟩ } :=
    { toFun := fun a ↦ ⟨⟨some (some a), by simp⟩, by simp⟩
      invFun := fun x ↦ match x with
        | ⟨⟨some (some a), _⟩, _⟩ => a
        | ⟨⟨some none, _⟩, h⟩ => absurd rfl h
        | ⟨⟨none, h⟩, _⟩ => absurd rfl h
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ by
        rcases x with ⟨⟨_ | _ | a, h1⟩, h2⟩
        · exact absurd rfl h1
        · exact absurd rfl h2
        · rfl }
  let eW : W ≃
      { y : { y : Option (Option W) // y ≠ some (some w₀) } //
        y ≠ ⟨some none, by simp⟩ } :=
    { toFun := fun w ↦ if hw : w = w₀ then ⟨⟨none, by simp⟩, by simp⟩
                       else ⟨⟨some (some w), fun h ↦ hw (Option.some.inj (Option.some.inj h))⟩, by simp⟩
      invFun := fun y ↦ match y with
        | ⟨⟨none, _⟩, _⟩ => w₀
        | ⟨⟨some (some w), _⟩, _⟩ => w
        | ⟨⟨some none, _⟩, h⟩ => absurd rfl h
      left_inv := fun w ↦ by by_cases hw : w = w₀ <;> simp [hw]
      right_inv := fun y ↦ by
        rcases y with ⟨⟨_ | _ | w, h1⟩, h2⟩
        · simp
        · exact absurd rfl h2
        · have hw : w ≠ w₀ := fun h ↦ h1 (by rw [h])
          simp [hw] }
  refine HasMatchingMinor.iso (Nonempty.some (runXState_iso st₀ _ es_top
    { eU := eU, eW := eW, map_adj := fun a b ↦ ?_ } ?_ ?_ ?_))
  · show (bicontractU st_W.graph ⟨some none, by simp⟩ ⟨none, by simp⟩ ⟨some none, by simp⟩).adj (eU a) (eW b) ↔ st₀.graph.adj a b
    dsimp only [bicontractU, BipGraph.dual, st_W, bicontractW, st_del, st₂, st₀, xStateOfPartial,
      buildPartialXAug, addEdge, edgeBisubdivide, eU, eW, Equiv.coe_fn_mk]
    simp only [he₁, he₂, he12.symm, ite_false]
    by_cases hb : b = w₀
    · subst hb
      simp only [dite_true, ite_true, reduceCtorEq, Option.some.injEq, Subtype.mk.injEq,
        and_false, false_and, or_false, not_false_eq_true, and_true]
      rw [hdeg3 a]
      by_cases ha : a = a₀
      · subst ha; simp [ha1, ha2]
      · simp [ha]; tauto
    · simp only [dite_eq_right_of_eq_false (eq_false hb)]
      have hneW' : (⟨some (some b), fun h ↦ hb (Option.some.inj (Option.some.inj h))⟩ :
          { y : Option (Option W) // y ≠ some (some w₀) }) ≠ ⟨none, by simp⟩ := by simp
      by_cases ha : a = a₀
      · subst ha; simp [hb, hneW']
      · simp [ha, hb, hneW']
  · simp [st₀, st_W, st_del, st₂, xStateOfPartial, buildPartialXAug, mapBicW, eU]
  · dsimp only [st₀, st_W, st_del, st₂, xStateOfPartial, buildPartialXAug, mapBicW, eW, Equiv.coe_fn_mk]
    simp [hv, embedIter]
  · intro e' he'
    dsimp only [st₀, st_W, st_del, st₂, xStateOfPartial, buildPartialXAug, mapBicW, eU, eW, Equiv.coe_fn_mk]
    by_cases h2 : e' = e₂
    · subst h2; simp [he₂, he12.symm]
    · by_cases h1 : e' = e₁
      · subst h1; simp [he₁, he12]
      · have hnw : e'.val.2 ≠ w₀ := hlast e' he' h1 h2
        simp [h1, h2, hnw]


/-! ## Section 7: Concrete Heawood Splitter Proof (RST 1999, §§5–6) -/

/-! ### Part 7A: Degree-4 lifting (RST 4.2 for one degree-4 W-vertex) -/

def HasOneDegFourW {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (w_star : W) : Prop :=
  (∀ u : U, (Finset.univ.filter (fun w ↦ H.adj u w)).card ≤ 3) ∧
  (∀ w : W, w ≠ w_star → (Finset.univ.filter (fun u ↦ H.adj u w)).card ≤ 3) ∧
  (Finset.univ.filter (fun u ↦ H.adj u w_star)).card ≤ 4

/-- Dual of lift_conformal_bicontractW_deg4 for bicontractU. -/
theorem lift_conformal_bicontractU_deg4 {U_K W_K U W : Type}
    [Fintype U_K] [Fintype W_K] [DecidableEq U_K] [DecidableEq W_K]
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {K : BipGraph U_K W_K} {G : BipGraph U W} {u₀ : U} {w₁ w₂ : W}
    (hdegW : ∀ w : W_K, (Finset.univ.filter (fun u ↦ K.adj u w)).card ≤ 4)
    (hdegG : HasDegTwoU G u₀ w₁ w₂)
    (cs : ConformalSubgraph K (bicontractU G u₀ w₁ w₂)) :
    Nonempty (ConformalSubgraph K G) ∨
    (∃ (x : U_K) (y : W_K), K.adj x y ∧
      Nonempty (ConformalSubgraph (edgeBisubdivide K x y) G)) ∨
    (∃ (y₀ : W_K) (x₁ x₂ : U_K),
      (Finset.univ.filter (fun u ↦ K.adj u y₀)).card = 4 ∧
      x₁ ≠ x₂ ∧ K.adj x₁ y₀ ∧ K.adj x₂ y₀ ∧
      Nonempty (ConformalSubgraph (splitW K y₀ x₁ x₂) G)) := by
  have hdegKd : ∀ w : W_K, (Finset.univ.filter (fun u ↦ K.dual.adj w u)).card ≤ 4 := hdegW
  have hdegGd : HasDegTwoW G.dual u₀ w₁ w₂ := hdegG
  have csd : ConformalSubgraph K.dual (bicontractW G.dual u₀ w₁ w₂) := conformalSubgraph_dual cs
  rcases lift_conformal_bicontractW_deg4 hdegKd hdegGd csd with
    hcs | ⟨y, x, hKyx, ⟨cs'⟩⟩ | ⟨y₀, x₁, x₂, h4, hne, h1, h2, ⟨cs'⟩⟩
  · rcases hcs with ⟨cs'⟩; exact Or.inl ⟨conformalSubgraph_dual cs'⟩
  · right; left
    refine ⟨x, y, hKyx, ⟨conformalSubgraph_trans
      (conformalSubgraph_of_iso (bipGraphIso_dual (edgeBisubdivide_dual_iso K x y)))
      (conformalSubgraph_dual cs')⟩⟩
  · right; right
    refine ⟨y₀, x₁, x₂, h4, hne, h1, h2, ⟨conformalSubgraph_trans
      (conformalSubgraph_of_iso (show (splitW K y₀ x₁ x₂).Iso (splitU K.dual y₀ x₁ x₂).dual from
        { eU := Equiv.refl _, eW := Equiv.refl _, map_adj := fun a b ↦ by
            rcases a with _ | a <;> rcases b with _ | b <;> rfl }))
      (conformalSubgraph_dual cs')⟩⟩

/-- splitW of a HasOneDegFourW graph at w_star has HasMaxDegLeThree! -/
theorem hasMaxDegLeThree_splitW {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {H : BipGraph U W} {w_star : W} {u₁ u₂ : U}
    (h4 : HasOneDegFourW H w_star) (hne : u₁ ≠ u₂) (h1 : H.adj u₁ w_star) (h2 : H.adj u₂ w_star) :
    HasMaxDegLeThree (splitW H w_star u₁ u₂) := by
  classical
  constructor
  · intro u
    cases u with
    | none =>
      have hsub : Finset.univ.filter (fun w : Option W ↦ (splitW H w_star u₁ u₂).adj none w) ⊆
          {none, some w_star} := by
        intro w hw
        rcases w with _ | w'
        · simp
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          dsimp only [splitW] at hw; rw [hw]; simp
      exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_le_two (by omega))
    | some u' =>
      by_cases hu : u' = u₁ ∨ u' = u₂
      · let f : Option W → W := fun w ↦ match w with | none => w_star | some w' => w'
        have hinj : Set.InjOn f (Finset.univ.filter (fun w : Option W ↦ (splitW H w_star u₁ u₂).adj (some u') w)) := by
          intro a ha b hb hab
          rcases a with _ | a' <;> rcases b with _ | b'
          · rfl
          · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb
            dsimp only [f] at hab; exact absurd ⟨hab.symm, hu⟩ hb.2
          · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha
            dsimp only [f] at hab; exact absurd ⟨hab, hu⟩ ha.2
          · exact congrArg some hab
        have himg : (Finset.univ.filter (fun w : Option W ↦ (splitW H w_star u₁ u₂).adj (some u') w)).image f ⊆
            Finset.univ.filter (fun w : W ↦ H.adj u' w) := by
          intro w hw
          rcases Finset.mem_image.mp hw with ⟨a, ha, rfl⟩
          rcases a with _ | a'
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha.1
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha.1
        calc (Finset.univ.filter (fun w : Option W ↦ (splitW H w_star u₁ u₂).adj (some u') w)).card
            = ((Finset.univ.filter (fun w : Option W ↦ (splitW H w_star u₁ u₂).adj (some u') w)).image f).card :=
                (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.univ.filter (fun w : W ↦ H.adj u' w)).card := Finset.card_le_card himg
          _ ≤ 3 := h4.1 u'
      · have hsub : (Finset.univ.filter (fun w : Option W ↦ (splitW H w_star u₁ u₂).adj (some u') w)) ⊆
            (Finset.univ.filter (fun w : W ↦ H.adj u' w)).image some := by
          intro w hw
          rcases w with _ | w'
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
            exact absurd hw.2 hu
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
            exact Finset.mem_image.mpr ⟨w', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.1⟩, rfl⟩
        exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (h4.1 u'))
  · intro w
    cases w with
    | none =>
      have hsub : Finset.univ.filter (fun u : Option U ↦ (splitW H w_star u₁ u₂).adj u none) ⊆
          {none, some u₁, some u₂} := by
        intro u hu
        rcases u with _ | u'
        · simp
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          dsimp only [splitW] at hu; rcases hu.2 with rfl | rfl <;> simp
      exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two))
    | some w' =>
      by_cases hw : w' = w_star
      · rw [hw]
        let S : Finset U := ((Finset.univ.filter (fun u : U ↦ H.adj u w_star)).erase u₁).erase u₂
        have hsub : Finset.univ.filter (fun u : Option U ↦ (splitW H w_star u₁ u₂).adj u (some w_star)) ⊆
            insert none (S.image some) := by
          intro u hu
          rcases u with _ | u'
          · simp
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            dsimp only [splitW] at hu
            apply Finset.mem_insert_of_mem
            refine Finset.mem_image.mpr ⟨u', ?_, rfl⟩
            have hne1 : u' ≠ u₁ := fun h ↦ hu.2 ⟨rfl, Or.inl h⟩
            have hne2 : u' ≠ u₂ := fun h ↦ hu.2 ⟨rfl, Or.inr h⟩
            simp [S, hne1, hne2, hu.1]
        have hu1_in : u₁ ∈ Finset.univ.filter (fun u : U ↦ H.adj u w_star) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
        have hu2_in : u₂ ∈ (Finset.univ.filter (fun u : U ↦ H.adj u w_star)).erase u₁ :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
        have hScard : S.card + 2 = (Finset.univ.filter (fun u : U ↦ H.adj u w_star)).card := by
          have h1c := Finset.card_erase_add_one hu1_in
          have h2c := Finset.card_erase_add_one hu2_in
          dsimp only [S]; omega
        calc (Finset.univ.filter (fun u : Option U ↦ (splitW H w_star u₁ u₂).adj u (some w_star))).card
            ≤ (insert none (S.image some)).card := Finset.card_le_card hsub
          _ ≤ (S.image some).card + 1 := Finset.card_insert_le _ _
          _ ≤ S.card + 1 := Nat.succ_le_succ Finset.card_image_le
          _ ≤ 3 := by have := h4.2.2; omega
      · have hsub : Finset.univ.filter (fun u : Option U ↦ (splitW H w_star u₁ u₂).adj u (some w')) ⊆
            (Finset.univ.filter (fun u : U ↦ H.adj u w')).image some := by
          intro u hu
          rcases u with _ | u'
          · simp [splitW, hw] at hu
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            exact Finset.mem_image.mpr ⟨u', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.1⟩, rfl⟩
        exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (h4.2.1 w' hw))

/-- Tracking w_star across IsBisubdivision! -/
theorem exists_w_star_of_isBisubdivision {U₁ W₁ U₂ W₂ : Type}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H : BipGraph U₁ W₁} {K : BipGraph U₂ W₂} (hb : IsBisubdivision H K) :
    ∀ (w_star : W₁), HasOneDegFourW H w_star →
    ∃ w_K : W₂, HasOneDegFourW K w_K ∧
      (∀ (x₁ x₂ : U₂), x₁ ≠ x₂ → K.adj x₁ w_K → K.adj x₂ w_K →
        ∃ (a₁ a₂ : U₁), a₁ ≠ a₂ ∧ H.adj a₁ w_star ∧ H.adj a₂ w_star ∧
          IsBisubdivision (splitW H w_star a₁ a₂) (splitW K w_K x₁ x₂)) := by
  induction hb with
  | @iso U1 W1 U2 W2 _ _ _ _ _ _ _ _ H1 H2 e =>
    intro w_star h4
    refine ⟨e.eW w_star, ?_, ?_⟩
    · refine ⟨fun u ↦ ?_, fun w hw ↦ ?_, ?_⟩
      · have hcard : (Finset.univ.filter (fun w ↦ H2.adj u w)).card =
            (Finset.univ.filter (fun w ↦ H1.adj (e.eU.symm u) w)).card := by
          refine Finset.card_bij (fun w _ ↦ e.eW.symm w) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ e.eW.symm.injective h) (fun w hw ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            exact (e.map_adj (e.eU.symm u) (e.eW.symm w)).mp (by simpa using hw)
          · refine ⟨e.eW w, ?_, e.eW.symm_apply_apply w⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            simpa using (e.map_adj (e.eU.symm u) w).mpr hw
        simpa [hcard] using h4.1 (e.eU.symm u)
      · have hne : e.eW.symm w ≠ w_star := fun h ↦ hw (by rw [← h, Equiv.apply_symm_apply])
        have hcard : (Finset.univ.filter (fun u ↦ H2.adj u w)).card =
            (Finset.univ.filter (fun u ↦ H1.adj u (e.eW.symm w))).card := by
          refine Finset.card_bij (fun u _ ↦ e.eU.symm u) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ e.eU.symm.injective h) (fun u hu ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            exact (e.map_adj (e.eU.symm u) (e.eW.symm w)).mp (by simpa using hu)
          · refine ⟨e.eU u, ?_, e.eU.symm_apply_apply u⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            simpa using (e.map_adj u (e.eW.symm w)).mpr hu
        simpa [hcard] using h4.2.1 (e.eW.symm w) hne
      · have hcard : (Finset.univ.filter (fun u ↦ H2.adj u (e.eW w_star))).card =
            (Finset.univ.filter (fun u ↦ H1.adj u w_star)).card := by
          refine Finset.card_bij (fun u _ ↦ e.eU.symm u) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ e.eU.symm.injective h) (fun u hu ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            exact (e.map_adj (e.eU.symm u) w_star).mp (by simpa using hu)
          · refine ⟨e.eU u, ?_, e.eU.symm_apply_apply u⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            exact (e.map_adj u w_star).mpr hu
        simpa [hcard] using h4.2.2
    · intro x₁ x₂ hne hx1 hx2
      refine ⟨e.eU.symm x₁, e.eU.symm x₂, fun h ↦ hne (e.eU.symm.injective h),
        (e.map_adj _ _).mp (by simpa using hx1), (e.map_adj _ _).mp (by simpa using hx2), ?_⟩
      refine IsBisubdivision.iso { eU := Equiv.optionCongr e.eU, eW := Equiv.optionCongr e.eW, map_adj := fun a b ↦ ?_ }
      rcases a with _ | a <;> rcases b with _ | b
      · simp [splitW]
      · simp [splitW, e.eW.injective.eq_iff]
      · simp [splitW, e.map_adj, Equiv.eq_symm_apply]
      · simp [splitW, e.map_adj, Equiv.eq_symm_apply]
  | bisubdivide G u₀ w₀ hadj =>
    intro w_star h4
    refine ⟨some w_star, ?_, ?_⟩
    · refine ⟨fun u ↦ ?_, fun w hw ↦ ?_, ?_⟩
      · rcases u with _ | u'
        · have hsub : Finset.univ.filter (fun w : Option _ ↦ (edgeBisubdivide G u₀ w₀).adj none w) ⊆ {none, some w₀} := by
            intro w hw; rcases w with _ | w'
            · simp
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
              dsimp only [edgeBisubdivide] at hw; rw [hw]; simp
          exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_le_two (by omega))
        · by_cases hu : u' = u₀
          · subst hu
            let f : Option _ → _ := fun w ↦ match w with | none => w₀ | some w' => w'
            have hinj : Set.InjOn f (Finset.univ.filter (fun w ↦ (edgeBisubdivide G u' w₀).adj (some u') w)) := by
              intro a ha b hb hab
              rcases a with _ | a' <;> rcases b with _ | b'
              · rfl
              · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb
                dsimp only [f] at hab; exact absurd ⟨rfl, hab.symm⟩ hb.2
              · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha
                dsimp only [f] at hab; exact absurd ⟨rfl, hab⟩ ha.2
              · exact congrArg some hab
            have himg : (Finset.univ.filter (fun w ↦ (edgeBisubdivide G u' w₀).adj (some u') w)).image f ⊆
                Finset.univ.filter (fun w ↦ G.adj u' w) := by
              intro w hw
              rcases Finset.mem_image.mp hw with ⟨_ | a', ha, rfl⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha.1
            calc _ = ((Finset.univ.filter (fun w ↦ (edgeBisubdivide G u' w₀).adj (some u') w)).image f).card :=
                    (Finset.card_image_of_injOn hinj).symm
              _ ≤ (Finset.univ.filter (fun w ↦ G.adj u' w)).card := Finset.card_le_card himg
              _ ≤ 3 := h4.1 u'
          · have hsub : Finset.univ.filter (fun w ↦ (edgeBisubdivide G u₀ w₀).adj (some u') w) ⊆
                (Finset.univ.filter (fun w ↦ G.adj u' w)).image some := by
              intro w hw; rcases w with _ | w'
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
                dsimp only [edgeBisubdivide] at hw; exact absurd hw hu
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
                exact Finset.mem_image.mpr ⟨w', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.1⟩, rfl⟩
            exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (h4.1 u'))
      · rcases w with _ | w'
        · have hsub : Finset.univ.filter (fun u : Option _ ↦ (edgeBisubdivide G u₀ w₀).adj u none) ⊆ {none, some u₀} := by
            intro u hu; rcases u with _ | u'
            · simp
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
              dsimp only [edgeBisubdivide] at hu; rw [hu]; simp
          exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_le_two (by omega))
        · have hne_w : w' ≠ w_star := fun h ↦ hw (congrArg some h)
          by_cases hw0 : w' = w₀
          · subst hw0
            let f : Option _ → _ := fun u ↦ match u with | none => u₀ | some u' => u'
            have hinj : Set.InjOn f (Finset.univ.filter (fun u ↦ (edgeBisubdivide G u₀ w').adj u (some w'))) := by
              intro a ha b hb hab
              rcases a with _ | a' <;> rcases b with _ | b'
              · rfl
              · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb
                dsimp only [f] at hab; exact absurd ⟨hab.symm, rfl⟩ hb.2
              · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha
                dsimp only [f] at hab; exact absurd ⟨hab, rfl⟩ ha.2
              · exact congrArg some hab
            have himg : (Finset.univ.filter (fun u ↦ (edgeBisubdivide G u₀ w').adj u (some w'))).image f ⊆
                Finset.univ.filter (fun u ↦ G.adj u w') := by
              intro u hu
              rcases Finset.mem_image.mp hu with ⟨_ | a', ha, rfl⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha.1
            calc _ = ((Finset.univ.filter (fun u ↦ (edgeBisubdivide G u₀ w').adj u (some w'))).image f).card :=
                    (Finset.card_image_of_injOn hinj).symm
              _ ≤ (Finset.univ.filter (fun u ↦ G.adj u w')).card := Finset.card_le_card himg
              _ ≤ 3 := h4.2.1 w' hne_w
          · have hsub : Finset.univ.filter (fun u ↦ (edgeBisubdivide G u₀ w₀).adj u (some w')) ⊆
                (Finset.univ.filter (fun u ↦ G.adj u w')).image some := by
              intro u hu; rcases u with _ | u'
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
                dsimp only [edgeBisubdivide] at hu; exact absurd hu hw0
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
                exact Finset.mem_image.mpr ⟨u', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.1⟩, rfl⟩
            exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (h4.2.1 w' hne_w))
      · by_cases hw0 : w_star = w₀
        · subst hw0
          let f : Option _ → _ := fun u ↦ match u with | none => u₀ | some u' => u'
          have hinj : Set.InjOn f (Finset.univ.filter (fun u ↦ (edgeBisubdivide G u₀ w_star).adj u (some w_star))) := by
            intro a ha b hb hab
            rcases a with _ | a' <;> rcases b with _ | b'
            · rfl
            · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb
              dsimp only [f] at hab; exact absurd ⟨hab.symm, rfl⟩ hb.2
            · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha
              dsimp only [f] at hab; exact absurd ⟨hab, rfl⟩ ha.2
            · exact congrArg some hab
          have himg : (Finset.univ.filter (fun u ↦ (edgeBisubdivide G u₀ w_star).adj u (some w_star))).image f ⊆
              Finset.univ.filter (fun u ↦ G.adj u w_star) := by
            intro u hu
            rcases Finset.mem_image.mp hu with ⟨_ | a', ha, rfl⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha.1
          calc _ = ((Finset.univ.filter (fun u ↦ (edgeBisubdivide G u₀ w_star).adj u (some w_star))).image f).card :=
                  (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.univ.filter (fun u ↦ G.adj u w_star)).card := Finset.card_le_card himg
            _ ≤ 4 := h4.2.2
        · have hsub : Finset.univ.filter (fun u ↦ (edgeBisubdivide G u₀ w₀).adj u (some w_star)) ⊆
              (Finset.univ.filter (fun u ↦ G.adj u w_star)).image some := by
            intro u hu; rcases u with _ | u'
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
              dsimp only [edgeBisubdivide] at hu; exact absurd hu hw0
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
              exact Finset.mem_image.mpr ⟨u', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.1⟩, rfl⟩
          exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le h4.2.2)
    · intro x₁ x₂ hne hx1 hx2
      let swapOpt : ∀ α, Option (Option α) ≃ Option (Option α) := fun α ↦
        { toFun := fun x ↦ match x with | none => some none | some none => none | some (some a) => some (some a)
          invFun := fun x ↦ match x with | none => some none | some none => none | some (some a) => some (some a)
          left_inv := fun x ↦ by rcases x with _ | _ | a <;> rfl
          right_inv := fun x ↦ by rcases x with _ | _ | a <;> rfl }
      rcases x₁ with _ | a₁ <;> rcases x₂ with _ | a₂
      · exact absurd rfl hne
      · dsimp only [edgeBisubdivide] at hx1 hx2
        have hw0 : w_star = w₀ := hx1
        subst hw0
        have ha2_ne : a₂ ≠ u₀ := fun h ↦ hx2.2 ⟨h, rfl⟩
        refine ⟨u₀, a₂, ha2_ne.symm, hadj, hx2.1, ?_⟩
        refine IsBisubdivision.trans
          (IsBisubdivision.bisubdivide (splitW G w_star u₀ a₂) (some u₀) none (by simp [splitW, hadj]))
          (IsBisubdivision.iso { eU := swapOpt _, eW := swapOpt _, map_adj := fun a b ↦ ?_ })
        rcases a with _ | _ | u <;> rcases b with _ | _ | w
        · simp [swapOpt, edgeBisubdivide, splitW]
        · simp [swapOpt, edgeBisubdivide, splitW]
        · simp [swapOpt, edgeBisubdivide, splitW]
        · simp [swapOpt, edgeBisubdivide, splitW]
        · simp [swapOpt, edgeBisubdivide, splitW]
        · simp [swapOpt, edgeBisubdivide, splitW]
        · simp [swapOpt, edgeBisubdivide, splitW]
        · dsimp only [swapOpt, Equiv.coe_fn_mk, edgeBisubdivide, splitW]
          simp only [Option.some.injEq, reduceCtorEq, and_false, not_false_eq_true, and_true]
          simp only [false_or, not_and]
          constructor
          · rintro ⟨⟨hu, _⟩, rfl⟩; exact ⟨⟨hu, Or.inr rfl⟩, ha2_ne⟩
          · rintro ⟨⟨hu, h12⟩, hne0⟩; exact ⟨⟨hu, hne0⟩, h12.resolve_left hne0⟩
        · dsimp only [swapOpt, Equiv.coe_fn_mk, edgeBisubdivide, splitW]
          simp only [Option.some.injEq, reduceCtorEq, and_false, not_false_eq_true, and_true]
          by_cases hw : w = w_star
          · subst hw; simp; tauto
          · simp [hw]
      · dsimp only [edgeBisubdivide] at hx1 hx2
        have hw0 : w_star = w₀ := hx2
        subst hw0
        have ha1_ne : a₁ ≠ u₀ := fun h ↦ hx1.2 ⟨h, rfl⟩
        refine ⟨a₁, u₀, ha1_ne, hx1.1, hadj, ?_⟩
        refine IsBisubdivision.trans
          (IsBisubdivision.bisubdivide (splitW G w_star a₁ u₀) (some u₀) none (by simp [splitW, hadj]))
          (IsBisubdivision.iso { eU := swapOpt _, eW := swapOpt _, map_adj := fun a b ↦ ?_ })
        rcases a with _ | _ | u <;> rcases b with _ | _ | w
        · simp [swapOpt, edgeBisubdivide, splitW]
        · simp [swapOpt, edgeBisubdivide, splitW]
        · simp [swapOpt, edgeBisubdivide, splitW]
        · simp [swapOpt, edgeBisubdivide, splitW]
        · simp [swapOpt, edgeBisubdivide, splitW]
        · simp [swapOpt, edgeBisubdivide, splitW]
        · simp [swapOpt, edgeBisubdivide, splitW]
        · dsimp only [swapOpt, Equiv.coe_fn_mk, edgeBisubdivide, splitW]
          simp only [Option.some.injEq, reduceCtorEq, and_false, not_false_eq_true, and_true]
          simp only [or_false, not_and]
          constructor
          · rintro ⟨⟨hu, _⟩, rfl⟩; exact ⟨⟨hu, Or.inl rfl⟩, ha1_ne⟩
          · rintro ⟨⟨hu, h12⟩, hne0⟩; exact ⟨⟨hu, hne0⟩, h12.resolve_right hne0⟩
        · dsimp only [swapOpt, Equiv.coe_fn_mk, edgeBisubdivide, splitW]
          simp only [Option.some.injEq, reduceCtorEq, and_false, not_false_eq_true, and_true]
          by_cases hw : w = w_star
          · subst hw; simp; tauto
          · simp [hw]
      · dsimp only [edgeBisubdivide] at hx1 hx2
        have hne_a : a₁ ≠ a₂ := fun h ↦ hne (congrArg some h)
        refine ⟨a₁, a₂, hne_a, hx1.1, hx2.1, ?_⟩
        have hadj_sp : (splitW G w_star a₁ a₂).adj (some u₀) (some w₀) := by
          refine ⟨hadj, ?_⟩
          rintro ⟨hw, hu | hu⟩
          · exact hx1.2 ⟨hu.symm, hw.symm⟩
          · exact hx2.2 ⟨hu.symm, hw.symm⟩
        refine IsBisubdivision.trans
          (IsBisubdivision.bisubdivide (splitW G w_star a₁ a₂) (some u₀) (some w₀) hadj_sp)
          (IsBisubdivision.iso { eU := swapOpt _, eW := swapOpt _, map_adj := fun a b ↦ ?_ })
        rcases a with _ | _ | u <;> rcases b with _ | _ | w
        · simp [swapOpt, edgeBisubdivide, splitW]
        · simp [swapOpt, edgeBisubdivide, splitW]
        · simp [swapOpt, edgeBisubdivide, splitW]
        · simp [swapOpt, edgeBisubdivide, splitW]
        · simp [swapOpt, edgeBisubdivide, splitW]
        · simp [swapOpt, edgeBisubdivide, splitW]
        · simp [swapOpt, edgeBisubdivide, splitW]
        · dsimp only [swapOpt, Equiv.coe_fn_mk, edgeBisubdivide, splitW]
          simp only [Option.some.injEq, reduceCtorEq, and_false, not_false_eq_true, and_true]
          constructor
          · rintro ⟨⟨hu, _⟩, h12⟩; exact ⟨hu, h12⟩
          · rintro ⟨hu, h12⟩
            refine ⟨⟨hu, fun ⟨h1, h2⟩ ↦ ?_⟩, h12⟩
            rcases h12 with rfl | rfl
            · exact hx1.2 ⟨h1, h2⟩
            · exact hx2.2 ⟨h1, h2⟩
        · dsimp only [swapOpt, Equiv.coe_fn_mk, edgeBisubdivide, splitW]
          simp only [Option.some.injEq, reduceCtorEq, and_false, not_false_eq_true, and_true]
          tauto
  | trans hb₁ hb₂ ih₁ ih₂ =>
    intro w_star h4
    rcases ih₁ w_star h4 with ⟨w_mid, h4_mid, hsp₁⟩
    rcases ih₂ w_mid h4_mid with ⟨w_K, h4_K, hsp₂⟩
    refine ⟨w_K, h4_K, fun x₁ x₂ hne hx1 hx2 ↦ ?_⟩
    rcases hsp₂ x₁ x₂ hne hx1 hx2 with ⟨m₁, m₂, hne_m, hm1, hm2, hb_sp₂⟩
    rcases hsp₁ m₁ m₂ hne_m hm1 hm2 with ⟨a₁, a₂, hne_a, ha1, ha2, hb_sp₁⟩
    exact ⟨a₁, a₂, hne_a, ha1, ha2, IsBisubdivision.trans hb_sp₁ hb_sp₂⟩

/-- **Degree-4 conformal bisubdivision lifting (RST 4.2 for one degree-4 W-vertex):**
If H has HasOneDegFourW H w_star and HasMatchingMinor H G, then G contains a conformal bisubdivision
of either H itself or splitW H w_star u₁ u₂ for some distinct neighbors u₁, u₂ of w_star in H. -/
theorem hasConformalBisubdivision_trans_matchingMinor_one_deg4W
    {U₁ W₁ U₂ W₂ U₃ W₃ : Type}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    [Fintype U₃] [Fintype W₃] [DecidableEq U₃] [DecidableEq W₃]
    {H : BipGraph U₁ W₁} {G₁ : BipGraph U₂ W₂} {G₂ : BipGraph U₃ W₃}
    (w_star : W₁) (h4 : HasOneDegFourW H w_star)
    (hcb : HasConformalBisubdivision H G₁)
    (hm : HasMatchingMinor G₁ G₂) :
    HasConformalBisubdivision H G₂ ∨
    ∃ (u₁ u₂ : U₁), u₁ ≠ u₂ ∧ H.adj u₁ w_star ∧ H.adj u₂ w_star ∧
      HasConformalBisubdivision (splitW H w_star u₁ u₂) G₂ := by
  induction hm with
  | iso e =>
    left
    rcases hcb with ⟨UK, WK, _, _, _, _, K, hb, ⟨cs⟩⟩
    exact ⟨UK, WK, inferInstance, inferInstance, inferInstance, inferInstance, K, hb,
      ⟨conformalSubgraph_trans cs (conformalSubgraph_of_iso e)⟩⟩
  | conformal cs₂ =>
    left
    rcases hcb with ⟨UK, WK, _, _, _, _, K, hb, ⟨cs₁⟩⟩
    exact ⟨UK, WK, inferInstance, inferInstance, inferInstance, inferInstance, K, hb,
      ⟨conformalSubgraph_trans cs₁ cs₂⟩⟩
  | bisubdivide G u₀ w₀ hadj =>
    left
    rcases hcb with ⟨UK, WK, _, _, _, _, K, hb, ⟨cs⟩⟩
    rcases lift_conformal_edgeBisubdivide cs with hcs | ⟨x, y, hKxy, ⟨cs'⟩⟩
    · exact ⟨UK, WK, inferInstance, inferInstance, inferInstance, inferInstance, K, hb, hcs⟩
    · exact ⟨Option UK, Option WK, inferInstance, inferInstance, inferInstance, inferInstance,
        edgeBisubdivide K x y, IsBisubdivision.trans hb (IsBisubdivision.bisubdivide K x y hKxy), ⟨cs'⟩⟩
  | bicontractW G w₀ u₁ u₂ hdeg =>
    left
    rcases hcb with ⟨UK, WK, _, _, _, _, K, hb, ⟨cs⟩⟩
    rcases exists_w_star_of_isBisubdivision hb w_star h4 with ⟨w_K, h4K, _⟩
    rcases lift_conformal_bicontractW_deg4 (fun u ↦ le_trans (h4K.1 u) (by omega)) hdeg cs with
      hcs | ⟨x, y, hKxy, ⟨cs'⟩⟩ | ⟨x₀, _, _, hcard4, _⟩
    · exact ⟨UK, WK, inferInstance, inferInstance, inferInstance, inferInstance, K, hb, hcs⟩
    · exact ⟨Option UK, Option WK, inferInstance, inferInstance, inferInstance, inferInstance,
        edgeBisubdivide K x y, IsBisubdivision.trans hb (IsBisubdivision.bisubdivide K x y hKxy), ⟨cs'⟩⟩
    · exact absurd hcard4 (by have := h4K.1 x₀; omega)
  | bicontractU G u₀ w₁ w₂ hdeg =>
    rcases hcb with ⟨UK, WK, _, _, _, _, K, hb, ⟨cs⟩⟩
    rcases exists_w_star_of_isBisubdivision hb w_star h4 with ⟨w_K, h4K, hsp⟩
    have hdegW : ∀ w : WK, (Finset.univ.filter (fun u ↦ K.adj u w)).card ≤ 4 := fun w ↦ by
      by_cases hw : w = w_K
      · subst hw; exact h4K.2.2
      · exact le_trans (h4K.2.1 w hw) (by omega)
    rcases lift_conformal_bicontractU_deg4 hdegW hdeg cs with
      hcs | ⟨x, y, hKxy, ⟨cs'⟩⟩ | ⟨y₀, x₁, x₂, hcard4, hne, hx1, hx2, ⟨cs'⟩⟩
    · left; exact ⟨UK, WK, inferInstance, inferInstance, inferInstance, inferInstance, K, hb, hcs⟩
    · left; exact ⟨Option UK, Option WK, inferInstance, inferInstance, inferInstance, inferInstance,
        edgeBisubdivide K x y, IsBisubdivision.trans hb (IsBisubdivision.bisubdivide K x y hKxy), ⟨cs'⟩⟩
    · right
      have hy0 : y₀ = w_K := by
        by_contra hne_w
        have := h4K.2.1 y₀ hne_w; omega
      subst hy0
      rcases hsp x₁ x₂ hne hx1 hx2 with ⟨a₁, a₂, hne_a, ha1, ha2, hb_sp⟩
      exact ⟨a₁, a₂, hne_a, ha1, ha2,
        ⟨Option UK, Option WK, inferInstance, inferInstance, inferInstance, inferInstance,
          splitW K y₀ x₁ x₂, hb_sp, ⟨cs'⟩⟩⟩
  | trans hm₁ hm₂ ih₁ ih₂ =>
    rcases ih₁ hcb with hcb₁ | ⟨u₁, u₂, hne, h1, h2, hcb_sp⟩
    · exact ih₂ hcb₁
    · right
      exact ⟨u₁, u₂, hne, h1, h2,
        hasConformalBisubdivision_trans_matchingMinor (hasMaxDegLeThree_splitW h4 hne h1 h2) hcb_sp hm₂⟩

theorem hasConformalBisubdivision_of_hasMatchingMinor_one_deg4W
    {U₁ W₁ U₂ W₂ : Type}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H : BipGraph U₁ W₁} {G : BipGraph U₂ W₂}
    (w_star : W₁) (h4 : HasOneDegFourW H w_star) (hm : HasMatchingMinor H G) :
    HasConformalBisubdivision H G ∨
    ∃ (u₁ u₂ : U₁), u₁ ≠ u₂ ∧ H.adj u₁ w_star ∧ H.adj u₂ w_star ∧
      HasConformalBisubdivision (splitW H w_star u₁ u₂) G := by
  have hrefl : HasConformalBisubdivision H H :=
    ⟨U₁, W₁, inferInstance, inferInstance, inferInstance, inferInstance, H,
      IsBisubdivision.iso (bipGraphIso_refl H),
      ⟨conformalSubgraph_of_iso (bipGraphIso_refl H)⟩⟩
  exact hasConformalBisubdivision_trans_matchingMinor_one_deg4W w_star h4 hrefl hm


/-! ### Part 7B: Heawood symmetries, flip matching minors, and flexibility contradictions -/

theorem hasMatchingMinor_flip {U₁ W₁ U₂ W₂ : Type}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H : BipGraph U₁ W₁} {G : BipGraph U₂ W₂}
    (hm : HasMatchingMinor H G) :
    HasMatchingMinor (flipBipGraph H) (flipBipGraph G) := by
  induction hm with
  | iso e => exact HasMatchingMinor.iso (bipGraphIso_flip e)
  | conformal cs => exact HasMatchingMinor.conformal (conformalSubgraph_flip cs)
  | bisubdivide H u₀ w₀ hadj =>
    exact HasMatchingMinor.trans
      (HasMatchingMinor.bisubdivide (flipBipGraph H) w₀ u₀ hadj)
      (HasMatchingMinor.iso (bipGraphIso_symm (edgeBisubdivide_flip_iso H u₀ w₀)))
  | bicontractW G w₀ u₁ u₂ hdeg =>
    have hdeg' : HasDegTwoU (flipBipGraph G) w₀ u₁ u₂ := hdeg
    have hiso : BipGraph.Iso (flipBipGraph (bicontractW G w₀ u₁ u₂))
        (bicontractU (flipBipGraph G) w₀ u₁ u₂) :=
      { eU := Equiv.refl _
        eW := Equiv.refl _
        map_adj := fun a b ↦ by
          dsimp only [flipBipGraph, bicontractW, bicontractU]
          rfl }
    exact HasMatchingMinor.trans (HasMatchingMinor.iso hiso)
      (HasMatchingMinor.bicontractU (flipBipGraph G) w₀ u₁ u₂ hdeg')
  | bicontractU G u₀ w₁ w₂ hdeg =>
    have hdeg' : HasDegTwoW (flipBipGraph G) u₀ w₁ w₂ := hdeg
    have hiso : BipGraph.Iso (flipBipGraph (bicontractU G u₀ w₁ w₂))
        (bicontractW (flipBipGraph G) u₀ w₁ w₂) :=
      { eU := Equiv.refl _
        eW := Equiv.refl _
        map_adj := fun a b ↦ by
          dsimp only [flipBipGraph, bicontractW, bicontractU]
          rfl }
    exact HasMatchingMinor.trans (HasMatchingMinor.iso hiso)
      (HasMatchingMinor.bicontractW (flipBipGraph G) u₀ w₁ w₂ hdeg')
  | trans _ _ ih₁ ih₂ => exact HasMatchingMinor.trans ih₁ ih₂

theorem hasMatchingMinor_of_flip {U₁ W₁ U₂ W₂ : Type}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H : BipGraph U₁ W₁} {G : BipGraph U₂ W₂}
    (hm : HasMatchingMinor (flipBipGraph H) (flipBipGraph G)) :
    HasMatchingMinor H G :=
  HasMatchingMinor.trans (HasMatchingMinor.iso (bipGraphIso_symm (flipFlipIso H)))
    (HasMatchingMinor.trans (hasMatchingMinor_flip hm)
      (HasMatchingMinor.iso (flipFlipIso G)))

/-- Shift automorphism (u, w) ↦ (u - c, w - c) of HeawoodGraph.toBipGraph. -/
def heawoodAutShift (c : Fin 7) :
    BipGraph.Iso HeawoodGraph.toBipGraph HeawoodGraph.toBipGraph where
  eU := Equiv.subRight c
  eW := Equiv.subRight c
  map_adj u w := by
    change HeawoodGraph.adj (u - c) (w - c) ↔ HeawoodGraph.adj u w
    simp only [HeawoodGraph, sub_sub_sub_cancel_right]

/-- Order-3 automorphism (u, w) ↦ (4*u, 4*w + 3) of HeawoodGraph.toBipGraph,
fixing u = 0 and cycling w: 1 ↦ 0 ↦ 3 ↦ 1. -/
def heawoodAutCycle :
    BipGraph.Iso HeawoodGraph.toBipGraph HeawoodGraph.toBipGraph where
  eU :=
    { toFun := fun u ↦ 4 * u
      invFun := fun u ↦ 2 * u
      left_inv := by decide
      right_inv := by decide }
  eW :=
    { toFun := fun w ↦ 4 * w + 3
      invFun := fun w ↦ 2 * (w - 3)
      left_inv := by decide
      right_inv := by decide }
  map_adj := by decide

/-- Involution of HeawoodGraph.toBipGraph fixing u = 0, w = 0 and swapping w = 1 ↔ w = 3. -/
def heawoodAutSwap13 :
    BipGraph.Iso HeawoodGraph.toBipGraph HeawoodGraph.toBipGraph where
  eU :=
    { toFun := ![0, 2, 1, 5, 4, 3, 6]
      invFun := ![0, 2, 1, 5, 4, 3, 6]
      left_inv := by decide
      right_inv := by decide }
  eW :=
    { toFun := ![0, 3, 2, 1, 5, 4, 6]
      invFun := ![0, 3, 2, 1, 5, 4, 6]
      left_inv := by decide
      right_inv := by decide }
  map_adj := by decide

/-- Involution of HeawoodGraph.toBipGraph fixing u = 0, w = 0, w = 1 and swapping u = 1 ↔ u = 5. -/
def heawoodAutSwapU15 :
    BipGraph.Iso HeawoodGraph.toBipGraph HeawoodGraph.toBipGraph where
  eU :=
    { toFun := ![0, 5, 2, 3, 6, 1, 4]
      invFun := ![0, 5, 2, 3, 6, 1, 4]
      left_inv := by decide
      right_inv := by decide }
  eW :=
    { toFun := ![0, 1, 5, 3, 6, 2, 4]
      invFun := ![0, 1, 5, 3, 6, 2, 4]
      left_inv := by decide
      right_inv := by decide }
  map_adj := by decide

/-- Edge-transitivity of HeawoodGraph.toBipGraph: every edge (u, w) maps to (0, 0). -/
theorem heawood_edge_transitive (u w : Fin 7) (hadj : HeawoodGraph.adj u w) :
    ∃ e : BipGraph.Iso HeawoodGraph.toBipGraph HeawoodGraph.toBipGraph,
      e.eU u = 0 ∧ e.eW w = 0 := by
  have hdiff : w - u = 0 ∨ w - u = 1 ∨ w - u = 3 := hadj
  rcases hdiff with h0 | h1 | h3
  · exact ⟨heawoodAutShift u, sub_self u, h0⟩
  · refine ⟨bipGraphIso_trans (heawoodAutShift u) heawoodAutCycle, ?_, ?_⟩
    · change 4 * (u - u) = 0; simp
    · change 4 * (w - u) + 3 = 0; rw [h1]; decide
  · refine ⟨bipGraphIso_trans (heawoodAutShift u) (bipGraphIso_trans heawoodAutCycle heawoodAutCycle), ?_, ?_⟩
    · change 4 * (4 * (u - u)) = 0; simp
    · change 4 * (4 * (w - u) + 3) + 3 = 0; rw [h3]; decide

/-- No Pfaffian graph contains HeawoodGraph + non-edge (u, w) as a matching minor. -/
theorem not_hasMatchingMinor_addEdge_heawood {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {G : BipGraph U W} (hpf : HasBipartitePfaffianSigning G)
    (u w : Fin 7) (hnadj : ¬ HeawoodGraph.adj u w)
    (hm : HasMatchingMinor (addEdge HeawoodGraph.toBipGraph u w) G) : False :=
  not_pfaffian_addEdge_heawood u w hnadj (hasBipartitePfaffianSigning_of_matchingMinor hm hpf)

/-- Heawood C₄-freeness in pairwise form: no x ≠ u is adjacent to two distinct neighbors of u. -/
private lemma heawood_not_both_adj :
    ∀ u x w₁ w₂ : Fin 7, x ≠ u → w₁ ≠ w₂ →
      HeawoodGraph.adj u w₁ → HeawoodGraph.adj u w₂ →
      ¬ HeawoodGraph.adj x w₁ ∨ ¬ HeawoodGraph.adj x w₂ := by
  decide

/-- Flexibility contradiction: if a Pfaffian graph G contains both Heawood + (x, w₁) and
Heawood + (x, w₂) for x ≠ u and distinct neighbors w₁, w₂ of u, then False. -/
theorem false_of_heawood_flexible {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {G : BipGraph U W} (hpf : HasBipartitePfaffianSigning G)
    (u x w₁ w₂ : Fin 7) (hxu : x ≠ u) (hw : w₁ ≠ w₂)
    (h1 : HeawoodGraph.adj u w₁) (h2 : HeawoodGraph.adj u w₂)
    (hm1 : HasMatchingMinor (addEdge HeawoodGraph.toBipGraph x w₁) G)
    (hm2 : HasMatchingMinor (addEdge HeawoodGraph.toBipGraph x w₂) G) : False := by
  rcases heawood_not_both_adj u x w₁ w₂ hxu hw h1 h2 with hn1 | hn2
  · exact not_hasMatchingMinor_addEdge_heawood hpf x w₁ hn1 hm1
  · exact not_hasMatchingMinor_addEdge_heawood hpf x w₂ hn2 hm2

/-! ### Part 7C: xAug_R3_second and RST (4.10) wrappers -/

/-- Second-position R3 reduction: if e₀ = (u₀, w₀) has w₀ of degree 2 (neighbors a₀, u₀) and
e₁ = (u₁, w₁) has w₁ ≠ w₀, u₁ ≠ a₀, then xAugGraph H a₀ es_top v is a matching minor of
xAugGraph H a₀ (es_top ++ [e₀, e₁]) v. -/
theorem xAug_R3_second {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (H : BipGraph U W) (a₀ : U) (v : W)
    (es_top : List (Edge H)) (e₀ e₁ : Edge H) (u₀ u₁ : U) (w₀ w₁ : W)
    (he₀ : e₀.val = (u₀, w₀)) (he₁ : e₁.val = (u₁, w₁))
    (hw01 : w₀ ≠ w₁) (ha1 : a₀ ≠ u₁)
    (hdeg : HasDegTwoW H w₀ a₀ u₀)
    (hv : v ≠ w₀)
    (hlast : ∀ e ∈ es_top, e ≠ e₀ → e ≠ e₁ → e.val.2 ≠ w₀) :
    HasMatchingMinor
      (xAugGraph H a₀ es_top v)
      (xAugGraph H a₀ (es_top ++ [e₀, e₁]) v) := by
  have he01 : e₀ ≠ e₁ := fun h ↦ hw01 (by
    have := congrArg (fun x : Edge H ↦ x.val.2) h; rw [he₀, he₁] at this; exact this)
  have hL' := xAugGraph_append_iso H a₀ es_top [] v
  rw [List.append_nil] at hL'
  rcases hL' with ⟨hL⟩
  rcases xAugGraph_append_iso H a₀ es_top [e₀, e₁] v with ⟨hR⟩
  refine HasMatchingMinor.trans (HasMatchingMinor.iso hL)
    (HasMatchingMinor.trans ?_ (HasMatchingMinor.iso (bipGraphIso_symm hR)))
  let st₀ := xStateOfPartial H a₀ [] v
  let st₂ := xStateOfPartial H a₀ [e₀, e₁] v
  let st_del : XState H (Option (Option U)) (Option (Option W)) :=
    { graph :=
        { adj := fun a b ↦ st₂.graph.adj a b ∧
            ¬(a = some none ∧ b = none) ∧ ¬(a = some (some a₀) ∧ b = some none)
          decAdj := fun _ _ ↦ inferInstance }
      cur := st₂.cur
      target := st₂.target
      lastEdge := st₂.lastEdge }
  have hsub : HasMatchingMinor (runXState st_del es_top) (runXState st₂ es_top) :=
    runXState_subgraph st_del st₂ es_top (fun _ _ h ↦ h.1) rfl rfl (fun _ _ ↦ rfl)
  -- Step 1: Bicontract W-vertex some (some w₀) (degree 2: neighbors some (some a₀) and none)
  have hdegW : HasDegTwoW st_del.graph (some (some w₀)) (some (some a₀)) none := by
    refine ⟨by simp, fun a ↦ ?_⟩
    dsimp only [st_del, st₂, xStateOfPartial, buildPartialXAug, addEdge, edgeBisubdivide]
    simp only [he₀, he₁, he01, ite_false]
    rcases a with _ | _ | a'
    · simp
    · simp [hw01]
    · simp only [Option.some.injEq, reduceCtorEq, and_false, or_false, and_true,
        not_false_eq_true]
      constructor
      · rintro ⟨⟨h1, _⟩, hne0⟩
        rcases (hdeg.2 a').mp h1 with rfl | rfl
        · rfl
        · exact absurd rfl hne0
      · intro ha'; rw [ha']
        exact ⟨⟨(hdeg.2 a₀).mpr (Or.inl rfl), fun h ↦ ha1 h.1⟩, fun h ↦ hdeg.1 (Option.some.inj h)⟩
  have hbicW := runXState_bicontractW st_del es_top (some (some w₀)) (some (some a₀)) none hdegW
    (fun h ↦ hv (Option.some.inj (Option.some.inj h)))
    (fun e he ↦ by
      dsimp only [st_del, st₂, xStateOfPartial, buildPartialXAug]
      by_cases h0 : e = e₀
      · simp [h0]
      · by_cases h1 : e = e₁
        · simp [h1, he01.symm]
        · simp only [h0, h1, ite_false]
          exact fun h ↦ hlast e he h0 h1 (Option.some.inj (Option.some.inj h)))
  let hneW : (some (some a₀) : Option (Option U)) ≠ none := by simp
  let st_W : XState H { x : Option (Option U) // x ≠ none }
                      { y : Option (Option W) // y ≠ some (some w₀) } :=
    { graph := bicontractW st_del.graph (some (some w₀)) (some (some a₀)) none
      cur := mapBicW (some (some a₀)) none hneW st_del.cur
      target := ⟨st_del.target, fun h ↦ hv (Option.some.inj (Option.some.inj h))⟩
      lastEdge := fun e' ↦
        (mapBicW (some (some a₀)) none hneW (st_del.lastEdge e').1,
         if hw : (st_del.lastEdge e').2 = some (some w₀) then
           ⟨st_del.target, fun h ↦ hv (Option.some.inj (Option.some.inj h))⟩
         else ⟨(st_del.lastEdge e').2, hw⟩) }
  -- Step 2: Bicontract U-vertex ⟨some none, _⟩ (u₁', degree 2: neighbors ⟨some (some w₁), _⟩ and ⟨some none, _⟩)
  have hne_w1_w0 : (some (some w₁) : Option (Option W)) ≠ some (some w₀) :=
    fun h ↦ hw01 (Option.some.inj (Option.some.inj h)).symm
  have hdegU : HasDegTwoU st_W.graph ⟨some none, by simp⟩
      ⟨some (some w₁), hne_w1_w0⟩ ⟨some none, by simp⟩ := by
    refine ⟨by simp, fun b ↦ ?_⟩
    rcases b with ⟨_ | _ | b', hb⟩
    · simp [st_W, bicontractW, st_del, st₂, xStateOfPartial, buildPartialXAug, addEdge, edgeBisubdivide, he₀, he01]
    · simp [st_W, bicontractW, st_del, st₂, xStateOfPartial, buildPartialXAug, addEdge, edgeBisubdivide, he₀, he01]
    · simp [st_W, bicontractW, st_del, st₂, xStateOfPartial, buildPartialXAug, addEdge, edgeBisubdivide, he₀, he₁, he01]
  have hbicU := runXState_bicontractU st_W es_top ⟨some none, by simp⟩
    ⟨some (some w₁), hne_w1_w0⟩ ⟨some none, by simp⟩ hdegU
    (by simp [st_W, st_del, st₂, xStateOfPartial, buildPartialXAug, mapBicW])
    (fun e' _ ↦ by
      dsimp only [st_W, st_del, st₂, xStateOfPartial, buildPartialXAug, mapBicW]
      split_ifs <;> simp)
  refine HasMatchingMinor.trans (HasMatchingMinor.trans (HasMatchingMinor.trans ?_ hbicU) hbicW) hsub
  -- Step 3: Exact isomorphism with st₀
  let eU : U ≃
      { x : { x : Option (Option U) // x ≠ none } //
        x ≠ ⟨some none, by simp⟩ } :=
    { toFun := fun a ↦ ⟨⟨some (some a), by simp⟩, by simp⟩
      invFun := fun x ↦ match x with
        | ⟨⟨some (some a), _⟩, _⟩ => a
        | ⟨⟨some none, _⟩, h⟩ => absurd rfl h
        | ⟨⟨none, h⟩, _⟩ => absurd rfl h
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ by
        rcases x with ⟨⟨_ | _ | a, h1⟩, h2⟩
        · exact absurd rfl h1
        · exact absurd rfl h2
        · rfl }
  let eW : W ≃
      { y : { y : Option (Option W) // y ≠ some (some w₀) } //
        y ≠ ⟨some none, by simp⟩ } :=
    { toFun := fun w ↦ if hw : w = w₀ then ⟨⟨none, by simp⟩, by simp⟩
                       else ⟨⟨some (some w), fun h ↦ hw (Option.some.inj (Option.some.inj h))⟩, by simp⟩
      invFun := fun y ↦ match y with
        | ⟨⟨none, _⟩, _⟩ => w₀
        | ⟨⟨some (some w), _⟩, _⟩ => w
        | ⟨⟨some none, _⟩, h⟩ => absurd rfl h
      left_inv := fun w ↦ by by_cases hw : w = w₀ <;> simp [hw]
      right_inv := fun y ↦ by
        rcases y with ⟨⟨_ | _ | w, h1⟩, h2⟩
        · simp
        · exact absurd rfl h2
        · have hw : w ≠ w₀ := fun h ↦ h1 (by rw [h])
          simp [hw] }
  refine HasMatchingMinor.iso (Nonempty.some (runXState_iso st₀ _ es_top
    { eU := eU, eW := eW, map_adj := fun a b ↦ ?_ } ?_ ?_ ?_))
  · show (bicontractU st_W.graph ⟨some none, by simp⟩ ⟨some (some w₁), hne_w1_w0⟩ ⟨some none, by simp⟩).adj (eU a) (eW b) ↔ st₀.graph.adj a b
    dsimp only [bicontractU, BipGraph.dual, st_W, bicontractW, st_del, st₂, st₀, xStateOfPartial,
      buildPartialXAug, addEdge, edgeBisubdivide, eU, eW, Equiv.coe_fn_mk]
    simp only [he₀, he₁, he01, ite_false]
    by_cases hbw : b = w₀
    · subst b
      simp only [dite_true, ite_false, reduceCtorEq, Option.some.injEq, Subtype.mk.injEq,
        and_false, or_false, not_false_eq_true, and_true]
      rw [hdeg.2 a]
      by_cases ha : a = a₀ <;> simp [ha]
    · simp only [dite_eq_right_of_eq_false (eq_false hbw)]
      by_cases hbw1 : b = w₁
      · subst b
        have hadj1 : H.adj u₁ w₁ := by have := e₁.2; rw [he₁] at this; exact this
        by_cases ha : a = a₀
        · subst a; simp [ha1, hw01.symm]
        · by_cases hau1 : a = u₁
          · subst a; simp [hadj1, ha, hw01.symm]
          · simp [ha, hau1, hw01.symm]
      · by_cases ha : a = a₀ <;> simp [ha, hbw, hbw1]
  · simp [st₀, st_W, st_del, st₂, xStateOfPartial, buildPartialXAug, mapBicW, eU]
  · dsimp only [st₀, st_W, st_del, st₂, xStateOfPartial, buildPartialXAug, mapBicW, eW, Equiv.coe_fn_mk]
    simp [hv, embedIter]
  · intro e' he'
    dsimp only [st₀, st_W, st_del, st₂, xStateOfPartial, buildPartialXAug, mapBicW, eU, eW, Equiv.coe_fn_mk]
    by_cases h0 : e' = e₀
    · subst h0; simp [he₀, he01]
    · by_cases h1 : e' = e₁
      · subst h1; simp [he₁, he01.symm, hw01.symm]
      · have hnw : e'.val.2 ≠ w₀ := hlast e' he' h0 h1
        simp [h0, h1, hnw]

/-- RST (4.10) when a₀ has degree 2 with two degree-3 neighbors w₁, w₂. -/
theorem rst_4_10_deg3 {U₁ W₁ U₂ W₂ : Type}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H : BipGraph U₁ W₁} {G : BipGraph U₂ W₂}
    (hbr : G.IsBrace) (h3 : 3 ≤ Fintype.card U₂)
    (hcb : HasConformalBisubdivision H G)
    (a₀ : U₁) (w₁ w₂ : W₁)
    (hdeg_a₀ : ∀ w, H.adj a₀ w ↔ w = w₁ ∨ w = w₂)
    (u₁ u₂ u₃ u₄ : U₁)
    (hdeg_w1 : ∀ u, H.adj u w₁ ↔ u = a₀ ∨ u = u₁ ∨ u = u₂)
    (hdeg_w2 : ∀ u, H.adj u w₂ ↔ u = a₀ ∨ u = u₃ ∨ u = u₄)
    (hfull : ({w₁, w₂} : Finset W₁) ≠ Finset.univ) :
    (∃ v : W₁, v ≠ w₁ ∧ v ≠ w₂ ∧ HasMatchingMinor (addEdge H a₀ v) G) ∨
    (∃ (e₁ : Edge H) (v : W₁),
      e₁.1.1 ≠ a₀ ∧ (e₁.1.2 = w₁ ∨ e₁.1.2 = w₂) ∧ v ≠ w₁ ∧ v ≠ w₂ ∧
      HasMatchingMinor (xAugGraph H a₀ [e₁] v) G) ∨
    (∃ (e₁ e₂ : Edge H),
      e₁.1.1 ≠ a₀ ∧ e₂.1.1 ≠ a₀ ∧
      ((e₁.1.2 = w₁ ∧ e₂.1.2 = w₂) ∨ (e₁.1.2 = w₂ ∧ e₂.1.2 = w₁)) ∧
      HasMatchingMinor (buildPartialXAug H a₀ [e₂, e₁]).graph G) := by
  have hnbhd : nbhdU H {a₀} = {w₁, w₂} := by
    ext w; simp [nbhdU, hdeg_a₀]
  have hXcard : (nbhdU H {a₀}).card ≤ ({a₀} : Finset U₁).card + 1 := by
    rw [hnbhd, Finset.card_singleton]; exact Finset.card_le_two
  have hXfull : nbhdU H {a₀} ≠ Finset.univ := by rwa [hnbhd]
  rcases exists_min_xAug_matchingMinor_of_brace hbr h3 hcb {a₀} (Finset.singleton_nonempty a₀)
    hXcard hXfull with ⟨a', es, v, ha', hphi, hv, hm, hmin⟩
  have ha'eq : a' = a₀ := Finset.mem_singleton.mp ha'
  subst a'
  have hv1 : v ≠ w₁ := fun h ↦ hv (by rw [hnbhd, h]; simp)
  have hv2 : v ≠ w₂ := fun h ↦ hv (by rw [hnbhd, h]; simp)
  have hphi_w : ∀ e ∈ es, e.1.1 ≠ a₀ ∧ (e.1.2 = w₁ ∨ e.1.2 = w₂) := by
    intro e he
    have := hphi e he
    rw [PhiEdge, Finset.mem_singleton, hnbhd] at this
    simpa using this
  cases hrev : es.reverse with
  | nil =>
    have hes : es = [] := List.reverse_eq_nil_iff.mp hrev
    subst hes
    left
    exact ⟨v, hv1, hv2, hm⟩
  | cons e₁ rest₁ =>
    cases rest₁ with
    | nil =>
      have hes : es = [e₁] := by
        have := congrArg List.reverse hrev
        simpa using this
      subst hes
      have h1 := hphi_w e₁ (by simp)
      right; left
      exact ⟨e₁, v, h1.1, h1.2, hv1, hv2, hm⟩
    | cons e₂ rest₂ =>
      have hes : es = rest₂.reverse ++ [e₂, e₁] := by
        have := congrArg List.reverse hrev
        simpa [List.append_assoc] using this
      have he1_mem : e₁ ∈ es := by rw [hes]; simp
      have he2_mem : e₂ ∈ es := by rw [hes]; simp
      have h1 := hphi_w e₁ he1_mem
      have h2 := hphi_w e₂ he2_mem
      by_cases heq : e₂ = e₁
      · subst e₂
        have hm' := HasMatchingMinor.trans
          (xAug_R1 H a₀ v rest₂.reverse [] e₁ h1.1)
          (by rw [← hes]; exact hm)
        have hle := hmin a₀ (rest₂.reverse ++ []) v (by simp)
          (fun e he ↦ hphi e (by rw [hes]; simp at he; simp [he])) hv hm'
        rw [hes] at hle; simp at hle
      · by_cases hw : e₁.1.2 = e₂.1.2
        · exfalso
          rcases h1.2 with h1w | h1w
          · have h2w : e₂.1.2 = w₁ := hw.symm.trans h1w
            have hu1 : e₁.1.1 = u₁ ∨ e₁.1.1 = u₂ := by
              rcases (hdeg_w1 _).mp (h1w ▸ e₁.2) with h | h | h
              · exact absurd h h1.1
              · exact Or.inl h
              · exact Or.inr h
            have hu2 : e₂.1.1 = u₁ ∨ e₂.1.1 = u₂ := by
              rcases (hdeg_w1 _).mp (h2w ▸ e₂.2) with h | h | h
              · exact absurd h h2.1
              · exact Or.inl h
              · exact Or.inr h
            have hne_u : e₁.1.1 ≠ e₂.1.1 := fun h ↦ heq (Subtype.ext (Prod.ext h.symm (h2w.trans h1w.symm)))
            have hdeg3' : ∀ u, H.adj u w₁ ↔ u = a₀ ∨ u = e₁.1.1 ∨ u = e₂.1.1 := fun u ↦ by
              rw [hdeg_w1 u]
              rcases hu1 with h1' | h1' <;> rcases hu2 with h2' | h2'
              · exact absurd (h1'.trans h2'.symm) hne_u
              · simp [h1', h2']
              · simp [h1', h2', or_comm]
              · exact absurd (h1'.trans h2'.symm) hne_u
            have hm' := HasMatchingMinor.trans
              (xAug_R2 H a₀ v rest₂.reverse e₁ e₂ e₁.1.1 e₂.1.1 w₁
                (Prod.ext rfl h1w) (Prod.ext rfl h2w) h1.1.symm h2.1.symm hne_u hdeg3' hv1
                (fun e he hne1 hne2 hw' ↦ by
                  have hpe := hphi_w e (by rw [hes]; simp [he])
                  rcases (hdeg_w1 _).mp (hw' ▸ e.2) with h | h | h
                  · exact hpe.1 h
                  · rcases hu1 with h1' | h1'
                    · exact hne1 (Subtype.ext (Prod.ext (h.trans h1'.symm) (hw'.trans h1w.symm)))
                    · rcases hu2 with h2' | h2'
                      · exact hne2 (Subtype.ext (Prod.ext (h.trans h2'.symm) (hw'.trans h2w.symm)))
                      · exact absurd (h1'.trans h2'.symm) hne_u
                  · rcases hu1 with h1' | h1'
                    · rcases hu2 with h2' | h2'
                      · exact absurd (h1'.trans h2'.symm) hne_u
                      · exact hne2 (Subtype.ext (Prod.ext (h.trans h2'.symm) (hw'.trans h2w.symm)))
                    · exact hne1 (Subtype.ext (Prod.ext (h.trans h1'.symm) (hw'.trans h1w.symm)))))
              (by rw [← hes]; exact hm)
            have hle := hmin a₀ rest₂.reverse v (by simp)
              (fun e he ↦ hphi e (by rw [hes]; simp [he])) hv hm'
            rw [hes] at hle; simp at hle
          · have h2w : e₂.1.2 = w₂ := hw.symm.trans h1w
            have hu1 : e₁.1.1 = u₃ ∨ e₁.1.1 = u₄ := by
              rcases (hdeg_w2 _).mp (h1w ▸ e₁.2) with h | h | h
              · exact absurd h h1.1
              · exact Or.inl h
              · exact Or.inr h
            have hu2 : e₂.1.1 = u₃ ∨ e₂.1.1 = u₄ := by
              rcases (hdeg_w2 _).mp (h2w ▸ e₂.2) with h | h | h
              · exact absurd h h2.1
              · exact Or.inl h
              · exact Or.inr h
            have hne_u : e₁.1.1 ≠ e₂.1.1 := fun h ↦ heq (Subtype.ext (Prod.ext h.symm (h2w.trans h1w.symm)))
            have hdeg3' : ∀ u, H.adj u w₂ ↔ u = a₀ ∨ u = e₁.1.1 ∨ u = e₂.1.1 := fun u ↦ by
              rw [hdeg_w2 u]
              rcases hu1 with h1' | h1' <;> rcases hu2 with h2' | h2'
              · exact absurd (h1'.trans h2'.symm) hne_u
              · simp [h1', h2']
              · simp [h1', h2', or_comm]
              · exact absurd (h1'.trans h2'.symm) hne_u
            have hm' := HasMatchingMinor.trans
              (xAug_R2 H a₀ v rest₂.reverse e₁ e₂ e₁.1.1 e₂.1.1 w₂
                (Prod.ext rfl h1w) (Prod.ext rfl h2w) h1.1.symm h2.1.symm hne_u hdeg3' hv2
                (fun e he hne1 hne2 hw' ↦ by
                  have hpe := hphi_w e (by rw [hes]; simp [he])
                  rcases (hdeg_w2 _).mp (hw' ▸ e.2) with h | h | h
                  · exact hpe.1 h
                  · rcases hu1 with h1' | h1'
                    · exact hne1 (Subtype.ext (Prod.ext (h.trans h1'.symm) (hw'.trans h1w.symm)))
                    · rcases hu2 with h2' | h2'
                      · exact hne2 (Subtype.ext (Prod.ext (h.trans h2'.symm) (hw'.trans h2w.symm)))
                      · exact absurd (h1'.trans h2'.symm) hne_u
                  · rcases hu1 with h1' | h1'
                    · rcases hu2 with h2' | h2'
                      · exact absurd (h1'.trans h2'.symm) hne_u
                      · exact hne2 (Subtype.ext (Prod.ext (h.trans h2'.symm) (hw'.trans h2w.symm)))
                    · exact hne1 (Subtype.ext (Prod.ext (h.trans h1'.symm) (hw'.trans h1w.symm)))))
              (by rw [← hes]; exact hm)
            have hle := hmin a₀ rest₂.reverse v (by simp)
              (fun e he ↦ hphi e (by rw [hes]; simp [he])) hv hm'
            rw [hes] at hle; simp at hle
        · right; right
          refine ⟨e₁, e₂, h1.1, h2.1, ?_, ?_⟩
          · rcases h1.2 with h1w | h1w <;> rcases h2.2 with h2w | h2w
            · exact absurd (h1w.trans h2w.symm) hw
            · exact Or.inl ⟨h1w, h2w⟩
            · exact Or.inr ⟨h1w, h2w⟩
            · exact absurd (h1w.trans h2w.symm) hw
          · exact HasMatchingMinor.trans
              (hasMatchingMinor_partialXAug_suffix H a₀ rest₂.reverse [e₂, e₁] v)
              (by rw [← hes]; exact hm)

/-- RST (4.10) when a₀ has degree 2 with one degree-2 neighbor w₁ and one degree-3 neighbor w₂:
only Kind 1 (es = []) and Kind 2 (es = [e₁] at w₂) survive! -/
theorem rst_4_10_deg2_deg3 {U₁ W₁ U₂ W₂ : Type}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H : BipGraph U₁ W₁} {G : BipGraph U₂ W₂}
    (hbr : G.IsBrace) (h3 : 3 ≤ Fintype.card U₂)
    (hcb : HasConformalBisubdivision H G)
    (a₀ : U₁) (w₁ w₂ : W₁) (hw12 : w₁ ≠ w₂)
    (hdeg_a₀ : ∀ w, H.adj a₀ w ↔ w = w₁ ∨ w = w₂)
    (u₀ u₁ u₂ : U₁)
    (hdeg_w1 : HasDegTwoW H w₁ a₀ u₀)
    (hdeg_w2 : ∀ u, H.adj u w₂ ↔ u = a₀ ∨ u = u₁ ∨ u = u₂)
    (hfull : ({w₁, w₂} : Finset W₁) ≠ Finset.univ) :
    (∃ v : W₁, v ≠ w₁ ∧ v ≠ w₂ ∧ HasMatchingMinor (addEdge H a₀ v) G) ∨
    (∃ (e₁ : Edge H) (v : W₁),
      e₁.1.1 ≠ a₀ ∧ e₁.1.2 = w₂ ∧ v ≠ w₁ ∧ v ≠ w₂ ∧
      HasMatchingMinor (xAugGraph H a₀ [e₁] v) G) := by
  have hnbhd : nbhdU H {a₀} = {w₁, w₂} := by
    ext w; simp [nbhdU, hdeg_a₀]
  have hXcard : (nbhdU H {a₀}).card ≤ ({a₀} : Finset U₁).card + 1 := by
    rw [hnbhd, Finset.card_singleton]; exact Finset.card_le_two
  have hXfull : nbhdU H {a₀} ≠ Finset.univ := by rwa [hnbhd]
  rcases exists_min_xAug_matchingMinor_of_brace hbr h3 hcb {a₀} (Finset.singleton_nonempty a₀)
    hXcard hXfull with ⟨a', es, v, ha', hphi, hv, hm, hmin⟩
  have ha'eq : a' = a₀ := Finset.mem_singleton.mp ha'
  subst a'
  have hv1 : v ≠ w₁ := fun h ↦ hv (by rw [hnbhd, h]; simp)
  have hv2 : v ≠ w₂ := fun h ↦ hv (by rw [hnbhd, h]; simp)
  have hphi_w : ∀ e ∈ es, e.1.1 ≠ a₀ ∧ (e.1.2 = w₁ ∨ e.1.2 = w₂) := by
    intro e he
    have := hphi e he
    rw [PhiEdge, Finset.mem_singleton, hnbhd] at this
    simpa using this
  have huniq_w1 : ∀ e ∈ es, e.1.2 = w₁ → e.1.1 = u₀ := by
    intro e he hw
    have hpe := hphi_w e he
    rcases (hdeg_w1.2 e.1.1).mp (hw ▸ e.2) with h | h
    · exact absurd h hpe.1
    · exact h
  cases hrev : es.reverse with
  | nil =>
    have hes : es = [] := List.reverse_eq_nil_iff.mp hrev
    subst hes
    left; exact ⟨v, hv1, hv2, hm⟩
  | cons e₁ rest₁ =>
    have hes1 : es = rest₁.reverse ++ [e₁] := by
      have := congrArg List.reverse hrev
      simpa using this
    have h1 := hphi_w e₁ (by rw [hes1]; simp)
    have h1w2 : e₁.1.2 = w₂ := by
      rcases h1.2 with h1w1 | h1w2
      · exfalso
        have hu0 := huniq_w1 e₁ (by rw [hes1]; simp) h1w1
        have hm' := HasMatchingMinor.trans
          (xAug_R3 H a₀ v rest₁.reverse e₁ u₀ w₁ (Prod.ext hu0 h1w1) hdeg_w1 hv1
            (fun e he hne hw' ↦ by
              have hu0' := huniq_w1 e (by rw [hes1]; simp [he]) hw'
              exact hne (Subtype.ext (Prod.ext (hu0'.trans hu0.symm) (hw'.trans h1w1.symm)))))
          (by rw [← hes1]; exact hm)
        have hle := hmin a₀ rest₁.reverse v (by simp)
          (fun e he ↦ hphi e (by rw [hes1]; simp [he])) hv hm'
        rw [hes1] at hle; simp at hle
      · exact h1w2
    cases rest₁ with
    | nil =>
      have hes : es = [e₁] := by simpa using hes1
      subst hes
      right; exact ⟨e₁, v, h1.1, h1w2, hv1, hv2, hm⟩
    | cons e₂ rest₂ =>
      exfalso
      have hes : es = rest₂.reverse ++ [e₂, e₁] := by
        have := congrArg List.reverse hrev
        simpa [List.append_assoc] using this
      have h2 := hphi_w e₂ (by rw [hes]; simp)
      by_cases heq : e₂ = e₁
      · subst e₂
        have hm' := HasMatchingMinor.trans
          (xAug_R1 H a₀ v rest₂.reverse [] e₁ h1.1)
          (by rw [← hes]; exact hm)
        have hle := hmin a₀ (rest₂.reverse ++ []) v (by simp)
          (fun e he ↦ hphi e (by rw [hes]; simp at he; simp [he])) hv hm'
        rw [hes] at hle; simp at hle
      · rcases h2.2 with h2w1 | h2w2
        · have hu0 := huniq_w1 e₂ (by rw [hes]; simp) h2w1
          have hm' := HasMatchingMinor.trans
            (xAug_R3_second H a₀ v rest₂.reverse e₂ e₁ u₀ e₁.1.1 w₁ w₂
              (Prod.ext hu0 h2w1) (Prod.ext rfl h1w2) hw12 h1.1.symm hdeg_w1 hv1
              (fun e he hne2 _ hw' ↦ by
                have hu0' := huniq_w1 e (by rw [hes]; simp [he]) hw'
                exact hne2 (Subtype.ext (Prod.ext (hu0'.trans hu0.symm) (hw'.trans h2w1.symm)))))
            (by rw [← hes]; exact hm)
          have hle := hmin a₀ rest₂.reverse v (by simp)
            (fun e he ↦ hphi e (by rw [hes]; simp [he])) hv hm'
          rw [hes] at hle; simp at hle
        · have hu1 : e₁.1.1 = u₁ ∨ e₁.1.1 = u₂ := by
            rcases (hdeg_w2 _).mp (h1w2 ▸ e₁.2) with h | h | h
            · exact absurd h h1.1
            · exact Or.inl h
            · exact Or.inr h
          have hu2 : e₂.1.1 = u₁ ∨ e₂.1.1 = u₂ := by
            rcases (hdeg_w2 _).mp (h2w2 ▸ e₂.2) with h | h | h
            · exact absurd h h2.1
            · exact Or.inl h
            · exact Or.inr h
          have hne_u : e₁.1.1 ≠ e₂.1.1 := fun h ↦ heq (Subtype.ext (Prod.ext h.symm (h2w2.trans h1w2.symm)))
          have hdeg3' : ∀ u, H.adj u w₂ ↔ u = a₀ ∨ u = e₁.1.1 ∨ u = e₂.1.1 := fun u ↦ by
            rw [hdeg_w2 u]
            rcases hu1 with h1' | h1' <;> rcases hu2 with h2' | h2'
            · exact absurd (h1'.trans h2'.symm) hne_u
            · simp [h1', h2']
            · simp [h1', h2', or_comm]
            · exact absurd (h1'.trans h2'.symm) hne_u
          have hm' := HasMatchingMinor.trans
            (xAug_R2 H a₀ v rest₂.reverse e₁ e₂ e₁.1.1 e₂.1.1 w₂
              (Prod.ext rfl h1w2) (Prod.ext rfl h2w2) h1.1.symm h2.1.symm hne_u hdeg3' hv2
              (fun e he hne1 hne2 hw' ↦ by
                have hpe := hphi_w e (by rw [hes]; simp [he])
                rcases (hdeg_w2 _).mp (hw' ▸ e.2) with h | h | h
                · exact hpe.1 h
                · rcases hu1 with h1' | h1'
                  · exact hne1 (Subtype.ext (Prod.ext (h.trans h1'.symm) (hw'.trans h1w2.symm)))
                  · rcases hu2 with h2' | h2'
                    · exact hne2 (Subtype.ext (Prod.ext (h.trans h2'.symm) (hw'.trans h2w2.symm)))
                    · exact absurd (h1'.trans h2'.symm) hne_u
                · rcases hu1 with h1' | h1'
                  · rcases hu2 with h2' | h2'
                    · exact absurd (h1'.trans h2'.symm) hne_u
                    · exact hne2 (Subtype.ext (Prod.ext (h.trans h2'.symm) (hw'.trans h2w2.symm)))
                  · exact hne1 (Subtype.ext (Prod.ext (h.trans h1'.symm) (hw'.trans h1w2.symm)))))
            (by rw [← hes]; exact hm)
          have hle := hmin a₀ rest₂.reverse v (by simp)
            (fun e he ↦ hphi e (by rw [hes]; simp [he])) hv hm'
          rw [hes] at hle; simp at hle


/-! ### Part 7D: Concrete finite-graph helpers, CrossExt (RST 5.1), and HexExt (RST 5.2) -/

instance instDecidableHasDegTwoU {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (G : BipGraph U W) (u₀ : U) (w₁ w₂ : W) :
    Decidable (HasDegTwoU G u₀ w₁ w₂) := by
  unfold HasDegTwoU; infer_instance

instance instDecidableHasDegTwoW {U W : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (G : BipGraph U W) (w₀ : W) (u₁ u₂ : U) :
    Decidable (HasDegTwoW G w₀ u₁ u₂) := by
  unfold HasDegTwoW; infer_instance

/-- Subgraph on the same vertex sets is a matching minor. -/
theorem hasMatchingMinor_of_subgraph {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {H G : BipGraph U W} (hsub : ∀ u w, H.adj u w → G.adj u w) :
    HasMatchingMinor H G := by
  refine HasMatchingMinor.conformal
    { ιU := Function.Embedding.refl U
      ιW := Function.Embedding.refl W
      map_adj := fun u w h ↦ hsub u w h
      M_rest :=
        { toFun := fun x ↦ absurd ⟨x.1, rfl⟩ x.2
          invFun := fun y ↦ absurd ⟨y.1, rfl⟩ y.2
          left_inv := fun x ↦ absurd ⟨x.1, rfl⟩ x.2
          right_inv := fun y ↦ absurd ⟨y.1, rfl⟩ y.2 }
      M_rest_adj := fun x ↦ absurd ⟨x.1, rfl⟩ x.2 }

/-- Delete a single edge (u₀, w₀) from G. -/
def delEdge {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W) (u₀ : U) (w₀ : W) : BipGraph U W where
  adj u w := G.adj u w ∧ ¬(u = u₀ ∧ w = w₀)
  decAdj _ _ := inferInstance

theorem hasMatchingMinor_delEdge {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W) (u₀ : U) (w₀ : W) :
    HasMatchingMinor (delEdge G u₀ w₀) G :=
  hasMatchingMinor_of_subgraph (fun _ _ h ↦ h.1)

/-- Construct BipGraph.Iso from bijections (no need to write invFun/left_inv/right_inv). -/
noncomputable def mkIsoOfBijective {U₁ W₁ U₂ W₂ : Type}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    (H : BipGraph U₁ W₁) (K : BipGraph U₂ W₂)
    (fU : U₁ → U₂) (fW : W₁ → W₂)
    (hU : Function.Bijective fU) (hW : Function.Bijective fW)
    (hadj : ∀ u w, K.adj (fU u) (fW w) ↔ H.adj u w) :
    BipGraph.Iso H K where
  eU := Equiv.ofBijective fU hU
  eW := Equiv.ofBijective fW hW
  map_adj := hadj

/-- Cross-extension of HeawoodGraph at u = 0 on edges (0, 0) and (0, 1), on Fin 9 × Fin 9:
0..6 = Heawood vertices (without (0,0) and (0,1)),
U: 7 = a₁ (to w=1), 8 = a₂ (to w=0);
W: 7 = b₁, 8 = b₂ (both adjacent to 0, 7, 8). -/
def crossExtHeawood : BipGraph (Fin 9) (Fin 9) where
  adj u w :=
    if hu : u.val < 7 then
      if hw : w.val < 7 then
        HeawoodGraph.adj ⟨u.val, hu⟩ ⟨w.val, hw⟩ ∧ ¬(u.val = 0 ∧ (w.val = 0 ∨ w.val = 1))
      else u.val = 0
    else if hw : w.val < 7 then
      (u.val = 7 ∧ w.val = 1) ∨ (u.val = 8 ∧ w.val = 0)
    else True
  decAdj _ _ := inferInstance

private lemma crossExtHeawood_hasMaxDegLeThree : HasMaxDegLeThree crossExtHeawood := by
  unfold HasMaxDegLeThree crossExtHeawood; decide

/-- Symmetry of crossExtHeawood swapping b₁ = 7 ↔ b₂ = 8. -/
def crossExtHeawood_swapB : BipGraph.Iso crossExtHeawood crossExtHeawood where
  eU := Equiv.refl (Fin 9)
  eW := Equiv.swap (7 : Fin 9) (8 : Fin 9)
  map_adj := by decide

/-- Adding (x, 7) to crossExtHeawood (for x ∈ {1..6}) contains Heawood + (x, 1). -/
private lemma crossExt_addEdge_to_w1 (x : Fin 7) (hx : x ≠ 0) :
    HasMatchingMinor
      (addEdge HeawoodGraph.toBipGraph x 1)
      (addEdge crossExtHeawood ⟨x.val, by omega⟩ 7) := by
  let G0 := addEdge crossExtHeawood ⟨x.val, by omega⟩ 7
  let G1 := delEdge (delEdge G0 7 8) 8 7
  have h1 : HasMatchingMinor G1 G0 :=
    HasMatchingMinor.trans (hasMatchingMinor_delEdge _ _ _) (hasMatchingMinor_delEdge _ _ _)
  have hd7 : HasDegTwoU G1 7 1 7 := by
    fin_cases x <;> first | exact absurd rfl hx | decide
  let G2 := bicontractU G1 7 1 7
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 7 1 7 hd7
  have hd8 : HasDegTwoU G2 ⟨8, by decide⟩ ⟨0, by decide⟩ ⟨8, by decide⟩ := by
    fin_cases x <;> first | exact absurd rfl hx | decide
  let G3 := bicontractU G2 ⟨8, by decide⟩ ⟨0, by decide⟩ ⟨8, by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd8
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 h1))
  refine mkIsoOfBijective _ _
    (fun u : Fin 7 ↦ ⟨⟨⟨u.val, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp at this; omega⟩,
      by intro h; have := congrArg (fun z ↦ z.1.val) h; dsimp at this; omega⟩)
    (fun w : Fin 7 ↦ ⟨⟨⟨w.val, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp at this; omega⟩,
      by intro h; have := congrArg (fun z ↦ z.1.val) h; dsimp at this; omega⟩)
    ?_ ?_ ?_
  · fin_cases x <;> first | exact absurd rfl hx | decide
  · fin_cases x <;> first | exact absurd rfl hx | decide
  · fin_cases x <;> first | exact absurd rfl hx | decide

/-- Adding (x, 7) to crossExtHeawood (for x ∈ {1..6}) contains Heawood + (x, 0). -/
private lemma crossExt_addEdge_to_w0 (x : Fin 7) (hx : x ≠ 0) :
    HasMatchingMinor
      (addEdge HeawoodGraph.toBipGraph x 0)
      (addEdge crossExtHeawood ⟨x.val, by omega⟩ 7) := by
  let G0 := addEdge crossExtHeawood ⟨x.val, by omega⟩ 7
  let G1 := delEdge (delEdge G0 0 7) 8 8
  have h1 : HasMatchingMinor G1 G0 :=
    HasMatchingMinor.trans (hasMatchingMinor_delEdge _ _ _) (hasMatchingMinor_delEdge _ _ _)
  have hd0 : HasDegTwoU G1 0 3 8 := by
    fin_cases x <;> first | exact absurd rfl hx | decide
  let G2 := bicontractU G1 0 3 8
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 0 3 8 hd0
  have hd8 : HasDegTwoU G2 ⟨8, by decide⟩ ⟨0, by decide⟩ ⟨7, by decide⟩ := by
    fin_cases x <;> first | exact absurd rfl hx | decide
  let G3 := bicontractU G2 ⟨8, by decide⟩ ⟨0, by decide⟩ ⟨7, by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd8
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 h1))
  refine mkIsoOfBijective _ _
    (fun u : Fin 7 ↦
      if hu : u = 0 then ⟨⟨⟨7, by decide⟩, by decide⟩, by decide⟩
      else ⟨⟨⟨u.val, by omega⟩, by intro h; exact hu (Fin.ext (by simpa using congrArg Fin.val h))⟩,
        by intro h; have := congrArg (fun z ↦ z.1.val) h; dsimp at this; omega⟩)
    (fun w : Fin 7 ↦ ⟨⟨⟨w.val, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp at this; omega⟩,
      by intro h; have := congrArg (fun z ↦ z.1.val) h; dsimp at this; omega⟩)
    ?_ ?_ ?_
  · fin_cases x <;> first | exact absurd rfl hx | decide
  · fin_cases x <;> first | exact absurd rfl hx | decide
  · fin_cases x <;> first | exact absurd rfl hx | decide

/-- RST (5.1) for Heawood: no Pfaffian brace contains crossExtHeawood as a matching minor. -/
theorem not_hasMatchingMinor_crossExt {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {G : BipGraph U W} (hbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hm : HasMatchingMinor crossExtHeawood G) : False := by
  have hcb : HasConformalBisubdivision crossExtHeawood G :=
    hasConformalBisubdivision_of_hasMatchingMinor crossExtHeawood_hasMaxDegLeThree hm
  have hcbF : HasConformalBisubdivision (flipBipGraph crossExtHeawood) (flipBipGraph G) :=
    hasConformalBisubdivision_flip hcb
  have hbrF : (flipBipGraph G).IsBrace := isBrace_flip hbr
  have h3F : 3 ≤ Fintype.card W := by
    rcases hcbF with ⟨_, _, _, _, _, _, K, hb, ⟨cs⟩⟩
    have hle1 : Fintype.card (Fin 9) ≤ Fintype.card _ := card_le_of_isBisubdivision hb
    have hle2 := Fintype.card_le_of_injective cs.ιU cs.ιU.injective
    have : Fintype.card (Fin 9) = 9 := Fintype.card_fin 9
    omega
  let X : Finset (Fin 9) := {7, 8}
  have hXne : X.Nonempty := ⟨7, by simp [X]⟩
  have hnbhd : nbhdU (flipBipGraph crossExtHeawood) X = {0, 7, 8} := by
    ext w; simp [nbhdU, X, flipBipGraph]; fin_cases w <;> decide
  have hXcard : (nbhdU (flipBipGraph crossExtHeawood) X).card ≤ X.card + 1 := by
    rw [hnbhd]; decide
  have hXfull : nbhdU (flipBipGraph crossExtHeawood) X ≠ Finset.univ := by
    rw [hnbhd]; decide
  rcases exists_min_xAug_matchingMinor_of_brace hbrF h3F hcbF X hXne hXcard hXfull with
    ⟨a₀, es, v, ha₀, hphi, hv, hmX, hmin⟩
  have hv_lt : v.val < 7 ∧ v.val ≠ 0 := by
    rw [hnbhd] at hv
    fin_cases v <;> simp at hv ⊢
  cases hrev : es.reverse with
  | cons e₁ rest =>
    exfalso
    have hes : es = rest.reverse ++ [e₁] := by
      have := congrArg List.reverse hrev; simpa using this
    have he1_phi : PhiEdge (flipBipGraph crossExtHeawood) X e₁ := hphi e₁ (by rw [hes]; simp)
    rw [PhiEdge, hnbhd] at he1_phi
    have ha₀' : a₀ = 7 ∨ a₀ = 8 := by simpa [X] using ha₀
    let x_alt : Fin 9 := if a₀ = 7 then 8 else 7
    have hx_mem : x_alt ∈ X := by rcases ha₀' with rfl | rfl <;> simp [X, x_alt]
    have hax : a₀ ≠ x_alt := by rcases ha₀' with rfl | rfl <;> decide
    have hxu : x_alt ≠ e₁.1.1 := fun h ↦ he1_phi.1 (h ▸ hx_mem)
    have hve1 : v ≠ e₁.1.2 := fun h ↦ hv (by rw [hnbhd, h]; exact he1_phi.2)
    have hdeg3_all : ∀ (a₀' u₁ w₁ : Fin 9),
        (a₀' = 7 ∨ a₀' = 8) → (u₁ ≠ 7 ∧ u₁ ≠ 8) → (w₁ = 0 ∨ w₁ = 7 ∨ w₁ = 8) →
        (flipBipGraph crossExtHeawood).adj u₁ w₁ →
        ∀ u, (flipBipGraph crossExtHeawood).adj u w₁ ↔ u = a₀' ∨ u = (if a₀' = 7 then 8 else 7) ∨ u = u₁ := by
      decide
    have hdeg3 : ∀ u, (flipBipGraph crossExtHeawood).adj u e₁.1.2 ↔ u = a₀ ∨ u = x_alt ∨ u = e₁.1.1 :=
      hdeg3_all a₀ e₁.1.1 e₁.1.2 ha₀' (by simpa [X] using he1_phi.1) (by simpa using he1_phi.2) e₁.2
    have hlast : ∀ e ∈ rest.reverse, e ≠ e₁ → e.1.2 ≠ e₁.1.2 := by
      intro e he hne hw
      have hep : PhiEdge (flipBipGraph crossExtHeawood) X e := hphi e (by rw [hes]; simp [he])
      have hadj : (flipBipGraph crossExtHeawood).adj e.1.1 e₁.1.2 := hw ▸ e.2
      rcases (hdeg3 e.1.1).mp hadj with h | h | h
      · exact hep.1 (h ▸ ha₀)
      · exact hep.1 (h ▸ hx_mem)
      · exact hne (Subtype.ext (Prod.ext h hw))
    have hm' := HasMatchingMinor.trans
      (xAug_R4 (flipBipGraph crossExtHeawood) a₀ x_alt v rest.reverse e₁ e₁.1.1 e₁.1.2
        rfl hax hxu hdeg3 hve1 hlast)
      (by rw [← hes]; exact hmX)
    have hle := hmin x_alt rest.reverse v hx_mem
      (fun e he ↦ hphi e (by rw [hes]; simp [he])) hv hm'
    rw [hes] at hle; simp at hle
  | nil =>
    have hes : es = [] := List.reverse_eq_nil_iff.mp hrev
    subst hes
    have hmG : HasMatchingMinor (addEdge crossExtHeawood v a₀) G := by
      have hm1 : HasMatchingMinor (flipBipGraph (addEdge crossExtHeawood v a₀)) (flipBipGraph G) :=
        HasMatchingMinor.trans (HasMatchingMinor.iso (addEdge_flip_iso crossExtHeawood v a₀)) hmX
      exact hasMatchingMinor_of_flip hm1
    have hm7 : HasMatchingMinor (addEdge crossExtHeawood v 7) G := by
      rcases (by simpa [X] using ha₀ : a₀ = 7 ∨ a₀ = 8) with rfl | rfl
      · exact hmG
      · refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) hmG
        exact
          { eU := crossExtHeawood_swapB.eU
            eW := crossExtHeawood_swapB.eW
            map_adj := fun a b ↦ by
              dsimp only [addEdge]
              rw [crossExtHeawood_swapB.map_adj a b]
              dsimp only [crossExtHeawood_swapB, Equiv.refl_apply]
              have hsw : Equiv.swap (7 : Fin 9) 8 b = 8 ↔ b = 7 := by
                fin_cases b <;> decide
              rw [hsw] }
    let x : Fin 7 := ⟨v.val, hv_lt.1⟩
    have hx : x ≠ 0 := fun h ↦ hv_lt.2 (congrArg Fin.val h)
    have hv_eq : (⟨x.val, by omega⟩ : Fin 9) = v := Fin.ext rfl
    rw [← hv_eq] at hm7
    exact false_of_heawood_flexible hpf 0 x 1 0 hx (by decide) (by decide) (by decide)
      (HasMatchingMinor.trans (crossExt_addEdge_to_w1 x hx) hm7)
      (HasMatchingMinor.trans (crossExt_addEdge_to_w0 x hx) hm7)

/-- Hexagonal extension of HeawoodGraph at u = 0 on Fin 10 × Fin 10:
0..6 = Heawood vertices (without (0,0), (0,1), (0,3)),
U: 7 = a₀ (to w=0), 8 = a₁ (to w=1), 9 = a₃ (to w=3);
W: 7 = b₀, 8 = b₁, 9 = b₃;
0 adj to {7, 8, 9}; 6-cycle: (7,7),(7,8),(8,8),(8,9),(9,9),(9,7). -/
def hexExtHeawood : BipGraph (Fin 10) (Fin 10) where
  adj u w :=
    if hu : u.val < 7 then
      if hw : w.val < 7 then
        HeawoodGraph.adj ⟨u.val, hu⟩ ⟨w.val, hw⟩ ∧ u.val ≠ 0
      else u.val = 0
    else if _hw : w.val < 7 then
      (u.val = 7 ∧ w.val = 0) ∨ (u.val = 8 ∧ w.val = 1) ∨ (u.val = 9 ∧ w.val = 3)
    else
      (u.val = 7 ∧ (w.val = 7 ∨ w.val = 8)) ∨
      (u.val = 8 ∧ (w.val = 8 ∨ w.val = 9)) ∨
      (u.val = 9 ∧ (w.val = 9 ∨ w.val = 7))
  decAdj _ _ := inferInstance

private lemma hexExtHeawood_hasMaxDegLeThree : HasMaxDegLeThree hexExtHeawood := by
  unfold HasMaxDegLeThree hexExtHeawood; decide

/-- Cyclic order-3 automorphism of hexExtHeawood mapping (7, 8, 9) ↦ (8, 9, 7) on both U and W. -/
def hexExtHeawood_cycle : BipGraph.Iso hexExtHeawood hexExtHeawood where
  eU :=
    { toFun := ![0, 2, 4, 6, 1, 3, 5, 8, 9, 7]
      invFun := ![0, 4, 1, 5, 2, 6, 3, 9, 7, 8]
      left_inv := by decide
      right_inv := by decide }
  eW :=
    { toFun := ![1, 3, 5, 0, 2, 4, 6, 8, 9, 7]
      invFun := ![3, 0, 4, 1, 5, 2, 6, 9, 7, 8]
      left_inv := by decide
      right_inv := by decide }
  map_adj := by decide

/-- Adding (x, 7) to hexExtHeawood (for x ∈ {1..6}) contains Heawood + (x, 0). -/
private lemma hexExt_addEdge_to_w0 (x : Fin 7) (hx : x ≠ 0) :
    HasMatchingMinor
      (addEdge HeawoodGraph.toBipGraph x 0)
      (addEdge hexExtHeawood ⟨x.val, by omega⟩ 7) := by
  let G0 := addEdge hexExtHeawood ⟨x.val, by omega⟩ 7
  let G1 := delEdge (delEdge (delEdge G0 7 8) 8 9) 9 7
  have h1 : HasMatchingMinor G1 G0 :=
    HasMatchingMinor.trans (hasMatchingMinor_delEdge _ _ _)
      (HasMatchingMinor.trans (hasMatchingMinor_delEdge _ _ _) (hasMatchingMinor_delEdge _ _ _))
  have hd7 : HasDegTwoU G1 7 0 7 := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G2 := bicontractU G1 7 0 7
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 7 0 7 hd7
  have hd8 : HasDegTwoU G2 ⟨8, by decide⟩ ⟨1, by decide⟩ ⟨8, by decide⟩ := by
    fin_cases x <;> first | exact absurd rfl hx | decide
  let G3 := bicontractU G2 ⟨8, by decide⟩ ⟨1, by decide⟩ ⟨8, by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd8
  have hd9 : HasDegTwoU G3 ⟨⟨9, by decide⟩, by decide⟩ ⟨⟨3, by decide⟩, by decide⟩ ⟨⟨9, by decide⟩, by decide⟩ := by
    fin_cases x <;> first | exact absurd rfl hx | decide
  let G4 := bicontractU G3 ⟨⟨9, by decide⟩, by decide⟩ ⟨⟨3, by decide⟩, by decide⟩ ⟨⟨9, by decide⟩, by decide⟩
  have h4 : HasMatchingMinor G4 G3 := HasMatchingMinor.bicontractU G3 _ _ _ hd9
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_)
    (HasMatchingMinor.trans h4 (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 h1)))
  refine mkIsoOfBijective _ _
    (fun u : Fin 7 ↦ ⟨⟨⟨⟨u.val, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp at this; omega⟩,
      by intro h; have := congrArg (fun z ↦ z.1.val) h; dsimp at this; omega⟩,
      by intro h; have := congrArg (fun z ↦ z.1.1.val) h; dsimp at this; omega⟩)
    (fun w : Fin 7 ↦ ⟨⟨⟨⟨w.val, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp at this; omega⟩,
      by intro h; have := congrArg (fun z ↦ z.1.val) h; dsimp at this; omega⟩,
      by intro h; have := congrArg (fun z ↦ z.1.1.val) h; dsimp at this; omega⟩)
    ?_ ?_ ?_
  · fin_cases x <;> first | exact absurd rfl hx | decide
  · fin_cases x <;> first | exact absurd rfl hx | decide
  · fin_cases x <;> first | exact absurd rfl hx | decide

/-- Adding (x, 7) to hexExtHeawood (for x ∈ {1..6}) contains Heawood + (x, 3). -/
private lemma hexExt_addEdge_to_w3 (x : Fin 7) (hx : x ≠ 0) :
    HasMatchingMinor
      (addEdge HeawoodGraph.toBipGraph x 3)
      (addEdge hexExtHeawood ⟨x.val, by omega⟩ 7) := by
  let G0 := addEdge hexExtHeawood ⟨x.val, by omega⟩ 7
  let G1 := delEdge (delEdge (delEdge G0 7 7) 8 8) 9 9
  have h1 : HasMatchingMinor G1 G0 :=
    HasMatchingMinor.trans (hasMatchingMinor_delEdge _ _ _)
      (HasMatchingMinor.trans (hasMatchingMinor_delEdge _ _ _) (hasMatchingMinor_delEdge _ _ _))
  have hd7 : HasDegTwoU G1 7 0 8 := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G2 := bicontractU G1 7 0 8
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 7 0 8 hd7
  have hd8 : HasDegTwoU G2 ⟨8, by decide⟩ ⟨1, by decide⟩ ⟨9, by decide⟩ := by
    fin_cases x <;> first | exact absurd rfl hx | decide
  let G3 := bicontractU G2 ⟨8, by decide⟩ ⟨1, by decide⟩ ⟨9, by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd8
  have hd9 : HasDegTwoU G3 ⟨⟨9, by decide⟩, by decide⟩ ⟨⟨3, by decide⟩, by decide⟩ ⟨⟨7, by decide⟩, by decide⟩ := by
    fin_cases x <;> first | exact absurd rfl hx | decide
  let G4 := bicontractU G3 ⟨⟨9, by decide⟩, by decide⟩ ⟨⟨3, by decide⟩, by decide⟩ ⟨⟨7, by decide⟩, by decide⟩
  have h4 : HasMatchingMinor G4 G3 := HasMatchingMinor.bicontractU G3 _ _ _ hd9
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_)
    (HasMatchingMinor.trans h4 (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 h1)))
  refine mkIsoOfBijective _ _
    (fun u : Fin 7 ↦ ⟨⟨⟨⟨u.val, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp at this; omega⟩,
      by intro h; have := congrArg (fun z ↦ z.1.val) h; dsimp at this; omega⟩,
      by intro h; have := congrArg (fun z ↦ z.1.1.val) h; dsimp at this; omega⟩)
    (fun w : Fin 7 ↦ ⟨⟨⟨⟨w.val, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp at this; omega⟩,
      by intro h; have := congrArg (fun z ↦ z.1.val) h; dsimp at this; omega⟩,
      by intro h; have := congrArg (fun z ↦ z.1.1.val) h; dsimp at this; omega⟩)
    ?_ ?_ ?_
  · fin_cases x <;> first | exact absurd rfl hx | decide
  · fin_cases x <;> first | exact absurd rfl hx | decide
  · fin_cases x <;> first | exact absurd rfl hx | decide

/-- Computable model of flipBipGraph (buildPartialXAug (flipBipGraph hexExtHeawood) 7 [(1, 8)]).graph. -/
private def hexStepGraph : BipGraph (Option (Fin 10)) (Option (Fin 10)) :=
  flipBipGraph (addEdge (edgeBisubdivide (flipBipGraph hexExtHeawood) 1 8) (some 7) none)

private lemma hexExt_step_contains_crossExt :
    HasMatchingMinor crossExtHeawood hexStepGraph := by
  let G1 := delEdge (delEdge hexStepGraph (some 8) (some 9)) (some 9) (some 7)
  have h1 : HasMatchingMinor G1 hexStepGraph :=
    HasMatchingMinor.trans (hasMatchingMinor_delEdge _ _ _) (hasMatchingMinor_delEdge _ _ _)
  have hd9 : HasDegTwoU G1 (some 9) (some 3) (some 9) := by decide
  let G2 := bicontractU G1 (some 9) (some 3) (some 9)
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd9
  have hdn : HasDegTwoW G2 ⟨none, by decide⟩ ⟨some 8, by decide⟩ ⟨none, by decide⟩ := by decide
  let G3 := bicontractW G2 ⟨none, by decide⟩ ⟨some 8, by decide⟩ ⟨none, by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractW G2 _ _ _ hdn
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 h1))
  refine mkIsoOfBijective _ _
    (fun u : Fin 9 ↦
      if hu : u.val < 7 then ⟨⟨some ⟨u.val, by omega⟩, by intro h; have := congrArg (fun o : Option (Fin 10) ↦ o.elim 99 Fin.val) h; dsimp at this; omega⟩, by simp⟩
      else if u.val = 7 then ⟨⟨some 8, by decide⟩, by decide⟩
      else ⟨⟨some 7, by decide⟩, by decide⟩)
    (fun w : Fin 9 ↦
      if hw : w.val < 7 then ⟨⟨some ⟨w.val, by omega⟩, by intro h; have := congrArg (fun o : Option (Fin 10) ↦ o.elim 99 Fin.val) h; dsimp at this; omega⟩, by simp⟩
      else if w.val = 7 then ⟨⟨some 7, by decide⟩, by decide⟩
      else ⟨⟨some 8, by decide⟩, by decide⟩)
    (by decide) (by decide) (by decide)

/-- RST (5.2) for Heawood: no Pfaffian brace contains hexExtHeawood as a matching minor. -/
theorem not_hasMatchingMinor_hexExt {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {G : BipGraph U W} (hbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hm : HasMatchingMinor hexExtHeawood G) : False := by
  have hcb : HasConformalBisubdivision hexExtHeawood G :=
    hasConformalBisubdivision_of_hasMatchingMinor hexExtHeawood_hasMaxDegLeThree hm
  have hcbF : HasConformalBisubdivision (flipBipGraph hexExtHeawood) (flipBipGraph G) :=
    hasConformalBisubdivision_flip hcb
  have hbrF : (flipBipGraph G).IsBrace := isBrace_flip hbr
  have h3F : 3 ≤ Fintype.card W := by
    rcases hcbF with ⟨_, _, _, _, _, _, K, hb, ⟨cs⟩⟩
    have hle1 : Fintype.card (Fin 10) ≤ Fintype.card _ := card_le_of_isBisubdivision hb
    have hle2 := Fintype.card_le_of_injective cs.ιU cs.ιU.injective
    have : Fintype.card (Fin 10) = 10 := Fintype.card_fin 10
    omega
  let X : Finset (Fin 10) := {7, 8, 9}
  have hXne : X.Nonempty := ⟨7, by simp [X]⟩
  have hnbhd : nbhdU (flipBipGraph hexExtHeawood) X = {0, 7, 8, 9} := by
    ext w; simp [nbhdU, X, flipBipGraph]; fin_cases w <;> decide
  have hXcard : (nbhdU (flipBipGraph hexExtHeawood) X).card ≤ X.card + 1 := by
    rw [hnbhd]; decide
  have hXfull : nbhdU (flipBipGraph hexExtHeawood) X ≠ Finset.univ := by
    rw [hnbhd]; decide
  rcases exists_min_xAug_matchingMinor_of_brace hbrF h3F hcbF X hXne hXcard hXfull with
    ⟨a₀, es, v, ha₀, hphi, hv, hmX, hmin⟩
  have hv_lt : v.val < 7 ∧ v.val ≠ 0 := by
    rw [hnbhd] at hv
    fin_cases v <;> simp at hv ⊢
  have ha₀' : a₀ = 7 ∨ a₀ = 8 ∨ a₀ = 9 := by simpa [X] using ha₀
  cases hrev : es.reverse with
  | nil =>
    have hes : es = [] := List.reverse_eq_nil_iff.mp hrev
    subst hes
    have hmG : HasMatchingMinor (addEdge hexExtHeawood v a₀) G :=
      hasMatchingMinor_of_flip
        (HasMatchingMinor.trans (HasMatchingMinor.iso (addEdge_flip_iso hexExtHeawood v a₀)) hmX)
    have hm7 : ∃ v' : Fin 10, v'.val < 7 ∧ v'.val ≠ 0 ∧ HasMatchingMinor (addEdge hexExtHeawood v' 7) G := by
      rcases ha₀' with rfl | rfl | rfl
      · exact ⟨v, hv_lt.1, hv_lt.2, hmG⟩
      · refine ⟨hexExtHeawood_cycle.eU.symm v, ?_, ?_, HasMatchingMinor.trans (HasMatchingMinor.iso ?_) hmG⟩
        · fin_cases v <;> simp_all [hexExtHeawood_cycle]
        · fin_cases v <;> simp_all [hexExtHeawood_cycle]
        · exact
            { eU := hexExtHeawood_cycle.eU
              eW := hexExtHeawood_cycle.eW
              map_adj := fun a b ↦ by
                dsimp only [addEdge]
                rw [hexExtHeawood_cycle.map_adj a b]
                have hU : hexExtHeawood_cycle.eU a = v ↔ a = hexExtHeawood_cycle.eU.symm v :=
                  hexExtHeawood_cycle.eU.apply_eq_iff_eq_symm_apply
                have hW : hexExtHeawood_cycle.eW b = 8 ↔ b = 7 := by fin_cases b <;> decide
                rw [hU, hW] }
      · let cyc2 := bipGraphIso_trans hexExtHeawood_cycle hexExtHeawood_cycle
        refine ⟨cyc2.eU.symm v, ?_, ?_, HasMatchingMinor.trans (HasMatchingMinor.iso ?_) hmG⟩
        · fin_cases v <;> simp_all [cyc2, bipGraphIso_trans, hexExtHeawood_cycle]
        · fin_cases v <;> simp_all [cyc2, bipGraphIso_trans, hexExtHeawood_cycle]
        · exact
            { eU := cyc2.eU
              eW := cyc2.eW
              map_adj := fun a b ↦ by
                dsimp only [addEdge]
                rw [cyc2.map_adj a b]
                have hU : cyc2.eU a = v ↔ a = cyc2.eU.symm v := cyc2.eU.apply_eq_iff_eq_symm_apply
                have hW : cyc2.eW b = 9 ↔ b = 7 := by fin_cases b <;> decide
                rw [hU, hW] }
    rcases hm7 with ⟨v', hv'1, hv'2, hm7'⟩
    let x : Fin 7 := ⟨v'.val, hv'1⟩
    have hx : x ≠ 0 := fun h ↦ hv'2 (congrArg Fin.val h)
    have hv_eq : (⟨x.val, by omega⟩ : Fin 10) = v' := Fin.ext rfl
    rw [← hv_eq] at hm7'
    exact false_of_heawood_flexible hpf 0 x 0 3 hx (by decide) (by decide) (by decide)
      (HasMatchingMinor.trans (hexExt_addEdge_to_w0 x hx) hm7')
      (HasMatchingMinor.trans (hexExt_addEdge_to_w3 x hx) hm7')
  | cons e₁ rest =>
    have hes : es = rest.reverse ++ [e₁] := by
      have := congrArg List.reverse hrev; simpa using this
    have he1_phi : PhiEdge (flipBipGraph hexExtHeawood) X e₁ := hphi e₁ (by rw [hes]; simp)
    rw [PhiEdge, hnbhd] at he1_phi
    by_cases hadj_a0 : (flipBipGraph hexExtHeawood).adj a₀ e₁.1.2
    · exfalso
      have hx_all : ∀ (a₀' u₁ w₁ : Fin 10),
          (a₀' = 7 ∨ a₀' = 8 ∨ a₀' = 9) → (u₁ ≠ 7 ∧ u₁ ≠ 8 ∧ u₁ ≠ 9) →
          (w₁ = 0 ∨ w₁ = 7 ∨ w₁ = 8 ∨ w₁ = 9) →
          (flipBipGraph hexExtHeawood).adj u₁ w₁ →
          (flipBipGraph hexExtHeawood).adj a₀' w₁ →
          ∃ x_alt : Fin 10, (x_alt = 7 ∨ x_alt = 8 ∨ x_alt = 9) ∧ a₀' ≠ x_alt ∧ x_alt ≠ u₁ ∧
            ∀ u, (flipBipGraph hexExtHeawood).adj u w₁ ↔ u = a₀' ∨ u = x_alt ∨ u = u₁ := by
        decide
      rcases hx_all a₀ e₁.1.1 e₁.1.2 ha₀' (by simpa [X] using he1_phi.1) (by simpa using he1_phi.2) e₁.2 hadj_a0 with
        ⟨x_alt, hx_or, hax, hxu, hdeg3⟩
      have hx_mem : x_alt ∈ X := by simpa [X] using hx_or
      have hve1 : v ≠ e₁.1.2 := fun h ↦ hv (by rw [hnbhd, h]; exact he1_phi.2)
      have hlast : ∀ e ∈ rest.reverse, e ≠ e₁ → e.1.2 ≠ e₁.1.2 := by
        intro e he hne hw
        have hep : PhiEdge (flipBipGraph hexExtHeawood) X e := hphi e (by rw [hes]; simp [he])
        rcases (hdeg3 e.1.1).mp (hw ▸ e.2) with h | h | h
        · exact hep.1 (h ▸ ha₀)
        · exact hep.1 (h ▸ hx_mem)
        · exact hne (Subtype.ext (Prod.ext h hw))
      have hm' := HasMatchingMinor.trans
        (xAug_R4 (flipBipGraph hexExtHeawood) a₀ x_alt v rest.reverse e₁ e₁.1.1 e₁.1.2
          rfl hax hxu hdeg3 hve1 hlast)
        (by rw [← hes]; exact hmX)
      have hle := hmin x_alt rest.reverse v hx_mem
        (fun e he ↦ hphi e (by rw [hes]; simp [he])) hv hm'
      rw [hes] at hle; simp at hle
    · have hm_step : HasMatchingMinor (buildPartialXAug (flipBipGraph hexExtHeawood) a₀ [e₁]).graph
          (flipBipGraph G) :=
        HasMatchingMinor.trans
          (hasMatchingMinor_partialXAug_suffix (flipBipGraph hexExtHeawood) a₀ rest.reverse [e₁] v)
          (by rw [← hes]; exact hmX)
      have he1_all : ∀ (a₀' u₁ w₁ : Fin 10),
          (a₀' = 7 ∨ a₀' = 8 ∨ a₀' = 9) → (u₁ ≠ 7 ∧ u₁ ≠ 8 ∧ u₁ ≠ 9) →
          (w₁ = 0 ∨ w₁ = 7 ∨ w₁ = 8 ∨ w₁ = 9) →
          (flipBipGraph hexExtHeawood).adj u₁ w₁ →
          ¬ (flipBipGraph hexExtHeawood).adj a₀' w₁ →
          (a₀' = 7 ∧ u₁ = 1 ∧ w₁ = 8) ∨ (a₀' = 8 ∧ u₁ = 3 ∧ w₁ = 9) ∨ (a₀' = 9 ∧ u₁ = 0 ∧ w₁ = 7) := by
        decide
      have he1_val : (a₀ = 7 ∧ e₁.1 = (1, 8)) ∨ (a₀ = 8 ∧ e₁.1 = (3, 9)) ∨ (a₀ = 9 ∧ e₁.1 = (0, 7)) := by
        rcases he1_all a₀ e₁.1.1 e₁.1.2 ha₀' (by simpa [X] using he1_phi.1) (by simpa using he1_phi.2) e₁.2 hadj_a0 with
          ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact Or.inl ⟨h1, Prod.ext h2 h3⟩
        · exact Or.inr (Or.inl ⟨h1, Prod.ext h2 h3⟩)
        · exact Or.inr (Or.inr ⟨h1, Prod.ext h2 h3⟩)
      have hm78 : HasMatchingMinor (flipBipGraph hexStepGraph) (flipBipGraph G) := by
        rcases he1_val with ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩
        · have : e₁ = ⟨(1, 8), by decide⟩ := Subtype.ext he1
          subst this
          exact HasMatchingMinor.trans (HasMatchingMinor.iso (flipFlipIso _)) hm_step
        · have : e₁ = ⟨(3, 9), by decide⟩ := Subtype.ext he1
          subst this
          refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) hm_step
          exact
            { eU := Equiv.optionCongr hexExtHeawood_cycle.eW
              eW := Equiv.optionCongr hexExtHeawood_cycle.eU
              map_adj := fun a b ↦ by
                rcases a with _ | a <;> rcases b with _ | b <;>
                  simp [hexStepGraph, flipBipGraph, buildPartialXAug, addEdge, edgeBisubdivide]
                · change hexExtHeawood_cycle.eU b = 9 ↔ b = 8; fin_cases b <;> decide
                · change (hexExtHeawood_cycle.eW a = 3 ∨ hexExtHeawood_cycle.eW a = 8) ↔ (a = 1 ∨ a = 7)
                  fin_cases a <;> decide
                · have hma := hexExtHeawood_cycle.map_adj b a
                  have h1 : hexExtHeawood_cycle.eW a = 3 ↔ a = 1 := by fin_cases a <;> decide
                  have h2 : hexExtHeawood_cycle.eU b = 9 ↔ b = 8 := by fin_cases b <;> decide
                  rw [hma, h1, h2] }
        · have : e₁ = ⟨(0, 7), by decide⟩ := Subtype.ext he1
          subst this
          refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) hm_step
          let cyc2 := bipGraphIso_trans hexExtHeawood_cycle hexExtHeawood_cycle
          exact
            { eU := Equiv.optionCongr cyc2.eW
              eW := Equiv.optionCongr cyc2.eU
              map_adj := fun a b ↦ by
                rcases a with _ | a <;> rcases b with _ | b <;>
                  simp [hexStepGraph, flipBipGraph, buildPartialXAug, addEdge, edgeBisubdivide]
                · change cyc2.eU b = 7 ↔ b = 8; fin_cases b <;> decide
                · change (cyc2.eW a = 0 ∨ cyc2.eW a = 9) ↔ (a = 1 ∨ a = 7)
                  fin_cases a <;> decide
                · have hma := cyc2.map_adj b a
                  have h1 : cyc2.eW a = 0 ↔ a = 1 := by fin_cases a <;> decide
                  have h2 : cyc2.eU b = 7 ↔ b = 8 := by fin_cases b <;> decide
                  rw [hma, h1, h2] }
      exact not_hasMatchingMinor_crossExt hbr hpf
        (HasMatchingMinor.trans hexExt_step_contains_crossExt (hasMatchingMinor_of_flip hm78))

/-! ### Part 7E: Concrete RST (5.3) cases h1CaseI, h1CaseIIa, h1CaseIIb -/

/-- Case I of RST (5.3): edgeBisubdivide Heawood (0, 0) + (a₂, w₁=1), on Fin 8 × Fin 8. -/
def h1CaseI : BipGraph (Fin 8) (Fin 8) where
  adj u w :=
    if hu : u.val < 7 then
      if hw : w.val < 7 then HeawoodGraph.adj ⟨u.val, hu⟩ ⟨w.val, hw⟩ ∧ ¬(u.val = 0 ∧ w.val = 0)
      else u.val = 0
    else if _hw : w.val < 7 then w.val = 0 ∨ w.val = 1
    else True
  decAdj _ _ := inferInstance

/-- Case IIa of RST (5.3): splitW of Case I at w₁ = 1 splitting {a₂, u₀}, on Fin 9 × Fin 9. -/
def h1CaseIIa : BipGraph (Fin 9) (Fin 9) where
  adj u w :=
    if hu : u.val < 7 then
      if hw : w.val < 7 then
        HeawoodGraph.adj ⟨u.val, hu⟩ ⟨w.val, hw⟩ ∧ ¬(u.val = 0 ∧ (w.val = 0 ∨ w.val = 1))
      else u.val = 0
    else if u.val = 7 then
      w.val = 0 ∨ w.val = 7 ∨ w.val = 8
    else
      w.val = 1 ∨ w.val = 8
  decAdj _ _ := inferInstance

/-- Case IIb of RST (5.3): splitW of Case I at w₁ = 1 splitting {a₂, u₁=1}, on Fin 9 × Fin 9. -/
def h1CaseIIb : BipGraph (Fin 9) (Fin 9) where
  adj u w :=
    if hu : u.val < 7 then
      if hw : w.val < 7 then
        HeawoodGraph.adj ⟨u.val, hu⟩ ⟨w.val, hw⟩ ∧ ¬(u.val = 0 ∧ w.val = 0) ∧ ¬(u.val = 1 ∧ w.val = 1)
      else (u.val = 0 ∧ w.val = 7) ∨ (u.val = 1 ∧ w.val = 8)
    else if u.val = 7 then
      w.val = 0 ∨ w.val = 7 ∨ w.val = 8
    else
      w.val = 1 ∨ w.val = 8
  decAdj _ _ := inferInstance

/-- Computable 1-step flip X-augmentation graph on H from cur along edge (e_w, e_u) of flip H,
flipped back to H's orientation, with added edge (x, none). -/
def flipStep1Add {n : ℕ} (H : BipGraph (Fin n) (Fin n)) (cur e_u e_w : Fin n) (x : Option (Fin n)) :
    BipGraph (Option (Fin n)) (Option (Fin n)) :=
  addEdge (flipBipGraph (addEdge (edgeBisubdivide (flipBipGraph H) e_w e_u) (some cur) none)) x none

/-- Computable 2-step flip X-augmentation partial graph (no final v-edge) on H from cur
along e1 = (e1_w, e1_u) then e2 = (e2_w, e2_u), flipped back to H's orientation. -/
def flipStep2 {n : ℕ} (H : BipGraph (Fin n) (Fin n)) (cur e1_u e1_w e2_u e2_w : Fin n) :
    BipGraph (Option (Option (Fin n))) (Option (Option (Fin n))) :=
  let G1 := addEdge (edgeBisubdivide (flipBipGraph H) e1_w e1_u) (some cur) none
  flipBipGraph (addEdge (edgeBisubdivide G1 (some e2_w) (some e2_u)) (some none) none)

/-! #### Case I (h1CaseI) -/

private lemma h1CaseI_k1_w0 (x : Fin 7) (hx : x ≠ 0) :
    HasMatchingMinor (addEdge HeawoodGraph.toBipGraph x 0) (addEdge h1CaseI ⟨x.val, by omega⟩ 7) := by
  let G0 := addEdge h1CaseI ⟨x.val, by omega⟩ 7
  let G1 := delEdge (G0) (7 : Fin 8) (1 : Fin 8)
  have h1 : HasMatchingMinor G1 G0 := hasMatchingMinor_delEdge _ _ _
  have hd0 : HasDegTwoU G1 (7 : Fin 8) (0 : Fin 8) (7 : Fin 8) := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G2 := bicontractU G1 (7 : Fin 8) (0 : Fin 8) (7 : Fin 8)
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h2 (h1))
  refine mkIsoOfBijective _ _ ![⟨(0 : Fin 8), by decide⟩, ⟨(1 : Fin 8), by decide⟩, ⟨(2 : Fin 8), by decide⟩, ⟨(3 : Fin 8), by decide⟩, ⟨(4 : Fin 8), by decide⟩, ⟨(5 : Fin 8), by decide⟩, ⟨(6 : Fin 8), by decide⟩] ![⟨(0 : Fin 8), by decide⟩, ⟨(1 : Fin 8), by decide⟩, ⟨(2 : Fin 8), by decide⟩, ⟨(3 : Fin 8), by decide⟩, ⟨(4 : Fin 8), by decide⟩, ⟨(5 : Fin 8), by decide⟩, ⟨(6 : Fin 8), by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · fin_cases x <;> first | exact absurd rfl hx | decide

private lemma h1CaseI_k1_w3 (x : Fin 7) (hx : x ≠ 0) :
    HasMatchingMinor (addEdge HeawoodGraph.toBipGraph x 3) (addEdge h1CaseI ⟨x.val, by omega⟩ 7) := by
  let G0 := addEdge h1CaseI ⟨x.val, by omega⟩ 7
  let G1 := delEdge (G0) (0 : Fin 8) (1 : Fin 8)
  have h1 : HasMatchingMinor G1 G0 := hasMatchingMinor_delEdge _ _ _
  have hd0 : HasDegTwoU G1 (0 : Fin 8) (3 : Fin 8) (7 : Fin 8) := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G2 := bicontractU G1 (0 : Fin 8) (3 : Fin 8) (7 : Fin 8)
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h2 (h1))
  refine mkIsoOfBijective _ _ ![⟨(7 : Fin 8), by decide⟩, ⟨(1 : Fin 8), by decide⟩, ⟨(2 : Fin 8), by decide⟩, ⟨(3 : Fin 8), by decide⟩, ⟨(4 : Fin 8), by decide⟩, ⟨(5 : Fin 8), by decide⟩, ⟨(6 : Fin 8), by decide⟩] ![⟨(0 : Fin 8), by decide⟩, ⟨(1 : Fin 8), by decide⟩, ⟨(2 : Fin 8), by decide⟩, ⟨(3 : Fin 8), by decide⟩, ⟨(4 : Fin 8), by decide⟩, ⟨(5 : Fin 8), by decide⟩, ⟨(6 : Fin 8), by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · fin_cases x <;> first | exact absurd rfl hx | decide

private lemma h1CaseI_k2_0_1_w1 (x : Fin 7) (hx : x ≠ 0) :
    HasMatchingMinor (addEdge HeawoodGraph.toBipGraph x 1) (flipStep1Add h1CaseI 7 0 1 (some ⟨x.val, by omega⟩)) := by
  let G0 := flipStep1Add h1CaseI 7 0 1 (some ⟨x.val, by omega⟩)
  let G1 := delEdge (delEdge (G0) (some (0 : Fin 8)) none) none (some (7 : Fin 8))
  have h1 : HasMatchingMinor G1 G0 := HasMatchingMinor.trans (hasMatchingMinor_delEdge _ _ _) (hasMatchingMinor_delEdge _ _ _)
  have hd0 : HasDegTwoU G1 none (some (1 : Fin 8)) none := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G2 := bicontractU G1 none (some (1 : Fin 8)) none
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨(some (0 : Fin 8)), by decide⟩ ⟨(some (3 : Fin 8)), by decide⟩ ⟨(some (7 : Fin 8)), by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G3 := bicontractU G2 ⟨(some (0 : Fin 8)), by decide⟩ ⟨(some (3 : Fin 8)), by decide⟩ ⟨(some (7 : Fin 8)), by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1)))
  refine mkIsoOfBijective _ _ ![⟨⟨(some (7 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (1 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (2 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (3 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (4 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (5 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (6 : Fin 8)), by decide⟩, by decide⟩] ![⟨⟨(some (0 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (1 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (2 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (3 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (4 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (5 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (6 : Fin 8)), by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · fin_cases x <;> first | exact absurd rfl hx | decide

private lemma h1CaseI_k2_0_1_w3 (x : Fin 7) (hx : x ≠ 0) :
    HasMatchingMinor (addEdge HeawoodGraph.toBipGraph x 3) (flipStep1Add h1CaseI 7 0 1 (some ⟨x.val, by omega⟩)) := by
  let G0 := flipStep1Add h1CaseI 7 0 1 (some ⟨x.val, by omega⟩)
  let G1 := delEdge (delEdge (G0) (some (0 : Fin 8)) none) none (some (1 : Fin 8))
  have h1 : HasMatchingMinor G1 G0 := HasMatchingMinor.trans (hasMatchingMinor_delEdge _ _ _) (hasMatchingMinor_delEdge _ _ _)
  have hd0 : HasDegTwoU G1 none none (some (7 : Fin 8)) := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G2 := bicontractU G1 none none (some (7 : Fin 8))
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨(some (0 : Fin 8)), by decide⟩ ⟨(some (3 : Fin 8)), by decide⟩ ⟨none, by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G3 := bicontractU G2 ⟨(some (0 : Fin 8)), by decide⟩ ⟨(some (3 : Fin 8)), by decide⟩ ⟨none, by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1)))
  refine mkIsoOfBijective _ _ ![⟨⟨(some (7 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (1 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (2 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (3 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (4 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (5 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (6 : Fin 8)), by decide⟩, by decide⟩] ![⟨⟨(some (0 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (1 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (2 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (3 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (4 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (5 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (6 : Fin 8)), by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · fin_cases x <;> first | exact absurd rfl hx | decide

private lemma h1CaseI_k2_0_3_w1 (x : Fin 7) (hx : x ≠ 0) :
    HasMatchingMinor (addEdge HeawoodGraph.toBipGraph x 1) (flipStep1Add h1CaseI 7 0 3 (some ⟨x.val, by omega⟩)) := by
  let G0 := flipStep1Add h1CaseI 7 0 3 (some ⟨x.val, by omega⟩)
  let G1 := delEdge (delEdge (G0) none none) (some (0 : Fin 8)) (some (7 : Fin 8))
  have h1 : HasMatchingMinor G1 G0 := HasMatchingMinor.trans (hasMatchingMinor_delEdge _ _ _) (hasMatchingMinor_delEdge _ _ _)
  have hd0 : HasDegTwoU G1 none (some (3 : Fin 8)) (some (7 : Fin 8)) := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G2 := bicontractU G1 none (some (3 : Fin 8)) (some (7 : Fin 8))
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨(some (0 : Fin 8)), by decide⟩ ⟨(some (1 : Fin 8)), by decide⟩ ⟨none, by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G3 := bicontractU G2 ⟨(some (0 : Fin 8)), by decide⟩ ⟨(some (1 : Fin 8)), by decide⟩ ⟨none, by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1)))
  refine mkIsoOfBijective _ _ ![⟨⟨(some (7 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (1 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (2 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (3 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (4 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (5 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (6 : Fin 8)), by decide⟩, by decide⟩] ![⟨⟨(some (0 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (1 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (2 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (3 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (4 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (5 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (6 : Fin 8)), by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · fin_cases x <;> first | exact absurd rfl hx | decide

private lemma h1CaseI_k2_0_3_w3 (x : Fin 7) (hx : x ≠ 0) :
    HasMatchingMinor (addEdge HeawoodGraph.toBipGraph x 3) (flipStep1Add h1CaseI 7 0 3 (some ⟨x.val, by omega⟩)) := by
  let G0 := flipStep1Add h1CaseI 7 0 3 (some ⟨x.val, by omega⟩)
  let G1 := delEdge (delEdge (G0) (some (0 : Fin 8)) (some (1 : Fin 8))) none none
  have h1 : HasMatchingMinor G1 G0 := HasMatchingMinor.trans (hasMatchingMinor_delEdge _ _ _) (hasMatchingMinor_delEdge _ _ _)
  have hd0 : HasDegTwoU G1 none (some (3 : Fin 8)) (some (7 : Fin 8)) := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G2 := bicontractU G1 none (some (3 : Fin 8)) (some (7 : Fin 8))
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨(some (0 : Fin 8)), by decide⟩ ⟨(some (3 : Fin 8)), by decide⟩ ⟨none, by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G3 := bicontractU G2 ⟨(some (0 : Fin 8)), by decide⟩ ⟨(some (3 : Fin 8)), by decide⟩ ⟨none, by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1)))
  refine mkIsoOfBijective _ _ ![⟨⟨(some (7 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (1 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (2 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (3 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (4 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (5 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (6 : Fin 8)), by decide⟩, by decide⟩] ![⟨⟨(some (0 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (1 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (2 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (3 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (4 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (5 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (6 : Fin 8)), by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · fin_cases x <;> first | exact absurd rfl hx | decide

private lemma h1CaseI_k2_7_0_w0 (x : Fin 7) (hx : x ≠ 0) :
    HasMatchingMinor (addEdge HeawoodGraph.toBipGraph x 0) (flipStep1Add h1CaseI 7 7 0 (some ⟨x.val, by omega⟩)) := by
  let G0 := flipStep1Add h1CaseI 7 7 0 (some ⟨x.val, by omega⟩)
  let G1 := delEdge (delEdge (G0) (some (0 : Fin 8)) (some (1 : Fin 8))) none (some (7 : Fin 8))
  have h1 : HasMatchingMinor G1 G0 := HasMatchingMinor.trans (hasMatchingMinor_delEdge _ _ _) (hasMatchingMinor_delEdge _ _ _)
  have hd0 : HasDegTwoU G1 none (some (0 : Fin 8)) none := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G2 := bicontractU G1 none (some (0 : Fin 8)) none
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨(some (0 : Fin 8)), by decide⟩ ⟨(some (3 : Fin 8)), by decide⟩ ⟨(some (7 : Fin 8)), by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G3 := bicontractU G2 ⟨(some (0 : Fin 8)), by decide⟩ ⟨(some (3 : Fin 8)), by decide⟩ ⟨(some (7 : Fin 8)), by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1)))
  refine mkIsoOfBijective _ _ ![⟨⟨(some (7 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (1 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (2 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (3 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (4 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (5 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (6 : Fin 8)), by decide⟩, by decide⟩] ![⟨⟨(some (0 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (1 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (2 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (3 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (4 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (5 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (6 : Fin 8)), by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · fin_cases x <;> first | exact absurd rfl hx | decide

private lemma h1CaseI_k2_7_0_w1 (x : Fin 7) (hx : x ≠ 0) :
    HasMatchingMinor (addEdge HeawoodGraph.toBipGraph x 1) (flipStep1Add h1CaseI 7 7 0 (some ⟨x.val, by omega⟩)) := by
  let G0 := flipStep1Add h1CaseI 7 7 0 (some ⟨x.val, by omega⟩)
  let G1 := delEdge (delEdge (G0) (some (0 : Fin 8)) (some (1 : Fin 8))) (some (7 : Fin 8)) (some (7 : Fin 8))
  have h1 : HasMatchingMinor G1 G0 := HasMatchingMinor.trans (hasMatchingMinor_delEdge _ _ _) (hasMatchingMinor_delEdge _ _ _)
  have hd0 : HasDegTwoU G1 (some (7 : Fin 8)) (some (1 : Fin 8)) none := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G2 := bicontractU G1 (some (7 : Fin 8)) (some (1 : Fin 8)) none
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨(some (0 : Fin 8)), by decide⟩ ⟨(some (3 : Fin 8)), by decide⟩ ⟨(some (7 : Fin 8)), by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G3 := bicontractU G2 ⟨(some (0 : Fin 8)), by decide⟩ ⟨(some (3 : Fin 8)), by decide⟩ ⟨(some (7 : Fin 8)), by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1)))
  refine mkIsoOfBijective _ _ ![⟨⟨none, by decide⟩, by decide⟩, ⟨⟨(some (1 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (2 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (3 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (4 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (5 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (6 : Fin 8)), by decide⟩, by decide⟩] ![⟨⟨(some (0 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (1 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (2 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (3 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (4 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (5 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (6 : Fin 8)), by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · fin_cases x <;> first | exact absurd rfl hx | decide

private lemma h1CaseI_k2_7_1_w0 (x : Fin 7) (hx : x ≠ 0) :
    HasMatchingMinor (addEdge HeawoodGraph.toBipGraph x 0) (flipStep1Add h1CaseI 7 7 1 (some ⟨x.val, by omega⟩)) := by
  let G0 := flipStep1Add h1CaseI 7 7 1 (some ⟨x.val, by omega⟩)
  let G1 := delEdge (delEdge (G0) (some (7 : Fin 8)) none) none (some (1 : Fin 8))
  have h1 : HasMatchingMinor G1 G0 := HasMatchingMinor.trans (hasMatchingMinor_delEdge _ _ _) (hasMatchingMinor_delEdge _ _ _)
  have hd0 : HasDegTwoU G1 (some (7 : Fin 8)) (some (0 : Fin 8)) (some (7 : Fin 8)) := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G2 := bicontractU G1 (some (7 : Fin 8)) (some (0 : Fin 8)) (some (7 : Fin 8))
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨none, by decide⟩ ⟨(some (0 : Fin 8)), by decide⟩ ⟨none, by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G3 := bicontractU G2 ⟨none, by decide⟩ ⟨(some (0 : Fin 8)), by decide⟩ ⟨none, by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1)))
  refine mkIsoOfBijective _ _ ![⟨⟨(some (0 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (1 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (2 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (3 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (4 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (5 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (6 : Fin 8)), by decide⟩, by decide⟩] ![⟨⟨(some (0 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (1 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (2 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (3 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (4 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (5 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (6 : Fin 8)), by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · fin_cases x <;> first | exact absurd rfl hx | decide

private lemma h1CaseI_k2_7_1_w1 (x : Fin 7) (hx : x ≠ 0) :
    HasMatchingMinor (addEdge HeawoodGraph.toBipGraph x 1) (flipStep1Add h1CaseI 7 7 1 (some ⟨x.val, by omega⟩)) := by
  let G0 := flipStep1Add h1CaseI 7 7 1 (some ⟨x.val, by omega⟩)
  let G1 := delEdge (delEdge (G0) (some (7 : Fin 8)) none) none (some (7 : Fin 8))
  have h1 : HasMatchingMinor G1 G0 := HasMatchingMinor.trans (hasMatchingMinor_delEdge _ _ _) (hasMatchingMinor_delEdge _ _ _)
  have hd0 : HasDegTwoU G1 (some (7 : Fin 8)) (some (0 : Fin 8)) (some (7 : Fin 8)) := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G2 := bicontractU G1 (some (7 : Fin 8)) (some (0 : Fin 8)) (some (7 : Fin 8))
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨none, by decide⟩ ⟨(some (1 : Fin 8)), by decide⟩ ⟨none, by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G3 := bicontractU G2 ⟨none, by decide⟩ ⟨(some (1 : Fin 8)), by decide⟩ ⟨none, by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1)))
  refine mkIsoOfBijective _ _ ![⟨⟨(some (0 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (1 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (2 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (3 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (4 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (5 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (6 : Fin 8)), by decide⟩, by decide⟩] ![⟨⟨(some (0 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (1 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (2 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (3 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (4 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (5 : Fin 8)), by decide⟩, by decide⟩, ⟨⟨(some (6 : Fin 8)), by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · fin_cases x <;> first | exact absurd rfl hx | decide

private lemma h1CaseI_k3_0_1_7_0 :
    HasMatchingMinor crossExtHeawood (flipStep2 h1CaseI 7 0 1 7 0) := by
  let G0 := flipStep2 h1CaseI 7 0 1 7 0
  let G1 := delEdge (G0) (some (some (7 : Fin 8))) (some (some (1 : Fin 8)))
  have h1 : HasMatchingMinor G1 G0 := hasMatchingMinor_delEdge _ _ _
  have hd0 : HasDegTwoU G1 (some (some (7 : Fin 8))) (some (some (7 : Fin 8))) none := by decide
  let G2 := bicontractU G1 (some (some (7 : Fin 8))) (some (some (7 : Fin 8))) none
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h2 (h1))
  refine mkIsoOfBijective _ _ ![⟨none, by decide⟩, ⟨(some (some (1 : Fin 8))), by decide⟩, ⟨(some (some (4 : Fin 8))), by decide⟩, ⟨(some (some (6 : Fin 8))), by decide⟩, ⟨(some (some (2 : Fin 8))), by decide⟩, ⟨(some (some (5 : Fin 8))), by decide⟩, ⟨(some (some (3 : Fin 8))), by decide⟩, ⟨(some none), by decide⟩, ⟨(some (some (0 : Fin 8))), by decide⟩] ![⟨(some (some (3 : Fin 8))), by decide⟩, ⟨(some (some (1 : Fin 8))), by decide⟩, ⟨(some (some (4 : Fin 8))), by decide⟩, ⟨(some (some (0 : Fin 8))), by decide⟩, ⟨(some (some (2 : Fin 8))), by decide⟩, ⟨(some (some (5 : Fin 8))), by decide⟩, ⟨(some (some (6 : Fin 8))), by decide⟩, ⟨(some none), by decide⟩, ⟨(some (some (7 : Fin 8))), by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · decide

private lemma h1CaseI_k3_0_1_7_1 :
    HasMatchingMinor crossExtHeawood (flipStep2 h1CaseI 7 0 1 7 1) := by
  let G0 := flipStep2 h1CaseI 7 0 1 7 1
  let G1 := delEdge (G0) none (some (some (1 : Fin 8)))
  have h1 : HasMatchingMinor G1 G0 := hasMatchingMinor_delEdge _ _ _
  have hd0 : HasDegTwoU G1 none none (some none) := by decide
  let G2 := bicontractU G1 none none (some none)
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h2 (h1))
  refine mkIsoOfBijective _ _ ![⟨(some none), by decide⟩, ⟨(some (some (2 : Fin 8))), by decide⟩, ⟨(some (some (1 : Fin 8))), by decide⟩, ⟨(some (some (5 : Fin 8))), by decide⟩, ⟨(some (some (4 : Fin 8))), by decide⟩, ⟨(some (some (3 : Fin 8))), by decide⟩, ⟨(some (some (6 : Fin 8))), by decide⟩, ⟨(some (some (0 : Fin 8))), by decide⟩, ⟨(some (some (7 : Fin 8))), by decide⟩] ![⟨(some (some (0 : Fin 8))), by decide⟩, ⟨(some (some (3 : Fin 8))), by decide⟩, ⟨(some (some (2 : Fin 8))), by decide⟩, ⟨(some (some (1 : Fin 8))), by decide⟩, ⟨(some (some (5 : Fin 8))), by decide⟩, ⟨(some (some (4 : Fin 8))), by decide⟩, ⟨(some (some (6 : Fin 8))), by decide⟩, ⟨none, by decide⟩, ⟨(some (some (7 : Fin 8))), by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · decide

private lemma h1CaseI_k3_0_3_7_0 :
    HasMatchingMinor crossExtHeawood (flipStep2 h1CaseI 7 0 3 7 0) := by
  let G0 := flipStep2 h1CaseI 7 0 3 7 0
  let G1 := delEdge (G0) (some (some (7 : Fin 8))) (some (some (1 : Fin 8)))
  have h1 : HasMatchingMinor G1 G0 := hasMatchingMinor_delEdge _ _ _
  have hd0 : HasDegTwoU G1 (some (some (7 : Fin 8))) (some (some (7 : Fin 8))) none := by decide
  let G2 := bicontractU G1 (some (some (7 : Fin 8))) (some (some (7 : Fin 8))) none
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h2 (h1))
  refine mkIsoOfBijective _ _ ![⟨none, by decide⟩, ⟨(some (some (2 : Fin 8))), by decide⟩, ⟨(some (some (4 : Fin 8))), by decide⟩, ⟨(some (some (6 : Fin 8))), by decide⟩, ⟨(some (some (1 : Fin 8))), by decide⟩, ⟨(some (some (3 : Fin 8))), by decide⟩, ⟨(some (some (5 : Fin 8))), by decide⟩, ⟨(some none), by decide⟩, ⟨(some (some (0 : Fin 8))), by decide⟩] ![⟨(some (some (1 : Fin 8))), by decide⟩, ⟨(some (some (3 : Fin 8))), by decide⟩, ⟨(some (some (5 : Fin 8))), by decide⟩, ⟨(some (some (0 : Fin 8))), by decide⟩, ⟨(some (some (2 : Fin 8))), by decide⟩, ⟨(some (some (4 : Fin 8))), by decide⟩, ⟨(some (some (6 : Fin 8))), by decide⟩, ⟨(some none), by decide⟩, ⟨(some (some (7 : Fin 8))), by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · decide

private lemma h1CaseI_k3_0_3_7_1 :
    HasMatchingMinor crossExtHeawood (flipStep2 h1CaseI 7 0 3 7 1) := by
  let G0 := flipStep2 h1CaseI 7 0 3 7 1
  let G1 := delEdge (G0) none (some (some (1 : Fin 8)))
  have h1 : HasMatchingMinor G1 G0 := hasMatchingMinor_delEdge _ _ _
  have hd0 : HasDegTwoU G1 none none (some none) := by decide
  let G2 := bicontractU G1 none none (some none)
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h2 (h1))
  refine mkIsoOfBijective _ _ ![⟨(some none), by decide⟩, ⟨(some (some (1 : Fin 8))), by decide⟩, ⟨(some (some (2 : Fin 8))), by decide⟩, ⟨(some (some (3 : Fin 8))), by decide⟩, ⟨(some (some (4 : Fin 8))), by decide⟩, ⟨(some (some (5 : Fin 8))), by decide⟩, ⟨(some (some (6 : Fin 8))), by decide⟩, ⟨(some (some (0 : Fin 8))), by decide⟩, ⟨(some (some (7 : Fin 8))), by decide⟩] ![⟨(some (some (0 : Fin 8))), by decide⟩, ⟨(some (some (1 : Fin 8))), by decide⟩, ⟨(some (some (2 : Fin 8))), by decide⟩, ⟨(some (some (3 : Fin 8))), by decide⟩, ⟨(some (some (4 : Fin 8))), by decide⟩, ⟨(some (some (5 : Fin 8))), by decide⟩, ⟨(some (some (6 : Fin 8))), by decide⟩, ⟨none, by decide⟩, ⟨(some (some (7 : Fin 8))), by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · decide

private lemma h1CaseI_k3_7_0_0_1 :
    HasMatchingMinor crossExtHeawood (flipStep2 h1CaseI 7 7 0 0 1) := by
  let G0 := flipStep2 h1CaseI 7 7 0 0 1
  let G1 := delEdge (G0) none (some (some (1 : Fin 8)))
  have h1 : HasMatchingMinor G1 G0 := hasMatchingMinor_delEdge _ _ _
  have hd0 : HasDegTwoU G1 none none (some none) := by decide
  let G2 := bicontractU G1 none none (some none)
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h2 (h1))
  refine mkIsoOfBijective _ _ ![⟨(some none), by decide⟩, ⟨(some (some (2 : Fin 8))), by decide⟩, ⟨(some (some (4 : Fin 8))), by decide⟩, ⟨(some (some (6 : Fin 8))), by decide⟩, ⟨(some (some (1 : Fin 8))), by decide⟩, ⟨(some (some (3 : Fin 8))), by decide⟩, ⟨(some (some (5 : Fin 8))), by decide⟩, ⟨(some (some (0 : Fin 8))), by decide⟩, ⟨(some (some (7 : Fin 8))), by decide⟩] ![⟨(some (some (1 : Fin 8))), by decide⟩, ⟨(some (some (3 : Fin 8))), by decide⟩, ⟨(some (some (5 : Fin 8))), by decide⟩, ⟨(some (some (0 : Fin 8))), by decide⟩, ⟨(some (some (2 : Fin 8))), by decide⟩, ⟨(some (some (4 : Fin 8))), by decide⟩, ⟨(some (some (6 : Fin 8))), by decide⟩, ⟨none, by decide⟩, ⟨(some (some (7 : Fin 8))), by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · decide

private lemma h1CaseI_k3_7_0_0_3 :
    HasMatchingMinor crossExtHeawood (flipStep2 h1CaseI 7 7 0 0 3) := by
  let G0 := flipStep2 h1CaseI 7 7 0 0 3
  let G1 := delEdge (G0) (some (some (0 : Fin 8))) (some (some (1 : Fin 8)))
  have h1 : HasMatchingMinor G1 G0 := hasMatchingMinor_delEdge _ _ _
  have hd0 : HasDegTwoU G1 (some (some (0 : Fin 8))) (some (some (7 : Fin 8))) none := by decide
  let G2 := bicontractU G1 (some (some (0 : Fin 8))) (some (some (7 : Fin 8))) none
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h2 (h1))
  refine mkIsoOfBijective _ _ ![⟨none, by decide⟩, ⟨(some (some (4 : Fin 8))), by decide⟩, ⟨(some (some (2 : Fin 8))), by decide⟩, ⟨(some (some (3 : Fin 8))), by decide⟩, ⟨(some (some (1 : Fin 8))), by decide⟩, ⟨(some (some (6 : Fin 8))), by decide⟩, ⟨(some (some (5 : Fin 8))), by decide⟩, ⟨(some none), by decide⟩, ⟨(some (some (7 : Fin 8))), by decide⟩] ![⟨(some (some (1 : Fin 8))), by decide⟩, ⟨(some (some (0 : Fin 8))), by decide⟩, ⟨(some (some (5 : Fin 8))), by decide⟩, ⟨(some (some (3 : Fin 8))), by decide⟩, ⟨(some (some (4 : Fin 8))), by decide⟩, ⟨(some (some (2 : Fin 8))), by decide⟩, ⟨(some (some (6 : Fin 8))), by decide⟩, ⟨(some none), by decide⟩, ⟨(some (some (7 : Fin 8))), by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · decide

private lemma h1CaseI_k3_7_1_0_1 :
    HasMatchingMinor crossExtHeawood (flipStep2 h1CaseI 7 7 1 0 1) := by
  let G0 := flipStep2 h1CaseI 7 7 1 0 1
  let G1 := delEdge (G0) none (some (some (1 : Fin 8)))
  have h1 : HasMatchingMinor G1 G0 := hasMatchingMinor_delEdge _ _ _
  have hd0 : HasDegTwoU G1 none none (some none) := by decide
  let G2 := bicontractU G1 none none (some none)
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h2 (h1))
  refine mkIsoOfBijective _ _ ![⟨(some none), by decide⟩, ⟨(some (some (2 : Fin 8))), by decide⟩, ⟨(some (some (1 : Fin 8))), by decide⟩, ⟨(some (some (5 : Fin 8))), by decide⟩, ⟨(some (some (4 : Fin 8))), by decide⟩, ⟨(some (some (3 : Fin 8))), by decide⟩, ⟨(some (some (6 : Fin 8))), by decide⟩, ⟨(some (some (0 : Fin 8))), by decide⟩, ⟨(some (some (7 : Fin 8))), by decide⟩] ![⟨(some (some (0 : Fin 8))), by decide⟩, ⟨(some (some (3 : Fin 8))), by decide⟩, ⟨(some (some (2 : Fin 8))), by decide⟩, ⟨(some (some (1 : Fin 8))), by decide⟩, ⟨(some (some (5 : Fin 8))), by decide⟩, ⟨(some (some (4 : Fin 8))), by decide⟩, ⟨(some (some (6 : Fin 8))), by decide⟩, ⟨none, by decide⟩, ⟨(some (some (7 : Fin 8))), by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · decide

private lemma h1CaseI_k3_7_1_0_3 :
    HasMatchingMinor crossExtHeawood (flipStep2 h1CaseI 7 7 1 0 3) := by
  let G0 := flipStep2 h1CaseI 7 7 1 0 3
  let G1 := delEdge (G0) (some (some (0 : Fin 8))) (some (some (1 : Fin 8)))
  have h1 : HasMatchingMinor G1 G0 := hasMatchingMinor_delEdge _ _ _
  have hd0 : HasDegTwoU G1 (some (some (0 : Fin 8))) (some (some (7 : Fin 8))) none := by decide
  let G2 := bicontractU G1 (some (some (0 : Fin 8))) (some (some (7 : Fin 8))) none
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h2 (h1))
  refine mkIsoOfBijective _ _ ![⟨none, by decide⟩, ⟨(some (some (1 : Fin 8))), by decide⟩, ⟨(some (some (2 : Fin 8))), by decide⟩, ⟨(some (some (3 : Fin 8))), by decide⟩, ⟨(some (some (4 : Fin 8))), by decide⟩, ⟨(some (some (5 : Fin 8))), by decide⟩, ⟨(some (some (6 : Fin 8))), by decide⟩, ⟨(some none), by decide⟩, ⟨(some (some (7 : Fin 8))), by decide⟩] ![⟨(some (some (0 : Fin 8))), by decide⟩, ⟨(some (some (1 : Fin 8))), by decide⟩, ⟨(some (some (2 : Fin 8))), by decide⟩, ⟨(some (some (3 : Fin 8))), by decide⟩, ⟨(some (some (4 : Fin 8))), by decide⟩, ⟨(some (some (5 : Fin 8))), by decide⟩, ⟨(some (some (6 : Fin 8))), by decide⟩, ⟨(some none), by decide⟩, ⟨(some (some (7 : Fin 8))), by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · decide

/-! #### Case IIa (h1CaseIIa) -/

private lemma h1CaseIIa_k1_w0 (x : Fin 7) (hx : x ≠ 0) :
    HasMatchingMinor (addEdge HeawoodGraph.toBipGraph x 0) (addEdge h1CaseIIa ⟨x.val, by omega⟩ 7) := by
  let G0 := addEdge h1CaseIIa ⟨x.val, by omega⟩ 7
  let G1 := delEdge (G0) (7 : Fin 9) (8 : Fin 9)
  have h1 : HasMatchingMinor G1 G0 := hasMatchingMinor_delEdge _ _ _
  have hd0 : HasDegTwoU G1 (7 : Fin 9) (0 : Fin 9) (7 : Fin 9) := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G2 := bicontractU G1 (7 : Fin 9) (0 : Fin 9) (7 : Fin 9)
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨(8 : Fin 9), by decide⟩ ⟨(1 : Fin 9), by decide⟩ ⟨(8 : Fin 9), by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G3 := bicontractU G2 ⟨(8 : Fin 9), by decide⟩ ⟨(1 : Fin 9), by decide⟩ ⟨(8 : Fin 9), by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1)))
  refine mkIsoOfBijective _ _ ![⟨⟨(0 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(1 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(2 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(3 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(4 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(5 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(6 : Fin 9), by decide⟩, by decide⟩] ![⟨⟨(0 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(1 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(2 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(3 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(4 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(5 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(6 : Fin 9), by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · fin_cases x <;> first | exact absurd rfl hx | decide

private lemma h1CaseIIa_k1_w3 (x : Fin 7) (hx : x ≠ 0) :
    HasMatchingMinor (addEdge HeawoodGraph.toBipGraph x 3) (addEdge h1CaseIIa ⟨x.val, by omega⟩ 7) := by
  let G0 := addEdge h1CaseIIa ⟨x.val, by omega⟩ 7
  let G1 := delEdge (G0) (0 : Fin 9) (8 : Fin 9)
  have h1 : HasMatchingMinor G1 G0 := hasMatchingMinor_delEdge _ _ _
  have hd0 : HasDegTwoU G1 (8 : Fin 9) (1 : Fin 9) (8 : Fin 9) := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G2 := bicontractU G1 (8 : Fin 9) (1 : Fin 9) (8 : Fin 9)
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨(0 : Fin 9), by decide⟩ ⟨(3 : Fin 9), by decide⟩ ⟨(7 : Fin 9), by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G3 := bicontractU G2 ⟨(0 : Fin 9), by decide⟩ ⟨(3 : Fin 9), by decide⟩ ⟨(7 : Fin 9), by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1)))
  refine mkIsoOfBijective _ _ ![⟨⟨(7 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(1 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(2 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(3 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(4 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(5 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(6 : Fin 9), by decide⟩, by decide⟩] ![⟨⟨(0 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(1 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(2 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(3 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(4 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(5 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(6 : Fin 9), by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · fin_cases x <;> first | exact absurd rfl hx | decide

private lemma h1CaseIIa_k1_a1 : HasMatchingMinor crossExtHeawood (addEdge h1CaseIIa 8 7) := by
  let G0 := addEdge h1CaseIIa 8 7
  let G1 := G0
  have h1 : HasMatchingMinor G1 G0 := HasMatchingMinor.iso (bipGraphIso_refl _)
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (h1)
  refine mkIsoOfBijective _ _ ![(0 : Fin 9), (4 : Fin 9), (2 : Fin 9), (3 : Fin 9), (1 : Fin 9), (6 : Fin 9), (5 : Fin 9), (7 : Fin 9), (8 : Fin 9)] ![(1 : Fin 9), (0 : Fin 9), (5 : Fin 9), (3 : Fin 9), (4 : Fin 9), (2 : Fin 9), (6 : Fin 9), (7 : Fin 9), (8 : Fin 9)] ?_ ?_ ?_
  · decide
  · decide
  · decide

private lemma h1CaseIIa_k2_0_3_w1 (x : Fin 7) (hx : x ≠ 0) :
    HasMatchingMinor (addEdge HeawoodGraph.toBipGraph x 1) (flipStep1Add h1CaseIIa 7 0 3 (some ⟨x.val, by omega⟩)) := by
  let G0 := flipStep1Add h1CaseIIa 7 0 3 (some ⟨x.val, by omega⟩)
  let G1 := delEdge (delEdge (G0) none none) (some (0 : Fin 9)) (some (7 : Fin 9))
  have h1 : HasMatchingMinor G1 G0 := HasMatchingMinor.trans (hasMatchingMinor_delEdge _ _ _) (hasMatchingMinor_delEdge _ _ _)
  have hd0 : HasDegTwoU G1 (some (8 : Fin 9)) (some (1 : Fin 9)) (some (8 : Fin 9)) := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G2 := bicontractU G1 (some (8 : Fin 9)) (some (1 : Fin 9)) (some (8 : Fin 9))
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨none, by decide⟩ ⟨(some (3 : Fin 9)), by decide⟩ ⟨(some (7 : Fin 9)), by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G3 := bicontractU G2 ⟨none, by decide⟩ ⟨(some (3 : Fin 9)), by decide⟩ ⟨(some (7 : Fin 9)), by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  have hd2 : HasDegTwoU G3 ⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨none, by decide⟩, by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G4 := bicontractU G3 ⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨none, by decide⟩, by decide⟩
  have h4 : HasMatchingMinor G4 G3 := HasMatchingMinor.bicontractU G3 _ _ _ hd2
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h4 (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1))))
  refine mkIsoOfBijective _ _ ![⟨⟨⟨(some (7 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ![⟨⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · fin_cases x <;> first | exact absurd rfl hx | decide

private lemma h1CaseIIa_k2_0_3_w3 (x : Fin 7) (hx : x ≠ 0) :
    HasMatchingMinor (addEdge HeawoodGraph.toBipGraph x 3) (flipStep1Add h1CaseIIa 7 0 3 (some ⟨x.val, by omega⟩)) := by
  let G0 := flipStep1Add h1CaseIIa 7 0 3 (some ⟨x.val, by omega⟩)
  let G1 := delEdge (delEdge (G0) none none) (some (0 : Fin 9)) (some (8 : Fin 9))
  have h1 : HasMatchingMinor G1 G0 := HasMatchingMinor.trans (hasMatchingMinor_delEdge _ _ _) (hasMatchingMinor_delEdge _ _ _)
  have hd0 : HasDegTwoU G1 (some (8 : Fin 9)) (some (1 : Fin 9)) (some (8 : Fin 9)) := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G2 := bicontractU G1 (some (8 : Fin 9)) (some (1 : Fin 9)) (some (8 : Fin 9))
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨none, by decide⟩ ⟨(some (3 : Fin 9)), by decide⟩ ⟨(some (7 : Fin 9)), by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G3 := bicontractU G2 ⟨none, by decide⟩ ⟨(some (3 : Fin 9)), by decide⟩ ⟨(some (7 : Fin 9)), by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  have hd2 : HasDegTwoU G3 ⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨none, by decide⟩, by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G4 := bicontractU G3 ⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨none, by decide⟩, by decide⟩
  have h4 : HasMatchingMinor G4 G3 := HasMatchingMinor.bicontractU G3 _ _ _ hd2
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h4 (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1))))
  refine mkIsoOfBijective _ _ ![⟨⟨⟨(some (7 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ![⟨⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · fin_cases x <;> first | exact absurd rfl hx | decide

private lemma h1CaseIIa_k2_0_3_a1 :
    HasMatchingMinor hexExtHeawood (flipStep1Add h1CaseIIa 7 0 3 (some 8)) := by
  let G0 := flipStep1Add h1CaseIIa 7 0 3 (some 8)
  let G1 := G0
  have h1 : HasMatchingMinor G1 G0 := HasMatchingMinor.iso (bipGraphIso_refl _)
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (h1)
  refine mkIsoOfBijective _ _ ![(some (0 : Fin 9)), (some (4 : Fin 9)), (some (1 : Fin 9)), (some (5 : Fin 9)), (some (2 : Fin 9)), (some (6 : Fin 9)), (some (3 : Fin 9)), none, (some (7 : Fin 9)), (some (8 : Fin 9))] ![(some (3 : Fin 9)), (some (0 : Fin 9)), (some (4 : Fin 9)), (some (1 : Fin 9)), (some (5 : Fin 9)), (some (2 : Fin 9)), (some (6 : Fin 9)), none, (some (7 : Fin 9)), (some (8 : Fin 9))] ?_ ?_ ?_
  · decide
  · decide
  · decide

private lemma h1CaseIIa_k2_0_8_w1 (x : Fin 7) (hx : x ≠ 0) :
    HasMatchingMinor (addEdge HeawoodGraph.toBipGraph x 1) (flipStep1Add h1CaseIIa 7 0 8 (some ⟨x.val, by omega⟩)) := by
  let G0 := flipStep1Add h1CaseIIa 7 0 8 (some ⟨x.val, by omega⟩)
  let G1 := delEdge (delEdge (G0) (some (0 : Fin 9)) none) none (some (7 : Fin 9))
  have h1 : HasMatchingMinor G1 G0 := HasMatchingMinor.trans (hasMatchingMinor_delEdge _ _ _) (hasMatchingMinor_delEdge _ _ _)
  have hd0 : HasDegTwoU G1 (some (8 : Fin 9)) (some (1 : Fin 9)) (some (8 : Fin 9)) := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G2 := bicontractU G1 (some (8 : Fin 9)) (some (1 : Fin 9)) (some (8 : Fin 9))
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨none, by decide⟩ ⟨(some (1 : Fin 9)), by decide⟩ ⟨none, by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G3 := bicontractU G2 ⟨none, by decide⟩ ⟨(some (1 : Fin 9)), by decide⟩ ⟨none, by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  have hd2 : HasDegTwoU G3 ⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (7 : Fin 9)), by decide⟩, by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G4 := bicontractU G3 ⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (7 : Fin 9)), by decide⟩, by decide⟩
  have h4 : HasMatchingMinor G4 G3 := HasMatchingMinor.bicontractU G3 _ _ _ hd2
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h4 (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1))))
  refine mkIsoOfBijective _ _ ![⟨⟨⟨(some (7 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ![⟨⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · fin_cases x <;> first | exact absurd rfl hx | decide

private lemma h1CaseIIa_k2_0_8_w3 (x : Fin 7) (hx : x ≠ 0) :
    HasMatchingMinor (addEdge HeawoodGraph.toBipGraph x 3) (flipStep1Add h1CaseIIa 7 0 8 (some ⟨x.val, by omega⟩)) := by
  let G0 := flipStep1Add h1CaseIIa 7 0 8 (some ⟨x.val, by omega⟩)
  let G1 := delEdge (delEdge (G0) none (some (8 : Fin 9))) (some (0 : Fin 9)) none
  have h1 : HasMatchingMinor G1 G0 := HasMatchingMinor.trans (hasMatchingMinor_delEdge _ _ _) (hasMatchingMinor_delEdge _ _ _)
  have hd0 : HasDegTwoU G1 (some (8 : Fin 9)) (some (1 : Fin 9)) (some (8 : Fin 9)) := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G2 := bicontractU G1 (some (8 : Fin 9)) (some (1 : Fin 9)) (some (8 : Fin 9))
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨none, by decide⟩ ⟨none, by decide⟩ ⟨(some (7 : Fin 9)), by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G3 := bicontractU G2 ⟨none, by decide⟩ ⟨none, by decide⟩ ⟨(some (7 : Fin 9)), by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  have hd2 : HasDegTwoU G3 ⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨none, by decide⟩, by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G4 := bicontractU G3 ⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨none, by decide⟩, by decide⟩
  have h4 : HasMatchingMinor G4 G3 := HasMatchingMinor.bicontractU G3 _ _ _ hd2
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h4 (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1))))
  refine mkIsoOfBijective _ _ ![⟨⟨⟨(some (7 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ![⟨⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · fin_cases x <;> first | exact absurd rfl hx | decide

private lemma h1CaseIIa_k2_0_8_a1 :
    HasMatchingMinor hexExtHeawood (flipStep1Add h1CaseIIa 7 0 8 (some 8)) := by
  let G0 := flipStep1Add h1CaseIIa 7 0 8 (some 8)
  let G1 := G0
  have h1 : HasMatchingMinor G1 G0 := HasMatchingMinor.iso (bipGraphIso_refl _)
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (h1)
  refine mkIsoOfBijective _ _ ![none, (some (4 : Fin 9)), (some (1 : Fin 9)), (some (5 : Fin 9)), (some (2 : Fin 9)), (some (6 : Fin 9)), (some (3 : Fin 9)), (some (0 : Fin 9)), (some (7 : Fin 9)), (some (8 : Fin 9))] ![(some (3 : Fin 9)), (some (0 : Fin 9)), (some (4 : Fin 9)), (some (1 : Fin 9)), (some (5 : Fin 9)), (some (2 : Fin 9)), (some (6 : Fin 9)), none, (some (7 : Fin 9)), (some (8 : Fin 9))] ?_ ?_ ?_
  · decide
  · decide
  · decide

private lemma h1CaseIIa_k2_7_0_w0 (x : Fin 7) (hx : x ≠ 0) :
    HasMatchingMinor (addEdge HeawoodGraph.toBipGraph x 0) (flipStep1Add h1CaseIIa 7 7 0 (some ⟨x.val, by omega⟩)) := by
  let G0 := flipStep1Add h1CaseIIa 7 7 0 (some ⟨x.val, by omega⟩)
  let G1 := delEdge (delEdge (G0) none none) (some (7 : Fin 9)) (some (8 : Fin 9))
  have h1 : HasMatchingMinor G1 G0 := HasMatchingMinor.trans (hasMatchingMinor_delEdge _ _ _) (hasMatchingMinor_delEdge _ _ _)
  have hd0 : HasDegTwoU G1 (some (7 : Fin 9)) none (some (7 : Fin 9)) := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G2 := bicontractU G1 (some (7 : Fin 9)) none (some (7 : Fin 9))
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨(some (8 : Fin 9)), by decide⟩ ⟨(some (1 : Fin 9)), by decide⟩ ⟨(some (8 : Fin 9)), by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G3 := bicontractU G2 ⟨(some (8 : Fin 9)), by decide⟩ ⟨(some (1 : Fin 9)), by decide⟩ ⟨(some (8 : Fin 9)), by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  have hd2 : HasDegTwoU G3 ⟨⟨none, by decide⟩, by decide⟩ ⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨none, by decide⟩, by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G4 := bicontractU G3 ⟨⟨none, by decide⟩, by decide⟩ ⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨none, by decide⟩, by decide⟩
  have h4 : HasMatchingMinor G4 G3 := HasMatchingMinor.bicontractU G3 _ _ _ hd2
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h4 (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1))))
  refine mkIsoOfBijective _ _ ![⟨⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ![⟨⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · fin_cases x <;> first | exact absurd rfl hx | decide

private lemma h1CaseIIa_k2_7_0_w1 (x : Fin 7) (hx : x ≠ 0) :
    HasMatchingMinor (addEdge HeawoodGraph.toBipGraph x 1) (flipStep1Add h1CaseIIa 7 7 0 (some ⟨x.val, by omega⟩)) := by
  let G0 := flipStep1Add h1CaseIIa 7 7 0 (some ⟨x.val, by omega⟩)
  let G1 := delEdge (delEdge (G0) none none) (some (7 : Fin 9)) (some (7 : Fin 9))
  have h1 : HasMatchingMinor G1 G0 := HasMatchingMinor.trans (hasMatchingMinor_delEdge _ _ _) (hasMatchingMinor_delEdge _ _ _)
  have hd0 : HasDegTwoU G1 (some (7 : Fin 9)) (some (8 : Fin 9)) none := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G2 := bicontractU G1 (some (7 : Fin 9)) (some (8 : Fin 9)) none
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨(some (8 : Fin 9)), by decide⟩ ⟨(some (1 : Fin 9)), by decide⟩ ⟨(some (8 : Fin 9)), by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G3 := bicontractU G2 ⟨(some (8 : Fin 9)), by decide⟩ ⟨(some (1 : Fin 9)), by decide⟩ ⟨(some (8 : Fin 9)), by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  have hd2 : HasDegTwoU G3 ⟨⟨none, by decide⟩, by decide⟩ ⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (7 : Fin 9)), by decide⟩, by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G4 := bicontractU G3 ⟨⟨none, by decide⟩, by decide⟩ ⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (7 : Fin 9)), by decide⟩, by decide⟩
  have h4 : HasMatchingMinor G4 G3 := HasMatchingMinor.bicontractU G3 _ _ _ hd2
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h4 (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1))))
  refine mkIsoOfBijective _ _ ![⟨⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ![⟨⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · fin_cases x <;> first | exact absurd rfl hx | decide

private lemma h1CaseIIa_k2_7_0_a1 :
    HasMatchingMinor hexExtHeawood (flipStep1Add h1CaseIIa 7 7 0 (some 8)) := by
  let G0 := flipStep1Add h1CaseIIa 7 7 0 (some 8)
  let G1 := G0
  have h1 : HasMatchingMinor G1 G0 := HasMatchingMinor.iso (bipGraphIso_refl _)
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (h1)
  refine mkIsoOfBijective _ _ ![(some (7 : Fin 9)), (some (2 : Fin 9)), (some (1 : Fin 9)), (some (5 : Fin 9)), (some (4 : Fin 9)), (some (3 : Fin 9)), (some (6 : Fin 9)), none, (some (0 : Fin 9)), (some (8 : Fin 9))] ![(some (0 : Fin 9)), (some (3 : Fin 9)), (some (2 : Fin 9)), (some (1 : Fin 9)), (some (5 : Fin 9)), (some (4 : Fin 9)), (some (6 : Fin 9)), none, (some (7 : Fin 9)), (some (8 : Fin 9))] ?_ ?_ ?_
  · decide
  · decide
  · decide

private lemma h1CaseIIa_k2_7_8_w0 (x : Fin 7) (hx : x ≠ 0) :
    HasMatchingMinor (addEdge HeawoodGraph.toBipGraph x 0) (flipStep1Add h1CaseIIa 7 7 8 (some ⟨x.val, by omega⟩)) := by
  let G0 := flipStep1Add h1CaseIIa 7 7 8 (some ⟨x.val, by omega⟩)
  let G1 := delEdge (delEdge (G0) none (some (8 : Fin 9))) (some (7 : Fin 9)) none
  have h1 : HasMatchingMinor G1 G0 := HasMatchingMinor.trans (hasMatchingMinor_delEdge _ _ _) (hasMatchingMinor_delEdge _ _ _)
  have hd0 : HasDegTwoU G1 (some (7 : Fin 9)) (some (0 : Fin 9)) (some (7 : Fin 9)) := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G2 := bicontractU G1 (some (7 : Fin 9)) (some (0 : Fin 9)) (some (7 : Fin 9))
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨(some (8 : Fin 9)), by decide⟩ ⟨(some (1 : Fin 9)), by decide⟩ ⟨(some (8 : Fin 9)), by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G3 := bicontractU G2 ⟨(some (8 : Fin 9)), by decide⟩ ⟨(some (1 : Fin 9)), by decide⟩ ⟨(some (8 : Fin 9)), by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  have hd2 : HasDegTwoU G3 ⟨⟨none, by decide⟩, by decide⟩ ⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨none, by decide⟩, by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G4 := bicontractU G3 ⟨⟨none, by decide⟩, by decide⟩ ⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨none, by decide⟩, by decide⟩
  have h4 : HasMatchingMinor G4 G3 := HasMatchingMinor.bicontractU G3 _ _ _ hd2
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h4 (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1))))
  refine mkIsoOfBijective _ _ ![⟨⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ![⟨⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · fin_cases x <;> first | exact absurd rfl hx | decide

private lemma h1CaseIIa_k2_7_8_w1 (x : Fin 7) (hx : x ≠ 0) :
    HasMatchingMinor (addEdge HeawoodGraph.toBipGraph x 1) (flipStep1Add h1CaseIIa 7 7 8 (some ⟨x.val, by omega⟩)) := by
  let G0 := flipStep1Add h1CaseIIa 7 7 8 (some ⟨x.val, by omega⟩)
  let G1 := delEdge (delEdge (G0) (some (7 : Fin 9)) none) none (some (7 : Fin 9))
  have h1 : HasMatchingMinor G1 G0 := HasMatchingMinor.trans (hasMatchingMinor_delEdge _ _ _) (hasMatchingMinor_delEdge _ _ _)
  have hd0 : HasDegTwoU G1 (some (7 : Fin 9)) (some (0 : Fin 9)) (some (7 : Fin 9)) := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G2 := bicontractU G1 (some (7 : Fin 9)) (some (0 : Fin 9)) (some (7 : Fin 9))
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨(some (8 : Fin 9)), by decide⟩ ⟨(some (1 : Fin 9)), by decide⟩ ⟨(some (8 : Fin 9)), by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G3 := bicontractU G2 ⟨(some (8 : Fin 9)), by decide⟩ ⟨(some (1 : Fin 9)), by decide⟩ ⟨(some (8 : Fin 9)), by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  have hd2 : HasDegTwoU G3 ⟨⟨none, by decide⟩, by decide⟩ ⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨none, by decide⟩, by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G4 := bicontractU G3 ⟨⟨none, by decide⟩, by decide⟩ ⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨none, by decide⟩, by decide⟩
  have h4 : HasMatchingMinor G4 G3 := HasMatchingMinor.bicontractU G3 _ _ _ hd2
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h4 (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1))))
  refine mkIsoOfBijective _ _ ![⟨⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ![⟨⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · fin_cases x <;> first | exact absurd rfl hx | decide

private lemma h1CaseIIa_k2_7_8_a1 :
    HasMatchingMinor hexExtHeawood (flipStep1Add h1CaseIIa 7 7 8 (some 8)) := by
  let G0 := flipStep1Add h1CaseIIa 7 7 8 (some 8)
  let G1 := G0
  have h1 : HasMatchingMinor G1 G0 := HasMatchingMinor.iso (bipGraphIso_refl _)
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (h1)
  refine mkIsoOfBijective _ _ ![none, (some (4 : Fin 9)), (some (1 : Fin 9)), (some (5 : Fin 9)), (some (2 : Fin 9)), (some (6 : Fin 9)), (some (3 : Fin 9)), (some (0 : Fin 9)), (some (7 : Fin 9)), (some (8 : Fin 9))] ![(some (3 : Fin 9)), (some (0 : Fin 9)), (some (4 : Fin 9)), (some (1 : Fin 9)), (some (5 : Fin 9)), (some (2 : Fin 9)), (some (6 : Fin 9)), (some (8 : Fin 9)), (some (7 : Fin 9)), none] ?_ ?_ ?_
  · decide
  · decide
  · decide

private lemma h1CaseIIa_k3_0_3_7_0 :
    HasMatchingMinor crossExtHeawood (flipStep2 h1CaseIIa 7 0 3 7 0) := by
  let G0 := flipStep2 h1CaseIIa 7 0 3 7 0
  let G1 := delEdge (G0) (some (some (7 : Fin 9))) (some (some (8 : Fin 9)))
  have h1 : HasMatchingMinor G1 G0 := hasMatchingMinor_delEdge _ _ _
  have hd0 : HasDegTwoU G1 (some (some (7 : Fin 9))) (some (some (7 : Fin 9))) none := by decide
  let G2 := bicontractU G1 (some (some (7 : Fin 9))) (some (some (7 : Fin 9))) none
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨(some (some (8 : Fin 9))), by decide⟩ ⟨(some (some (1 : Fin 9))), by decide⟩ ⟨(some (some (8 : Fin 9))), by decide⟩ := by decide
  let G3 := bicontractU G2 ⟨(some (some (8 : Fin 9))), by decide⟩ ⟨(some (some (1 : Fin 9))), by decide⟩ ⟨(some (some (8 : Fin 9))), by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1)))
  refine mkIsoOfBijective _ _ ![⟨⟨none, by decide⟩, by decide⟩, ⟨⟨(some (some (2 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (4 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (6 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (1 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (3 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (5 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some none), by decide⟩, by decide⟩, ⟨⟨(some (some (0 : Fin 9))), by decide⟩, by decide⟩] ![⟨⟨(some (some (1 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (3 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (5 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (0 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (2 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (4 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (6 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some none), by decide⟩, by decide⟩, ⟨⟨(some (some (7 : Fin 9))), by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · decide

private lemma h1CaseIIa_k3_0_3_7_8 :
    HasMatchingMinor crossExtHeawood (flipStep2 h1CaseIIa 7 0 3 7 8) := by
  let G0 := flipStep2 h1CaseIIa 7 0 3 7 8
  let G1 := delEdge (G0) none (some (some (8 : Fin 9)))
  have h1 : HasMatchingMinor G1 G0 := hasMatchingMinor_delEdge _ _ _
  have hd0 : HasDegTwoU G1 (some (some (8 : Fin 9))) (some (some (1 : Fin 9))) (some (some (8 : Fin 9))) := by decide
  let G2 := bicontractU G1 (some (some (8 : Fin 9))) (some (some (1 : Fin 9))) (some (some (8 : Fin 9)))
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨none, by decide⟩ ⟨none, by decide⟩ ⟨(some none), by decide⟩ := by decide
  let G3 := bicontractU G2 ⟨none, by decide⟩ ⟨none, by decide⟩ ⟨(some none), by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1)))
  refine mkIsoOfBijective _ _ ![⟨⟨(some none), by decide⟩, by decide⟩, ⟨⟨(some (some (1 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (2 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (3 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (4 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (5 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (6 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (0 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (7 : Fin 9))), by decide⟩, by decide⟩] ![⟨⟨(some (some (0 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (1 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (2 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (3 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (4 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (5 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (6 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨none, by decide⟩, by decide⟩, ⟨⟨(some (some (7 : Fin 9))), by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · decide

private lemma h1CaseIIa_k3_0_8_7_0 :
    HasMatchingMinor crossExtHeawood (flipStep2 h1CaseIIa 7 0 8 7 0) := by
  let G0 := flipStep2 h1CaseIIa 7 0 8 7 0
  let G1 := delEdge (G0) (some (some (7 : Fin 9))) (some (some (8 : Fin 9)))
  have h1 : HasMatchingMinor G1 G0 := hasMatchingMinor_delEdge _ _ _
  have hd0 : HasDegTwoU G1 (some (some (7 : Fin 9))) (some (some (7 : Fin 9))) none := by decide
  let G2 := bicontractU G1 (some (some (7 : Fin 9))) (some (some (7 : Fin 9))) none
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨(some (some (8 : Fin 9))), by decide⟩ ⟨(some (some (1 : Fin 9))), by decide⟩ ⟨(some (some (8 : Fin 9))), by decide⟩ := by decide
  let G3 := bicontractU G2 ⟨(some (some (8 : Fin 9))), by decide⟩ ⟨(some (some (1 : Fin 9))), by decide⟩ ⟨(some (some (8 : Fin 9))), by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1)))
  refine mkIsoOfBijective _ _ ![⟨⟨none, by decide⟩, by decide⟩, ⟨⟨(some (some (1 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (4 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (6 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (2 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (5 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (3 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some none), by decide⟩, by decide⟩, ⟨⟨(some (some (0 : Fin 9))), by decide⟩, by decide⟩] ![⟨⟨(some (some (3 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (1 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (4 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (0 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (2 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (5 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (6 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some none), by decide⟩, by decide⟩, ⟨⟨(some (some (7 : Fin 9))), by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · decide

private lemma h1CaseIIa_k3_0_8_7_8 :
    HasMatchingMinor crossExtHeawood (flipStep2 h1CaseIIa 7 0 8 7 8) := by
  let G0 := flipStep2 h1CaseIIa 7 0 8 7 8
  let G1 := delEdge (G0) none (some (some (8 : Fin 9)))
  have h1 : HasMatchingMinor G1 G0 := hasMatchingMinor_delEdge _ _ _
  have hd0 : HasDegTwoU G1 (some (some (8 : Fin 9))) (some (some (1 : Fin 9))) (some (some (8 : Fin 9))) := by decide
  let G2 := bicontractU G1 (some (some (8 : Fin 9))) (some (some (1 : Fin 9))) (some (some (8 : Fin 9)))
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨none, by decide⟩ ⟨none, by decide⟩ ⟨(some none), by decide⟩ := by decide
  let G3 := bicontractU G2 ⟨none, by decide⟩ ⟨none, by decide⟩ ⟨(some none), by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1)))
  refine mkIsoOfBijective _ _ ![⟨⟨(some none), by decide⟩, by decide⟩, ⟨⟨(some (some (2 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (1 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (5 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (4 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (3 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (6 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (0 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (7 : Fin 9))), by decide⟩, by decide⟩] ![⟨⟨(some (some (0 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (3 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (2 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (1 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (5 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (4 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (6 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨none, by decide⟩, by decide⟩, ⟨⟨(some (some (7 : Fin 9))), by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · decide

private lemma h1CaseIIa_k3_7_0_0_3 :
    HasMatchingMinor crossExtHeawood (flipStep2 h1CaseIIa 7 7 0 0 3) := by
  let G0 := flipStep2 h1CaseIIa 7 7 0 0 3
  let G1 := delEdge (G0) (some (some (0 : Fin 9))) (some (some (8 : Fin 9)))
  have h1 : HasMatchingMinor G1 G0 := hasMatchingMinor_delEdge _ _ _
  have hd0 : HasDegTwoU G1 (some (some (8 : Fin 9))) (some (some (1 : Fin 9))) (some (some (8 : Fin 9))) := by decide
  let G2 := bicontractU G1 (some (some (8 : Fin 9))) (some (some (1 : Fin 9))) (some (some (8 : Fin 9)))
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨(some (some (0 : Fin 9))), by decide⟩ ⟨(some (some (7 : Fin 9))), by decide⟩ ⟨none, by decide⟩ := by decide
  let G3 := bicontractU G2 ⟨(some (some (0 : Fin 9))), by decide⟩ ⟨(some (some (7 : Fin 9))), by decide⟩ ⟨none, by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1)))
  refine mkIsoOfBijective _ _ ![⟨⟨none, by decide⟩, by decide⟩, ⟨⟨(some (some (4 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (2 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (3 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (1 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (6 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (5 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some none), by decide⟩, by decide⟩, ⟨⟨(some (some (7 : Fin 9))), by decide⟩, by decide⟩] ![⟨⟨(some (some (1 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (0 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (5 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (3 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (4 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (2 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (6 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some none), by decide⟩, by decide⟩, ⟨⟨(some (some (7 : Fin 9))), by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · decide

private lemma h1CaseIIa_k3_7_0_0_8 :
    HasMatchingMinor crossExtHeawood (flipStep2 h1CaseIIa 7 7 0 0 8) := by
  let G0 := flipStep2 h1CaseIIa 7 7 0 0 8
  let G1 := delEdge (G0) none (some (some (8 : Fin 9)))
  have h1 : HasMatchingMinor G1 G0 := hasMatchingMinor_delEdge _ _ _
  have hd0 : HasDegTwoU G1 (some (some (8 : Fin 9))) (some (some (1 : Fin 9))) (some (some (8 : Fin 9))) := by decide
  let G2 := bicontractU G1 (some (some (8 : Fin 9))) (some (some (1 : Fin 9))) (some (some (8 : Fin 9)))
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨none, by decide⟩ ⟨none, by decide⟩ ⟨(some none), by decide⟩ := by decide
  let G3 := bicontractU G2 ⟨none, by decide⟩ ⟨none, by decide⟩ ⟨(some none), by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1)))
  refine mkIsoOfBijective _ _ ![⟨⟨(some none), by decide⟩, by decide⟩, ⟨⟨(some (some (2 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (4 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (6 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (1 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (3 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (5 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (0 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (7 : Fin 9))), by decide⟩, by decide⟩] ![⟨⟨(some (some (1 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (3 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (5 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (0 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (2 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (4 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (6 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨none, by decide⟩, by decide⟩, ⟨⟨(some (some (7 : Fin 9))), by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · decide

private lemma h1CaseIIa_k3_7_8_0_3 :
    HasMatchingMinor crossExtHeawood (flipStep2 h1CaseIIa 7 7 8 0 3) := by
  let G0 := flipStep2 h1CaseIIa 7 7 8 0 3
  let G1 := delEdge (G0) (some (some (0 : Fin 9))) (some (some (8 : Fin 9)))
  have h1 : HasMatchingMinor G1 G0 := hasMatchingMinor_delEdge _ _ _
  have hd0 : HasDegTwoU G1 (some (some (8 : Fin 9))) (some (some (1 : Fin 9))) (some (some (8 : Fin 9))) := by decide
  let G2 := bicontractU G1 (some (some (8 : Fin 9))) (some (some (1 : Fin 9))) (some (some (8 : Fin 9)))
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨(some (some (0 : Fin 9))), by decide⟩ ⟨(some (some (7 : Fin 9))), by decide⟩ ⟨none, by decide⟩ := by decide
  let G3 := bicontractU G2 ⟨(some (some (0 : Fin 9))), by decide⟩ ⟨(some (some (7 : Fin 9))), by decide⟩ ⟨none, by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1)))
  refine mkIsoOfBijective _ _ ![⟨⟨none, by decide⟩, by decide⟩, ⟨⟨(some (some (1 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (2 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (3 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (4 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (5 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (6 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some none), by decide⟩, by decide⟩, ⟨⟨(some (some (7 : Fin 9))), by decide⟩, by decide⟩] ![⟨⟨(some (some (0 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (1 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (2 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (3 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (4 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (5 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (6 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some none), by decide⟩, by decide⟩, ⟨⟨(some (some (7 : Fin 9))), by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · decide

private lemma h1CaseIIa_k3_7_8_0_8 :
    HasMatchingMinor crossExtHeawood (flipStep2 h1CaseIIa 7 7 8 0 8) := by
  let G0 := flipStep2 h1CaseIIa 7 7 8 0 8
  let G1 := delEdge (G0) none (some (some (8 : Fin 9)))
  have h1 : HasMatchingMinor G1 G0 := hasMatchingMinor_delEdge _ _ _
  have hd0 : HasDegTwoU G1 (some (some (8 : Fin 9))) (some (some (1 : Fin 9))) (some (some (8 : Fin 9))) := by decide
  let G2 := bicontractU G1 (some (some (8 : Fin 9))) (some (some (1 : Fin 9))) (some (some (8 : Fin 9)))
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨none, by decide⟩ ⟨none, by decide⟩ ⟨(some none), by decide⟩ := by decide
  let G3 := bicontractU G2 ⟨none, by decide⟩ ⟨none, by decide⟩ ⟨(some none), by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1)))
  refine mkIsoOfBijective _ _ ![⟨⟨(some none), by decide⟩, by decide⟩, ⟨⟨(some (some (2 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (1 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (5 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (4 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (3 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (6 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (0 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (7 : Fin 9))), by decide⟩, by decide⟩] ![⟨⟨(some (some (0 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (3 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (2 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (1 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (5 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (4 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (6 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨none, by decide⟩, by decide⟩, ⟨⟨(some (some (7 : Fin 9))), by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · decide

/-! #### Case IIb (h1CaseIIb) -/

private lemma h1CaseIIb_k1_w0 (x : Fin 7) (hx : x ≠ 0) :
    HasMatchingMinor (addEdge HeawoodGraph.toBipGraph x 0) (addEdge h1CaseIIb ⟨x.val, by omega⟩ 7) := by
  let G0 := addEdge h1CaseIIb ⟨x.val, by omega⟩ 7
  let G1 := delEdge (G0) (7 : Fin 9) (8 : Fin 9)
  have h1 : HasMatchingMinor G1 G0 := hasMatchingMinor_delEdge _ _ _
  have hd0 : HasDegTwoU G1 (7 : Fin 9) (0 : Fin 9) (7 : Fin 9) := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G2 := bicontractU G1 (7 : Fin 9) (0 : Fin 9) (7 : Fin 9)
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨(8 : Fin 9), by decide⟩ ⟨(1 : Fin 9), by decide⟩ ⟨(8 : Fin 9), by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G3 := bicontractU G2 ⟨(8 : Fin 9), by decide⟩ ⟨(1 : Fin 9), by decide⟩ ⟨(8 : Fin 9), by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1)))
  refine mkIsoOfBijective _ _ ![⟨⟨(0 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(1 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(2 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(3 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(4 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(5 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(6 : Fin 9), by decide⟩, by decide⟩] ![⟨⟨(0 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(1 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(2 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(3 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(4 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(5 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(6 : Fin 9), by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · fin_cases x <;> first | exact absurd rfl hx | decide

private lemma h1CaseIIb_k1_w3 (x : Fin 7) (hx : x ≠ 0) :
    HasMatchingMinor (addEdge HeawoodGraph.toBipGraph x 3) (addEdge h1CaseIIb ⟨x.val, by omega⟩ 7) := by
  let G0 := addEdge h1CaseIIb ⟨x.val, by omega⟩ 7
  let G1 := delEdge (G0) (0 : Fin 9) (1 : Fin 9)
  have h1 : HasMatchingMinor G1 G0 := hasMatchingMinor_delEdge _ _ _
  have hd0 : HasDegTwoU G1 (8 : Fin 9) (1 : Fin 9) (8 : Fin 9) := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G2 := bicontractU G1 (8 : Fin 9) (1 : Fin 9) (8 : Fin 9)
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨(0 : Fin 9), by decide⟩ ⟨(3 : Fin 9), by decide⟩ ⟨(7 : Fin 9), by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G3 := bicontractU G2 ⟨(0 : Fin 9), by decide⟩ ⟨(3 : Fin 9), by decide⟩ ⟨(7 : Fin 9), by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1)))
  refine mkIsoOfBijective _ _ ![⟨⟨(7 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(1 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(2 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(3 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(4 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(5 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(6 : Fin 9), by decide⟩, by decide⟩] ![⟨⟨(0 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(1 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(2 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(3 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(4 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(5 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(6 : Fin 9), by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · fin_cases x <;> first | exact absurd rfl hx | decide

private lemma h1CaseIIb_k1_a1 : HasMatchingMinor (addEdge HeawoodGraph.toBipGraph 1 0) (addEdge h1CaseIIb 8 7) := by
  let G0 := addEdge h1CaseIIb 8 7
  let G1 := delEdge (G0) (7 : Fin 9) (8 : Fin 9)
  have h1 : HasMatchingMinor G1 G0 := hasMatchingMinor_delEdge _ _ _
  have hd0 : HasDegTwoU G1 (7 : Fin 9) (0 : Fin 9) (7 : Fin 9) := by decide
  let G2 := bicontractU G1 (7 : Fin 9) (0 : Fin 9) (7 : Fin 9)
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoW G2 ⟨(8 : Fin 9), by decide⟩ ⟨(1 : Fin 9), by decide⟩ ⟨(8 : Fin 9), by decide⟩ := by decide
  let G3 := bicontractW G2 ⟨(8 : Fin 9), by decide⟩ ⟨(1 : Fin 9), by decide⟩ ⟨(8 : Fin 9), by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractW G2 _ _ _ hd1
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1)))
  refine mkIsoOfBijective _ _ ![⟨⟨(0 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(1 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(2 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(3 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(4 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(5 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(6 : Fin 9), by decide⟩, by decide⟩] ![⟨⟨(0 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(1 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(2 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(3 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(4 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(5 : Fin 9), by decide⟩, by decide⟩, ⟨⟨(6 : Fin 9), by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · decide

private lemma h1CaseIIb_k2_0_1_w1 (x : Fin 7) (hx : x ≠ 0) :
    HasMatchingMinor (addEdge HeawoodGraph.toBipGraph x 1) (flipStep1Add h1CaseIIb 7 0 1 (some ⟨x.val, by omega⟩)) := by
  let G0 := flipStep1Add h1CaseIIb 7 0 1 (some ⟨x.val, by omega⟩)
  let G1 := delEdge (delEdge (G0) (some (0 : Fin 9)) none) none (some (7 : Fin 9))
  have h1 : HasMatchingMinor G1 G0 := HasMatchingMinor.trans (hasMatchingMinor_delEdge _ _ _) (hasMatchingMinor_delEdge _ _ _)
  have hd0 : HasDegTwoU G1 (some (8 : Fin 9)) (some (1 : Fin 9)) (some (8 : Fin 9)) := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G2 := bicontractU G1 (some (8 : Fin 9)) (some (1 : Fin 9)) (some (8 : Fin 9))
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨none, by decide⟩ ⟨(some (1 : Fin 9)), by decide⟩ ⟨none, by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G3 := bicontractU G2 ⟨none, by decide⟩ ⟨(some (1 : Fin 9)), by decide⟩ ⟨none, by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  have hd2 : HasDegTwoU G3 ⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (7 : Fin 9)), by decide⟩, by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G4 := bicontractU G3 ⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (7 : Fin 9)), by decide⟩, by decide⟩
  have h4 : HasMatchingMinor G4 G3 := HasMatchingMinor.bicontractU G3 _ _ _ hd2
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h4 (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1))))
  refine mkIsoOfBijective _ _ ![⟨⟨⟨(some (7 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ![⟨⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · fin_cases x <;> first | exact absurd rfl hx | decide

private lemma h1CaseIIb_k2_0_1_w3 (x : Fin 7) (hx : x ≠ 0) :
    HasMatchingMinor (addEdge HeawoodGraph.toBipGraph x 3) (flipStep1Add h1CaseIIb 7 0 1 (some ⟨x.val, by omega⟩)) := by
  let G0 := flipStep1Add h1CaseIIb 7 0 1 (some ⟨x.val, by omega⟩)
  let G1 := delEdge (delEdge (G0) (some (0 : Fin 9)) none) none (some (1 : Fin 9))
  have h1 : HasMatchingMinor G1 G0 := HasMatchingMinor.trans (hasMatchingMinor_delEdge _ _ _) (hasMatchingMinor_delEdge _ _ _)
  have hd0 : HasDegTwoU G1 (some (8 : Fin 9)) (some (1 : Fin 9)) (some (8 : Fin 9)) := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G2 := bicontractU G1 (some (8 : Fin 9)) (some (1 : Fin 9)) (some (8 : Fin 9))
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨none, by decide⟩ ⟨none, by decide⟩ ⟨(some (7 : Fin 9)), by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G3 := bicontractU G2 ⟨none, by decide⟩ ⟨none, by decide⟩ ⟨(some (7 : Fin 9)), by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  have hd2 : HasDegTwoU G3 ⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨none, by decide⟩, by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G4 := bicontractU G3 ⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨none, by decide⟩, by decide⟩
  have h4 : HasMatchingMinor G4 G3 := HasMatchingMinor.bicontractU G3 _ _ _ hd2
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h4 (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1))))
  refine mkIsoOfBijective _ _ ![⟨⟨⟨(some (7 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ![⟨⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · fin_cases x <;> first | exact absurd rfl hx | decide

private lemma h1CaseIIb_k2_0_1_a1 :
    HasMatchingMinor (addEdge HeawoodGraph.toBipGraph 1 0) (flipStep1Add h1CaseIIb 7 0 1 (some 8)) := by
  let G0 := flipStep1Add h1CaseIIb 7 0 1 (some 8)
  let G1 := delEdge (G0) (some (0 : Fin 9)) none
  have h1 : HasMatchingMinor G1 G0 := hasMatchingMinor_delEdge _ _ _
  have hd0 : HasDegTwoU G1 (some (0 : Fin 9)) (some (3 : Fin 9)) (some (7 : Fin 9)) := by decide
  let G2 := bicontractU G1 (some (0 : Fin 9)) (some (3 : Fin 9)) (some (7 : Fin 9))
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoW G2 ⟨none, by decide⟩ ⟨none, by decide⟩ ⟨(some (8 : Fin 9)), by decide⟩ := by decide
  let G3 := bicontractW G2 ⟨none, by decide⟩ ⟨none, by decide⟩ ⟨(some (8 : Fin 9)), by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractW G2 _ _ _ hd1
  have hd2 : HasDegTwoW G3 ⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨none, by decide⟩, by decide⟩ := by decide
  let G4 := bicontractW G3 ⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨none, by decide⟩, by decide⟩
  have h4 : HasMatchingMinor G4 G3 := HasMatchingMinor.bicontractW G3 _ _ _ hd2
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h4 (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1))))
  refine mkIsoOfBijective _ _ ![⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (7 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ![⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (8 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · decide

private lemma h1CaseIIb_k2_0_3_w1 (x : Fin 7) (hx : x ≠ 0) :
    HasMatchingMinor (addEdge HeawoodGraph.toBipGraph x 1) (flipStep1Add h1CaseIIb 7 0 3 (some ⟨x.val, by omega⟩)) := by
  let G0 := flipStep1Add h1CaseIIb 7 0 3 (some ⟨x.val, by omega⟩)
  let G1 := delEdge (delEdge (G0) none none) (some (0 : Fin 9)) (some (7 : Fin 9))
  have h1 : HasMatchingMinor G1 G0 := HasMatchingMinor.trans (hasMatchingMinor_delEdge _ _ _) (hasMatchingMinor_delEdge _ _ _)
  have hd0 : HasDegTwoU G1 (some (8 : Fin 9)) (some (1 : Fin 9)) (some (8 : Fin 9)) := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G2 := bicontractU G1 (some (8 : Fin 9)) (some (1 : Fin 9)) (some (8 : Fin 9))
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨none, by decide⟩ ⟨(some (3 : Fin 9)), by decide⟩ ⟨(some (7 : Fin 9)), by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G3 := bicontractU G2 ⟨none, by decide⟩ ⟨(some (3 : Fin 9)), by decide⟩ ⟨(some (7 : Fin 9)), by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  have hd2 : HasDegTwoU G3 ⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨none, by decide⟩, by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G4 := bicontractU G3 ⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨none, by decide⟩, by decide⟩
  have h4 : HasMatchingMinor G4 G3 := HasMatchingMinor.bicontractU G3 _ _ _ hd2
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h4 (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1))))
  refine mkIsoOfBijective _ _ ![⟨⟨⟨(some (7 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ![⟨⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · fin_cases x <;> first | exact absurd rfl hx | decide

private lemma h1CaseIIb_k2_0_3_w3 (x : Fin 7) (hx : x ≠ 0) :
    HasMatchingMinor (addEdge HeawoodGraph.toBipGraph x 3) (flipStep1Add h1CaseIIb 7 0 3 (some ⟨x.val, by omega⟩)) := by
  let G0 := flipStep1Add h1CaseIIb 7 0 3 (some ⟨x.val, by omega⟩)
  let G1 := delEdge (delEdge (G0) (some (0 : Fin 9)) (some (1 : Fin 9))) none none
  have h1 : HasMatchingMinor G1 G0 := HasMatchingMinor.trans (hasMatchingMinor_delEdge _ _ _) (hasMatchingMinor_delEdge _ _ _)
  have hd0 : HasDegTwoU G1 (some (8 : Fin 9)) (some (1 : Fin 9)) (some (8 : Fin 9)) := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G2 := bicontractU G1 (some (8 : Fin 9)) (some (1 : Fin 9)) (some (8 : Fin 9))
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨none, by decide⟩ ⟨(some (3 : Fin 9)), by decide⟩ ⟨(some (7 : Fin 9)), by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G3 := bicontractU G2 ⟨none, by decide⟩ ⟨(some (3 : Fin 9)), by decide⟩ ⟨(some (7 : Fin 9)), by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  have hd2 : HasDegTwoU G3 ⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨none, by decide⟩, by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G4 := bicontractU G3 ⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨none, by decide⟩, by decide⟩
  have h4 : HasMatchingMinor G4 G3 := HasMatchingMinor.bicontractU G3 _ _ _ hd2
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h4 (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1))))
  refine mkIsoOfBijective _ _ ![⟨⟨⟨(some (7 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ![⟨⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · fin_cases x <;> first | exact absurd rfl hx | decide

private lemma h1CaseIIb_k2_0_3_a1 :
    HasMatchingMinor (addEdge HeawoodGraph.toBipGraph 1 0) (flipStep1Add h1CaseIIb 7 0 3 (some 8)) := by
  let G0 := flipStep1Add h1CaseIIb 7 0 3 (some 8)
  let G1 := delEdge (G0) (some (0 : Fin 9)) (some (1 : Fin 9))
  have h1 : HasMatchingMinor G1 G0 := hasMatchingMinor_delEdge _ _ _
  have hd0 : HasDegTwoU G1 (some (0 : Fin 9)) none (some (7 : Fin 9)) := by decide
  let G2 := bicontractU G1 (some (0 : Fin 9)) none (some (7 : Fin 9))
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨none, by decide⟩ ⟨(some (3 : Fin 9)), by decide⟩ ⟨none, by decide⟩ := by decide
  let G3 := bicontractU G2 ⟨none, by decide⟩ ⟨(some (3 : Fin 9)), by decide⟩ ⟨none, by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  have hd2 : HasDegTwoW G3 ⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (8 : Fin 9)), by decide⟩, by decide⟩ := by decide
  let G4 := bicontractW G3 ⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (8 : Fin 9)), by decide⟩, by decide⟩
  have h4 : HasMatchingMinor G4 G3 := HasMatchingMinor.bicontractW G3 _ _ _ hd2
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h4 (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1))))
  refine mkIsoOfBijective _ _ ![⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (7 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ![⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (8 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · decide

private lemma h1CaseIIb_k2_7_0_w0 (x : Fin 7) (hx : x ≠ 0) :
    HasMatchingMinor (addEdge HeawoodGraph.toBipGraph x 0) (flipStep1Add h1CaseIIb 7 7 0 (some ⟨x.val, by omega⟩)) := by
  let G0 := flipStep1Add h1CaseIIb 7 7 0 (some ⟨x.val, by omega⟩)
  let G1 := delEdge (delEdge (G0) (some (0 : Fin 9)) (some (1 : Fin 9))) none (some (7 : Fin 9))
  have h1 : HasMatchingMinor G1 G0 := HasMatchingMinor.trans (hasMatchingMinor_delEdge _ _ _) (hasMatchingMinor_delEdge _ _ _)
  have hd0 : HasDegTwoU G1 (some (8 : Fin 9)) (some (1 : Fin 9)) (some (8 : Fin 9)) := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G2 := bicontractU G1 (some (8 : Fin 9)) (some (1 : Fin 9)) (some (8 : Fin 9))
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨none, by decide⟩ ⟨(some (0 : Fin 9)), by decide⟩ ⟨none, by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G3 := bicontractU G2 ⟨none, by decide⟩ ⟨(some (0 : Fin 9)), by decide⟩ ⟨none, by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  have hd2 : HasDegTwoU G3 ⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (7 : Fin 9)), by decide⟩, by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G4 := bicontractU G3 ⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (7 : Fin 9)), by decide⟩, by decide⟩
  have h4 : HasMatchingMinor G4 G3 := HasMatchingMinor.bicontractU G3 _ _ _ hd2
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h4 (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1))))
  refine mkIsoOfBijective _ _ ![⟨⟨⟨(some (7 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ![⟨⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · fin_cases x <;> first | exact absurd rfl hx | decide

private lemma h1CaseIIb_k2_7_0_w1 (x : Fin 7) (hx : x ≠ 0) :
    HasMatchingMinor (addEdge HeawoodGraph.toBipGraph x 1) (flipStep1Add h1CaseIIb 7 7 0 (some ⟨x.val, by omega⟩)) := by
  let G0 := flipStep1Add h1CaseIIb 7 7 0 (some ⟨x.val, by omega⟩)
  let G1 := delEdge (delEdge (G0) (some (0 : Fin 9)) (some (1 : Fin 9))) (some (7 : Fin 9)) (some (7 : Fin 9))
  have h1 : HasMatchingMinor G1 G0 := HasMatchingMinor.trans (hasMatchingMinor_delEdge _ _ _) (hasMatchingMinor_delEdge _ _ _)
  have hd0 : HasDegTwoU G1 (some (7 : Fin 9)) (some (8 : Fin 9)) none := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G2 := bicontractU G1 (some (7 : Fin 9)) (some (8 : Fin 9)) none
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨(some (8 : Fin 9)), by decide⟩ ⟨(some (1 : Fin 9)), by decide⟩ ⟨(some (8 : Fin 9)), by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G3 := bicontractU G2 ⟨(some (8 : Fin 9)), by decide⟩ ⟨(some (1 : Fin 9)), by decide⟩ ⟨(some (8 : Fin 9)), by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  have hd2 : HasDegTwoU G3 ⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (7 : Fin 9)), by decide⟩, by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G4 := bicontractU G3 ⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (7 : Fin 9)), by decide⟩, by decide⟩
  have h4 : HasMatchingMinor G4 G3 := HasMatchingMinor.bicontractU G3 _ _ _ hd2
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h4 (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1))))
  refine mkIsoOfBijective _ _ ![⟨⟨⟨none, by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ![⟨⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · fin_cases x <;> first | exact absurd rfl hx | decide

private lemma h1CaseIIb_k2_7_0_a1 :
    HasMatchingMinor (addEdge HeawoodGraph.toBipGraph 1 0) (flipStep1Add h1CaseIIb 7 7 0 (some 8)) := by
  let G0 := flipStep1Add h1CaseIIb 7 7 0 (some 8)
  let G1 := delEdge (G0) none none
  have h1 : HasMatchingMinor G1 G0 := hasMatchingMinor_delEdge _ _ _
  have hd0 : HasDegTwoU G1 none (some (0 : Fin 9)) (some (7 : Fin 9)) := by decide
  let G2 := bicontractU G1 none (some (0 : Fin 9)) (some (7 : Fin 9))
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoW G2 ⟨none, by decide⟩ ⟨(some (7 : Fin 9)), by decide⟩ ⟨(some (8 : Fin 9)), by decide⟩ := by decide
  let G3 := bicontractW G2 ⟨none, by decide⟩ ⟨(some (7 : Fin 9)), by decide⟩ ⟨(some (8 : Fin 9)), by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractW G2 _ _ _ hd1
  have hd2 : HasDegTwoW G3 ⟨⟨(some (8 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (7 : Fin 9)), by decide⟩, by decide⟩ := by decide
  let G4 := bicontractW G3 ⟨⟨(some (8 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (7 : Fin 9)), by decide⟩, by decide⟩
  have h4 : HasMatchingMinor G4 G3 := HasMatchingMinor.bicontractW G3 _ _ _ hd2
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h4 (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1))))
  refine mkIsoOfBijective _ _ ![⟨⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ![⟨⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · decide

private lemma h1CaseIIb_k2_7_8_w0 (x : Fin 7) (hx : x ≠ 0) :
    HasMatchingMinor (addEdge HeawoodGraph.toBipGraph x 0) (flipStep1Add h1CaseIIb 7 7 8 (some ⟨x.val, by omega⟩)) := by
  let G0 := flipStep1Add h1CaseIIb 7 7 8 (some ⟨x.val, by omega⟩)
  let G1 := delEdge (delEdge (G0) none (some (8 : Fin 9))) (some (7 : Fin 9)) none
  have h1 : HasMatchingMinor G1 G0 := HasMatchingMinor.trans (hasMatchingMinor_delEdge _ _ _) (hasMatchingMinor_delEdge _ _ _)
  have hd0 : HasDegTwoU G1 (some (7 : Fin 9)) (some (0 : Fin 9)) (some (7 : Fin 9)) := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G2 := bicontractU G1 (some (7 : Fin 9)) (some (0 : Fin 9)) (some (7 : Fin 9))
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨(some (8 : Fin 9)), by decide⟩ ⟨(some (1 : Fin 9)), by decide⟩ ⟨(some (8 : Fin 9)), by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G3 := bicontractU G2 ⟨(some (8 : Fin 9)), by decide⟩ ⟨(some (1 : Fin 9)), by decide⟩ ⟨(some (8 : Fin 9)), by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  have hd2 : HasDegTwoU G3 ⟨⟨none, by decide⟩, by decide⟩ ⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨none, by decide⟩, by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G4 := bicontractU G3 ⟨⟨none, by decide⟩, by decide⟩ ⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨none, by decide⟩, by decide⟩
  have h4 : HasMatchingMinor G4 G3 := HasMatchingMinor.bicontractU G3 _ _ _ hd2
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h4 (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1))))
  refine mkIsoOfBijective _ _ ![⟨⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ![⟨⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · fin_cases x <;> first | exact absurd rfl hx | decide

private lemma h1CaseIIb_k2_7_8_w1 (x : Fin 7) (hx : x ≠ 0) :
    HasMatchingMinor (addEdge HeawoodGraph.toBipGraph x 1) (flipStep1Add h1CaseIIb 7 7 8 (some ⟨x.val, by omega⟩)) := by
  let G0 := flipStep1Add h1CaseIIb 7 7 8 (some ⟨x.val, by omega⟩)
  let G1 := delEdge (delEdge (G0) (some (7 : Fin 9)) none) none (some (7 : Fin 9))
  have h1 : HasMatchingMinor G1 G0 := HasMatchingMinor.trans (hasMatchingMinor_delEdge _ _ _) (hasMatchingMinor_delEdge _ _ _)
  have hd0 : HasDegTwoU G1 (some (7 : Fin 9)) (some (0 : Fin 9)) (some (7 : Fin 9)) := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G2 := bicontractU G1 (some (7 : Fin 9)) (some (0 : Fin 9)) (some (7 : Fin 9))
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨(some (8 : Fin 9)), by decide⟩ ⟨(some (1 : Fin 9)), by decide⟩ ⟨(some (8 : Fin 9)), by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G3 := bicontractU G2 ⟨(some (8 : Fin 9)), by decide⟩ ⟨(some (1 : Fin 9)), by decide⟩ ⟨(some (8 : Fin 9)), by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  have hd2 : HasDegTwoU G3 ⟨⟨none, by decide⟩, by decide⟩ ⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨none, by decide⟩, by decide⟩ := by fin_cases x <;> first | exact absurd rfl hx | decide
  let G4 := bicontractU G3 ⟨⟨none, by decide⟩, by decide⟩ ⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨none, by decide⟩, by decide⟩
  have h4 : HasMatchingMinor G4 G3 := HasMatchingMinor.bicontractU G3 _ _ _ hd2
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h4 (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1))))
  refine mkIsoOfBijective _ _ ![⟨⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ![⟨⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · fin_cases x <;> first | exact absurd rfl hx | decide

private lemma h1CaseIIb_k2_7_8_a1 :
    HasMatchingMinor (addEdge HeawoodGraph.toBipGraph 1 0) (flipStep1Add h1CaseIIb 7 7 8 (some 8)) := by
  let G0 := flipStep1Add h1CaseIIb 7 7 8 (some 8)
  let G1 := delEdge (G0) none (some (8 : Fin 9))
  have h1 : HasMatchingMinor G1 G0 := hasMatchingMinor_delEdge _ _ _
  have hd0 : HasDegTwoU G1 none none (some (7 : Fin 9)) := by decide
  let G2 := bicontractU G1 none none (some (7 : Fin 9))
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨(some (7 : Fin 9)), by decide⟩ ⟨(some (0 : Fin 9)), by decide⟩ ⟨none, by decide⟩ := by decide
  let G3 := bicontractU G2 ⟨(some (7 : Fin 9)), by decide⟩ ⟨(some (0 : Fin 9)), by decide⟩ ⟨none, by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  have hd2 : HasDegTwoW G3 ⟨⟨(some (8 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (8 : Fin 9)), by decide⟩, by decide⟩ := by decide
  let G4 := bicontractW G3 ⟨⟨(some (8 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩ ⟨⟨(some (8 : Fin 9)), by decide⟩, by decide⟩
  have h4 : HasMatchingMinor G4 G3 := HasMatchingMinor.bicontractW G3 _ _ _ hd2
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h4 (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1))))
  refine mkIsoOfBijective _ _ ![⟨⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ![⟨⟨⟨(some (0 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (1 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (2 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (3 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (4 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (5 : Fin 9)), by decide⟩, by decide⟩, by decide⟩, ⟨⟨⟨(some (6 : Fin 9)), by decide⟩, by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · decide

private lemma h1CaseIIb_k3_0_1_7_0 :
    HasMatchingMinor crossExtHeawood (flipStep2 h1CaseIIb 7 0 1 7 0) := by
  let G0 := flipStep2 h1CaseIIb 7 0 1 7 0
  let G1 := delEdge (G0) (some (some (7 : Fin 9))) (some (some (8 : Fin 9)))
  have h1 : HasMatchingMinor G1 G0 := hasMatchingMinor_delEdge _ _ _
  have hd0 : HasDegTwoU G1 (some (some (7 : Fin 9))) (some (some (7 : Fin 9))) none := by decide
  let G2 := bicontractU G1 (some (some (7 : Fin 9))) (some (some (7 : Fin 9))) none
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨(some (some (8 : Fin 9))), by decide⟩ ⟨(some (some (1 : Fin 9))), by decide⟩ ⟨(some (some (8 : Fin 9))), by decide⟩ := by decide
  let G3 := bicontractU G2 ⟨(some (some (8 : Fin 9))), by decide⟩ ⟨(some (some (1 : Fin 9))), by decide⟩ ⟨(some (some (8 : Fin 9))), by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1)))
  refine mkIsoOfBijective _ _ ![⟨⟨none, by decide⟩, by decide⟩, ⟨⟨(some (some (1 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (4 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (6 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (2 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (5 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (3 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some none), by decide⟩, by decide⟩, ⟨⟨(some (some (0 : Fin 9))), by decide⟩, by decide⟩] ![⟨⟨(some (some (3 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (1 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (4 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (0 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (2 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (5 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (6 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some none), by decide⟩, by decide⟩, ⟨⟨(some (some (7 : Fin 9))), by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · decide

private lemma h1CaseIIb_k3_0_1_7_8 :
    HasMatchingMinor crossExtHeawood (flipStep2 h1CaseIIb 7 0 1 7 8) := by
  let G0 := flipStep2 h1CaseIIb 7 0 1 7 8
  let G1 := delEdge (G0) none (some (some (8 : Fin 9)))
  have h1 : HasMatchingMinor G1 G0 := hasMatchingMinor_delEdge _ _ _
  have hd0 : HasDegTwoU G1 (some (some (8 : Fin 9))) (some (some (1 : Fin 9))) (some (some (8 : Fin 9))) := by decide
  let G2 := bicontractU G1 (some (some (8 : Fin 9))) (some (some (1 : Fin 9))) (some (some (8 : Fin 9)))
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨none, by decide⟩ ⟨none, by decide⟩ ⟨(some none), by decide⟩ := by decide
  let G3 := bicontractU G2 ⟨none, by decide⟩ ⟨none, by decide⟩ ⟨(some none), by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1)))
  refine mkIsoOfBijective _ _ ![⟨⟨(some none), by decide⟩, by decide⟩, ⟨⟨(some (some (2 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (1 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (5 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (4 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (3 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (6 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (0 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (7 : Fin 9))), by decide⟩, by decide⟩] ![⟨⟨(some (some (0 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (3 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (2 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (1 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (5 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (4 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (6 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨none, by decide⟩, by decide⟩, ⟨⟨(some (some (7 : Fin 9))), by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · decide

private lemma h1CaseIIb_k3_0_3_7_0 :
    HasMatchingMinor crossExtHeawood (flipStep2 h1CaseIIb 7 0 3 7 0) := by
  let G0 := flipStep2 h1CaseIIb 7 0 3 7 0
  let G1 := delEdge (G0) (some (some (7 : Fin 9))) (some (some (8 : Fin 9)))
  have h1 : HasMatchingMinor G1 G0 := hasMatchingMinor_delEdge _ _ _
  have hd0 : HasDegTwoU G1 (some (some (7 : Fin 9))) (some (some (7 : Fin 9))) none := by decide
  let G2 := bicontractU G1 (some (some (7 : Fin 9))) (some (some (7 : Fin 9))) none
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨(some (some (8 : Fin 9))), by decide⟩ ⟨(some (some (1 : Fin 9))), by decide⟩ ⟨(some (some (8 : Fin 9))), by decide⟩ := by decide
  let G3 := bicontractU G2 ⟨(some (some (8 : Fin 9))), by decide⟩ ⟨(some (some (1 : Fin 9))), by decide⟩ ⟨(some (some (8 : Fin 9))), by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1)))
  refine mkIsoOfBijective _ _ ![⟨⟨none, by decide⟩, by decide⟩, ⟨⟨(some (some (2 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (4 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (6 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (1 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (3 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (5 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some none), by decide⟩, by decide⟩, ⟨⟨(some (some (0 : Fin 9))), by decide⟩, by decide⟩] ![⟨⟨(some (some (1 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (3 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (5 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (0 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (2 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (4 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (6 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some none), by decide⟩, by decide⟩, ⟨⟨(some (some (7 : Fin 9))), by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · decide

private lemma h1CaseIIb_k3_0_3_7_8 :
    HasMatchingMinor crossExtHeawood (flipStep2 h1CaseIIb 7 0 3 7 8) := by
  let G0 := flipStep2 h1CaseIIb 7 0 3 7 8
  let G1 := delEdge (G0) none (some (some (8 : Fin 9)))
  have h1 : HasMatchingMinor G1 G0 := hasMatchingMinor_delEdge _ _ _
  have hd0 : HasDegTwoU G1 (some (some (8 : Fin 9))) (some (some (1 : Fin 9))) (some (some (8 : Fin 9))) := by decide
  let G2 := bicontractU G1 (some (some (8 : Fin 9))) (some (some (1 : Fin 9))) (some (some (8 : Fin 9)))
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨none, by decide⟩ ⟨none, by decide⟩ ⟨(some none), by decide⟩ := by decide
  let G3 := bicontractU G2 ⟨none, by decide⟩ ⟨none, by decide⟩ ⟨(some none), by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1)))
  refine mkIsoOfBijective _ _ ![⟨⟨(some none), by decide⟩, by decide⟩, ⟨⟨(some (some (1 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (2 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (3 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (4 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (5 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (6 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (0 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (7 : Fin 9))), by decide⟩, by decide⟩] ![⟨⟨(some (some (0 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (1 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (2 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (3 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (4 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (5 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (6 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨none, by decide⟩, by decide⟩, ⟨⟨(some (some (7 : Fin 9))), by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · decide

private lemma h1CaseIIb_k3_7_0_0_1 :
    HasMatchingMinor crossExtHeawood (flipStep2 h1CaseIIb 7 7 0 0 1) := by
  let G0 := flipStep2 h1CaseIIb 7 7 0 0 1
  let G1 := delEdge (G0) none (some (some (1 : Fin 9)))
  have h1 : HasMatchingMinor G1 G0 := hasMatchingMinor_delEdge _ _ _
  have hd0 : HasDegTwoU G1 (some (some (8 : Fin 9))) (some (some (1 : Fin 9))) (some (some (8 : Fin 9))) := by decide
  let G2 := bicontractU G1 (some (some (8 : Fin 9))) (some (some (1 : Fin 9))) (some (some (8 : Fin 9)))
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨none, by decide⟩ ⟨none, by decide⟩ ⟨(some none), by decide⟩ := by decide
  let G3 := bicontractU G2 ⟨none, by decide⟩ ⟨none, by decide⟩ ⟨(some none), by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1)))
  refine mkIsoOfBijective _ _ ![⟨⟨(some none), by decide⟩, by decide⟩, ⟨⟨(some (some (2 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (4 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (6 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (1 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (3 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (5 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (0 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (7 : Fin 9))), by decide⟩, by decide⟩] ![⟨⟨(some (some (1 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (3 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (5 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (0 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (2 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (4 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (6 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨none, by decide⟩, by decide⟩, ⟨⟨(some (some (7 : Fin 9))), by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · decide

private lemma h1CaseIIb_k3_7_0_0_3 :
    HasMatchingMinor crossExtHeawood (flipStep2 h1CaseIIb 7 7 0 0 3) := by
  let G0 := flipStep2 h1CaseIIb 7 7 0 0 3
  let G1 := delEdge (G0) (some (some (0 : Fin 9))) (some (some (1 : Fin 9)))
  have h1 : HasMatchingMinor G1 G0 := hasMatchingMinor_delEdge _ _ _
  have hd0 : HasDegTwoU G1 (some (some (8 : Fin 9))) (some (some (1 : Fin 9))) (some (some (8 : Fin 9))) := by decide
  let G2 := bicontractU G1 (some (some (8 : Fin 9))) (some (some (1 : Fin 9))) (some (some (8 : Fin 9)))
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨(some (some (0 : Fin 9))), by decide⟩ ⟨(some (some (7 : Fin 9))), by decide⟩ ⟨none, by decide⟩ := by decide
  let G3 := bicontractU G2 ⟨(some (some (0 : Fin 9))), by decide⟩ ⟨(some (some (7 : Fin 9))), by decide⟩ ⟨none, by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1)))
  refine mkIsoOfBijective _ _ ![⟨⟨none, by decide⟩, by decide⟩, ⟨⟨(some (some (4 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (2 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (3 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (1 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (6 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (5 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some none), by decide⟩, by decide⟩, ⟨⟨(some (some (7 : Fin 9))), by decide⟩, by decide⟩] ![⟨⟨(some (some (1 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (0 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (5 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (3 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (4 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (2 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (6 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some none), by decide⟩, by decide⟩, ⟨⟨(some (some (7 : Fin 9))), by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · decide

private lemma h1CaseIIb_k3_7_8_0_1 :
    HasMatchingMinor crossExtHeawood (flipStep2 h1CaseIIb 7 7 8 0 1) := by
  let G0 := flipStep2 h1CaseIIb 7 7 8 0 1
  let G1 := delEdge (G0) none (some (some (1 : Fin 9)))
  have h1 : HasMatchingMinor G1 G0 := hasMatchingMinor_delEdge _ _ _
  have hd0 : HasDegTwoU G1 (some (some (8 : Fin 9))) (some (some (1 : Fin 9))) (some (some (8 : Fin 9))) := by decide
  let G2 := bicontractU G1 (some (some (8 : Fin 9))) (some (some (1 : Fin 9))) (some (some (8 : Fin 9)))
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨none, by decide⟩ ⟨none, by decide⟩ ⟨(some none), by decide⟩ := by decide
  let G3 := bicontractU G2 ⟨none, by decide⟩ ⟨none, by decide⟩ ⟨(some none), by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1)))
  refine mkIsoOfBijective _ _ ![⟨⟨(some none), by decide⟩, by decide⟩, ⟨⟨(some (some (2 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (1 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (5 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (4 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (3 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (6 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (0 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (7 : Fin 9))), by decide⟩, by decide⟩] ![⟨⟨(some (some (0 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (3 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (2 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (1 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (5 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (4 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (6 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨none, by decide⟩, by decide⟩, ⟨⟨(some (some (7 : Fin 9))), by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · decide

private lemma h1CaseIIb_k3_7_8_0_3 :
    HasMatchingMinor crossExtHeawood (flipStep2 h1CaseIIb 7 7 8 0 3) := by
  let G0 := flipStep2 h1CaseIIb 7 7 8 0 3
  let G1 := delEdge (G0) (some (some (0 : Fin 9))) (some (some (1 : Fin 9)))
  have h1 : HasMatchingMinor G1 G0 := hasMatchingMinor_delEdge _ _ _
  have hd0 : HasDegTwoU G1 (some (some (8 : Fin 9))) (some (some (1 : Fin 9))) (some (some (8 : Fin 9))) := by decide
  let G2 := bicontractU G1 (some (some (8 : Fin 9))) (some (some (1 : Fin 9))) (some (some (8 : Fin 9)))
  have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractU G1 _ _ _ hd0
  have hd1 : HasDegTwoU G2 ⟨(some (some (0 : Fin 9))), by decide⟩ ⟨(some (some (7 : Fin 9))), by decide⟩ ⟨none, by decide⟩ := by decide
  let G3 := bicontractU G2 ⟨(some (some (0 : Fin 9))), by decide⟩ ⟨(some (some (7 : Fin 9))), by decide⟩ ⟨none, by decide⟩
  have h3 : HasMatchingMinor G3 G2 := HasMatchingMinor.bicontractU G2 _ _ _ hd1
  refine HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans h3 (HasMatchingMinor.trans h2 (h1)))
  refine mkIsoOfBijective _ _ ![⟨⟨none, by decide⟩, by decide⟩, ⟨⟨(some (some (1 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (2 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (3 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (4 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (5 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (6 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some none), by decide⟩, by decide⟩, ⟨⟨(some (some (7 : Fin 9))), by decide⟩, by decide⟩] ![⟨⟨(some (some (0 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (1 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (2 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (3 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (4 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (5 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some (some (6 : Fin 9))), by decide⟩, by decide⟩, ⟨⟨(some none), by decide⟩, by decide⟩, ⟨⟨(some (some (7 : Fin 9))), by decide⟩, by decide⟩] ?_ ?_ ?_
  · decide
  · decide
  · decide


/-! ### Part 7E (wrappers): Discharging h1CaseI, h1CaseIIa, h1CaseIIb -/

private theorem hasMatchingMinor_flipStep1Add_of_xAug {n : ℕ} {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {H : BipGraph (Fin n) (Fin n)} {G : BipGraph U W}
    (cur : Fin n) (e₁ : Edge (flipBipGraph H)) (v : Fin n)
    (hm : HasMatchingMinor (xAugGraph (flipBipGraph H) cur [e₁] v) (flipBipGraph G)) :
    HasMatchingMinor (flipStep1Add H cur e₁.1.2 e₁.1.1 (some v)) G := by
  refine hasMatchingMinor_of_flip (HasMatchingMinor.trans (HasMatchingMinor.iso ?_) hm)
  exact
    { eU := Equiv.refl _
      eW := Equiv.refl _
      map_adj := fun a b ↦ by
        change ((edgeBisubdivide (flipBipGraph H) e₁.1.1 e₁.1.2).adj a b ∨ a = some cur ∧ b = none) ∨
            a = none ∧ b = some v ↔
          ((edgeBisubdivide (flipBipGraph H) e₁.1.1 e₁.1.2).adj a b ∨ a = some cur ∧ b = none) ∨
            b = some v ∧ a = none
        tauto }

private theorem hasMatchingMinor_flipStep2_of_partial {n : ℕ} {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {H : BipGraph (Fin n) (Fin n)} {G : BipGraph U W}
    (cur : Fin n) (e₁ e₂ : Edge (flipBipGraph H)) (hne : e₂ ≠ e₁)
    (hm : HasMatchingMinor (buildPartialXAug (flipBipGraph H) cur [e₂, e₁]).graph (flipBipGraph G)) :
    HasMatchingMinor (flipStep2 H cur e₁.1.2 e₁.1.1 e₂.1.2 e₂.1.1) G := by
  refine hasMatchingMinor_of_flip (HasMatchingMinor.trans (HasMatchingMinor.iso ?_) hm)
  exact
    { eU := Equiv.refl _
      eW := Equiv.refl _
      map_adj := fun a b ↦ by
        change (addEdge (edgeBisubdivide (addEdge (edgeBisubdivide (flipBipGraph H) e₁.1.1 e₁.1.2) (some cur) none)
            (if e₂ = e₁ then (some e₁.1.1, none) else (some e₂.1.1, some e₂.1.2)).1
            (if e₂ = e₁ then (some e₁.1.1, none) else (some e₂.1.1, some e₂.1.2)).2) (some none) none).adj a b ↔
          (addEdge (edgeBisubdivide (addEdge (edgeBisubdivide (flipBipGraph H) e₁.1.1 e₁.1.2) (some cur) none)
            (some e₂.1.1) (some e₂.1.2)) (some none) none).adj a b
        simp [hne] }

theorem not_hasConformalBisubdivision_h1CaseI {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {G : BipGraph U W} (hbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hcb : HasConformalBisubdivision h1CaseI G) : False := by
  have hcbF := hasConformalBisubdivision_flip hcb
  have hbrF := isBrace_flip hbr
  have h3F : 3 ≤ Fintype.card W := by
    rcases hcbF with ⟨_, _, _, _, _, _, K, hb, ⟨cs⟩⟩
    have h1 := card_le_of_isBisubdivision hb
    have h2 := Fintype.card_le_of_injective cs.ιU cs.ιU.injective
    have : Fintype.card (Fin 8) = 8 := Fintype.card_fin 8
    omega
  rcases rst_4_10_deg3 hbrF h3F hcbF (7 : Fin 8) 0 7
    (by decide) 1 3 0 1 (by decide) (by decide) (by decide) with
    ⟨v, hv0, hv7, hm1⟩ | ⟨e₁, v, he1u, he1w, hv0, hv7, hm2⟩ | ⟨e₁, e₂, he1u, he2u, hpair, hm3⟩
  · -- Kind 1: v ∈ {1..6}
    have hmG : HasMatchingMinor (addEdge h1CaseI v 7) G :=
      hasMatchingMinor_of_flip (HasMatchingMinor.trans (HasMatchingMinor.iso (addEdge_flip_iso h1CaseI v 7)) hm1)
    have hv_lt : v.val < 7 ∧ v.val ≠ 0 := by fin_cases v <;> simp_all
    let x : Fin 7 := ⟨v.val, hv_lt.1⟩
    have hx : x ≠ 0 := fun h ↦ hv_lt.2 (congrArg Fin.val h)
    have hv_eq : (⟨x.val, by omega⟩ : Fin 8) = v := Fin.ext rfl
    rw [← hv_eq] at hmG
    exact false_of_heawood_flexible hpf 0 x 0 3 hx (by decide) (by decide) (by decide)
      (HasMatchingMinor.trans (h1CaseI_k1_w0 x hx) hmG)
      (HasMatchingMinor.trans (h1CaseI_k1_w3 x hx) hmG)
  · -- Kind 2: 4 choices of e₁, v ∈ {1..6}
    have hmG := hasMatchingMinor_flipStep1Add_of_xAug 7 e₁ v hm2
    have hv_lt : v.val < 7 ∧ v.val ≠ 0 := by fin_cases v <;> simp_all
    let x : Fin 7 := ⟨v.val, hv_lt.1⟩
    have hx : x ≠ 0 := fun h ↦ hv_lt.2 (congrArg Fin.val h)
    have hv_eq : (⟨x.val, by omega⟩ : Fin 8) = v := Fin.ext rfl
    rw [← hv_eq] at hmG
    have he1_cases : (e₁.1.2 = 0 ∧ e₁.1.1 = 1) ∨ (e₁.1.2 = 0 ∧ e₁.1.1 = 3) ∨
        (e₁.1.2 = 7 ∧ e₁.1.1 = 0) ∨ (e₁.1.2 = 7 ∧ e₁.1.1 = 1) := by
      have hall : ∀ (a b : Fin 8), a ≠ 7 → (b = 0 ∨ b = 7) → (flipBipGraph h1CaseI).adj a b →
          (b = 0 ∧ a = 1) ∨ (b = 0 ∧ a = 3) ∨ (b = 7 ∧ a = 0) ∨ (b = 7 ∧ a = 1) := by decide
      exact hall e₁.1.1 e₁.1.2 he1u he1w e₁.2
    rcases he1_cases with ⟨h2, h1⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> rw [h1, h2] at hmG
    · exact false_of_heawood_flexible hpf 0 x 1 3 hx (by decide) (by decide) (by decide)
        (HasMatchingMinor.trans (h1CaseI_k2_0_1_w1 x hx) hmG)
        (HasMatchingMinor.trans (h1CaseI_k2_0_1_w3 x hx) hmG)
    · exact false_of_heawood_flexible hpf 0 x 1 3 hx (by decide) (by decide) (by decide)
        (HasMatchingMinor.trans (h1CaseI_k2_0_3_w1 x hx) hmG)
        (HasMatchingMinor.trans (h1CaseI_k2_0_3_w3 x hx) hmG)
    · exact false_of_heawood_flexible hpf 0 x 0 1 hx (by decide) (by decide) (by decide)
        (HasMatchingMinor.trans (h1CaseI_k2_7_0_w0 x hx) hmG)
        (HasMatchingMinor.trans (h1CaseI_k2_7_0_w1 x hx) hmG)
    · exact false_of_heawood_flexible hpf 0 x 0 1 hx (by decide) (by decide) (by decide)
        (HasMatchingMinor.trans (h1CaseI_k2_7_1_w0 x hx) hmG)
        (HasMatchingMinor.trans (h1CaseI_k2_7_1_w1 x hx) hmG)
  · -- Kind 3: 8 ordered pairs -> crossExtHeawood
    have hne : e₂ ≠ e₁ := by
      intro h; subst h; rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at h2 <;> exact absurd h2 (by decide)
    have hmG := hasMatchingMinor_flipStep2_of_partial 7 e₁ e₂ hne hm3
    have hall0 : ∀ (a : Fin 8), a ≠ 7 → (flipBipGraph h1CaseI).adj a 0 → a = 1 ∨ a = 3 := by decide
    have hall7 : ∀ (a : Fin 8), a ≠ 7 → (flipBipGraph h1CaseI).adj a 7 → a = 0 ∨ a = 1 := by decide
    rcases hpair with ⟨h1w, h2w⟩ | ⟨h1w, h2w⟩
    · rcases hall0 e₁.1.1 he1u (h1w ▸ e₁.2) with h1u | h1u <;>
      rcases hall7 e₂.1.1 he2u (h2w ▸ e₂.2) with h2u | h2u <;>
      rw [h1w, h1u, h2w, h2u] at hmG
      · exact not_hasMatchingMinor_crossExt hbr hpf (HasMatchingMinor.trans h1CaseI_k3_0_1_7_0 hmG)
      · exact not_hasMatchingMinor_crossExt hbr hpf (HasMatchingMinor.trans h1CaseI_k3_0_1_7_1 hmG)
      · exact not_hasMatchingMinor_crossExt hbr hpf (HasMatchingMinor.trans h1CaseI_k3_0_3_7_0 hmG)
      · exact not_hasMatchingMinor_crossExt hbr hpf (HasMatchingMinor.trans h1CaseI_k3_0_3_7_1 hmG)
    · rcases hall7 e₁.1.1 he1u (h1w ▸ e₁.2) with h1u | h1u <;>
      rcases hall0 e₂.1.1 he2u (h2w ▸ e₂.2) with h2u | h2u <;>
      rw [h1w, h1u, h2w, h2u] at hmG
      · exact not_hasMatchingMinor_crossExt hbr hpf (HasMatchingMinor.trans h1CaseI_k3_7_0_0_1 hmG)
      · exact not_hasMatchingMinor_crossExt hbr hpf (HasMatchingMinor.trans h1CaseI_k3_7_0_0_3 hmG)
      · exact not_hasMatchingMinor_crossExt hbr hpf (HasMatchingMinor.trans h1CaseI_k3_7_1_0_1 hmG)
      · exact not_hasMatchingMinor_crossExt hbr hpf (HasMatchingMinor.trans h1CaseI_k3_7_1_0_3 hmG)

theorem not_hasConformalBisubdivision_h1CaseIIa {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {G : BipGraph U W} (hbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hcb : HasConformalBisubdivision h1CaseIIa G) : False := by
  have hcbF := hasConformalBisubdivision_flip hcb
  have hbrF := isBrace_flip hbr
  have h3F : 3 ≤ Fintype.card W := by
    rcases hcbF with ⟨_, _, _, _, _, _, K, hb, ⟨cs⟩⟩
    have h1 := card_le_of_isBisubdivision hb
    have h2 := Fintype.card_le_of_injective cs.ιU cs.ιU.injective
    have : Fintype.card (Fin 9) = 9 := Fintype.card_fin 9
    omega
  rcases rst_4_10_deg3 hbrF h3F hcbF (7 : Fin 9) 0 7
    (by decide) 3 8 0 8 (by decide) (by decide) (by decide) with
    ⟨v, hv0, hv7, hm1⟩ | ⟨e₁, v, he1u, he1w, hv0, hv7, hm2⟩ | ⟨e₁, e₂, he1u, he2u, hpair, hm3⟩
  · -- Kind 1: v = 8 (crossExt) or v ∈ {1..6}
    have hmG : HasMatchingMinor (addEdge h1CaseIIa v 7) G :=
      hasMatchingMinor_of_flip (HasMatchingMinor.trans (HasMatchingMinor.iso (addEdge_flip_iso h1CaseIIa v 7)) hm1)
    by_cases hv8 : v = 8
    · subst hv8; exact not_hasMatchingMinor_crossExt hbr hpf (HasMatchingMinor.trans h1CaseIIa_k1_a1 hmG)
    · have hv_lt : v.val < 7 ∧ v.val ≠ 0 := by fin_cases v <;> simp_all
      let x : Fin 7 := ⟨v.val, hv_lt.1⟩
      have hx : x ≠ 0 := fun h ↦ hv_lt.2 (congrArg Fin.val h)
      have hv_eq : (⟨x.val, by omega⟩ : Fin 9) = v := Fin.ext rfl
      rw [← hv_eq] at hmG
      exact false_of_heawood_flexible hpf 0 x 0 3 hx (by decide) (by decide) (by decide)
        (HasMatchingMinor.trans (h1CaseIIa_k1_w0 x hx) hmG)
        (HasMatchingMinor.trans (h1CaseIIa_k1_w3 x hx) hmG)
  · -- Kind 2: 4 choices of e₁, v = 8 (hexExt) or v ∈ {1..6}
    have hmG := hasMatchingMinor_flipStep1Add_of_xAug 7 e₁ v hm2
    have he1_cases : (e₁.1.2 = 0 ∧ e₁.1.1 = 3) ∨ (e₁.1.2 = 0 ∧ e₁.1.1 = 8) ∨
        (e₁.1.2 = 7 ∧ e₁.1.1 = 0) ∨ (e₁.1.2 = 7 ∧ e₁.1.1 = 8) := by
      have hall : ∀ (a b : Fin 9), a ≠ 7 → (b = 0 ∨ b = 7) → (flipBipGraph h1CaseIIa).adj a b →
          (b = 0 ∧ a = 3) ∨ (b = 0 ∧ a = 8) ∨ (b = 7 ∧ a = 0) ∨ (b = 7 ∧ a = 8) := by decide
      exact hall e₁.1.1 e₁.1.2 he1u he1w e₁.2
    by_cases hv8 : v = 8
    · subst hv8
      rcases he1_cases with ⟨h2, h1⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> rw [h1, h2] at hmG
      · exact not_hasMatchingMinor_hexExt hbr hpf (HasMatchingMinor.trans h1CaseIIa_k2_0_3_a1 hmG)
      · exact not_hasMatchingMinor_hexExt hbr hpf (HasMatchingMinor.trans h1CaseIIa_k2_0_8_a1 hmG)
      · exact not_hasMatchingMinor_hexExt hbr hpf (HasMatchingMinor.trans h1CaseIIa_k2_7_0_a1 hmG)
      · exact not_hasMatchingMinor_hexExt hbr hpf (HasMatchingMinor.trans h1CaseIIa_k2_7_8_a1 hmG)
    · have hv_lt : v.val < 7 ∧ v.val ≠ 0 := by fin_cases v <;> simp_all
      let x : Fin 7 := ⟨v.val, hv_lt.1⟩
      have hx : x ≠ 0 := fun h ↦ hv_lt.2 (congrArg Fin.val h)
      have hv_eq : (⟨x.val, by omega⟩ : Fin 9) = v := Fin.ext rfl
      rw [← hv_eq] at hmG
      rcases he1_cases with ⟨h2, h1⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> rw [h1, h2] at hmG
      · exact false_of_heawood_flexible hpf 0 x 1 3 hx (by decide) (by decide) (by decide)
          (HasMatchingMinor.trans (h1CaseIIa_k2_0_3_w1 x hx) hmG)
          (HasMatchingMinor.trans (h1CaseIIa_k2_0_3_w3 x hx) hmG)
      · exact false_of_heawood_flexible hpf 0 x 1 3 hx (by decide) (by decide) (by decide)
          (HasMatchingMinor.trans (h1CaseIIa_k2_0_8_w1 x hx) hmG)
          (HasMatchingMinor.trans (h1CaseIIa_k2_0_8_w3 x hx) hmG)
      · exact false_of_heawood_flexible hpf 0 x 0 1 hx (by decide) (by decide) (by decide)
          (HasMatchingMinor.trans (h1CaseIIa_k2_7_0_w0 x hx) hmG)
          (HasMatchingMinor.trans (h1CaseIIa_k2_7_0_w1 x hx) hmG)
      · exact false_of_heawood_flexible hpf 0 x 0 1 hx (by decide) (by decide) (by decide)
          (HasMatchingMinor.trans (h1CaseIIa_k2_7_8_w0 x hx) hmG)
          (HasMatchingMinor.trans (h1CaseIIa_k2_7_8_w1 x hx) hmG)
  · -- Kind 3: 8 ordered pairs -> crossExtHeawood
    have hne : e₂ ≠ e₁ := by
      intro h; subst h; rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at h2 <;> exact absurd h2 (by decide)
    have hmG := hasMatchingMinor_flipStep2_of_partial 7 e₁ e₂ hne hm3
    have hall0 : ∀ (a : Fin 9), a ≠ 7 → (flipBipGraph h1CaseIIa).adj a 0 → a = 3 ∨ a = 8 := by decide
    have hall7 : ∀ (a : Fin 9), a ≠ 7 → (flipBipGraph h1CaseIIa).adj a 7 → a = 0 ∨ a = 8 := by decide
    rcases hpair with ⟨h1w, h2w⟩ | ⟨h1w, h2w⟩
    · rcases hall0 e₁.1.1 he1u (h1w ▸ e₁.2) with h1u | h1u <;>
      rcases hall7 e₂.1.1 he2u (h2w ▸ e₂.2) with h2u | h2u <;>
      rw [h1w, h1u, h2w, h2u] at hmG
      · exact not_hasMatchingMinor_crossExt hbr hpf (HasMatchingMinor.trans h1CaseIIa_k3_0_3_7_0 hmG)
      · exact not_hasMatchingMinor_crossExt hbr hpf (HasMatchingMinor.trans h1CaseIIa_k3_0_3_7_8 hmG)
      · exact not_hasMatchingMinor_crossExt hbr hpf (HasMatchingMinor.trans h1CaseIIa_k3_0_8_7_0 hmG)
      · exact not_hasMatchingMinor_crossExt hbr hpf (HasMatchingMinor.trans h1CaseIIa_k3_0_8_7_8 hmG)
    · rcases hall7 e₁.1.1 he1u (h1w ▸ e₁.2) with h1u | h1u <;>
      rcases hall0 e₂.1.1 he2u (h2w ▸ e₂.2) with h2u | h2u <;>
      rw [h1w, h1u, h2w, h2u] at hmG
      · exact not_hasMatchingMinor_crossExt hbr hpf (HasMatchingMinor.trans h1CaseIIa_k3_7_0_0_3 hmG)
      · exact not_hasMatchingMinor_crossExt hbr hpf (HasMatchingMinor.trans h1CaseIIa_k3_7_0_0_8 hmG)
      · exact not_hasMatchingMinor_crossExt hbr hpf (HasMatchingMinor.trans h1CaseIIa_k3_7_8_0_3 hmG)
      · exact not_hasMatchingMinor_crossExt hbr hpf (HasMatchingMinor.trans h1CaseIIa_k3_7_8_0_8 hmG)

theorem not_hasConformalBisubdivision_h1CaseIIb {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {G : BipGraph U W} (hbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hcb : HasConformalBisubdivision h1CaseIIb G) : False := by
  have hcbF := hasConformalBisubdivision_flip hcb
  have hbrF := isBrace_flip hbr
  have h3F : 3 ≤ Fintype.card W := by
    rcases hcbF with ⟨_, _, _, _, _, _, K, hb, ⟨cs⟩⟩
    have h1 := card_le_of_isBisubdivision hb
    have h2 := Fintype.card_le_of_injective cs.ιU cs.ιU.injective
    have : Fintype.card (Fin 9) = 9 := Fintype.card_fin 9
    omega
  rcases rst_4_10_deg3 hbrF h3F hcbF (7 : Fin 9) 0 7
    (by decide) 1 3 0 8 (by decide) (by decide) (by decide) with
    ⟨v, hv0, hv7, hm1⟩ | ⟨e₁, v, he1u, he1w, hv0, hv7, hm2⟩ | ⟨e₁, e₂, he1u, he2u, hpair, hm3⟩
  · -- Kind 1: v = 8 (Heawood+(1,0)) or v ∈ {1..6}
    have hmG : HasMatchingMinor (addEdge h1CaseIIb v 7) G :=
      hasMatchingMinor_of_flip (HasMatchingMinor.trans (HasMatchingMinor.iso (addEdge_flip_iso h1CaseIIb v 7)) hm1)
    by_cases hv8 : v = 8
    · subst hv8
      exact not_hasMatchingMinor_addEdge_heawood hpf 1 0 (by decide) (HasMatchingMinor.trans h1CaseIIb_k1_a1 hmG)
    · have hv_lt : v.val < 7 ∧ v.val ≠ 0 := by fin_cases v <;> simp_all
      let x : Fin 7 := ⟨v.val, hv_lt.1⟩
      have hx : x ≠ 0 := fun h ↦ hv_lt.2 (congrArg Fin.val h)
      have hv_eq : (⟨x.val, by omega⟩ : Fin 9) = v := Fin.ext rfl
      rw [← hv_eq] at hmG
      exact false_of_heawood_flexible hpf 0 x 0 3 hx (by decide) (by decide) (by decide)
        (HasMatchingMinor.trans (h1CaseIIb_k1_w0 x hx) hmG)
        (HasMatchingMinor.trans (h1CaseIIb_k1_w3 x hx) hmG)
  · -- Kind 2: 4 choices of e₁, v = 8 (Heawood+(1,0)) or v ∈ {1..6}
    have hmG := hasMatchingMinor_flipStep1Add_of_xAug 7 e₁ v hm2
    have he1_cases : (e₁.1.2 = 0 ∧ e₁.1.1 = 1) ∨ (e₁.1.2 = 0 ∧ e₁.1.1 = 3) ∨
        (e₁.1.2 = 7 ∧ e₁.1.1 = 0) ∨ (e₁.1.2 = 7 ∧ e₁.1.1 = 8) := by
      have hall : ∀ (a b : Fin 9), a ≠ 7 → (b = 0 ∨ b = 7) → (flipBipGraph h1CaseIIb).adj a b →
          (b = 0 ∧ a = 1) ∨ (b = 0 ∧ a = 3) ∨ (b = 7 ∧ a = 0) ∨ (b = 7 ∧ a = 8) := by decide
      exact hall e₁.1.1 e₁.1.2 he1u he1w e₁.2
    by_cases hv8 : v = 8
    · subst hv8
      rcases he1_cases with ⟨h2, h1⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> rw [h1, h2] at hmG
      · exact not_hasMatchingMinor_addEdge_heawood hpf 1 0 (by decide) (HasMatchingMinor.trans h1CaseIIb_k2_0_1_a1 hmG)
      · exact not_hasMatchingMinor_addEdge_heawood hpf 1 0 (by decide) (HasMatchingMinor.trans h1CaseIIb_k2_0_3_a1 hmG)
      · exact not_hasMatchingMinor_addEdge_heawood hpf 1 0 (by decide) (HasMatchingMinor.trans h1CaseIIb_k2_7_0_a1 hmG)
      · exact not_hasMatchingMinor_addEdge_heawood hpf 1 0 (by decide) (HasMatchingMinor.trans h1CaseIIb_k2_7_8_a1 hmG)
    · have hv_lt : v.val < 7 ∧ v.val ≠ 0 := by fin_cases v <;> simp_all
      let x : Fin 7 := ⟨v.val, hv_lt.1⟩
      have hx : x ≠ 0 := fun h ↦ hv_lt.2 (congrArg Fin.val h)
      have hv_eq : (⟨x.val, by omega⟩ : Fin 9) = v := Fin.ext rfl
      rw [← hv_eq] at hmG
      rcases he1_cases with ⟨h2, h1⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ <;> rw [h1, h2] at hmG
      · exact false_of_heawood_flexible hpf 0 x 1 3 hx (by decide) (by decide) (by decide)
          (HasMatchingMinor.trans (h1CaseIIb_k2_0_1_w1 x hx) hmG)
          (HasMatchingMinor.trans (h1CaseIIb_k2_0_1_w3 x hx) hmG)
      · exact false_of_heawood_flexible hpf 0 x 1 3 hx (by decide) (by decide) (by decide)
          (HasMatchingMinor.trans (h1CaseIIb_k2_0_3_w1 x hx) hmG)
          (HasMatchingMinor.trans (h1CaseIIb_k2_0_3_w3 x hx) hmG)
      · exact false_of_heawood_flexible hpf 0 x 0 1 hx (by decide) (by decide) (by decide)
          (HasMatchingMinor.trans (h1CaseIIb_k2_7_0_w0 x hx) hmG)
          (HasMatchingMinor.trans (h1CaseIIb_k2_7_0_w1 x hx) hmG)
      · exact false_of_heawood_flexible hpf 0 x 0 1 hx (by decide) (by decide) (by decide)
          (HasMatchingMinor.trans (h1CaseIIb_k2_7_8_w0 x hx) hmG)
          (HasMatchingMinor.trans (h1CaseIIb_k2_7_8_w1 x hx) hmG)
  · -- Kind 3: 8 ordered pairs -> crossExtHeawood
    have hne : e₂ ≠ e₁ := by
      intro h; subst h; rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at h2 <;> exact absurd h2 (by decide)
    have hmG := hasMatchingMinor_flipStep2_of_partial 7 e₁ e₂ hne hm3
    have hall0 : ∀ (a : Fin 9), a ≠ 7 → (flipBipGraph h1CaseIIb).adj a 0 → a = 1 ∨ a = 3 := by decide
    have hall7 : ∀ (a : Fin 9), a ≠ 7 → (flipBipGraph h1CaseIIb).adj a 7 → a = 0 ∨ a = 8 := by decide
    rcases hpair with ⟨h1w, h2w⟩ | ⟨h1w, h2w⟩
    · rcases hall0 e₁.1.1 he1u (h1w ▸ e₁.2) with h1u | h1u <;>
      rcases hall7 e₂.1.1 he2u (h2w ▸ e₂.2) with h2u | h2u <;>
      rw [h1w, h1u, h2w, h2u] at hmG
      · exact not_hasMatchingMinor_crossExt hbr hpf (HasMatchingMinor.trans h1CaseIIb_k3_0_1_7_0 hmG)
      · exact not_hasMatchingMinor_crossExt hbr hpf (HasMatchingMinor.trans h1CaseIIb_k3_0_1_7_8 hmG)
      · exact not_hasMatchingMinor_crossExt hbr hpf (HasMatchingMinor.trans h1CaseIIb_k3_0_3_7_0 hmG)
      · exact not_hasMatchingMinor_crossExt hbr hpf (HasMatchingMinor.trans h1CaseIIb_k3_0_3_7_8 hmG)
    · rcases hall7 e₁.1.1 he1u (h1w ▸ e₁.2) with h1u | h1u <;>
      rcases hall0 e₂.1.1 he2u (h2w ▸ e₂.2) with h2u | h2u <;>
      rw [h1w, h1u, h2w, h2u] at hmG
      · exact not_hasMatchingMinor_crossExt hbr hpf (HasMatchingMinor.trans h1CaseIIb_k3_7_0_0_1 hmG)
      · exact not_hasMatchingMinor_crossExt hbr hpf (HasMatchingMinor.trans h1CaseIIb_k3_7_0_0_3 hmG)
      · exact not_hasMatchingMinor_crossExt hbr hpf (HasMatchingMinor.trans h1CaseIIb_k3_7_8_0_1 hmG)
      · exact not_hasMatchingMinor_crossExt hbr hpf (HasMatchingMinor.trans h1CaseIIb_k3_7_8_0_3 hmG)

/-! ### Part 7F: RST (5.3) + (6.6) + (6.7) → HeawoodSplitterTheorem -/

/-- Transfer HasConformalBisubdivision across an isomorphism on the left. -/
private theorem hasConformalBisubdivision_of_iso {U₁ W₁ U₂ W₂ U₃ W₃ : Type}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    [Fintype U₃] [Fintype W₃] [DecidableEq U₃] [DecidableEq W₃]
    {H₁ : BipGraph U₁ W₁} {H₂ : BipGraph U₂ W₂} {G : BipGraph U₃ W₃}
    (e : BipGraph.Iso H₁ H₂) (hcb : HasConformalBisubdivision H₂ G) :
    HasConformalBisubdivision H₁ G := by
  rcases hcb with ⟨UK, WK, _, _, _, _, K, hb, hcs⟩
  exact ⟨UK, WK, inferInstance, inferInstance, inferInstance, inferInstance, K,
    IsBisubdivision.trans (IsBisubdivision.iso e) hb, hcs⟩

/-- No Pfaffian brace contains h1CaseI as a matching minor (RST 5.3 for Heawood). -/
theorem not_hasMatchingMinor_h1CaseI {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {G : BipGraph U W} (hbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hm : HasMatchingMinor h1CaseI G) : False := by
  have h4 : HasOneDegFourW h1CaseI 1 := by
    unfold HasOneDegFourW h1CaseI; decide
  rcases hasConformalBisubdivision_of_hasMatchingMinor_one_deg4W 1 h4 hm with
    hcb | ⟨u₁, u₂, hne, h1, h2, hcb_sp⟩
  · exact not_hasConformalBisubdivision_h1CaseI hbr hpf hcb
  · -- The 4 neighbors of w = 1 in h1CaseI are {0, 1, 5, 7}; every pair {u₁, u₂} gives a splitW
    -- isomorphic to either h1CaseIIa or h1CaseIIb!
    -- Helper: splitW h1CaseI 1 u₁ u₂ is isomorphic to h1CaseIIa or h1CaseIIb for all 6 pairs!
    have hcases : (u₁ = 0 ∧ u₂ = 7) ∨ (u₁ = 7 ∧ u₂ = 0) ∨ (u₁ = 1 ∧ u₂ = 5) ∨ (u₁ = 5 ∧ u₂ = 1) ∨
        (u₁ = 1 ∧ u₂ = 7) ∨ (u₁ = 7 ∧ u₂ = 1) ∨ (u₁ = 0 ∧ u₂ = 5) ∨ (u₁ = 5 ∧ u₂ = 0) ∨
        (u₁ = 5 ∧ u₂ = 7) ∨ (u₁ = 7 ∧ u₂ = 5) ∨ (u₁ = 0 ∧ u₂ = 1) ∨ (u₁ = 1 ∧ u₂ = 0) := by
      have hall : ∀ a b : Fin 8, a ≠ b → h1CaseI.adj a 1 → h1CaseI.adj b 1 →
          (a = 0 ∧ b = 7) ∨ (a = 7 ∧ b = 0) ∨ (a = 1 ∧ b = 5) ∨ (a = 5 ∧ b = 1) ∨
          (a = 1 ∧ b = 7) ∨ (a = 7 ∧ b = 1) ∨ (a = 0 ∧ b = 5) ∨ (a = 5 ∧ b = 0) ∨
          (a = 5 ∧ b = 7) ∨ (a = 7 ∧ b = 5) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
      exact hall u₁ u₂ hne h1 h2
    -- SplitW is symmetric in (u₁, u₂) and under swapping none ↔ some 1 on W!
    -- Helper: map Option (Fin 8) to Fin 9 (some i ↦ i, none ↦ 8)
    let optToFin9 : Fin 9 → Option (Fin 8) :=
      ![some 0, some 1, some 2, some 3, some 4, some 5, some 6, some 7, none]
    let optToFin9_swap18 : Fin 9 → Option (Fin 8) :=
      ![some 0, none, some 2, some 3, some 4, some 5, some 6, some 7, some 1]
    -- And with heawoodAutSwapU15 (u: 0,5,2,3,6,1,4; w: 0,1,5,3,6,2,4):
    let optU15 : Fin 9 → Option (Fin 8) :=
      ![some 0, some 5, some 2, some 3, some 6, some 1, some 4, some 7, none]
    let optW15 : Fin 9 → Option (Fin 8) :=
      ![some 0, some 1, some 5, some 3, some 6, some 2, some 4, some 7, none]
    let optW15_swap : Fin 9 → Option (Fin 8) :=
      ![some 0, none, some 5, some 3, some 6, some 2, some 4, some 7, some 1]
    rcases hcases with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact not_hasConformalBisubdivision_h1CaseIIa hbr hpf
        (hasConformalBisubdivision_of_iso (mkIsoOfBijective _ _ optToFin9 optToFin9 (by decide) (by decide) (fun a b ↦ by fin_cases a <;> fin_cases b <;> dsimp [splitW, optToFin9] <;> decide)) hcb_sp)
    · exact not_hasConformalBisubdivision_h1CaseIIa hbr hpf
        (hasConformalBisubdivision_of_iso (mkIsoOfBijective _ _ optToFin9 optToFin9 (by decide) (by decide) (fun a b ↦ by fin_cases a <;> fin_cases b <;> dsimp [splitW, optToFin9] <;> decide)) hcb_sp)
    · exact not_hasConformalBisubdivision_h1CaseIIa hbr hpf
        (hasConformalBisubdivision_of_iso (mkIsoOfBijective _ _ optToFin9 optToFin9_swap18 (by decide) (by decide) (fun a b ↦ by fin_cases a <;> fin_cases b <;> dsimp [splitW, optToFin9, optToFin9_swap18] <;> decide)) hcb_sp)
    · exact not_hasConformalBisubdivision_h1CaseIIa hbr hpf
        (hasConformalBisubdivision_of_iso (mkIsoOfBijective _ _ optToFin9 optToFin9_swap18 (by decide) (by decide) (fun a b ↦ by fin_cases a <;> fin_cases b <;> dsimp [splitW, optToFin9, optToFin9_swap18] <;> decide)) hcb_sp)
    · exact not_hasConformalBisubdivision_h1CaseIIb hbr hpf
        (hasConformalBisubdivision_of_iso (mkIsoOfBijective _ _ optToFin9 optToFin9 (by decide) (by decide) (fun a b ↦ by fin_cases a <;> fin_cases b <;> dsimp [splitW, optToFin9] <;> decide)) hcb_sp)
    · exact not_hasConformalBisubdivision_h1CaseIIb hbr hpf
        (hasConformalBisubdivision_of_iso (mkIsoOfBijective _ _ optToFin9 optToFin9 (by decide) (by decide) (fun a b ↦ by fin_cases a <;> fin_cases b <;> dsimp [splitW, optToFin9] <;> decide)) hcb_sp)
    · exact not_hasConformalBisubdivision_h1CaseIIb hbr hpf
        (hasConformalBisubdivision_of_iso (mkIsoOfBijective _ _ optToFin9 optToFin9_swap18 (by decide) (by decide) (fun a b ↦ by fin_cases a <;> fin_cases b <;> dsimp [splitW, optToFin9, optToFin9_swap18] <;> decide)) hcb_sp)
    · exact not_hasConformalBisubdivision_h1CaseIIb hbr hpf
        (hasConformalBisubdivision_of_iso (mkIsoOfBijective _ _ optToFin9 optToFin9_swap18 (by decide) (by decide) (fun a b ↦ by fin_cases a <;> fin_cases b <;> dsimp [splitW, optToFin9, optToFin9_swap18] <;> decide)) hcb_sp)
    · exact not_hasConformalBisubdivision_h1CaseIIb hbr hpf
        (hasConformalBisubdivision_of_iso (mkIsoOfBijective _ _ optU15 optW15 (by decide) (by decide) (fun a b ↦ by fin_cases a <;> fin_cases b <;> dsimp [splitW, optU15, optW15] <;> decide)) hcb_sp)
    · exact not_hasConformalBisubdivision_h1CaseIIb hbr hpf
        (hasConformalBisubdivision_of_iso (mkIsoOfBijective _ _ optU15 optW15 (by decide) (by decide) (fun a b ↦ by fin_cases a <;> fin_cases b <;> dsimp [splitW, optU15, optW15] <;> decide)) hcb_sp)
    · exact not_hasConformalBisubdivision_h1CaseIIb hbr hpf
        (hasConformalBisubdivision_of_iso (mkIsoOfBijective _ _ optU15 optW15_swap (by decide) (by decide) (fun a b ↦ by fin_cases a <;> fin_cases b <;> dsimp [splitW, optU15, optW15_swap] <;> decide)) hcb_sp)
    · exact not_hasConformalBisubdivision_h1CaseIIb hbr hpf
        (hasConformalBisubdivision_of_iso (mkIsoOfBijective _ _ optU15 optW15_swap (by decide) (by decide) (fun a b ↦ by fin_cases a <;> fin_cases b <;> dsimp [splitW, optU15, optW15_swap] <;> decide)) hcb_sp)

/-- Helper: Kind 1 on edgeBisubdivide Heawood (0, 0) + (none, some w) (w ≠ 0) contradicts Pfaffian brace! -/
private theorem not_hasMatchingMinor_bisub00_addW {U W : Type}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {G : BipGraph U W} (hbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (w : Fin 7) (hw : w ≠ 0)
    (hm : HasMatchingMinor (addEdge (edgeBisubdivide HeawoodGraph.toBipGraph 0 0) none (some w)) G) :
    False := by
  by_cases hadj : HeawoodGraph.adj 0 w
  · -- w ∈ {1, 3}: isomorphic to h1CaseI!
    have hw13 : w = 1 ∨ w = 3 := by fin_cases w <;> simp_all [HeawoodGraph]
    rcases hw13 with rfl | rfl
    · refine not_hasMatchingMinor_h1CaseI hbr hpf (HasMatchingMinor.trans (HasMatchingMinor.iso ?_) hm)
      refine mkIsoOfBijective _ _
        ![some 0, some 1, some 2, some 3, some 4, some 5, some 6, none]
        ![some 0, some 1, some 2, some 3, some 4, some 5, some 6, none]
        (by decide) (by decide) (by decide)
    · refine not_hasMatchingMinor_h1CaseI hbr hpf (HasMatchingMinor.trans (HasMatchingMinor.iso ?_) hm)
      refine mkIsoOfBijective _ _
        ![some 0, some 2, some 1, some 5, some 4, some 3, some 6, none]
        ![some 0, some 3, some 2, some 1, some 5, some 4, some 6, none]
        (by decide) (by decide) (by decide)
  · -- ¬ HeawoodGraph.adj 0 w: bicontractW none -> addEdge Heawood 0 w -> contradicts not_pfaffian_addEdge_heawood!
    have hdeg : HasDegTwoW (addEdge (edgeBisubdivide HeawoodGraph.toBipGraph 0 0) none (some w))
        none (some 0) none := by
      refine ⟨by simp, fun a ↦ ?_⟩
      cases a <;> simp [addEdge, edgeBisubdivide, or_comm]
    have hbic := HasMatchingMinor.bicontractW _ none (some 0) none hdeg
    refine not_hasMatchingMinor_addEdge_heawood hpf 0 w hadj
      (HasMatchingMinor.trans (HasMatchingMinor.iso ?_) (HasMatchingMinor.trans hbic hm))
    refine
      { eU :=
          { toFun := fun u ↦ ⟨some u, by simp⟩
            invFun := fun x ↦ match x with | ⟨some u, _⟩ => u | ⟨none, h⟩ => absurd rfl h
            left_inv := fun _ ↦ rfl
            right_inv := fun x ↦ by rcases x with ⟨_ | u, h⟩; exact absurd rfl h; rfl }
        eW :=
          { toFun := fun y ↦ ⟨some y, by simp⟩
            invFun := fun y ↦ match y with | ⟨some y, _⟩ => y | ⟨none, h⟩ => absurd rfl h
            left_inv := fun _ ↦ rfl
            right_inv := fun y ↦ by rcases y with ⟨_ | y, h⟩; exact absurd rfl h; rfl }
        map_adj := fun a b ↦ by
          dsimp only [bicontractW, addEdge, edgeBisubdivide]
          by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0 <;> by_cases hbw : b = w <;>
            simp_all [CubicBip.toBipGraph, HeawoodGraph] }

/-- **Main Theorem of Phase D4 (Robertson–Seymour–Thomas 1999, (6.7)):**
Every Pfaffian brace containing HeawoodGraph.toBipGraph as a matching minor is isomorphic to
HeawoodGraph.toBipGraph. -/
theorem heawoodSplitterTheorem : HeawoodSplitterTheorem := by
  intro U W _ _ _ _ G hbr hpf hm
  by_contra hni
  rcases exists_bisub_heawood_of_not_iso hbr hpf hm hni with ⟨u₀, w₀, hadj0, hcb0⟩
  -- Use edge-transitivity of HeawoodGraph to get HasConformalBisubdivision (edgeBisubdivide Heawood 0 0) G
  rcases heawood_edge_transitive u₀ w₀ hadj0 with ⟨e_aut, heU, heW⟩
  have hiso0 : BipGraph.Iso (edgeBisubdivide HeawoodGraph.toBipGraph 0 0)
      (edgeBisubdivide HeawoodGraph.toBipGraph u₀ w₀) := by
    have := edgeBisubdivide_iso_of_iso e_aut u₀ w₀
    rw [heU, heW] at this
    exact bipGraphIso_symm this
  have hcb : HasConformalBisubdivision (edgeBisubdivide HeawoodGraph.toBipGraph 0 0) G :=
    hasConformalBisubdivision_of_iso hiso0 hcb0
  have h3 : 3 ≤ Fintype.card U := by
    rcases hcb with ⟨_, _, _, _, _, _, K, hb, ⟨cs⟩⟩
    have h1 := card_le_of_isBisubdivision hb
    have h2 := Fintype.card_le_of_injective cs.ιU cs.ιU.injective
    have : Fintype.card (Option (Fin 7)) = 8 := by decide
    omega
  -- Apply rst_4_10_deg2_deg3 to H₁ = edgeBisubdivide Heawood 0 0 at a₀ = none!
  rcases rst_4_10_deg2_deg3 hbr h3 hcb (none : Option (Fin 7)) none (some 0) (by decide)
    (by decide) (some 0) (some 4) (some 6) (by decide) (by decide) (by decide) with
    ⟨v, hv_none, hv_0, hm1⟩ | ⟨e₁, v, he1u, he1w, hv_none, hv_0, hm2⟩
  · -- Kind 1: v = some w with w ≠ 0
    cases v with
    | none => exact absurd rfl hv_none
    | some w =>
      exact not_hasMatchingMinor_bisub00_addW hbr hpf w (fun h ↦ hv_0 (congrArg some h)) hm1
  · -- Kind 2: e₁ = (some u₁, some 0) with u₁ ∈ {4, 6}, v = some w with w ≠ 0!
    -- Delete edge (some none, none) and bicontractW (some none) -> addEdge (edgeBisubdivide Heawood u₁ 0) none (some w)!
    cases v with
    | none => exact absurd rfl hv_none
    | some w =>
      have hw : w ≠ 0 := fun h ↦ hv_0 (congrArg some h)
      have hu1_cases : e₁.1 = (some 4, some 0) ∨ e₁.1 = (some 6, some 0) := by
        have hall : ∀ a b : Option (Fin 7), a ≠ none → b = some 0 →
            (edgeBisubdivide HeawoodGraph.toBipGraph 0 0).adj a b →
            a = some 4 ∨ a = some 6 := by decide
        rcases hall e₁.1.1 e₁.1.2 he1u he1w e₁.2 with h | h
        · exact Or.inl (Prod.ext h he1w)
        · exact Or.inr (Prod.ext h he1w)
      -- Delete (some none, none) and bicontractW (some none) (neighbors some (some 0) and some none)
      let G0 := xAugGraph (edgeBisubdivide HeawoodGraph.toBipGraph 0 0) none [e₁] (some w)
      have hG0 : ∀ a b, G0.adj a b ↔
          (addEdge (addEdge (edgeBisubdivide (edgeBisubdivide HeawoodGraph.toBipGraph 0 0) e₁.1.1 e₁.1.2)
            (some none) none) none (some (some w))).adj a b := fun _ _ ↦ Iff.rfl
      let G1 := delEdge G0 (some none) none
      have h1 : HasMatchingMinor G1 G0 := hasMatchingMinor_delEdge G0 (some none) none
      have hdeg : HasDegTwoW G1 (some none) (some (some 0)) (some none) := by
        refine ⟨by simp, fun a ↦ ?_⟩
        rcases hu1_cases with he1 | he1 <;>
        · dsimp only [G1, delEdge]
          rw [hG0]
          dsimp only [addEdge, edgeBisubdivide]
          rw [he1]
          have hsi : ∀ x y : Option (Fin 7),
              (some x : IterOption [e₁].length (Option (Fin 7))) = some y ↔ x = y :=
            fun _ _ ↦ ⟨Option.some.inj, congrArg some⟩
          rcases a with _ | _ | a' <;> simp [hsi, or_comm]
      let G2 := bicontractW G1 (some none) (some (some 0)) (some none)
      have h2 : HasMatchingMinor G2 G1 := HasMatchingMinor.bicontractW G1 _ _ _ hdeg
      have hm_u1 : ∃ u₁ : Fin 7, HeawoodGraph.adj u₁ 0 ∧
          HasMatchingMinor (addEdge (edgeBisubdivide HeawoodGraph.toBipGraph u₁ 0) none (some w)) G := by
        rcases hu1_cases with he1 | he1
        · refine ⟨4, by decide, HasMatchingMinor.trans (HasMatchingMinor.iso ?_)
            (HasMatchingMinor.trans h2 (HasMatchingMinor.trans h1 hm2))⟩
          exact
            { eU :=
                { toFun := fun u ↦ match u with
                    | none => ⟨none, by simp⟩
                    | some a => ⟨some (some a), by simp⟩
                  invFun := fun x ↦ match x with
                    | ⟨none, _⟩ => none
                    | ⟨some (some a), _⟩ => some a
                    | ⟨some none, h⟩ => absurd rfl h
                  left_inv := fun u ↦ by cases u <;> rfl
                  right_inv := fun x ↦ by rcases x with ⟨_ | _ | a, h⟩; rfl; exact absurd rfl h; rfl }
              eW :=
                { toFun := fun y ↦ match y with
                    | none => ⟨none, by simp⟩
                    | some b => ⟨some (some b), by simp⟩
                  invFun := fun y ↦ match y with
                    | ⟨none, _⟩ => none
                    | ⟨some (some b), _⟩ => some b
                    | ⟨some none, h⟩ => absurd rfl h
                  left_inv := fun y ↦ by cases y <;> rfl
                  right_inv := fun y ↦ by rcases y with ⟨_ | _ | b, h⟩; rfl; exact absurd rfl h; rfl }
              map_adj := fun a b ↦ by
                dsimp only [G2, G1, bicontractW, delEdge]
                simp only [hG0]
                dsimp only [addEdge, edgeBisubdivide]
                rw [he1]
                have hsi : ∀ x y : Option (Fin 7),
                    (some x : IterOption [e₁].length (Option (Fin 7))) = some y ↔ x = y :=
                  fun _ _ ↦ ⟨Option.some.inj, congrArg some⟩
                rcases a with _ | a <;> rcases b with _ | b
                · simp [hsi]
                · simp [hsi, hw.symm]
                · simp [hsi]; revert a; decide
                · by_cases ha0 : a = 0 <;> by_cases ha4 : a = 4 <;> by_cases hb0 : b = 0 <;>
                    simp [hsi, ha0, ha4, hb0, CubicBip.toBipGraph, HeawoodGraph] }
        · refine ⟨6, by decide, HasMatchingMinor.trans (HasMatchingMinor.iso ?_)
            (HasMatchingMinor.trans h2 (HasMatchingMinor.trans h1 hm2))⟩
          exact
            { eU :=
                { toFun := fun u ↦ match u with
                    | none => ⟨none, by simp⟩
                    | some a => ⟨some (some a), by simp⟩
                  invFun := fun x ↦ match x with
                    | ⟨none, _⟩ => none
                    | ⟨some (some a), _⟩ => some a
                    | ⟨some none, h⟩ => absurd rfl h
                  left_inv := fun u ↦ by cases u <;> rfl
                  right_inv := fun x ↦ by rcases x with ⟨_ | _ | a, h⟩; rfl; exact absurd rfl h; rfl }
              eW :=
                { toFun := fun y ↦ match y with
                    | none => ⟨none, by simp⟩
                    | some b => ⟨some (some b), by simp⟩
                  invFun := fun y ↦ match y with
                    | ⟨none, _⟩ => none
                    | ⟨some (some b), _⟩ => some b
                    | ⟨some none, h⟩ => absurd rfl h
                  left_inv := fun y ↦ by cases y <;> rfl
                  right_inv := fun y ↦ by rcases y with ⟨_ | _ | b, h⟩; rfl; exact absurd rfl h; rfl }
              map_adj := fun a b ↦ by
                dsimp only [G2, G1, bicontractW, delEdge]
                simp only [hG0]
                dsimp only [addEdge, edgeBisubdivide]
                rw [he1]
                have hsi : ∀ x y : Option (Fin 7),
                    (some x : IterOption [e₁].length (Option (Fin 7))) = some y ↔ x = y :=
                  fun _ _ ↦ ⟨Option.some.inj, congrArg some⟩
                rcases a with _ | a <;> rcases b with _ | b
                · simp [hsi]
                · simp [hsi, hw.symm]
                · simp [hsi]; revert a; decide
                · by_cases ha0 : a = 0 <;> by_cases ha6 : a = 6 <;> by_cases hb0 : b = 0 <;>
                    simp [hsi, ha0, ha6, hb0, CubicBip.toBipGraph, HeawoodGraph] }
      rcases hm_u1 with ⟨u₁, hu1_adj, hm_u1⟩
      -- Map edge (u₁, 0) to (0, 0) via edge-transitivity!
      rcases heawood_edge_transitive u₁ 0 hu1_adj with ⟨e_u1, heu1U, heu1W⟩
      have hw' : e_u1.eW w ≠ 0 := fun h ↦ hw (e_u1.eW.injective (h.trans heu1W.symm))
      refine not_hasMatchingMinor_bisub00_addW hbr hpf (e_u1.eW w) hw'
        (HasMatchingMinor.trans (HasMatchingMinor.iso ?_) hm_u1)
      refine bipGraphIso_symm
        { eU := Equiv.optionCongr e_u1.eU
          eW := Equiv.optionCongr e_u1.eW
          map_adj := fun a b ↦ by
            have hU0 : ∀ x, e_u1.eU x = 0 ↔ x = u₁ := fun x ↦ by
              rw [← heu1U]; exact e_u1.eU.injective.eq_iff
            have hW0 : ∀ y, e_u1.eW y = 0 ↔ y = 0 := fun y ↦ by
              conv_lhs => rw [← heu1W]
              exact e_u1.eW.injective.eq_iff
            rcases a with _ | a <;> rcases b with _ | b <;>
              simp [addEdge, edgeBisubdivide, e_u1.map_adj, hU0, hW0] }

/-- Direct D5 corollary (unconditional): no Pfaffian brace with 8 ≤ |U| contains HeawoodGraph
as a matching minor. -/
theorem not_hasMatchingMinor_heawood_of_pfaffian_of_eight_le
    {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {G : BipGraph U W} (hbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (h8 : 8 ≤ Fintype.card U) :
    ¬ HasMatchingMinor HeawoodGraph.toBipGraph G :=
  not_hasMatchingMinor_heawood_of_pfaffian_of_eight_le_of_splitter
    heawoodSplitterTheorem G hbr hpf h8

end MathLean.Erdos151.D4
