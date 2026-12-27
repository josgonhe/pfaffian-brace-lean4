module

public import MathLean.Erdos151.C4b_BipartiteCuts

/-!
# Fase C, Bloque C4c: Heawood graph, minimal tight-cut brace extraction, and leaf reduction

Defines:
- HeawoodGraph : CubicBip (Fin 7) (Fin 7), the Fano incidence graph (w - u ∈ {0, 1, 3}).
- HeawoodUniqueCubicBrace : Prop (explicit Prop, NOT an axiom): the C4e uniqueness statement that
  every nonempty, strongly connected, Pfaffian cubic brace that is C₄-free after deleting at most
  one vertex is isomorphic to HeawoodGraph.

Proves:
- Complement symmetry of left/right tight 3-cuts.
- A minimal symmetric tight 3-cut contracts to a cubic brace (leftContraction_isCubicBrace_of_min).
- Under HeawoodUniqueCubicBrace, every nonempty C₄-free strongly connected Pfaffian cubic bipartite
  graph either has order 7 or admits a minimal tight 3-cut whose contraction is isomorphic to
  HeawoodGraph (in either Orientation 1 or Orientation 2).
- Consequently, HeawoodUniqueCubicBrace → PuncturedFanoLeafConjecture.
-/

@[expose] public section

namespace MathLean.Erdos151.C4

open Finset MathLean.Erdos151.C1 MathLean.Erdos151.C3

/-! ### The Heawood graph (Fano incidence graph) -/

/-- The Heawood graph H₁₄ on Fin 7 × Fin 7: u is adjacent to w iff w - u ∈ {0, 1, 3}. -/
def HeawoodGraph : CubicBip (Fin 7) (Fin 7) where
  adj u w := w - u = 0 ∨ w - u = 1 ∨ w - u = 3
  decAdj _ _ := inferInstance
  degU := by decide
  degW := by decide

lemma heawoodGraph_isC4Free : HeawoodGraph.IsC4Free := by
  unfold CubicBip.IsC4Free HeawoodGraph
  decide

/-- Isomorphism transfers C₄-freeness. -/
lemma isC4Free_of_iso {U₁ W₁ U₂ W₂ : Type*} [Fintype U₁] [Fintype W₁]
    [DecidableEq U₁] [DecidableEq W₁] [Fintype U₂] [Fintype W₂]
    [DecidableEq U₂] [DecidableEq W₂]
    {B₁ : CubicBip U₁ W₁} {B₂ : CubicBip U₂ W₂} (iso : CubicBip.Iso B₁ B₂)
    (h₂ : B₂.IsC4Free) : B₁.IsC4Free := by
  intro w₁ w₂ hne
  have hne2 : iso.eW w₁ ≠ iso.eW w₂ := fun h ↦ hne (iso.eW.injective h)
  have hle := h₂ (iso.eW w₁) (iso.eW w₂) hne2
  have hcard : (Finset.univ.filter (fun u ↦ B₁.adj u w₁ ∧ B₁.adj u w₂)).card ≤
      (Finset.univ.filter (fun u' ↦ B₂.adj u' (iso.eW w₁) ∧ B₂.adj u' (iso.eW w₂))).card := by
    refine Finset.card_le_card_of_injOn iso.eU ?_ ?_
    · intro u hu
      have hu' := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (iso.map_adj u w₁).mpr hu'.1, (iso.map_adj u w₂).mpr hu'.2⟩)
    · intro u₁ _ u₂ _ h; exact iso.eU.injective h
  exact hcard.trans hle

/-- **C4e boundary (explicit Prop, NEVER an axiom):**
Every nonempty cubic brace B that is C₄-free after deleting at most one vertex and admits a
perfect matching whose contracted digraph is strongly connected and Pfaffian is isomorphic to
HeawoodGraph. -/
def HeawoodUniqueCubicBrace : Prop :=
  ∀ {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (B : CubicBip U W),
    Nonempty U →
    IsCubicBrace B →
    B.IsC4FreeMinusOneVertex →
    (∃ M : U ≃ W, (∀ u, B.adj u (M u)) ∧
      DigraphStronglyConnected (B.digraph M) ∧
      HasPfaffianSigning (B.digraph M)) →
    Nonempty (CubicBip.Iso B HeawoodGraph)

/-! ### Complement symmetry of tight 3-cuts and brace extraction -/

section TightCutMin

variable {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

lemma isRightTightCut_compl_of_isLeftTightCut {B : CubicBip U W} {A : Finset U} {X : Finset W}
    (h : IsLeftTightCut B A X) :
    IsRightTightCut B (Finset.univ \ A) (Finset.univ \ X) := by
  rcases h with ⟨hcard, hXne, hAcne, hno⟩
  have hUW := B.card_eq
  refine ⟨?_, hAcne, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ X),
      Finset.card_sdiff_of_subset (Finset.subset_univ A),
      Finset.card_univ, Finset.card_univ]
    have hAle : A.card ≤ Fintype.card U := Finset.card_le_univ A
    have hXle : X.card ≤ Fintype.card W := Finset.card_le_univ X
    omega
  · rcases hXne with ⟨w, hw⟩
    refine ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ (Finset.mem_sdiff.mp h).2 hw⟩⟩
  · intro w hw u hu
    have hwX : w ∈ X := by
      by_contra hnot
      exact hw (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
    have huA : u ∉ A := (Finset.mem_sdiff.mp hu).2
    exact hno u huA w hwX

lemma isLeftTightCut_compl_of_isRightTightCut {B : CubicBip U W} {A : Finset U} {X : Finset W}
    (h : IsRightTightCut B A X) :
    IsLeftTightCut B (Finset.univ \ A) (Finset.univ \ X) :=
  isRightTightCut_compl_of_isLeftTightCut (B := B.dual) h

/-- A left tight 3-cut minimizing |A| + |X| over all symmetric (left and right) tight 3-cuts
contracts to a cubic brace. -/
theorem leftContraction_isCubicBrace_of_min {B : CubicBip U W} {A : Finset U} {X : Finset W}
    (hcut : IsLeftTightCut B A X)
    (hdeg1 : ∀ a ∈ A, (Finset.univ.filter (fun w ↦ w ∉ X ∧ B.adj a w)).card ≤ 1)
    (hminL : ∀ A' X', IsLeftTightCut B A' X' → A.card + X.card ≤ A'.card + X'.card)
    (hminR : ∀ A' X', IsRightTightCut B A' X' → A.card + X.card ≤ A'.card + X'.card) :
    IsCubicBrace (leftContraction B A X hcut hdeg1) := by
  classical
  let B₁ := leftContraction B A X hcut hdeg1
  have hno_left_avoid : ∀ (A₁ : Finset A) (X₁ : Finset (Option X)),
      none ∉ X₁ → ¬ IsLeftTightCut B₁ A₁ X₁ := by
    intro A₁ X₁ hnone h1
    let A' : Finset U := A₁.image Subtype.val
    let X' : Finset W := X.filter (fun w ↦ ∃ hw : w ∈ X, some ⟨w, hw⟩ ∈ X₁)
    have hA'card : A'.card = A₁.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hX'card : X'.card = X₁.card := by
      refine Finset.card_bij (fun w hw ↦ some ⟨w, (Finset.mem_filter.mp hw).1⟩) ?_ ?_ ?_
      · intro w hw
        rcases (Finset.mem_filter.mp hw).2 with ⟨_, hmem⟩
        exact hmem
      · intro w₁ _ w₂ _ heq
        exact congrArg Subtype.val (Option.some.inj heq)
      · intro o ho
        cases o with
        | none => exact absurd ho hnone
        | some x =>
          refine ⟨x.val, Finset.mem_filter.mpr ⟨x.property, x.property, ho⟩, rfl⟩
    have hX'sub : X' ⊆ X := Finset.filter_subset _ _
    have hA'sub : A' ⊆ A := by
      intro u hu; rcases Finset.mem_image.mp hu with ⟨a, _, rfl⟩; exact a.property
    have hA'lt : A'.card < A.card := by
      rcases h1.2.2.1 with ⟨a, ha⟩
      have hanot : (a : U) ∉ A' := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨a', ha', heq⟩
        exact (Finset.mem_sdiff.mp ha).2 (Subtype.ext heq ▸ ha')
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hA'sub, fun h ↦ hanot (h.symm ▸ a.property)⟩)
    have hcut' : IsLeftTightCut B A' X' := by
      refine ⟨by have := h1.1; omega, ?_, ?_, ?_⟩
      · exact Finset.card_pos.mp (by rw [hX'card]; exact Finset.card_pos.mpr h1.2.1)
      · rcases hcut.2.2.1 with ⟨u, hu⟩
        refine ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦
          (Finset.mem_sdiff.mp hu).2 (hA'sub h)⟩⟩
      · intro u huA' w hwX' hadj
        have hwX : w ∈ X := hX'sub hwX'
        by_cases huA : u ∈ A
        · have hunot : (⟨u, huA⟩ : A) ∉ A₁ := fun h ↦
            huA' (Finset.mem_image.mpr ⟨⟨u, huA⟩, h, rfl⟩)
          have hwin : (some ⟨w, hwX⟩ : Option X) ∈ X₁ := by
            rcases (Finset.mem_filter.mp hwX').2 with ⟨_, hmem⟩; exact hmem
          exact h1.2.2.2 ⟨u, huA⟩ hunot (some ⟨w, hwX⟩) hwin hadj
        · exact hcut.2.2.2 u huA w hwX hadj
    have hle := hminL A' X' hcut'
    have hX'le : X'.card ≤ X.card := Finset.card_le_card hX'sub
    omega
  have hno_right_avoid : ∀ (A₁ : Finset A) (X₁ : Finset (Option X)),
      none ∉ X₁ → ¬ IsRightTightCut B₁ A₁ X₁ := by
    intro A₁ X₁ hnone h1
    let A' : Finset U := A₁.image Subtype.val
    let X' : Finset W := X.filter (fun w ↦ ∃ hw : w ∈ X, some ⟨w, hw⟩ ∈ X₁)
    have hA'card : A'.card = A₁.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hX'card : X'.card = X₁.card := by
      refine Finset.card_bij (fun w hw ↦ some ⟨w, (Finset.mem_filter.mp hw).1⟩) ?_ ?_ ?_
      · intro w hw
        rcases (Finset.mem_filter.mp hw).2 with ⟨_, hmem⟩; exact hmem
      · intro w₁ _ w₂ _ heq
        exact congrArg Subtype.val (Option.some.inj heq)
      · intro o ho
        cases o with
        | none => exact absurd ho hnone
        | some x => refine ⟨x.val, Finset.mem_filter.mpr ⟨x.property, x.property, ho⟩, rfl⟩
    have hX'sub : X' ⊆ X := Finset.filter_subset _ _
    have hX'le : X'.card ≤ X.card := Finset.card_le_card hX'sub
    have hcut' : IsRightTightCut B A' X' := by
      refine ⟨by have := h1.1; omega, ?_, ?_, ?_⟩
      · exact Finset.card_pos.mp (by rw [hA'card]; exact Finset.card_pos.mpr h1.2.1)
      · have hUW := B.card_eq
        have hAlt : A.card < Fintype.card U := by
          rcases hcut.2.2.1 with ⟨u, hu⟩
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ A, fun h ↦ (Finset.mem_sdiff.mp hu).2 (h.symm ▸ Finset.mem_univ u)⟩)
        have hX'lt : X'.card < Fintype.card W := by have := hcut.1; omega
        exact Finset.card_pos.mp (by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ X'), Finset.card_univ]; omega)
      · intro w hwX' u huA' hadj
        rcases Finset.mem_image.mp huA' with ⟨a, haA₁, rfl⟩
        by_cases hwX : w ∈ X
        · have hwnot : (some ⟨w, hwX⟩ : Option X) ∉ X₁ := fun h ↦
            hwX' (Finset.mem_filter.mpr ⟨hwX, hwX, h⟩)
          exact h1.2.2.2 (some ⟨w, hwX⟩) hwnot a haA₁ hadj
        · exact h1.2.2.2 none hnone a haA₁ ⟨w, hwX, hadj⟩
    have hle := hminR A' X' hcut'
    have h1card := h1.1
    have hcutcard := hcut.1
    omega
  constructor
  · intro A₁ X₁ h1
    by_cases hnone : none ∈ X₁
    · have hcompl := isRightTightCut_compl_of_isLeftTightCut h1
      exact hno_right_avoid _ _ (fun h ↦ (Finset.mem_sdiff.mp h).2 hnone) hcompl
    · exact hno_left_avoid A₁ X₁ hnone h1
  · intro A₁ X₁ h1
    by_cases hnone : none ∈ X₁
    · have hcompl := isLeftTightCut_compl_of_isRightTightCut h1
      exact hno_left_avoid _ _ (fun h ↦ (Finset.mem_sdiff.mp h).2 hnone) hcompl
    · exact hno_right_avoid A₁ X₁ hnone h1

end TightCutMin

/-! ### Sum-tree / minimal-cut leaf extraction under HeawoodUniqueCubicBrace -/

/-- Under HeawoodUniqueCubicBrace, every nonempty C₄-free cubic bipartite graph B with a
strongly connected Pfaffian contracted digraph either has order 7 (is isomorphic to HeawoodGraph),
or has a left tight 3-cut of size (7, 6), or has a right tight 3-cut of size (6, 7) whose
contraction is isomorphic to HeawoodGraph. -/
theorem exists_heawood_or_tight_leaf {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (B : CubicBip U W)
    (hne : Nonempty U) (hc4 : B.IsC4Free)
    (M : U ≃ W) (hM : ∀ u, B.adj u (M u))
    (hsc : DigraphStronglyConnected (B.digraph M))
    (hpf : HasPfaffianSigning (B.digraph M))
    (huniq : HeawoodUniqueCubicBrace) :
    Fintype.card U = 7 ∨
    (∃ A X, IsLeftTightCut B A X ∧ A.card = 7 ∧ X.card = 6) ∨
    (∃ (A : Finset U) (X : Finset W) (hcut : IsRightTightCut B A X)
      (hdeg1 : ∀ x ∈ X, (Finset.univ.filter (fun u ↦ u ∉ A ∧ B.dual.adj x u)).card ≤ 1),
      A.card = 6 ∧ X.card = 7 ∧
      Nonempty (CubicBip.Iso (leftContraction B.dual X A hcut hdeg1) HeawoodGraph)) := by
  classical
  haveI : Nonempty W := ⟨M (Classical.arbitrary U)⟩
  by_cases hbrace : IsCubicBrace B
  · rcases huniq B hne hbrace (B.isC4FreeMinusOneVertex_of_isC4Free hc4) ⟨M, hM, hsc, hpf⟩ with
      ⟨iso⟩
    left
    simpa using Fintype.card_congr iso.eU
  · let hasCut (s : ℕ) : Prop :=
      ∃ (A : Finset U) (X : Finset W), A.card + X.card = s ∧
        (IsLeftTightCut B A X ∨ IsRightTightCut B A X)
    have hex : ∃ s, hasCut s := by
      unfold IsCubicBrace at hbrace
      push Not at hbrace
      by_cases hL : ∃ A X, IsLeftTightCut B A X
      · rcases hL with ⟨A, X, h⟩; exact ⟨A.card + X.card, A, X, rfl, Or.inl h⟩
      · push Not at hL
        rcases hbrace hL with ⟨A, X, h⟩
        exact ⟨A.card + X.card, A, X, rfl, Or.inr h⟩
    let s₀ := Nat.find hex
    rcases Nat.find_spec hex with ⟨A, X, hsum, hcutLR⟩
    have hminL : ∀ A' X', IsLeftTightCut B A' X' → A.card + X.card ≤ A'.card + X'.card := by
      intro A' X' h'
      rw [hsum]
      exact Nat.find_min' hex ⟨A', X', rfl, Or.inl h'⟩
    have hminR : ∀ A' X', IsRightTightCut B A' X' → A.card + X.card ≤ A'.card + X'.card := by
      intro A' X' h'
      rw [hsum]
      exact Nat.find_min' hex ⟨A', X', rfl, Or.inr h'⟩
    rcases hcutLR with hcutL | hcutR
    · have hdeg1 := leftTightCut_crossing_deg_le_one_of_min M hM hsc hcutL hminL
      let B₁ := leftContraction B A X hcutL hdeg1
      let M₁ := leftContractionMatching hcutL M hM
      have hneA : Nonempty A := by
        have hpos : 0 < A.card := by have := (leftTightCut_card_ge hcutL).1; omega
        rcases Finset.card_pos.mp hpos with ⟨a, ha⟩
        exact ⟨⟨a, ha⟩⟩
      have hbrace₁ : IsCubicBrace B₁ :=
        leftContraction_isCubicBrace_of_min hcutL hdeg1 hminL hminR
      have hc4₁ : B₁.IsC4FreeMinusOneVertex :=
        Or.inl (leftContraction_isC4FreeMinusOneW hcutL hdeg1 hc4)
      have hM₁ : ∀ a, B₁.adj a (M₁ a) := leftContractionMatching_adj hcutL hdeg1 M hM
      have hsc₁ : DigraphStronglyConnected (B₁.digraph M₁) :=
        leftContraction_stronglyConnected hcutL hdeg1 M hM hsc
      have hpf₁ : HasPfaffianSigning (B₁.digraph M₁) :=
        leftContraction_hasPfaffianSigning hcutL hdeg1 M hM hsc hpf
      rcases huniq B₁ hneA hbrace₁ hc4₁ ⟨M₁, hM₁, hsc₁, hpf₁⟩ with ⟨iso⟩
      have hA7 : A.card = 7 := by
        have := Fintype.card_congr iso.eU
        simpa using this
      have hX6 : X.card = 6 := by have := hcutL.1; omega
      exact Or.inr (Or.inl ⟨A, X, hcutL, hA7, hX6⟩)
    · have hM' : ∀ w, B.dual.adj w (M.symm w) := fun w ↦ by
        unfold CubicBip.dual; dsimp; simpa using hM (M.symm w)
      have hsc' : DigraphStronglyConnected (B.dual.digraph M.symm) :=
        dual_digraph_stronglyConnected B M hsc
      have hpf' : HasPfaffianSigning (B.dual.digraph M.symm) :=
        dual_digraph_hasPfaffianSigning B M hpf
      have hminL' : ∀ X' A', IsLeftTightCut B.dual X' A' → X.card + A.card ≤ X'.card + A'.card :=
        fun X' A' h' ↦ by have := hminR A' X' h'; omega
      have hminR' : ∀ X' A', IsRightTightCut B.dual X' A' → X.card + A.card ≤ X'.card + A'.card :=
        fun X' A' h' ↦ by have := hminL A' X' h'; omega
      have hdeg1 := leftTightCut_crossing_deg_le_one_of_min M.symm hM' hsc' hcutR hminL'
      let B₁ := leftContraction B.dual X A hcutR hdeg1
      let M₁ := leftContractionMatching hcutR M.symm hM'
      have hneX : Nonempty X := by
        have hpos : 0 < X.card := by have := (leftTightCut_card_ge hcutR).1; omega
        rcases Finset.card_pos.mp hpos with ⟨x, hx⟩
        exact ⟨⟨x, hx⟩⟩
      have hbrace₁ : IsCubicBrace B₁ :=
        leftContraction_isCubicBrace_of_min hcutR hdeg1 hminL' hminR'
      have hc4₁ : B₁.IsC4FreeMinusOneVertex :=
        Or.inl (leftContraction_isC4FreeMinusOneW hcutR hdeg1 (B.isC4Free_dual hc4))
      have hM₁ : ∀ x, B₁.adj x (M₁ x) := leftContractionMatching_adj hcutR hdeg1 M.symm hM'
      have hsc₁ : DigraphStronglyConnected (B₁.digraph M₁) :=
        leftContraction_stronglyConnected hcutR hdeg1 M.symm hM' hsc'
      have hpf₁ : HasPfaffianSigning (B₁.digraph M₁) :=
        leftContraction_hasPfaffianSigning hcutR hdeg1 M.symm hM' hsc' hpf'
      rcases huniq B₁ hneX hbrace₁ hc4₁ ⟨M₁, hM₁, hsc₁, hpf₁⟩ with ⟨iso⟩
      have hX7 : X.card = 7 := by
        have := Fintype.card_congr iso.eU
        simpa using this
      have hA6 : A.card = 6 := by have := hcutR.1; omega
      exact Or.inr (Or.inr ⟨A, X, hcutR, hdeg1, hA6, hX7, ⟨iso⟩⟩)

/-- **C4c main theorem:** HeawoodUniqueCubicBrace implies PuncturedFanoLeafConjecture. -/
theorem puncturedFanoLeafConjecture_of_heawood_unique_brace
    (huniq : HeawoodUniqueCubicBrace) : PuncturedFanoLeafConjecture := by
  classical
  intro β _ H hne _hmin h3 hreg hc4 h8 _hcard ⟨M, hM, hsc, hnoeven⟩
  let B := cubicBipOfHypergraph h3 hreg
  have hneU : Nonempty (hypergraphSupport H) := by
    rcases hne with ⟨e, he⟩
    have he3 := h3 e he
    rcases Finset.card_pos.mp (by omega : 0 < e.card) with ⟨v, hv⟩
    exact ⟨⟨v, mem_hypergraphSupport.mpr ⟨e, he, hv⟩⟩⟩
  have hc4B : B.IsC4Free := isC4Free_cubicBipOfHypergraph h3 hreg hc4
  have hpf : HasPfaffianSigning (B.digraph M) :=
    hasPfaffianSigning_of_no_even_dicycle hnoeven
  rcases exists_heawood_or_tight_leaf B hneU hc4B M hM hsc hpf huniq with
    h7 | ⟨A, X, hcut, hA7, hX6⟩ | ⟨A, X, hcut, hdeg1, hA6, hX7, ⟨iso⟩⟩
  · rw [Fintype.card_coe] at h7
    omega
  · left
    let H₀ : Finset (Finset β) := X.image Subtype.val
    have hH₀sub : H₀ ⊆ H := by
      intro e he; rcases Finset.mem_image.mp he with ⟨w, _, rfl⟩; exact w.property
    have hH₀card : H₀.card = 6 := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, hX6]
    have hsupp_sub : hypergraphSupport H₀ ⊆ A.image Subtype.val := by
      intro v hv
      rcases mem_hypergraphSupport.mp hv with ⟨e, he, hve⟩
      rcases Finset.mem_image.mp he with ⟨w, hwX, rfl⟩
      have hvU : v ∈ hypergraphSupport H := mem_hypergraphSupport.mpr ⟨w.val, w.property, hve⟩
      have hvA : (⟨v, hvU⟩ : hypergraphSupport H) ∈ A := by
        by_contra hnot
        exact hcut.2.2.2 ⟨v, hvU⟩ hnot w hwX hve
      exact Finset.mem_image.mpr ⟨⟨v, hvU⟩, hvA, rfl⟩
    have hsupp_le : (hypergraphSupport H₀).card ≤ 7 := by
      calc (hypergraphSupport H₀).card
          ≤ (A.image Subtype.val).card := Finset.card_le_card hsupp_sub
        _ = A.card := Finset.card_image_of_injective _ Subtype.val_injective
        _ = 7 := hA7
    exact ⟨H₀, hH₀sub, hsupp_le, by omega⟩
  · right
    let B₁ := leftContraction B.dual X A hcut hdeg1
    have hB₁_c4 : B₁.IsC4Free := isC4Free_of_iso iso heawoodGraph_isC4Free
    have hB₁_dual_c4 : B₁.dual.IsC4Free := B₁.isC4Free_dual hB₁_c4
    let Xext : Finset X := Finset.univ.filter (fun x : X ↦ B₁.adj x none)
    have hXext3 : Xext.card = 3 := B₁.degW none
    let X₀ : Finset X := Finset.univ \ Xext
    have hX₀4 : X₀.card = 4 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ Xext), Finset.card_univ, Fintype.card_coe,
        hX7, hXext3]
    let H₀ : Finset (Finset β) := X₀.image (fun x : X ↦ (x.val : Finset β))
    have hH₀sub : H₀ ⊆ H := by
      intro e he; rcases Finset.mem_image.mp he with ⟨x, _, rfl⟩; exact x.val.property
    have hH₀4 : H₀.card = 4 := by
      rw [Finset.card_image_of_injective _ (fun x₁ x₂ h ↦ Subtype.ext (Subtype.ext h)), hX₀4]
    have hsupp_sub : hypergraphSupport H₀ ⊆ A.image Subtype.val := by
      intro v hv
      rcases mem_hypergraphSupport.mp hv with ⟨e, he, hve⟩
      rcases Finset.mem_image.mp he with ⟨x, hxX₀, rfl⟩
      have hvU : v ∈ hypergraphSupport H := mem_hypergraphSupport.mpr ⟨x.val.val, x.val.property, hve⟩
      have hvA : (⟨v, hvU⟩ : hypergraphSupport H) ∈ A := by
        by_contra hnot
        have hnone : B₁.adj x none := ⟨⟨v, hvU⟩, hnot, hve⟩
        exact (Finset.mem_sdiff.mp hxX₀).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone⟩)
      exact Finset.mem_image.mpr ⟨⟨v, hvU⟩, hvA, rfl⟩
    have hsupp_le6 : (hypergraphSupport H₀).card ≤ 6 := by
      calc (hypergraphSupport H₀).card
          ≤ (A.image Subtype.val).card := Finset.card_le_card hsupp_sub
        _ = A.card := Finset.card_image_of_injective _ Subtype.val_injective
        _ = 6 := hA6
    have hA_in_supp : ∀ a : A, (a.val : β) ∈ hypergraphSupport H₀ := by
      intro a
      have hdegA : (Finset.univ.filter (fun x : X ↦ B₁.adj x (some a))).card = 3 := B₁.degW (some a)
      have hinter_le1 : (Finset.univ.filter (fun x : X ↦ B₁.adj x (some a) ∧ B₁.adj x none)).card ≤ 1 :=
        hB₁_c4 (some a) none (Option.some_ne_none _)
      have hex_x : ∃ x : X, B₁.adj x (some a) ∧ ¬ B₁.adj x none := by
        by_contra hall
        push Not at hall
        have hsub : Finset.univ.filter (fun x : X ↦ B₁.adj x (some a)) ⊆
            Finset.univ.filter (fun x : X ↦ B₁.adj x (some a) ∧ B₁.adj x none) := by
          intro x hx
          have h1 := (Finset.mem_filter.mp hx).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hall x h1⟩
        have := Finset.card_le_card hsub
        omega
      rcases hex_x with ⟨x, hxa, hxnot⟩
      have hxX₀ : x ∈ X₀ := Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, fun h ↦ hxnot (Finset.mem_filter.mp h).2⟩
      exact mem_hypergraphSupport.mpr
        ⟨x.val.val, Finset.mem_image.mpr ⟨x, hxX₀, rfl⟩, hxa⟩
    rcases Finset.card_pos.mp (by omega : 0 < Xext.card) with ⟨x₁, hx₁⟩
    have hx₁_none : B₁.adj x₁ none := (Finset.mem_filter.mp hx₁).2
    have hdeg_x₁ : (Finset.univ.filter (fun o : Option A ↦ B₁.adj x₁ o)).card = 3 := B₁.degU x₁
    have hsome_x₁ : (Finset.univ.filter (fun a : A ↦ B₁.adj x₁ (some a))).card = 2 := by
      rw [Finset.card_filter, Fintype.sum_option] at hdeg_x₁
      dsimp at hdeg_x₁
      simp only [hx₁_none, ↓reduceIte] at hdeg_x₁
      have hsum_eq : (Finset.univ.filter (fun a : A ↦ B₁.adj x₁ (some a))).card =
          ∑ i ∈ A.attach, if B₁.adj x₁ (some i) then 1 else 0 := Finset.card_filter _ _
      rw [hsum_eq]
      omega
    rcases Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter (fun a : A ↦ B₁.adj x₁ (some a))).card)
      with ⟨a₁, ha₁, a₂, ha₂, ha_ne⟩
    have ha₁_adj : B₁.adj x₁ (some a₁) := (Finset.mem_filter.mp ha₁).2
    have ha₂_adj : B₁.adj x₁ (some a₂) := (Finset.mem_filter.mp ha₂).2
    refine ⟨H₀, hH₀sub, hH₀4, hsupp_le6, x₁.val.val, x₁.val.property,
      a₁.val.val, hA_in_supp a₁, a₂.val.val, hA_in_supp a₂,
      fun h ↦ ha_ne (Subtype.ext (Subtype.ext h)), ha₁_adj, ha₂_adj, ?_⟩
    rintro s hs ⟨h1, h2⟩
    rcases Finset.mem_image.mp hs with ⟨x, hxX₀, rfl⟩
    have hx_ne : x ≠ x₁ := by
      intro h
      rw [h] at hxX₀
      exact (Finset.mem_sdiff.mp hxX₀).2 hx₁
    have hc4_x := hB₁_dual_c4 x x₁ hx_ne
    have h2sub : ({some a₁, some a₂} : Finset (Option A)) ⊆
        Finset.univ.filter (fun o : Option A ↦ B₁.dual.adj o x ∧ B₁.dual.adj o x₁) := by
      intro o ho
      simp only [Finset.mem_insert, Finset.mem_singleton] at ho
      rcases ho with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ha₁_adj⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, ha₂_adj⟩
    have hcard2 := Finset.card_le_card h2sub
    rw [Finset.card_pair (fun h ↦ ha_ne (Option.some.inj h))] at hcard2
    omega

end MathLean.Erdos151.C4
