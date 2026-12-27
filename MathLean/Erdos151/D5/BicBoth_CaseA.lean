module

public import MathLean.Erdos151.D5.Base
public import MathLean.Erdos151.D5.BicWCaseB_Part1
public import MathLean.Erdos151.D5.BicWCaseB_Case3
public import MathLean.Erdos151.D5.BicWCaseB_H32
public import MathLean.Erdos151.D5.BicWCaseB_Close

@[expose] public section
-- === Merged from hbicBoth.lean ===
/-!
# Phase D5: hbicBoth_strong (Double Bicontraction + Edge Addition)

Proves the final remaining branch `hbicBoth` of `StrongPfaffianRetractLiftingStep`
(McCuaig 2004, Cases 5–9 of Theorem 56).
-/

namespace MathLean.Erdos151.D5.BicBoth

open MathLean.Erdos151.C4
open MathLean.Erdos151.D1
open MathLean.Erdos151.D2
open MathLean.Erdos151.D3
open MathLean.Erdos151.D4
open MathLean.Erdos151.D5
open MathLean.Erdos151.D5.SphereMap
open MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.CaseB2
open MathLean.Erdos151.D5.BicW

section Setup

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- Abbreviation for the double-bicontracted graph H = bicontractU (bicontractW (G - u₀w₀) w₀ u₁ u₂) u₀ w₁ w₂. -/
abbrev bicBothGraph (G : BipGraph U W) (u₀ u₁ u₂ : U) (w₀ : W) (hu₀ : u₀ ≠ u₂)
    (w₁ w₂ : {w : W // w ≠ w₀}) :
    BipGraph {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} {w : {w : W // w ≠ w₀} // w ≠ w₂} :=
  bicontractU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂

lemma u0_ne_u1_of_degW {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂) : u₀ ≠ u₁ :=
  (u0_ne_u1_u2_of_hasDegTwoW hdegW).1

lemma u0_ne_u2_of_degW {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂) : u₀ ≠ u₂ :=
  (u0_ne_u1_u2_of_hasDegTwoW hdegW).2

lemma bicBoth_u0_adj_iff {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂}
    {w₁ w₂ : {w : W // w ≠ w₀}}
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (w : W) :
    G.adj u₀ w ↔ w = w₀ ∨ w = w₁.1 ∨ w = w₂.1 := by
  have hu01 : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
  by_cases hw0 : w = w₀
  · subst hw0; simp [hadj]
  · have h1 := hdegU.2 ⟨w, hw0⟩
    simp only [bicontractW, deleteEdge, hu01, ↓reduceIte, Subtype.ext_iff, true_and] at h1
    constructor
    · intro h
      rcases h1.mp ⟨h, hw0⟩ with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact hadj
      · exact (h1.mpr (Or.inl rfl)).1
      · exact (h1.mpr (Or.inr rfl)).1

lemma bicBoth_w0_adj_iff {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (u : U) :
    G.adj u w₀ ↔ u = u₀ ∨ u = u₁ ∨ u = u₂ := by
  by_cases hu0 : u = u₀
  · subst hu0; simp [hadj]
  · have h1 := hdegW.2 u
    simp only [deleteEdge] at h1
    constructor
    · intro h
      rcases h1.mp ⟨h, fun hc ↦ hu0 hc.1⟩ with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact hadj
      · exact (h1.mpr (Or.inl rfl)).1
      · exact (h1.mpr (Or.inr rfl)).1

lemma bicBoth_adj_iff {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂}
    {w₁ w₂ : {w : W // w ≠ w₀}}
    (_hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (a : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
    (b : {w : {w : W // w ≠ w₀} // w ≠ w₂}) :
    (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj a b ↔
      if b.1 = w₁ then
        (if a.1.1 = u₁ then (G.adj u₁ w₁.1 ∨ G.adj u₂ w₁.1) ∨ (G.adj u₁ w₂.1 ∨ G.adj u₂ w₂.1)
         else G.adj a.1.1 w₁.1 ∨ G.adj a.1.1 w₂.1)
      else
        (if a.1.1 = u₁ then G.adj u₁ b.1.1 ∨ G.adj u₂ b.1.1
         else G.adj a.1.1 b.1.1) := by
  have h1 : ∀ u : U, ∀ w : {w : W // w ≠ w₀}, (deleteEdge G u₀ w₀).adj u w.1 ↔ G.adj u w.1 :=
    fun u w ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hc ↦ w.2 hc.2⟩⟩
  change (bicontractW (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).dual ⟨u₀, hu₀⟩ w₁ w₂).adj b a ↔ _
  simp only [bicontractW, BipGraph.dual, h1]
  by_cases hb : b.1 = w₁ <;> by_cases ha : a.1.1 = u₁ <;> simp [hb, ha]

lemma hasMatchingMinor_bicBoth {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂}
    {w₁ w₂ : {w : W // w ≠ w₀}}
    (hGbr : G.IsBrace) (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂) :
    HasMatchingMinor (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) G :=
  hasMatchingMinor_of_retractAt
    (BraceRetractStepAt.delBicontractBoth hadj hGbr.1 hdegW hu₀ w₁ w₂ hdegU)

lemma card_U_ge_four_of_trisector {U' W' : Type} [Fintype U'] [Fintype W']
    [DecidableEq U'] [DecidableEq W'] {H : BipGraph U' W'}
    (hHbr : H.IsBrace) (T : Trisector H) :
    4 ≤ Fintype.card U' := by
  have h1 : 1 ≤ T.U₁.card + T.W₁.card := by
    rcases T.hne1 with h | h <;> [have := Finset.card_pos.mpr h; have := Finset.card_pos.mpr h] <;> omega
  have h2 : 1 ≤ T.U₂.card + T.W₂.card := by
    rcases T.hne2 with h | h <;> [have := Finset.card_pos.mpr h; have := Finset.card_pos.mpr h] <;> omega
  have h3 : 1 ≤ T.U₃.card + T.W₃.card := by
    rcases T.hne3 with h | h <;> [have := Finset.card_pos.mpr h; have := Finset.card_pos.mpr h] <;> omega
  have hSU : ({T.u₁, T.u₂} : Finset U').card = 2 := Finset.card_pair T.hu
  have hSW : ({T.w₁, T.w₂} : Finset W').card = 2 := Finset.card_pair T.hw
  have hU : (T.U₁ ∪ T.U₂ ∪ T.U₃ ∪ {T.u₁, T.u₂}).card ≤ Fintype.card U' := Finset.card_le_univ _
  have hW : (T.W₁ ∪ T.W₂ ∪ T.W₃ ∪ {T.w₁, T.w₂}).card ≤ Fintype.card W' := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint T.hU_disjS,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨T.hU_disj13, T.hU_disj23⟩),
      Finset.card_union_of_disjoint T.hU_disj12] at hU
  rw [Finset.card_union_of_disjoint T.hW_disjS,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨T.hW_disj13, T.hW_disj23⟩),
      Finset.card_union_of_disjoint T.hW_disj12] at hW
  have heq : Fintype.card U' = Fintype.card W' := hHbr.1
  omega

/-- Swap u₁ ↔ u₂ isomorphism on bicBothGraph. -/
def bicBoth_swapU_iso {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂}
    {w₁ w₂ : {w : W // w ≠ w₀}}
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂) :
    let hu₀' : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
    BipGraph.Iso
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂)
      (bicBothGraph G u₀ u₂ u₁ w₀ hu₀' w₁ w₂) := by
  intro hu₀'
  have hu12 : u₁ ≠ u₂ := hdegW.1
  let eU : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ≃
      {u : {u : U // u ≠ u₁} // u ≠ ⟨u₀, hu₀'⟩} :=
    { toFun := fun a ↦
        if h : a.1.1 = u₁ then ⟨⟨u₂, hu12.symm⟩, fun hc ↦ hu₀ (congrArg Subtype.val hc).symm⟩
        else ⟨⟨a.1.1, h⟩, fun hc ↦ a.2 (Subtype.ext (congrArg (fun z ↦ z.1) hc))⟩
      invFun := fun a ↦
        if h : a.1.1 = u₂ then ⟨⟨u₁, hu12⟩, fun hc ↦ hu₀' (congrArg Subtype.val hc).symm⟩
        else ⟨⟨a.1.1, h⟩, fun hc ↦ a.2 (Subtype.ext (congrArg (fun z ↦ z.1) hc))⟩
      left_inv := fun a ↦ by
        by_cases h : a.1.1 = u₁
        · simp only [h, ↓reduceDIte]
          exact Subtype.ext (Subtype.ext h.symm)
        · have h2 : a.1.1 ≠ u₂ := a.1.2
          simp only [h, ↓reduceDIte, h2]
      right_inv := fun a ↦ by
        by_cases h : a.1.1 = u₂
        · simp only [h, ↓reduceDIte]
          exact Subtype.ext (Subtype.ext h.symm)
        · have h1 : a.1.1 ≠ u₁ := a.1.2
          simp only [h, ↓reduceDIte, h1] }
  refine ⟨eU, Equiv.refl _, fun a b ↦ ?_⟩
  have hdegW' : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₂ u₁ :=
    ⟨hu12.symm, fun u ↦ (hdegW.2 u).trans or_comm⟩
  rw [bicBoth_adj_iff hdegW, bicBoth_adj_iff hdegW']
  simp only [Equiv.refl_apply, eU, Equiv.coe_fn_mk]
  by_cases ha : a.1.1 = u₁
  · simp only [ha, ↓reduceDIte, ↓reduceIte]
    by_cases hb : b.1 = w₁ <;> simp [hb, or_comm]
  · have ha2 : a.1.1 ≠ u₂ := a.1.2
    simp only [ha, ↓reduceDIte, ha2, ↓reduceIte]

lemma hasDegTwoU_swapU {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂}
    {w₁ w₂ : {w : W // w ≠ w₀}}
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂) :
    HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₂ u₁) ⟨u₀, u0_ne_u1_of_degW hdegW⟩ w₁ w₂ := by
  refine ⟨hdegU.1, fun w ↦ ?_⟩
  have hu01 : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
  have h := hdegU.2 w
  simp only [bicontractW, hu01, hu₀, ↓reduceIte] at h ⊢
  exact h

/-- Swap w₁ ↔ w₂ isomorphism on bicBothGraph. -/
def bicBoth_swapW_iso {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂}
    {w₁ w₂ : {w : W // w ≠ w₀}}
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂) :
    BipGraph.Iso
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂)
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₂ w₁) := by
  have hw12 : w₁ ≠ w₂ := hdegU.1
  let eW : {w : {w : W // w ≠ w₀} // w ≠ w₂} ≃ {w : {w : W // w ≠ w₀} // w ≠ w₁} :=
    { toFun := fun b ↦
        if h : b.1 = w₁ then ⟨w₂, hw12.symm⟩ else ⟨b.1, h⟩
      invFun := fun b ↦
        if h : b.1 = w₂ then ⟨w₁, hw12⟩ else ⟨b.1, h⟩
      left_inv := fun b ↦ by
        by_cases h : b.1 = w₁
        · simp only [h, ↓reduceDIte]
          exact Subtype.ext h.symm
        · simp only [h, ↓reduceDIte, b.2]
      right_inv := fun b ↦ by
        by_cases h : b.1 = w₂
        · simp only [h, ↓reduceDIte]
          exact Subtype.ext h.symm
        · simp only [h, ↓reduceDIte, b.2] }
  refine ⟨Equiv.refl _, eW, fun a b ↦ ?_⟩
  rw [bicBoth_adj_iff hdegW, bicBoth_adj_iff hdegW]
  simp only [Equiv.refl_apply, eW, Equiv.coe_fn_mk]
  by_cases hb : b.1 = w₁
  · simp only [hb, ↓reduceDIte, ↓reduceIte]
    by_cases ha : a.1.1 = u₁ <;> simp [ha, or_comm]
  · simp only [hb, ↓reduceDIte, b.2, ↓reduceIte]

lemma hasDegTwoW_dual {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂}
    {w₁ w₂ : {w : W // w ≠ w₀}}
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂) :
    HasDegTwoW (deleteEdge G.dual w₀ u₀) u₀ w₁.1 w₂.1 := by
  refine ⟨fun h ↦ hdegU.1 (Subtype.ext h), fun w ↦ ?_⟩
  simp only [deleteEdge, BipGraph.dual, and_true]
  rw [bicBoth_u0_adj_iff hadj hdegW hdegU w]
  constructor
  · rintro ⟨h | h | h, hne⟩
    · exact False.elim (hne h)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), w₁.2⟩
    · exact ⟨Or.inr (Or.inr rfl), w₂.2⟩

lemma hasDegTwoU_dual {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂}
    {w₁ w₂ : {w : W // w ≠ w₀}}
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂) :
    HasDegTwoU (bicontractW (deleteEdge G.dual w₀ u₀) u₀ w₁.1 w₂.1)
      ⟨w₀, w₂.2.symm⟩ ⟨u₁, (u0_ne_u1_of_degW hdegW).symm⟩ ⟨u₂, hu₀.symm⟩ := by
  refine ⟨fun h ↦ hdegW.1 (congrArg Subtype.val h), fun u ↦ ?_⟩
  simp only [bicontractW, deleteEdge, BipGraph.dual, w₁.2.symm, ↓reduceIte, Subtype.ext_iff]
  rw [bicBoth_w0_adj_iff hadj hdegW u.1]
  constructor
  · rintro ⟨h | h | h, _⟩
    · exact False.elim (u.2 h)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨Or.inr (Or.inl h), fun hc ↦ u.2 hc.2⟩
    · exact ⟨Or.inr (Or.inr h), fun hc ↦ u.2 hc.2⟩

/-- Dual isomorphism: (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).dual ≅
bicBothGraph G.dual w₀ w₁.1 w₂.1 u₀ w₂.2.symm ⟨u₁, ...⟩ ⟨u₂, ...⟩. -/
def bicBoth_dual_iso {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂}
    {w₁ w₂ : {w : W // w ≠ w₀}}
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂) :
    let u₁' : {u : U // u ≠ u₀} := ⟨u₁, (u0_ne_u1_of_degW hdegW).symm⟩
    let u₂' : {u : U // u ≠ u₀} := ⟨u₂, hu₀.symm⟩
    BipGraph.Iso
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).dual
      (bicBothGraph G.dual w₀ w₁.1 w₂.1 u₀ w₂.2.symm u₁' u₂') := by
  intro u₁' u₂'
  let eU : {w : {w : W // w ≠ w₀} // w ≠ w₂} ≃
      {w : {w : W // w ≠ w₂.1} // w ≠ ⟨w₀, w₂.2.symm⟩} :=
    { toFun := fun b ↦ ⟨⟨b.1.1, fun h ↦ b.2 (Subtype.ext h)⟩,
        fun h ↦ b.1.2 (congrArg Subtype.val h)⟩
      invFun := fun b ↦ ⟨⟨b.1.1, fun h ↦ b.2 (Subtype.ext h)⟩,
        fun h ↦ b.1.2 (congrArg Subtype.val h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eW : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ≃
      {u : {u : U // u ≠ u₀} // u ≠ u₂'} :=
    { toFun := fun a ↦ ⟨⟨a.1.1, fun h ↦ a.2 (Subtype.ext h)⟩,
        fun h ↦ a.1.2 (congrArg Subtype.val h)⟩
      invFun := fun a ↦ ⟨⟨a.1.1, fun h ↦ a.2 (Subtype.ext h)⟩,
        fun h ↦ a.1.2 (congrArg Subtype.val h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hdegW_D := hasDegTwoW_dual hadj hdegW hdegU
  refine ⟨eU, eW, fun b a ↦ ?_⟩
  change (bicBothGraph G.dual w₀ w₁.1 w₂.1 u₀ w₂.2.symm u₁' u₂').adj (eU b) (eW a) ↔
    (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj a b
  rw [bicBoth_adj_iff hdegW, bicBoth_adj_iff hdegW_D]
  have hba : (eW a).1 = u₁' ↔ a.1.1 = u₁ := by simp [eW, u₁', Subtype.ext_iff]
  have hbb : (eU b).1.1 = w₁.1 ↔ b.1 = w₁ := by simp [eU, Subtype.ext_iff]
  simp only [hba, hbb]
  by_cases hb : b.1 = w₁ <;> by_cases ha : a.1.1 = u₁ <;>
    simp only [hb, ha, ↓reduceIte, BipGraph.dual, eU, eW, Equiv.coe_fn_mk, u₁', u₂']
  tauto

/-! ### Unified Direct Trisector Lift (Case A1) -/

/-- Unified direct Trisector lift for hbicBoth:
Whenever x ∉ T.U₂ ∪ T.U₃, y ∉ T.W₂ ∪ T.W₃, u₂ has no G-neighbors in T.W₂ ∪ T.W₃,
and w₂ has no G-neighbors in T.U₂ ∪ T.U₃, T lifts directly to T' : Trisector G
with u₀, u₂ ∈ T'.U₁ and w₀, w₂ ∈ T'.W₁. -/
theorem trisector_lift_bicBoth_to_side1 {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (T : Trisector (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hm2 : HasMatchingMinor T.piece2 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hm3 : HasMatchingMinor T.piece3 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hx_not2 : (⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ :
        {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) ∉ T.U₂)
    (hx_not3 : (⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ :
        {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) ∉ T.U₃)
    (hy_not2 : (⟨w₁, hdegU.1⟩ : {w : {w : W // w ≠ w₀} // w ≠ w₂}) ∉ T.W₂)
    (hy_not3 : (⟨w₁, hdegU.1⟩ : {w : {w : W // w ≠ w₀} // w ≠ w₂}) ∉ T.W₃)
    (hu2_no2 : ∀ w ∈ T.W₂, ¬ G.adj u₂ w.1.1)
    (hu2_no3 : ∀ w ∈ T.W₃, ¬ G.adj u₂ w.1.1)
    (hw2_no2 : ∀ u ∈ T.U₂, ¬ G.adj u.1.1 w₂.1)
    (hw2_no3 : ∀ u ∈ T.U₃, ¬ G.adj u.1.1 w₂.1) :
    ∃ T' : Trisector G,
      HasMatchingMinor T'.piece1 G ∧
      HasMatchingMinor T'.piece2 G ∧
      HasMatchingMinor T'.piece3 G := by
  classical
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  have hHG : HasMatchingMinor H G := hasMatchingMinor_bicBoth hGbr hadj hdegW hdegU
  have hH4 : 4 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    card_U_ge_four_of_trisector hHbr T
  let embU : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↪ U :=
    ⟨fun a ↦ a.1.1, fun a b h ↦ Subtype.ext (Subtype.ext h)⟩
  let embW : {w : {w : W // w ≠ w₀} // w ≠ w₂} ↪ W :=
    ⟨fun b ↦ b.1.1, fun a b h ↦ Subtype.ext (Subtype.ext h)⟩
  have hu0_not_img : ∀ S : Finset {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩},
      u₀ ∉ S.map embU := fun S h ↦ by
    rcases Finset.mem_map.mp h with ⟨a, _, ha⟩
    exact a.2 (Subtype.ext ha)
  have hu2_not_img : ∀ S : Finset {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩},
      u₂ ∉ S.map embU := fun S h ↦ by
    rcases Finset.mem_map.mp h with ⟨a, _, ha⟩
    exact a.1.2 ha
  have hw0_not_img : ∀ S : Finset {w : {w : W // w ≠ w₀} // w ≠ w₂},
      w₀ ∉ S.map embW := fun S h ↦ by
    rcases Finset.mem_map.mp h with ⟨b, _, hb⟩
    exact b.1.2 hb
  have hw2_not_img : ∀ S : Finset {w : {w : W // w ≠ w₀} // w ≠ w₂},
      w₂.1 ∉ S.map embW := fun S h ↦ by
    rcases Finset.mem_map.mp h with ⟨b, _, hb⟩
    exact b.2 (Subtype.ext hb)
  have hG_to_H : ∀ (a : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
      (b : {w : {w : W // w ≠ w₀} // w ≠ w₂}),
      G.adj a.1.1 b.1.1 → H.adj a b := by
    intro a b h
    rw [bicBoth_adj_iff hdegW]
    by_cases hb : b.1 = w₁ <;> by_cases ha : a.1.1 = u₁
    · simp only [hb, ha, ↓reduceIte]; exact Or.inl (Or.inl (by rwa [← ha, ← hb]))
    · simp only [hb, ha, ↓reduceIte]; exact Or.inl (by rwa [← hb])
    · simp only [hb, ha, ↓reduceIte]; exact Or.inl (by rwa [← ha])
    · simp only [hb, ha, ↓reduceIte]; exact h
  have hu1_not_U2 : u₁ ∉ T.U₂.map embU := fun h ↦ by
    rcases Finset.mem_map.mp h with ⟨a, ha, hval⟩
    have hax : a = x := Subtype.ext (Subtype.ext hval)
    rw [hax] at ha; exact hx_not2 ha
  have hu1_not_U3 : u₁ ∉ T.U₃.map embU := fun h ↦ by
    rcases Finset.mem_map.mp h with ⟨a, ha, hval⟩
    have hax : a = x := Subtype.ext (Subtype.ext hval)
    rw [hax] at ha; exact hx_not3 ha
  have hw1_not_W2 : w₁.1 ∉ T.W₂.map embW := fun h ↦ by
    rcases Finset.mem_map.mp h with ⟨b, hb, hval⟩
    have hby : b = y := Subtype.ext (Subtype.ext hval)
    rw [hby] at hb; exact hy_not2 hb
  have hw1_not_W3 : w₁.1 ∉ T.W₃.map embW := fun h ↦ by
    rcases Finset.mem_map.mp h with ⟨b, hb, hval⟩
    have hby : b = y := Subtype.ext (Subtype.ext hval)
    rw [hby] at hb; exact hy_not3 hb
  let T' : Trisector G :=
    { u₁ := T.u₁.1.1
      u₂ := T.u₂.1.1
      w₁ := T.w₁.1.1
      w₂ := T.w₂.1.1
      hu := fun h ↦ T.hu (Subtype.ext (Subtype.ext h))
      hw := fun h ↦ T.hw (Subtype.ext (Subtype.ext h))
      U₁ := T.U₁.map embU ∪ {u₀, u₂}
      W₁ := T.W₁.map embW ∪ {w₀, w₂.1}
      U₂ := T.U₂.map embU
      W₂ := T.W₂.map embW
      U₃ := T.U₃.map embU
      W₃ := T.W₃.map embW
      hne1 := Or.inl ⟨u₀, by simp⟩
      hne2 := by
        rcases T.hne2 with h | h
        · exact Or.inl (Finset.Nonempty.map (f := embU) h)
        · exact Or.inr (Finset.Nonempty.map (f := embW) h)
      hne3 := by
        rcases T.hne3 with h | h
        · exact Or.inl (Finset.Nonempty.map (f := embU) h)
        · exact Or.inr (Finset.Nonempty.map (f := embW) h)
      hU_disj12 := Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_map embU |>.mpr T.hU_disj12,
         Finset.disjoint_left.mpr (fun u hu ↦ by
           simp only [Finset.mem_insert, Finset.mem_singleton] at hu
           rcases hu with rfl | rfl
           · exact hu0_not_img T.U₂
           · exact hu2_not_img T.U₂)⟩
      hU_disj13 := Finset.disjoint_union_left.mpr
        ⟨(Finset.disjoint_map embU).mpr T.hU_disj13,
         Finset.disjoint_left.mpr (fun u hu ↦ by
           simp only [Finset.mem_insert, Finset.mem_singleton] at hu
           rcases hu with rfl | rfl
           · exact hu0_not_img T.U₃
           · exact hu2_not_img T.U₃)⟩
      hU_disj23 := (Finset.disjoint_map embU).mpr T.hU_disj23
      hW_disj12 := Finset.disjoint_union_left.mpr
        ⟨(Finset.disjoint_map embW).mpr T.hW_disj12,
         Finset.disjoint_left.mpr (fun w hw ↦ by
           simp only [Finset.mem_insert, Finset.mem_singleton] at hw
           rcases hw with rfl | rfl
           · exact hw0_not_img T.W₂
           · exact hw2_not_img T.W₂)⟩
      hW_disj13 := Finset.disjoint_union_left.mpr
        ⟨(Finset.disjoint_map embW).mpr T.hW_disj13,
         Finset.disjoint_left.mpr (fun w hw ↦ by
           simp only [Finset.mem_insert, Finset.mem_singleton] at hw
           rcases hw with rfl | rfl
           · exact hw0_not_img T.W₃
           · exact hw2_not_img T.W₃)⟩
      hW_disj23 := (Finset.disjoint_map embW).mpr T.hW_disj23
      hU_disjS := by
        refine Finset.disjoint_right.mpr (fun u hu hmem ↦ ?_)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
        have hnot0 : u ≠ u₀ := by
          rcases hu with rfl | rfl
          · exact fun h ↦ T.u₁.2 (Subtype.ext h)
          · exact fun h ↦ T.u₂.2 (Subtype.ext h)
        have hnot2 : u ≠ u₂ := by
          rcases hu with rfl | rfl
          · exact T.u₁.1.2
          · exact T.u₂.1.2
        have hinS : ∀ a : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩},
            embU a = u → a ∈ ({T.u₁, T.u₂} : Finset _) := fun a ha ↦ by
          rcases hu with rfl | rfl
          · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext (Subtype.ext ha)))
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext (Subtype.ext ha))))
        rcases hmem with ((h | (rfl | rfl)) | h) | h
        · rcases Finset.mem_map.mp h with ⟨a, ha, hval⟩
          exact Finset.disjoint_left.mp T.hU_disjS (by simp [ha]) (hinS a hval)
        · exact hnot0 rfl
        · exact hnot2 rfl
        · rcases Finset.mem_map.mp h with ⟨a, ha, hval⟩
          exact Finset.disjoint_left.mp T.hU_disjS (by simp [ha]) (hinS a hval)
        · rcases Finset.mem_map.mp h with ⟨a, ha, hval⟩
          exact Finset.disjoint_left.mp T.hU_disjS (by simp [ha]) (hinS a hval)
      hW_disjS := by
        refine Finset.disjoint_right.mpr (fun w hw hmem ↦ ?_)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
        have hnot0 : w ≠ w₀ := by
          rcases hw with rfl | rfl
          · exact T.w₁.1.2
          · exact T.w₂.1.2
        have hnot2 : w ≠ w₂.1 := by
          rcases hw with rfl | rfl
          · exact fun h ↦ T.w₁.2 (Subtype.ext h)
          · exact fun h ↦ T.w₂.2 (Subtype.ext h)
        have hinS : ∀ b : {w : {w : W // w ≠ w₀} // w ≠ w₂},
            embW b = w → b ∈ ({T.w₁, T.w₂} : Finset _) := fun b hb ↦ by
          rcases hw with rfl | rfl
          · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext (Subtype.ext hb)))
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext (Subtype.ext hb))))
        rcases hmem with ((h | (rfl | rfl)) | h) | h
        · rcases Finset.mem_map.mp h with ⟨b, hb, hval⟩
          exact Finset.disjoint_left.mp T.hW_disjS (by simp [hb]) (hinS b hval)
        · exact hnot0 rfl
        · exact hnot2 rfl
        · rcases Finset.mem_map.mp h with ⟨b, hb, hval⟩
          exact Finset.disjoint_left.mp T.hW_disjS (by simp [hb]) (hinS b hval)
        · rcases Finset.mem_map.mp h with ⟨b, hb, hval⟩
          exact Finset.disjoint_left.mp T.hW_disjS (by simp [hb]) (hinS b hval)
      hU_cover := by
        ext u
        simp only [Finset.mem_univ, iff_true, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton]
        by_cases hu2 : u = u₂
        · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr hu2))))
        · by_cases hu0 : u = u₀
          · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl hu0))))
          · let a : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
              ⟨⟨u, hu2⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩
            have hcov : a ∈ T.U₁ ∪ T.U₂ ∪ T.U₃ ∪ {T.u₁, T.u₂} := by
              rw [T.hU_cover]; exact Finset.mem_univ a
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hcov
            rcases hcov with ((h | h) | h) | (h | h)
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_map.mpr ⟨a, h, rfl⟩))))
            · exact Or.inl (Or.inl (Or.inr (Finset.mem_map.mpr ⟨a, h, rfl⟩)))
            · exact Or.inl (Or.inr (Finset.mem_map.mpr ⟨a, h, rfl⟩))
            · exact Or.inr (Or.inl (congrArg (fun z ↦ z.1.1) h))
            · exact Or.inr (Or.inr (congrArg (fun z ↦ z.1.1) h))
      hW_cover := by
        ext w
        simp only [Finset.mem_univ, iff_true, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton]
        by_cases hw0 : w = w₀
        · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl hw0))))
        · by_cases hw2 : w = w₂.1
          · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr hw2))))
          · let b : {w : {w : W // w ≠ w₀} // w ≠ w₂} :=
              ⟨⟨w, hw0⟩, fun h ↦ hw2 (congrArg Subtype.val h)⟩
            have hcov : b ∈ T.W₁ ∪ T.W₂ ∪ T.W₃ ∪ {T.w₁, T.w₂} := by
              rw [T.hW_cover]; exact Finset.mem_univ b
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hcov
            rcases hcov with ((h | h) | h) | (h | h)
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_map.mpr ⟨b, h, rfl⟩))))
            · exact Or.inl (Or.inl (Or.inr (Finset.mem_map.mpr ⟨b, h, rfl⟩)))
            · exact Or.inl (Or.inr (Finset.mem_map.mpr ⟨b, h, rfl⟩))
            · exact Or.inr (Or.inl (congrArg (fun z ↦ z.1.1) h))
            · exact Or.inr (Or.inr (congrArg (fun z ↦ z.1.1) h))
      hno12 := fun u hu w hw hadjG ↦ by
        rcases Finset.mem_map.mp hw with ⟨b, hb, rfl⟩
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with h | rfl | rfl
        · rcases Finset.mem_map.mp h with ⟨a, ha, rfl⟩
          exact T.hno12 a ha b hb (hG_to_H a b hadjG)
        · rw [bicBoth_u0_adj_iff hadj hdegW hdegU] at hadjG
          rcases hadjG with h | h | h
          · exact b.1.2 h
          · exact hw1_not_W2 (Finset.mem_map.mpr ⟨b, hb, h⟩)
          · exact b.2 (Subtype.ext h)
        · exact hu2_no2 b hb hadjG
      hno13 := fun u hu w hw hadjG ↦ by
        rcases Finset.mem_map.mp hw with ⟨b, hb, rfl⟩
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with h | rfl | rfl
        · rcases Finset.mem_map.mp h with ⟨a, ha, rfl⟩
          exact T.hno13 a ha b hb (hG_to_H a b hadjG)
        · rw [bicBoth_u0_adj_iff hadj hdegW hdegU] at hadjG
          rcases hadjG with h | h | h
          · exact b.1.2 h
          · exact hw1_not_W3 (Finset.mem_map.mpr ⟨b, hb, h⟩)
          · exact b.2 (Subtype.ext h)
        · exact hu2_no3 b hb hadjG
      hno21 := fun u hu w hw hadjG ↦ by
        rcases Finset.mem_map.mp hu with ⟨a, ha, rfl⟩
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with h | rfl | rfl
        · rcases Finset.mem_map.mp h with ⟨b, hb, rfl⟩
          exact T.hno21 a ha b hb (hG_to_H a b hadjG)
        · rw [bicBoth_w0_adj_iff hadj hdegW] at hadjG
          rcases hadjG with h | h | h
          · exact a.2 (Subtype.ext h)
          · exact hu1_not_U2 (Finset.mem_map.mpr ⟨a, ha, h⟩)
          · exact a.1.2 h
        · exact hw2_no2 a ha hadjG
      hno23 := fun u hu w hw hadjG ↦ by
        rcases Finset.mem_map.mp hu with ⟨a, ha, rfl⟩
        rcases Finset.mem_map.mp hw with ⟨b, hb, rfl⟩
        exact T.hno23 a ha b hb (hG_to_H a b hadjG)
      hno31 := fun u hu w hw hadjG ↦ by
        rcases Finset.mem_map.mp hu with ⟨a, ha, rfl⟩
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with h | rfl | rfl
        · rcases Finset.mem_map.mp h with ⟨b, hb, rfl⟩
          exact T.hno31 a ha b hb (hG_to_H a b hadjG)
        · rw [bicBoth_w0_adj_iff hadj hdegW] at hadjG
          rcases hadjG with h | h | h
          · exact a.2 (Subtype.ext h)
          · exact hu1_not_U3 (Finset.mem_map.mpr ⟨a, ha, h⟩)
          · exact a.1.2 h
        · exact hw2_no3 a ha hadjG
      hno32 := fun u hu w hw hadjG ↦ by
        rcases Finset.mem_map.mp hu with ⟨a, ha, rfl⟩
        rcases Finset.mem_map.mp hw with ⟨b, hb, rfl⟩
        exact T.hno32 a ha b hb (hG_to_H a b hadjG) }
  -- Build isos T'.piece2 ≅ T.piece2 and T'.piece3 ≅ T.piece3
  let mkIsoU (S : Finset {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) :
      {u : U // u ∈ S.map embU ∪ {T.u₁.1.1, T.u₂.1.1}} ≃
      {a : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} // a ∈ S ∪ {T.u₁, T.u₂}} :=
    { toFun := fun u ↦ by
        have hnot2 : u.1 ≠ u₂ := by
          rcases Finset.mem_union.mp u.2 with h | h
          · rcases Finset.mem_map.mp h with ⟨a, _, hval⟩; rw [← hval]; exact a.1.2
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with h | h <;> rw [h]
            · exact T.u₁.1.2
            · exact T.u₂.1.2
        have hnot0 : u.1 ≠ u₀ := by
          rcases Finset.mem_union.mp u.2 with h | h
          · rcases Finset.mem_map.mp h with ⟨a, _, hval⟩
            exact fun hc ↦ a.2 (Subtype.ext (hval.trans hc))
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with h | h
            · exact fun hc ↦ T.u₁.2 (Subtype.ext (h.symm.trans hc))
            · exact fun hc ↦ T.u₂.2 (Subtype.ext (h.symm.trans hc))
        refine ⟨⟨⟨u.1, hnot2⟩, fun hc ↦ hnot0 (congrArg Subtype.val hc)⟩, ?_⟩
        rcases Finset.mem_union.mp u.2 with h | h
        · rcases Finset.mem_map.mp h with ⟨a, ha, hval⟩
          have heq : (⟨⟨u.1, hnot2⟩, fun hc ↦ hnot0 (congrArg Subtype.val hc)⟩ :
              {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) = a := Subtype.ext (Subtype.ext hval.symm)
          rw [heq]; exact Finset.mem_union_left _ ha
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h
          · have heq : (⟨⟨u.1, hnot2⟩, fun hc ↦ hnot0 (congrArg Subtype.val hc)⟩ :
                {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) = T.u₁ := Subtype.ext (Subtype.ext h)
            rw [heq]; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
          · have heq : (⟨⟨u.1, hnot2⟩, fun hc ↦ hnot0 (congrArg Subtype.val hc)⟩ :
                {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) = T.u₂ := Subtype.ext (Subtype.ext h)
            rw [heq]; exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      invFun := fun a ↦ ⟨a.1.1.1, by
        rcases Finset.mem_union.mp a.2 with h | h
        · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨a.1, h, rfl⟩)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h <;> simp [h]⟩
      left_inv := fun u ↦ Subtype.ext rfl
      right_inv := fun a ↦ Subtype.ext (Subtype.ext (Subtype.ext rfl)) }
  let mkIsoW (S : Finset {w : {w : W // w ≠ w₀} // w ≠ w₂}) :
      {w : W // w ∈ S.map embW ∪ {T.w₁.1.1, T.w₂.1.1}} ≃
      {b : {w : {w : W // w ≠ w₀} // w ≠ w₂} // b ∈ S ∪ {T.w₁, T.w₂}} :=
    { toFun := fun w ↦ by
        have hnot0 : w.1 ≠ w₀ := by
          rcases Finset.mem_union.mp w.2 with h | h
          · rcases Finset.mem_map.mp h with ⟨b, _, hval⟩; rw [← hval]; exact b.1.2
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with h | h <;> rw [h]
            · exact T.w₁.1.2
            · exact T.w₂.1.2
        have hnot2 : w.1 ≠ w₂.1 := by
          rcases Finset.mem_union.mp w.2 with h | h
          · rcases Finset.mem_map.mp h with ⟨b, _, hval⟩
            exact fun hc ↦ b.2 (Subtype.ext (hval.trans hc))
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with h | h
            · exact fun hc ↦ T.w₁.2 (Subtype.ext (h.symm.trans hc))
            · exact fun hc ↦ T.w₂.2 (Subtype.ext (h.symm.trans hc))
        refine ⟨⟨⟨w.1, hnot0⟩, fun hc ↦ hnot2 (congrArg Subtype.val hc)⟩, ?_⟩
        rcases Finset.mem_union.mp w.2 with h | h
        · rcases Finset.mem_map.mp h with ⟨b, hb, hval⟩
          have heq : (⟨⟨w.1, hnot0⟩, fun hc ↦ hnot2 (congrArg Subtype.val hc)⟩ :
              {w : {w : W // w ≠ w₀} // w ≠ w₂}) = b := Subtype.ext (Subtype.ext hval.symm)
          rw [heq]; exact Finset.mem_union_left _ hb
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h
          · have heq : (⟨⟨w.1, hnot0⟩, fun hc ↦ hnot2 (congrArg Subtype.val hc)⟩ :
                {w : {w : W // w ≠ w₀} // w ≠ w₂}) = T.w₁ := Subtype.ext (Subtype.ext h)
            rw [heq]; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
          · have heq : (⟨⟨w.1, hnot0⟩, fun hc ↦ hnot2 (congrArg Subtype.val hc)⟩ :
                {w : {w : W // w ≠ w₀} // w ≠ w₂}) = T.w₂ := Subtype.ext (Subtype.ext h)
            rw [heq]; exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      invFun := fun b ↦ ⟨b.1.1.1, by
        rcases Finset.mem_union.mp b.2 with h | h
        · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨b.1, h, rfl⟩)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h <;> simp [h]⟩
      left_inv := fun w ↦ Subtype.ext rfl
      right_inv := fun b ↦ Subtype.ext (Subtype.ext (Subtype.ext rfl)) }
  have mkMapAdj : ∀ (SU : Finset {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
      (SW : Finset {w : {w : W // w ≠ w₀} // w ≠ w₂})
      (_hx : x ∉ SU) (_hy : y ∉ SW)
      (_hu2 : ∀ w ∈ SW, ¬ G.adj u₂ w.1.1) (_hw2 : ∀ u ∈ SU, ¬ G.adj u.1.1 w₂.1)
      (u : {u : U // u ∈ SU.map embU ∪ {T.u₁.1.1, T.u₂.1.1}})
      (w : {w : W // w ∈ SW.map embW ∪ {T.w₁.1.1, T.w₂.1.1}}),
      (H.adj (mkIsoU SU u).1 (mkIsoW SW w).1 ∨
        ((mkIsoU SU u).1 ∈ ({T.u₁, T.u₂} : Finset _) ∧ (mkIsoW SW w).1 ∈ ({T.w₁, T.w₂} : Finset _))) ↔
      (G.adj u.1 w.1 ∨ (u.1 ∈ ({T.u₁.1.1, T.u₂.1.1} : Finset U) ∧ w.1 ∈ ({T.w₁.1.1, T.w₂.1.1} : Finset W))) := by
    intro SU SW hxS hyS hu2S hw2S u w
    have ha_val : (mkIsoU SU u).1.1.1 = u.1 := rfl
    have hb_val : (mkIsoW SW w).1.1.1 = w.1 := rfl
    have ha_mem := (mkIsoU SU u).2
    have hb_mem := (mkIsoW SW w).2
    generalize (mkIsoU SU u).1 = a at ha_val ha_mem ⊢
    generalize (mkIsoW SW w).1 = b at hb_val hb_mem ⊢
    have hS : (a ∈ ({T.u₁, T.u₂} : Finset _) ∧ b ∈ ({T.w₁, T.w₂} : Finset _)) ↔
        (u.1 ∈ ({T.u₁.1.1, T.u₂.1.1} : Finset U) ∧ w.1 ∈ ({T.w₁.1.1, T.w₂.1.1} : Finset W)) := by
      simp [← ha_val, ← hb_val, Subtype.ext_iff]
    by_cases hboth : a ∈ ({T.u₁, T.u₂} : Finset _) ∧ b ∈ ({T.w₁, T.w₂} : Finset _)
    · simp [hS.mp hboth, hboth.1, hboth.2]
    · have hboth' : ¬(u.1 ∈ ({T.u₁.1.1, T.u₂.1.1} : Finset U) ∧ w.1 ∈ ({T.w₁.1.1, T.w₂.1.1} : Finset W)) :=
        fun h ↦ hboth (hS.mpr h)
      simp only [hboth, hboth', or_false]
      rw [bicBoth_adj_iff hdegW]
      by_cases hb : b.1 = w₁
      · have hbS : b ∉ SW := fun hm ↦ hyS (by
          have heq : b = y := Subtype.ext hb
          rwa [← heq])
        have hbC : b ∈ ({T.w₁, T.w₂} : Finset _) := (Finset.mem_union.mp hb_mem).resolve_left hbS
        have haS : a ∈ SU := (Finset.mem_union.mp ha_mem).resolve_right (fun haC ↦ hboth ⟨haC, hbC⟩)
        have ha_ne : a.1.1 ≠ u₁ := fun h ↦ hxS (by
          have heq : a = x := Subtype.ext (Subtype.ext h)
          rwa [← heq])
        rw [if_pos hb, if_neg ha_ne, ha_val]
        have hnw2 : ¬ G.adj u.1 w₂.1 := ha_val ▸ hw2S a haS
        have hbw1 : w.1 = w₁.1 := by rw [← hb_val, hb]
        rw [hbw1]
        exact ⟨fun h ↦ h.resolve_right hnw2, fun h ↦ Or.inl h⟩
      · simp only [hb, ↓reduceIte]
        by_cases ha : a.1.1 = u₁
        · have haS : a ∉ SU := fun hm ↦ hxS (by
            have heq : a = x := Subtype.ext (Subtype.ext ha)
            rwa [← heq])
          have haC : a ∈ ({T.u₁, T.u₂} : Finset _) := (Finset.mem_union.mp ha_mem).resolve_left haS
          have hbS : b ∈ SW := (Finset.mem_union.mp hb_mem).resolve_right (fun hbC ↦ hboth ⟨haC, hbC⟩)
          rw [if_pos ha, hb_val]
          have hnu2 : ¬ G.adj u₂ w.1 := hb_val ▸ hu2S b hbS
          have hau1 : u.1 = u₁ := by rw [← ha_val, ha]
          rw [hau1]
          exact ⟨fun h ↦ h.resolve_right hnu2, fun h ↦ Or.inl h⟩
        · rw [if_neg ha, ha_val, hb_val]
  let hiso2 : BipGraph.Iso T'.piece2 T.piece2 :=
    ⟨mkIsoU T.U₂, mkIsoW T.W₂, fun u w ↦ mkMapAdj T.U₂ T.W₂ hx_not2 hy_not2 hu2_no2 hw2_no2 u w⟩
  let hiso3 : BipGraph.Iso T'.piece3 T.piece3 :=
    ⟨mkIsoU T.U₃, mkIsoW T.W₃, fun u w ↦ mkMapAdj T.U₃ T.W₃ hx_not3 hy_not3 hu2_no3 hw2_no3 u w⟩
  have hm2' : HasMatchingMinor T'.piece2 G :=
    HasMatchingMinor.trans (HasMatchingMinor.iso hiso2) (HasMatchingMinor.trans hm2 hHG)
  have hm3' : HasMatchingMinor T'.piece3 G :=
    HasMatchingMinor.trans (HasMatchingMinor.iso hiso3) (HasMatchingMinor.trans hm3 hHG)
  have hiso2_symm : BipGraph.Iso T.piece2 T'.piece2 :=
    ⟨hiso2.eU.symm, hiso2.eW.symm, fun u w ↦ by simpa using (hiso2.map_adj (hiso2.eU.symm u) (hiso2.eW.symm w)).symm⟩
  have hiso3_symm : BipGraph.Iso T.piece3 T'.piece3 :=
    ⟨hiso3.eU.symm, hiso3.eW.symm, fun u w ↦ by simpa using (hiso3.map_adj (hiso3.eU.symm u) (hiso3.eW.symm w)).symm⟩
  have hbr2 : T'.piece2.IsBrace := isBrace_of_iso hiso2_symm (T.cut2.piece1_isBrace hHbr hH4)
  have hbr3 : T'.piece3.IsBrace := isBrace_of_iso hiso3_symm (T.cut3.piece1_isBrace hHbr hH4)
  have hpf2 : HasBipartitePfaffianSigning T'.piece2 :=
    hasBipartitePfaffianSigning_of_matchingMinor hm2' hpf
  have hpf3 : HasBipartitePfaffianSigning T'.piece3 :=
    hasBipartitePfaffianSigning_of_matchingMinor hm3' hpf
  have h3_2 : 3 ≤ Fintype.card {u : U // u ∈ T'.cut2.U₁ ∪ T'.cut2.S_U} := by
    rw [Fintype.card_congr hiso2.eU]; exact (T.cut2.piece1_card hHbr hH4).1
  have h3_3 : 3 ≤ Fintype.card {u : U // u ∈ T'.cut3.U₁ ∪ T'.cut3.S_U} := by
    rw [Fintype.card_congr hiso3.eU]; exact (T.cut3.piece1_card hHbr hH4).1
  have h4_2 : 4 ≤ Fintype.card {u : U // u ∈ T'.cut2.U₁ ∪ T'.cut2.S_U} :=
    four_le_card_of_isBrace_of_pfaffian h3_2 hbr2 hpf2
  have h4_3 : 4 ≤ Fintype.card {u : U // u ∈ T'.cut3.U₁ ∪ T'.cut3.S_U} :=
    four_le_card_of_isBrace_of_pfaffian h3_3 hbr3 hpf3
  have hm1' : HasMatchingMinor T'.piece1 G :=
    trisector_piece1_hasMatchingMinor_of_pfaffian T' hbr2 hpf2 h4_2 hbr3 hpf3 h4_3
  exact ⟨T', hm1', hm2', hm3'⟩

end Setup

section CaseAReduction

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- Swap W-cut vertices T.w₁ ↔ T.w₂ on a Trisector. -/
def trisectorSwapW {U' W' : Type} [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
    {H : BipGraph U' W'} (T : Trisector H) : Trisector H where
  u₁ := T.u₁
  u₂ := T.u₂
  w₁ := T.w₂
  w₂ := T.w₁
  hu := T.hu
  hw := T.hw.symm
  U₁ := T.U₁
  U₂ := T.U₂
  U₃ := T.U₃
  W₁ := T.W₁
  W₂ := T.W₂
  W₃ := T.W₃
  hU_disj12 := T.hU_disj12
  hU_disj13 := T.hU_disj13
  hU_disj23 := T.hU_disj23
  hU_disjS := T.hU_disjS
  hU_cover := T.hU_cover
  hW_disj12 := T.hW_disj12
  hW_disj13 := T.hW_disj13
  hW_disj23 := T.hW_disj23
  hW_disjS := by rw [Finset.pair_comm]; exact T.hW_disjS
  hW_cover := by rw [Finset.pair_comm]; exact T.hW_cover
  hne1 := T.hne1
  hne2 := T.hne2
  hne3 := T.hne3
  hno12 := T.hno12
  hno13 := T.hno13
  hno21 := T.hno21
  hno23 := T.hno23
  hno31 := T.hno31
  hno32 := T.hno32

def trisectorSwapW_piece1_iso {U' W' : Type} [Fintype U'] [Fintype W']
    [DecidableEq U'] [DecidableEq W'] {H : BipGraph U' W'} (T : Trisector H) :
    BipGraph.Iso (trisectorSwapW T).piece1 T.piece1 :=
  { eU := Equiv.refl _
    eW := Equiv.subtypeEquivRight (fun w ↦ by simp [trisectorSwapW, FourCut.S_W, Trisector.cut1, Finset.pair_comm])
    map_adj := fun u w ↦ by
      simp only [FourCut.piece1, trisectorSwapW, FourCut.S_U, FourCut.S_W, Trisector.cut1,
        Finset.pair_comm, Equiv.refl_apply, Equiv.subtypeEquivRight_apply]; exact Iff.rfl }

/-- The 4×3 auxiliary bipartite graph dichotomy (McCuaig Cases 8 & 9),
proved by finite decidability over 12 booleans! -/
lemma bicBoth_aux_dichotomy (u1 u2 w1 w2 : Fin 3 → Bool)
    (hcov : ∀ k : Fin 3, (u1 k || u2 k) && (w1 k || w2 k)) :
    (∃ s : Fin 3, ∃ iu iw : Bool, ∀ k : Fin 3, k ≠ s →
      (if iu then !u2 k else !u1 k) && (if iw then !w2 k else !w1 k)) ∨
    (∃ s1 s2 s3 : Fin 3, s1 ≠ s2 ∧ s1 ≠ s3 ∧ s2 ≠ s3 ∧ ∃ iu iw : Bool,
      (if iu then u1 s1 else u2 s1) && (if iw then w1 s1 else w2 s1) &&
      (if iu then u2 s2 else u1 s2) && (if iw then w2 s2 else w1 s2) &&
      (if iu then u1 s3 else u2 s3) && (if iw then w2 s3 else w1 s3)) ∨
    (∃ iu : Bool, (∀ k : Fin 3, if iu then !u1 k else !u2 k) ∧
      ∃ s1 s2 : Fin 3, s1 ≠ s2 ∧ w1 s1 ∧ w2 s2) ∨
    (∃ iw : Bool, (∀ k : Fin 3, if iw then !w1 k else !w2 k) ∧
      ∃ s1 s2 : Fin 3, s1 ≠ s2 ∧ u1 s1 ∧ u2 s2) := by
  revert u1 u2 w1 w2 hcov
  decide

/-- Brace Hall+2 lemma for Case 9:
If x = T.u₁, y = T.w₁, and u₁ has no G-neighbors in T.W₁ ∪ T.W₂ ∪ T.W₃,
then G.adj u₁ T.w₂.1.1 and (G.adj u₁ w₁.1 ∨ G.adj u₁ w₂.1). -/
lemma bicBoth_u1_adj_w2_and_y {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (T : Trisector (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hTw1 : T.w₁ = (⟨w₁, hdegU.1⟩ : {w : {w : W // w ≠ w₀} // w ≠ w₂}))
    (hno1 : ∀ w ∈ T.W₁, ¬ G.adj u₁ w.1.1)
    (hno2 : ∀ w ∈ T.W₂, ¬ G.adj u₁ w.1.1)
    (hno3 : ∀ w ∈ T.W₃, ¬ G.adj u₁ w.1.1) :
    G.adj u₁ T.w₂.1.1 ∧ (G.adj u₁ w₁.1 ∨ G.adj u₁ w₂.1) := by
  classical
  have hu01 : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
  have hsub : ∀ w : W, G.adj u₁ w → w ∈ ({w₀, w₁.1, w₂.1, T.w₂.1.1} : Finset W) := by
    intro w hw
    by_cases hw0 : w = w₀
    · simp [hw0]
    · by_cases hw2 : w = w₂.1
      · simp [hw2]
      · let b : {w : {w : W // w ≠ w₀} // w ≠ w₂} :=
          ⟨⟨w, hw0⟩, fun h ↦ hw2 (congrArg Subtype.val h)⟩
        have hcov : b ∈ T.W₁ ∪ T.W₂ ∪ T.W₃ ∪ {T.w₁, T.w₂} := by
          rw [T.hW_cover]; exact Finset.mem_univ b
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hcov
        rcases hcov with ((h | h) | h) | (h | h)
        · exact False.elim (hno1 b h hw)
        · exact False.elim (hno2 b h hw)
        · exact False.elim (hno3 b h hw)
        · have : w = w₁.1 := congrArg (fun z ↦ z.1.1) (h.trans hTw1)
          simp [this]
        · have : w = T.w₂.1.1 := congrArg (fun z ↦ z.1.1) h
          simp [this]
  have hTw2 : G.adj u₁ T.w₂.1.1 := by
    by_contra hnot
    let S : Finset U := {u₀, u₁}
    have hS_card : S.card = 2 := Finset.card_pair hu01
    have hNS : Finset.univ.filter (fun w : W ↦ ∃ u ∈ S, G.adj u w) ⊆
        ({w₀, w₁.1, w₂.1} : Finset W) := by
      intro w hw
      rw [Finset.mem_filter] at hw
      rcases hw.2 with ⟨u, huS, huw⟩
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at huS
      rcases huS with rfl | rfl
      · rw [bicBoth_u0_adj_iff hadj hdegW hdegU] at huw
        rcases huw with rfl | rfl | rfl <;> simp
      · have hm := hsub w huw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact False.elim (hnot huw)
    have hcard3 : ({w₀, w₁.1, w₂.1} : Finset W).card ≤ 3 := by
      calc ({w₀, w₁.1, w₂.1} : Finset W).card
          ≤ ({w₁.1, w₂.1} : Finset W).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({w₂.1} : Finset W).card + 1 + 1 := by grw [Finset.card_insert_le]
        _ = 3 := by simp
    have hle : (Finset.univ.filter (fun w : W ↦ ∃ u ∈ S, G.adj u w)).card ≤ 3 :=
      le_trans (Finset.card_le_card hNS) hcard3
    have hge : S.card + 2 ≤ (Finset.univ.filter (fun w : W ↦ ∃ u ∈ S, G.adj u w)).card :=
      hGbr.2 S ⟨u₀, by simp [S]⟩ (by omega)
    omega
  refine ⟨hTw2, ?_⟩
  by_contra hnot
  have hnot1 : ¬ G.adj u₁ w₁.1 := fun h ↦ hnot (Or.inl h)
  have hnot2 : ¬ G.adj u₁ w₂.1 := fun h ↦ hnot (Or.inr h)
  let S : Finset U := {u₁}
  have hNS : Finset.univ.filter (fun w : W ↦ ∃ u ∈ S, G.adj u w) ⊆
      ({w₀, T.w₂.1.1} : Finset W) := by
    intro w hw
    rw [Finset.mem_filter] at hw
    rcases hw.2 with ⟨u, huS, huw⟩
    simp only [S, Finset.mem_singleton] at huS
    subst huS
    have hm := hsub w huw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact False.elim (hnot1 huw)
    · exact False.elim (hnot2 huw)
    · exact Or.inr rfl
  have hcard2 : ({w₀, T.w₂.1.1} : Finset W).card ≤ 2 :=
    le_trans (Finset.card_insert_le _ _) (by simp)
  have hle : (Finset.univ.filter (fun w : W ↦ ∃ u ∈ S, G.adj u w)).card ≤ 2 :=
    le_trans (Finset.card_le_card hNS) hcard2
  have hge : S.card + 2 ≤ (Finset.univ.filter (fun w : W ↦ ∃ u ∈ S, G.adj u w)).card :=
    hGbr.2 S ⟨u₁, by simp [S]⟩ (by simp [S]; omega)
  simp only [S, Finset.card_singleton] at hge hle
  omega

/-- Helper to lift a Trisector T of H along a side permutation (rot / swap23). -/
lemma trisector_pieces_of_rot {U' W' : Type} [Fintype U'] [Fintype W']
    [DecidableEq U'] [DecidableEq W'] {H : BipGraph U' W'} {T : Trisector H}
    (hm1 : HasMatchingMinor T.piece1 H) (hm2 : HasMatchingMinor T.piece2 H)
    (hm3 : HasMatchingMinor T.piece3 H) :
    HasMatchingMinor T.rot.piece1 H ∧ HasMatchingMinor T.rot.piece2 H ∧ HasMatchingMinor T.rot.piece3 H :=
  ⟨hm2, hm3, hm1⟩

lemma trisector_pieces_of_swap23 {U' W' : Type} [Fintype U'] [Fintype W']
    [DecidableEq U'] [DecidableEq W'] {H : BipGraph U' W'} {T : Trisector H}
    (hm1 : HasMatchingMinor T.piece1 H) (hm2 : HasMatchingMinor T.piece2 H)
    (hm3 : HasMatchingMinor T.piece3 H) :
    HasMatchingMinor (trisectorSwap23 T).piece1 H ∧
    HasMatchingMinor (trisectorSwap23 T).piece2 H ∧
    HasMatchingMinor (trisectorSwap23 T).piece3 H :=
  ⟨HasMatchingMinor.trans (HasMatchingMinor.iso (trisectorSwap23_piece1_iso T)) hm1,
   HasMatchingMinor.trans (HasMatchingMinor.iso (trisectorSwap23_piece2_iso T)) hm3,
   HasMatchingMinor.trans (HasMatchingMinor.iso (trisectorSwap23_piece3_iso T)) hm2⟩

lemma trisector_pieces_of_swapU {U' W' : Type} [Fintype U'] [Fintype W']
    [DecidableEq U'] [DecidableEq W'] {H : BipGraph U' W'} {T : Trisector H}
    (hm1 : HasMatchingMinor T.piece1 H) (hm2 : HasMatchingMinor T.piece2 H)
    (hm3 : HasMatchingMinor T.piece3 H) :
    HasMatchingMinor (trisectorSwapU T).piece1 H ∧
    HasMatchingMinor (trisectorSwapU T).piece2 H ∧
    HasMatchingMinor (trisectorSwapU T).piece3 H :=
  ⟨HasMatchingMinor.trans (HasMatchingMinor.iso (trisectorSwapU_piece1_iso T)) hm1,
   HasMatchingMinor.trans (HasMatchingMinor.iso (trisectorSwapU_piece2_iso T)) hm2,
   HasMatchingMinor.trans (HasMatchingMinor.iso (trisectorSwapU_piece3_iso T)) hm3⟩

lemma trisector_pieces_of_swapW {U' W' : Type} [Fintype U'] [Fintype W']
    [DecidableEq U'] [DecidableEq W'] {H : BipGraph U' W'} {T : Trisector H}
    (hm1 : HasMatchingMinor T.piece1 H) (hm2 : HasMatchingMinor T.piece2 H)
    (hm3 : HasMatchingMinor T.piece3 H) :
    HasMatchingMinor (trisectorSwapW T).piece1 H ∧
    HasMatchingMinor (trisectorSwapW T).piece2 H ∧
    HasMatchingMinor (trisectorSwapW T).piece3 H :=
  ⟨HasMatchingMinor.trans (HasMatchingMinor.iso (trisectorSwapW_piece1_iso T)) hm1,
   HasMatchingMinor.trans (HasMatchingMinor.iso (trisectorSwapW_piece1_iso T.rot)) hm2,
   HasMatchingMinor.trans (HasMatchingMinor.iso (trisectorSwapW_piece1_iso T.rot.rot)) hm3⟩

lemma trisector_pieces_of_dual {U' W' : Type} [Fintype U'] [Fintype W']
    [DecidableEq U'] [DecidableEq W'] {H : BipGraph U' W'} {T : Trisector H}
    (hm1 : HasMatchingMinor T.piece1 H) (hm2 : HasMatchingMinor T.piece2 H)
    (hm3 : HasMatchingMinor T.piece3 H) :
    HasMatchingMinor T.dual.piece1 H.dual ∧
    HasMatchingMinor T.dual.piece2 H.dual ∧
    HasMatchingMinor T.dual.piece3 H.dual :=
  ⟨HasMatchingMinor.trans (HasMatchingMinor.iso T.cut1.dual_piece1_iso) (hasMatchingMinor_dual hm1),
   HasMatchingMinor.trans (HasMatchingMinor.iso T.cut2.dual_piece1_iso) (hasMatchingMinor_dual hm2),
   HasMatchingMinor.trans (HasMatchingMinor.iso T.cut3.dual_piece1_iso) (hasMatchingMinor_dual hm3)⟩

lemma trisector_pieces_of_iso {U₁ W₁ U₂ W₂ : Type}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {G₁ : BipGraph U₁ W₁} {G₂ : BipGraph U₂ W₂} (e : BipGraph.Iso G₁ G₂)
    {T : Trisector G₁}
    (hm1 : HasMatchingMinor T.piece1 G₁) (hm2 : HasMatchingMinor T.piece2 G₁)
    (hm3 : HasMatchingMinor T.piece3 G₁) :
    HasMatchingMinor (trisectorOfIso e T).piece1 G₂ ∧
    HasMatchingMinor (trisectorOfIso e T).piece2 G₂ ∧
    HasMatchingMinor (trisectorOfIso e T).piece3 G₂ :=
  ⟨HasMatchingMinor.trans (HasMatchingMinor.iso (trisectorOfIso_piece1_iso e T))
     (HasMatchingMinor.trans hm1 (HasMatchingMinor.iso e)),
   HasMatchingMinor.trans (HasMatchingMinor.iso (trisectorOfIso_piece1_iso e T.rot))
     (HasMatchingMinor.trans hm2 (HasMatchingMinor.iso e)),
   HasMatchingMinor.trans (HasMatchingMinor.iso (trisectorOfIso_piece1_iso e T.rot.rot))
     (HasMatchingMinor.trans hm3 (HasMatchingMinor.iso e))⟩

lemma exists_trisector_of_dual {G : BipGraph U W}
    (h : ∃ T' : Trisector G.dual,
      HasMatchingMinor T'.piece1 G.dual ∧
      HasMatchingMinor T'.piece2 G.dual ∧
      HasMatchingMinor T'.piece3 G.dual) :
    ∃ T' : Trisector G,
      HasMatchingMinor T'.piece1 G ∧
      HasMatchingMinor T'.piece2 G ∧
      HasMatchingMinor T'.piece3 G := by
  rcases h with ⟨T', h1, h2, h3⟩
  have hd := trisector_pieces_of_dual h1 h2 h3
  have e : BipGraph.Iso G.dual.dual G := ⟨Equiv.refl _, Equiv.refl _, fun _ _ ↦ Iff.rfl⟩
  have hi := trisector_pieces_of_iso e hd.1 hd.2.1 hd.2.2
  exact ⟨trisectorOfIso e T'.dual, hi.1, hi.2.1, hi.2.2⟩

/-- Direct lift to side 1 allowing swap of u₁ ↔ u₂ and/or w₁ ↔ w₂! -/
theorem trisector_lift_bicBoth_to_side1_gen {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (T : Trisector (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hm1 : HasMatchingMinor T.piece1 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hm2 : HasMatchingMinor T.piece2 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hm3 : HasMatchingMinor T.piece3 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hx_not2 : (⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ :
        {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) ∉ T.U₂)
    (hx_not3 : (⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ :
        {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) ∉ T.U₃)
    (hy_not2 : (⟨w₁, hdegU.1⟩ : {w : {w : W // w ≠ w₀} // w ≠ w₂}) ∉ T.W₂)
    (hy_not3 : (⟨w₁, hdegU.1⟩ : {w : {w : W // w ≠ w₀} // w ≠ w₂}) ∉ T.W₃)
    (hu_av : (∀ w ∈ T.W₂, ¬ G.adj u₂ w.1.1) ∧ (∀ w ∈ T.W₃, ¬ G.adj u₂ w.1.1) ∨
             (∀ w ∈ T.W₂, ¬ G.adj u₁ w.1.1) ∧ (∀ w ∈ T.W₃, ¬ G.adj u₁ w.1.1))
    (hw_av : (∀ u ∈ T.U₂, ¬ G.adj u.1.1 w₂.1) ∧ (∀ u ∈ T.U₃, ¬ G.adj u.1.1 w₂.1) ∨
             (∀ u ∈ T.U₂, ¬ G.adj u.1.1 w₁.1) ∧ (∀ u ∈ T.U₃, ¬ G.adj u.1.1 w₁.1)) :
    ∃ T' : Trisector G,
      HasMatchingMinor T'.piece1 G ∧
      HasMatchingMinor T'.piece2 G ∧
      HasMatchingMinor T'.piece3 G := by
  have hliftW : ∀ {u₁' u₂' : U} {hu₀' : u₀ ≠ u₂'}
      (hdegW' : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁' u₂')
      (hdegU' : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁' u₂') ⟨u₀, hu₀'⟩ w₁ w₂)
      (hHbr' : (bicBothGraph G u₀ u₁' u₂' w₀ hu₀' w₁ w₂).IsBrace)
      (T' : Trisector (bicBothGraph G u₀ u₁' u₂' w₀ hu₀' w₁ w₂))
      (hm1' : HasMatchingMinor T'.piece1 (bicBothGraph G u₀ u₁' u₂' w₀ hu₀' w₁ w₂))
      (hm2' : HasMatchingMinor T'.piece2 (bicBothGraph G u₀ u₁' u₂' w₀ hu₀' w₁ w₂))
      (hm3' : HasMatchingMinor T'.piece3 (bicBothGraph G u₀ u₁' u₂' w₀ hu₀' w₁ w₂))
      (hx2' : (⟨⟨u₁', hdegW'.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW' (congrArg Subtype.val h).symm⟩ :
          {u : {u : U // u ≠ u₂'} // u ≠ ⟨u₀, hu₀'⟩}) ∉ T'.U₂)
      (hx3' : (⟨⟨u₁', hdegW'.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW' (congrArg Subtype.val h).symm⟩ :
          {u : {u : U // u ≠ u₂'} // u ≠ ⟨u₀, hu₀'⟩}) ∉ T'.U₃)
      (hy2' : (⟨w₁, hdegU'.1⟩ : {w : {w : W // w ≠ w₀} // w ≠ w₂}) ∉ T'.W₂)
      (hy3' : (⟨w₁, hdegU'.1⟩ : {w : {w : W // w ≠ w₀} // w ≠ w₂}) ∉ T'.W₃)
      (hu2_2 : ∀ w ∈ T'.W₂, ¬ G.adj u₂' w.1.1)
      (hu2_3 : ∀ w ∈ T'.W₃, ¬ G.adj u₂' w.1.1)
      (hw_av' : (∀ u ∈ T'.U₂, ¬ G.adj u.1.1 w₂.1) ∧ (∀ u ∈ T'.U₃, ¬ G.adj u.1.1 w₂.1) ∨
               (∀ u ∈ T'.U₂, ¬ G.adj u.1.1 w₁.1) ∧ (∀ u ∈ T'.U₃, ¬ G.adj u.1.1 w₁.1)),
      ∃ T'' : Trisector G,
        HasMatchingMinor T''.piece1 G ∧
        HasMatchingMinor T''.piece2 G ∧
        HasMatchingMinor T''.piece3 G := by
    intro u₁' u₂' hu₀' hdegW' hdegU' hHbr' T' hm1' hm2' hm3' hx2' hx3' hy2' hy3' hu2_2 hu2_3 hw_av'
    rcases hw_av' with ⟨hw2_2, hw2_3⟩ | ⟨hw1_2, hw1_3⟩
    · exact trisector_lift_bicBoth_to_side1 hGbr hpf hadj hdegW' hdegU' hHbr' T' hm2' hm3'
        hx2' hx3' hy2' hy3' hu2_2 hu2_3 hw2_2 hw2_3
    · let isoW := bicBoth_swapW_iso hdegW' hdegU'
      have hdegU_sw : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁' u₂') ⟨u₀, hu₀'⟩ w₂ w₁ :=
        ⟨hdegU'.1.symm, fun w ↦ (hdegU'.2 w).trans or_comm⟩
      have hHbr_sw := isBrace_of_iso isoW hHbr'
      let T_sw := trisectorOfIso isoW T'
      have hms := trisector_pieces_of_iso isoW hm1' hm2' hm3'
      refine trisector_lift_bicBoth_to_side1 hGbr hpf hadj hdegW' hdegU_sw hHbr_sw T_sw hms.2.1 hms.2.2
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro h; rcases Finset.mem_map.mp h with ⟨a, ha, hval⟩
        have heq : a = ⟨⟨u₁', hdegW'.1⟩, fun hc ↦ u0_ne_u1_of_degW hdegW' (congrArg Subtype.val hc).symm⟩ := hval
        rw [heq] at ha; exact hx2' ha
      · intro h; rcases Finset.mem_map.mp h with ⟨a, ha, hval⟩
        have heq : a = ⟨⟨u₁', hdegW'.1⟩, fun hc ↦ u0_ne_u1_of_degW hdegW' (congrArg Subtype.val hc).symm⟩ := hval
        rw [heq] at ha; exact hx3' ha
      · intro h; rcases Finset.mem_map.mp h with ⟨b, hb, hval⟩
        by_cases hbw1 : b.1 = w₁
        · have heq : b = ⟨w₁, hdegU'.1⟩ := Subtype.ext hbw1
          rw [heq] at hb; exact hy2' hb
        · have : b.1 = w₂ := by
            have := congrArg Subtype.val hval
            simp [isoW, bicBoth_swapW_iso, hbw1] at this
            exact this
          exact b.2 this
      · intro h; rcases Finset.mem_map.mp h with ⟨b, hb, hval⟩
        by_cases hbw1 : b.1 = w₁
        · have heq : b = ⟨w₁, hdegU'.1⟩ := Subtype.ext hbw1
          rw [heq] at hb; exact hy3' hb
        · have : b.1 = w₂ := by
            have := congrArg Subtype.val hval
            simp [isoW, bicBoth_swapW_iso, hbw1] at this
            exact this
          exact b.2 this
      · intro w hw; rcases Finset.mem_map.mp hw with ⟨b, hb, rfl⟩
        have hbw1 : b.1 ≠ w₁ := fun h ↦ by
          have heq : b = ⟨w₁, hdegU'.1⟩ := Subtype.ext h
          rw [heq] at hb; exact hy2' hb
        simpa [isoW, bicBoth_swapW_iso, hbw1] using hu2_2 b hb
      · intro w hw; rcases Finset.mem_map.mp hw with ⟨b, hb, rfl⟩
        have hbw1 : b.1 ≠ w₁ := fun h ↦ by
          have heq : b = ⟨w₁, hdegU'.1⟩ := Subtype.ext h
          rw [heq] at hb; exact hy3' hb
        simpa [isoW, bicBoth_swapW_iso, hbw1] using hu2_3 b hb
      · intro u hu; rcases Finset.mem_map.mp hu with ⟨a, ha, rfl⟩
        exact hw1_2 a ha
      · intro u hu; rcases Finset.mem_map.mp hu with ⟨a, ha, rfl⟩
        exact hw1_3 a ha
  rcases hu_av with ⟨hu2_2, hu2_3⟩ | ⟨hu1_2, hu1_3⟩
  · exact hliftW hdegW hdegU hHbr T hm1 hm2 hm3 hx_not2 hx_not3 hy_not2 hy_not3 hu2_2 hu2_3 hw_av
  · let isoU := bicBoth_swapU_iso (hu₀ := hu₀) (w₁ := w₁) (w₂ := w₂) hdegW
    have hdegW_sw : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₂ u₁ :=
      ⟨hdegW.1.symm, fun u ↦ (hdegW.2 u).trans or_comm⟩
    have hdegU_sw := hasDegTwoU_swapU hdegW hdegU
    have hHbr_sw := isBrace_of_iso isoU hHbr
    let T_sw := trisectorOfIso isoU T
    have hms := trisector_pieces_of_iso isoU hm1 hm2 hm3
    refine hliftW hdegW_sw hdegU_sw hHbr_sw T_sw hms.1 hms.2.1 hms.2.2 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro h; rcases Finset.mem_map.mp h with ⟨a, ha, hval⟩
      by_cases hau1 : a.1.1 = u₁
      · have heq : a = ⟨⟨u₁, hdegW.1⟩, fun hc ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val hc).symm⟩ :=
          Subtype.ext (Subtype.ext hau1)
        rw [heq] at ha; exact hx_not2 ha
      · have : a.1.1 = u₂ := by
          have := congrArg (fun z ↦ z.1.1) hval
          simp [isoU, bicBoth_swapU_iso, hau1] at this
          exact this
        exact a.1.2 this
    · intro h; rcases Finset.mem_map.mp h with ⟨a, ha, hval⟩
      by_cases hau1 : a.1.1 = u₁
      · have heq : a = ⟨⟨u₁, hdegW.1⟩, fun hc ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val hc).symm⟩ :=
          Subtype.ext (Subtype.ext hau1)
        rw [heq] at ha; exact hx_not3 ha
      · have : a.1.1 = u₂ := by
          have := congrArg (fun z ↦ z.1.1) hval
          simp [isoU, bicBoth_swapU_iso, hau1] at this
          exact this
        exact a.1.2 this
    · intro h; rcases Finset.mem_map.mp h with ⟨b, hb, hval⟩
      have heq : b = ⟨w₁, hdegU.1⟩ := hval
      rw [heq] at hb; exact hy_not2 hb
    · intro h; rcases Finset.mem_map.mp h with ⟨b, hb, hval⟩
      have heq : b = ⟨w₁, hdegU.1⟩ := hval
      rw [heq] at hb; exact hy_not3 hb
    · intro w hw; rcases Finset.mem_map.mp hw with ⟨b, hb, rfl⟩
      exact hu1_2 b hb
    · intro w hw; rcases Finset.mem_map.mp hw with ⟨b, hb, rfl⟩
      exact hu1_3 b hb
    · rcases hw_av with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · refine Or.inl ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
        · rcases Finset.mem_map.mp hu with ⟨a, ha, rfl⟩
          have hau1 : a.1.1 ≠ u₁ := fun h ↦ by
            have heq : a = ⟨⟨u₁, hdegW.1⟩, fun hc ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val hc).symm⟩ :=
              Subtype.ext (Subtype.ext h)
            rw [heq] at ha; exact hx_not2 ha
          simpa [isoU, bicBoth_swapU_iso, hau1] using h2 a ha
        · rcases Finset.mem_map.mp hu with ⟨a, ha, rfl⟩
          have hau1 : a.1.1 ≠ u₁ := fun h ↦ by
            have heq : a = ⟨⟨u₁, hdegW.1⟩, fun hc ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val hc).symm⟩ :=
              Subtype.ext (Subtype.ext h)
            rw [heq] at ha; exact hx_not3 ha
          simpa [isoU, bicBoth_swapU_iso, hau1] using h3 a ha
      · refine Or.inr ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
        · rcases Finset.mem_map.mp hu with ⟨a, ha, rfl⟩
          have hau1 : a.1.1 ≠ u₁ := fun h ↦ by
            have heq : a = ⟨⟨u₁, hdegW.1⟩, fun hc ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val hc).symm⟩ :=
              Subtype.ext (Subtype.ext h)
            rw [heq] at ha; exact hx_not2 ha
          simpa [isoU, bicBoth_swapU_iso, hau1] using h2 a ha
        · rcases Finset.mem_map.mp hu with ⟨a, ha, rfl⟩
          have hau1 : a.1.1 ≠ u₁ := fun h ↦ by
            have heq : a = ⟨⟨u₁, hdegW.1⟩, fun hc ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val hc).symm⟩ :=
              Subtype.ext (Subtype.ext h)
            rw [heq] at ha; exact hx_not3 ha
          simpa [isoU, bicBoth_swapU_iso, hau1] using h3 a ha


/-- Helper: apply a side permutation to a Trisector T so any given side s : Fin 3 becomes side 1,
or any pair of distinct sides (s1, s2) becomes (side 1, side 2), or any triple becomes (1, 2, 3). -/
def trisectorPerm3 {U' W' : Type} [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
    {H : BipGraph U' W'} (T : Trisector H) (s1 s2 : Fin 3) : Trisector H :=
  match s1, s2 with
  | 0, 1 => T
  | 0, 2 => trisectorSwap23 T
  | 1, 2 => T.rot
  | 1, 0 => trisectorSwap23 T.rot
  | 2, 0 => T.rot.rot
  | 2, 1 => trisectorSwap23 T.rot.rot
  | _, _ => T

lemma trisectorPerm3_pieces {U' W' : Type} [Fintype U'] [Fintype W']
    [DecidableEq U'] [DecidableEq W'] {H : BipGraph U' W'} {T : Trisector H}
    (hm1 : HasMatchingMinor T.piece1 H) (hm2 : HasMatchingMinor T.piece2 H)
    (hm3 : HasMatchingMinor T.piece3 H) (s1 s2 : Fin 3) :
    HasMatchingMinor (trisectorPerm3 T s1 s2).piece1 H ∧
    HasMatchingMinor (trisectorPerm3 T s1 s2).piece2 H ∧
    HasMatchingMinor (trisectorPerm3 T s1 s2).piece3 H := by
  fin_cases s1 <;> fin_cases s2 <;> simp only [trisectorPerm3]
  · exact ⟨hm1, hm2, hm3⟩
  · exact ⟨hm1, hm2, hm3⟩
  · exact trisector_pieces_of_swap23 hm1 hm2 hm3
  · exact trisector_pieces_of_swap23 hm2 hm3 hm1
  · exact ⟨hm1, hm2, hm3⟩
  · exact ⟨hm2, hm3, hm1⟩
  · exact ⟨hm3, hm1, hm2⟩
  · exact trisector_pieces_of_swap23 hm3 hm1 hm2
  · exact ⟨hm1, hm2, hm3⟩



def trisectorUk {U' W' : Type} [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
    {H : BipGraph U' W'} (T : Trisector H) (k : Fin 3) : Finset U' :=
  match k with | 0 => T.U₁ | 1 => T.U₂ | 2 => T.U₃

def trisectorWk {U' W' : Type} [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
    {H : BipGraph U' W'} (T : Trisector H) (k : Fin 3) : Finset W' :=
  match k with | 0 => T.W₁ | 1 => T.W₂ | 2 => T.W₃

lemma trisectorPerm3_u₁ {U' W' : Type} [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
    {H : BipGraph U' W'} (T : Trisector H) (s1 s2 : Fin 3) :
    (trisectorPerm3 T s1 s2).u₁ = T.u₁ := by
  fin_cases s1 <;> fin_cases s2 <;> rfl

lemma trisectorPerm3_w₁ {U' W' : Type} [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
    {H : BipGraph U' W'} (T : Trisector H) (s1 s2 : Fin 3) :
    (trisectorPerm3 T s1 s2).w₁ = T.w₁ := by
  fin_cases s1 <;> fin_cases s2 <;> rfl

lemma trisectorPerm3_U₁ {U' W' : Type} [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
    {H : BipGraph U' W'} (T : Trisector H) {s1 s2 : Fin 3} (h12 : s1 ≠ s2) :
    (trisectorPerm3 T s1 s2).U₁ = trisectorUk T s1 := by
  fin_cases s1 <;> fin_cases s2 <;> first | exact (h12 rfl).elim | rfl

lemma trisectorPerm3_W₁ {U' W' : Type} [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
    {H : BipGraph U' W'} (T : Trisector H) {s1 s2 : Fin 3} (h12 : s1 ≠ s2) :
    (trisectorPerm3 T s1 s2).W₁ = trisectorWk T s1 := by
  fin_cases s1 <;> fin_cases s2 <;> first | exact (h12 rfl).elim | rfl

lemma trisectorPerm3_U₂ {U' W' : Type} [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
    {H : BipGraph U' W'} (T : Trisector H) {s1 s2 : Fin 3} (h12 : s1 ≠ s2) :
    (trisectorPerm3 T s1 s2).U₂ = trisectorUk T s2 := by
  fin_cases s1 <;> fin_cases s2 <;> first | exact (h12 rfl).elim | rfl

lemma trisectorPerm3_W₂ {U' W' : Type} [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
    {H : BipGraph U' W'} (T : Trisector H) {s1 s2 : Fin 3} (h12 : s1 ≠ s2) :
    (trisectorPerm3 T s1 s2).W₂ = trisectorWk T s2 := by
  fin_cases s1 <;> fin_cases s2 <;> first | exact (h12 rfl).elim | rfl

lemma trisectorPerm3_U₃ {U' W' : Type} [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
    {H : BipGraph U' W'} (T : Trisector H) {s1 s2 s3 : Fin 3}
    (h12 : s1 ≠ s2) (h13 : s1 ≠ s3) (h23 : s2 ≠ s3) :
    (trisectorPerm3 T s1 s2).U₃ = trisectorUk T s3 := by
  fin_cases s1 <;> fin_cases s2 <;> fin_cases s3 <;>
    first | exact (h12 rfl).elim | exact (h13 rfl).elim | exact (h23 rfl).elim | rfl

lemma trisectorPerm3_W₃ {U' W' : Type} [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
    {H : BipGraph U' W'} (T : Trisector H) {s1 s2 s3 : Fin 3}
    (h12 : s1 ≠ s2) (h13 : s1 ≠ s3) (h23 : s2 ≠ s3) :
    (trisectorPerm3 T s1 s2).W₃ = trisectorWk T s3 := by
  fin_cases s1 <;> fin_cases s2 <;> fin_cases s3 <;>
    first | exact (h12 rfl).elim | exact (h13 rfl).elim | exact (h23 rfl).elim | rfl

lemma trisectorPerm3_W_mem {U' W' : Type} [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
    {H : BipGraph U' W'} (T : Trisector H) (s1 s2 : Fin 3) :
    (∀ w ∈ (trisectorPerm3 T s1 s2).W₁, w ∈ T.W₁ ∨ w ∈ T.W₂ ∨ w ∈ T.W₃) ∧
    (∀ w ∈ (trisectorPerm3 T s1 s2).W₂, w ∈ T.W₁ ∨ w ∈ T.W₂ ∨ w ∈ T.W₃) ∧
    (∀ w ∈ (trisectorPerm3 T s1 s2).W₃, w ∈ T.W₁ ∨ w ∈ T.W₂ ∨ w ∈ T.W₃) := by
  fin_cases s1 <;> fin_cases s2 <;>
    exact ⟨fun _ h ↦ by simp [trisectorPerm3, trisectorSwap23, Trisector.rot] at h; tauto,
           fun _ h ↦ by simp [trisectorPerm3, trisectorSwap23, Trisector.rot] at h; tauto,
           fun _ h ↦ by simp [trisectorPerm3, trisectorSwap23, Trisector.rot] at h; tauto⟩

lemma trisectorPerm3_U_mem {U' W' : Type} [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
    {H : BipGraph U' W'} (T : Trisector H) (s1 s2 : Fin 3) :
    (∀ u ∈ (trisectorPerm3 T s1 s2).U₁, u ∈ T.U₁ ∨ u ∈ T.U₂ ∨ u ∈ T.U₃) ∧
    (∀ u ∈ (trisectorPerm3 T s1 s2).U₂, u ∈ T.U₁ ∨ u ∈ T.U₂ ∨ u ∈ T.U₃) ∧
    (∀ u ∈ (trisectorPerm3 T s1 s2).U₃, u ∈ T.U₁ ∨ u ∈ T.U₂ ∨ u ∈ T.U₃) := by
  fin_cases s1 <;> fin_cases s2 <;>
    exact ⟨fun _ h ↦ by simp [trisectorPerm3, trisectorSwap23, Trisector.rot] at h; tauto,
           fun _ h ↦ by simp [trisectorPerm3, trisectorSwap23, Trisector.rot] at h; tauto,
           fun _ h ↦ by simp [trisectorPerm3, trisectorSwap23, Trisector.rot] at h; tauto⟩

set_option maxHeartbeats 1200000 in
/-- Complete combinatorial reduction of Case A of hbicBoth_strong to the 4 K_{3,3} contradictions. -/
theorem hbicBoth_caseA_of_contras
    (hcontra_diff : ∀ {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
      {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}},
      5 ≤ Fintype.card U → G.IsBrace → HasBipartitePfaffianSigning G → G.adj u₀ w₀ →
      ∀ (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
        (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂),
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace →
      ∀ (T : Trisector (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂)),
      HasMatchingMinor T.piece1 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) →
      HasMatchingMinor T.piece2 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) →
      HasMatchingMinor T.piece3 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) →
      (⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ :
        {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) ∈ T.U₁ →
      (⟨w₁, hdegU.1⟩ : {w : {w : W // w ≠ w₀} // w ≠ w₂}) ∈ T.W₂ → False)
    (hcontra_oneCut : ∀ {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
      {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}},
      5 ≤ Fintype.card U → G.IsBrace → HasBipartitePfaffianSigning G → G.adj u₀ w₀ →
      ∀ (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
        (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂),
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace →
      ∀ (T : Trisector (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂)),
      HasMatchingMinor T.piece1 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) →
      HasMatchingMinor T.piece2 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) →
      HasMatchingMinor T.piece3 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) →
      T.u₁ = (⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ :
        {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) →
      (⟨w₁, hdegU.1⟩ : {w : {w : W // w ≠ w₀} // w ≠ w₂}) ∈ T.W₃ →
      (∃ w ∈ T.W₁, G.adj u₁ w.1.1) → (∃ w ∈ T.W₂, G.adj u₂ w.1.1) → False)
    (hcontra_bothCut_m3 : ∀ {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
      {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}},
      5 ≤ Fintype.card U → G.IsBrace → HasBipartitePfaffianSigning G → G.adj u₀ w₀ →
      ∀ (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
        (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂),
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace →
      ∀ (T : Trisector (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂)),
      HasMatchingMinor T.piece1 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) →
      HasMatchingMinor T.piece2 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) →
      HasMatchingMinor T.piece3 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) →
      T.u₁ = (⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ :
        {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) →
      T.w₁ = (⟨w₁, hdegU.1⟩ : {w : {w : W // w ≠ w₀} // w ≠ w₂}) →
      (∃ w ∈ T.W₁, G.adj u₁ w.1.1) → (∃ u ∈ T.U₁, G.adj u.1.1 w₁.1) →
      (∃ w ∈ T.W₂, G.adj u₂ w.1.1) → (∃ u ∈ T.U₂, G.adj u.1.1 w₂.1) →
      (∃ w ∈ T.W₃, G.adj u₁ w.1.1) → (∃ u ∈ T.U₃, G.adj u.1.1 w₂.1) →
      ∃ T' : Trisector G, HasMatchingMinor T'.piece1 G ∧ HasMatchingMinor T'.piece2 G ∧ HasMatchingMinor T'.piece3 G)
    (hcontra_bothCut_case9 : ∀ {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
      {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}},
      5 ≤ Fintype.card U → G.IsBrace → HasBipartitePfaffianSigning G → G.adj u₀ w₀ →
      ∀ (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
        (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂),
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace →
      ∀ (T : Trisector (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂)),
      HasMatchingMinor T.piece1 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) →
      HasMatchingMinor T.piece2 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) →
      HasMatchingMinor T.piece3 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) →
      T.u₁ = (⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ :
        {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) →
      T.w₁ = (⟨w₁, hdegU.1⟩ : {w : {w : W // w ≠ w₀} // w ≠ w₂}) →
      (∀ w ∈ T.W₁, ¬ G.adj u₁ w.1.1) → (∀ w ∈ T.W₂, ¬ G.adj u₁ w.1.1) →
      (∀ w ∈ T.W₃, ¬ G.adj u₁ w.1.1) →
      G.adj u₁ T.w₂.1.1 → (G.adj u₁ w₁.1 ∨ G.adj u₁ w₂.1) →
      (∃ u ∈ T.U₁, G.adj u.1.1 w₁.1) → (∃ u ∈ T.U₂, G.adj u.1.1 w₂.1) → False)
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (T : Trisector (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hm1 : HasMatchingMinor T.piece1 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hm2 : HasMatchingMinor T.piece2 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hm3 : HasMatchingMinor T.piece3 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂)) :
    ∃ T' : Trisector G,
      HasMatchingMinor T'.piece1 G ∧
      HasMatchingMinor T'.piece2 G ∧
      HasMatchingMinor T'.piece3 G := by
  classical
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  have hH4 : 4 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    card_U_ge_four_of_trisector hHbr T
  -- Helper: if x ∈ T₀.U₁ then u₂ avoids T₀.W₂ and T₀.W₃
  have hxU1_no_u2 : ∀ (T₀ : Trisector H), x ∈ T₀.U₁ →
      (∀ w ∈ T₀.W₂, ¬ G.adj u₂ w.1.1) ∧ (∀ w ∈ T₀.W₃, ¬ G.adj u₂ w.1.1) := by
    intro T₀ hx1
    refine ⟨fun w hw hadj2 ↦ T₀.hno12 x hx1 w hw ?_, fun w hw hadj2 ↦ T₀.hno13 x hx1 w hw ?_⟩
    · rw [bicBoth_adj_iff hdegW]
      by_cases hbw : w.1 = w₁
      · rw [hbw] at hadj2; simp [x, hbw, hadj2]
      · simp [x, hbw, hadj2]
    · rw [bicBoth_adj_iff hdegW]
      by_cases hbw : w.1 = w₁
      · rw [hbw] at hadj2; simp [x, hbw, hadj2]
      · simp [x, hbw, hadj2]
  have hyW1_no_w2 : ∀ (T₀ : Trisector H), y ∈ T₀.W₁ →
      (∀ u ∈ T₀.U₂, ¬ G.adj u.1.1 w₂.1) ∧ (∀ u ∈ T₀.U₃, ¬ G.adj u.1.1 w₂.1) := by
    intro T₀ hy1
    refine ⟨fun u hu hadj2 ↦ T₀.hno21 u hu y hy1 ?_, fun u hu hadj2 ↦ T₀.hno31 u hu y hy1 ?_⟩
    · rw [bicBoth_adj_iff hdegW]
      by_cases hau : u.1.1 = u₁
      · rw [hau] at hadj2; simp [y, hau, hadj2]
      · simp [y, hau, hadj2]
    · rw [bicBoth_adj_iff hdegW]
      by_cases hau : u.1.1 = u₁
      · rw [hau] at hadj2; simp [y, hau, hadj2]
      · simp [y, hau, hadj2]
  -- Case split helper for x = T₀.u₁ and y ∈ T₀.W₃ (one on cut, one off cut)
  have honeCut : ∀ (T₀ : Trisector H),
      HasMatchingMinor T₀.piece1 H → HasMatchingMinor T₀.piece2 H → HasMatchingMinor T₀.piece3 H →
      T₀.u₁ = x → y ∈ T₀.W₃ →
      ∃ T' : Trisector G, HasMatchingMinor T'.piece1 G ∧ HasMatchingMinor T'.piece2 G ∧ HasMatchingMinor T'.piece3 G := by
    intro T₀ h1 h2 h3 hTu1 hy3
    -- Rotate so side 3 becomes side 1 (sides 1,2 become sides 2,3)
    let T₁ := T₀.rot.rot
    have hms1 : HasMatchingMinor T₁.piece1 H ∧ HasMatchingMinor T₁.piece2 H ∧ HasMatchingMinor T₁.piece3 H :=
      ⟨h3, h1, h2⟩
    have hxS : x ∈ ({T₁.u₁, T₁.u₂} : Finset _) := by
      have : T₁.u₁ = x := hTu1
      rw [← this]; exact Finset.mem_insert_self _ _
    have hx_not2 : x ∉ T₁.U₂ := fun hm ↦ Finset.disjoint_left.mp T₁.hU_disjS (by simp [hm]) hxS
    have hx_not3 : x ∉ T₁.U₃ := fun hm ↦ Finset.disjoint_left.mp T₁.hU_disjS (by simp [hm]) hxS
    have hy1 : y ∈ T₁.W₁ := hy3
    have hy_not2 : y ∉ T₁.W₂ := Finset.disjoint_left.mp T₁.hW_disj12 hy1
    have hy_not3 : y ∉ T₁.W₃ := Finset.disjoint_left.mp T₁.hW_disj13 hy1
    have hw_av : (∀ u ∈ T₁.U₂, ¬ G.adj u.1.1 w₂.1) ∧ (∀ u ∈ T₁.U₃, ¬ G.adj u.1.1 w₂.1) :=
      hyW1_no_w2 T₁ hy1
    by_cases hu2_av : (∀ w ∈ T₁.W₂, ¬ G.adj u₂ w.1.1) ∧ (∀ w ∈ T₁.W₃, ¬ G.adj u₂ w.1.1)
    · exact trisector_lift_bicBoth_to_side1_gen hGbr hpf hadj hdegW hdegU hHbr T₁
        hms1.1 hms1.2.1 hms1.2.2 hx_not2 hx_not3 hy_not2 hy_not3 (Or.inl hu2_av) (Or.inl hw_av)
    · by_cases hu1_av : (∀ w ∈ T₁.W₂, ¬ G.adj u₁ w.1.1) ∧ (∀ w ∈ T₁.W₃, ¬ G.adj u₁ w.1.1)
      · exact trisector_lift_bicBoth_to_side1_gen hGbr hpf hadj hdegW hdegU hHbr T₁
          hms1.1 hms1.2.1 hms1.2.2 hx_not2 hx_not3 hy_not2 hy_not3 (Or.inr hu1_av) (Or.inl hw_av)
      · -- Both u₁ and u₂ have neighbors in T₀.W₁ ∪ T₀.W₂!
        -- Also x = T₀.u₁ has an H-neighbor in T₀.W₁ and in T₀.W₂ (by trisector_u1_has_neighbor_in_W1).
        have hW1_ex : ∃ w ∈ T₀.W₁, G.adj u₁ w.1.1 ∨ G.adj u₂ w.1.1 := by
          rcases trisector_u1_has_neighbor_in_W1 hHbr hH4 T₀ with ⟨w, hw, hadjH⟩
          rw [hTu1, bicBoth_adj_iff hdegW] at hadjH
          have hwy : w ≠ y := fun heq ↦ Finset.disjoint_left.mp T₀.hW_disj13 hw (heq ▸ hy3)
          have hw1 : w.1 ≠ w₁ := fun h ↦ hwy (Subtype.ext h)
          simp only [hw1, ↓reduceIte, x] at hadjH
          exact ⟨w, hw, hadjH⟩
        have hW2_ex : ∃ w ∈ T₀.W₂, G.adj u₁ w.1.1 ∨ G.adj u₂ w.1.1 := by
          rcases trisector_u1_has_neighbor_in_W1 hHbr hH4 T₀.rot with ⟨w, hw, hadjH⟩
          change H.adj T₀.u₁ w at hadjH
          rw [hTu1, bicBoth_adj_iff hdegW] at hadjH
          have hwy : w ≠ y := fun heq ↦ Finset.disjoint_left.mp T₀.hW_disj23 hw (heq ▸ hy3)
          have hw1 : w.1 ≠ w₁ := fun h ↦ hwy (Subtype.ext h)
          simp only [hw1, ↓reduceIte, x] at hadjH
          exact ⟨w, hw, hadjH⟩
        -- Either (u₁ in W₁ ∧ u₂ in W₂) or (u₂ in W₁ ∧ u₁ in W₂)
        by_cases h11 : ∃ w ∈ T₀.W₁, G.adj u₁ w.1.1
        · by_cases h22 : ∃ w ∈ T₀.W₂, G.adj u₂ w.1.1
          · exact False.elim (hcontra_oneCut h5 hGbr hpf hadj hdegW hdegU hHbr T₀ h1 h2 h3 hTu1 hy3 h11 h22)
          · -- ¬ u₂ in W₂, so u₂ must be in W₁ (from ¬hu2_av), and u₁ must be in W₂ (from hW2_ex)
            have h21 : ∃ w ∈ T₀.W₁, G.adj u₂ w.1.1 := by
              by_contra hnot; exact hu2_av ⟨fun w hw hadj2 ↦ hnot ⟨w, hw, hadj2⟩, fun w hw hadj2 ↦ h22 ⟨w, hw, hadj2⟩⟩
            have h12 : ∃ w ∈ T₀.W₂, G.adj u₁ w.1.1 := by
              rcases hW2_ex with ⟨w, hw, h | h⟩
              · exact ⟨w, hw, h⟩
              · exact False.elim (h22 ⟨w, hw, h⟩)
            -- Swap sides 1 and 2 via trisectorSwap23 T₀.rot (keeps side 3 = side 3)!
            let T_sw := trisectorSwap23 T₀.rot
            have hms_sw : HasMatchingMinor T_sw.piece1 H ∧ HasMatchingMinor T_sw.piece2 H ∧ HasMatchingMinor T_sw.piece3 H := by
              have h1' := trisector_pieces_of_rot h1 h2 h3
              have h2' := trisector_pieces_of_swap23 h1'.1 h1'.2.1 h1'.2.2
              exact h2'
            exact False.elim (hcontra_oneCut h5 hGbr hpf hadj hdegW hdegU hHbr T_sw
              hms_sw.1 hms_sw.2.1 hms_sw.2.2 hTu1 hy3 h12 h21)
        · -- ¬ u₁ in W₁, so u₁ in W₂ (from ¬hu1_av), and u₂ in W₁ (from hW1_ex)
          have h12 : ∃ w ∈ T₀.W₂, G.adj u₁ w.1.1 := by
            by_contra hnot; exact hu1_av ⟨fun w hw hadj1 ↦ h11 ⟨w, hw, hadj1⟩, fun w hw hadj1 ↦ hnot ⟨w, hw, hadj1⟩⟩
          have h21 : ∃ w ∈ T₀.W₁, G.adj u₂ w.1.1 := by
            rcases hW1_ex with ⟨w, hw, h | h⟩
            · exact False.elim (h11 ⟨w, hw, h⟩)
            · exact ⟨w, hw, h⟩
          let T_sw := trisectorSwap23 T₀.rot
          have hms_sw : HasMatchingMinor T_sw.piece1 H ∧ HasMatchingMinor T_sw.piece2 H ∧ HasMatchingMinor T_sw.piece3 H := by
            have h1' := trisector_pieces_of_rot h1 h2 h3
            exact trisector_pieces_of_swap23 h1'.1 h1'.2.1 h1'.2.2
          exact False.elim (hcontra_oneCut h5 hGbr hpf hadj hdegW hdegU hHbr T_sw
            hms_sw.1 hms_sw.2.1 hms_sw.2.2 hTu1 hy3 h12 h21)
  -- Helper: handle both on cut (T₀.u₁ = x, T₀.w₁ = y) via bicBoth_aux_dichotomy!
  have hbothCut : ∀ (T₀ : Trisector H),
      HasMatchingMinor T₀.piece1 H → HasMatchingMinor T₀.piece2 H → HasMatchingMinor T₀.piece3 H →
      T₀.u₁ = x → T₀.w₁ = y →
      ∃ T' : Trisector G, HasMatchingMinor T'.piece1 G ∧ HasMatchingMinor T'.piece2 G ∧ HasMatchingMinor T'.piece3 G := by
    intro T₀ h1 h2 h3 hTu1 hTw1
    let Uk := trisectorUk T₀
    let Wk := trisectorWk T₀
    let bu1 : Fin 3 → Bool := fun k ↦ decide (∃ w ∈ Wk k, G.adj u₁ w.1.1)
    let bu2 : Fin 3 → Bool := fun k ↦ decide (∃ w ∈ Wk k, G.adj u₂ w.1.1)
    let bw1 : Fin 3 → Bool := fun k ↦ decide (∃ u ∈ Uk k, G.adj u.1.1 w₁.1)
    let bw2 : Fin 3 → Bool := fun k ↦ decide (∃ u ∈ Uk k, G.adj u.1.1 w₂.1)
    have hcov : ∀ k : Fin 3, (bu1 k || bu2 k) && (bw1 k || bw2 k) := by
      intro k
      have hu_ex : (∃ w ∈ Wk k, G.adj u₁ w.1.1) ∨ (∃ w ∈ Wk k, G.adj u₂ w.1.1) := by
        have hTk : ∃ w ∈ Wk k, H.adj T₀.u₁ w := by
          fin_cases k
          · exact trisector_u1_has_neighbor_in_W1 hHbr hH4 T₀
          · exact trisector_u1_has_neighbor_in_W1 hHbr hH4 T₀.rot
          · exact trisector_u1_has_neighbor_in_W1 hHbr hH4 T₀.rot.rot
        rcases hTk with ⟨w, hw, hadjH⟩
        rw [hTu1, bicBoth_adj_iff hdegW] at hadjH
        have hwy : w ≠ y := by
          intro heq
          have hmem : w ∈ T₀.W₁ ∪ T₀.W₂ ∪ T₀.W₃ := by fin_cases k <;> simp [Wk] at hw ⊢ <;> tauto
          exact Finset.disjoint_left.mp T₀.hW_disjS hmem (by rw [heq, ← hTw1]; exact Finset.mem_insert_self _ _)
        have hw1 : w.1 ≠ w₁ := fun h ↦ hwy (Subtype.ext h)
        simp only [hw1, ↓reduceIte, x] at hadjH
        rcases hadjH with h | h
        · exact Or.inl ⟨w, hw, h⟩
        · exact Or.inr ⟨w, hw, h⟩
      have hw_ex : (∃ u ∈ Uk k, G.adj u.1.1 w₁.1) ∨ (∃ u ∈ Uk k, G.adj u.1.1 w₂.1) := by
        have hHbrD : H.dual.IsBrace := isBrace_dual hHbr
        have hH4D : 4 ≤ Fintype.card {w : {w : W // w ≠ w₀} // w ≠ w₂} := by
          rw [← hHbr.1]; exact hH4
        have hTk : ∃ u ∈ Uk k, H.adj u T₀.w₁ := by
          fin_cases k
          · exact trisector_u1_has_neighbor_in_W1 hHbrD hH4D T₀.dual
          · exact trisector_u1_has_neighbor_in_W1 hHbrD hH4D T₀.dual.rot
          · exact trisector_u1_has_neighbor_in_W1 hHbrD hH4D T₀.dual.rot.rot
        rcases hTk with ⟨u, hu, hadjH⟩
        rw [hTw1, bicBoth_adj_iff hdegW] at hadjH
        have hux : u ≠ x := by
          intro heq
          have hmem : u ∈ T₀.U₁ ∪ T₀.U₂ ∪ T₀.U₃ := by fin_cases k <;> simp [Uk] at hu ⊢ <;> tauto
          exact Finset.disjoint_left.mp T₀.hU_disjS hmem (by rw [heq, ← hTu1]; exact Finset.mem_insert_self _ _)
        have hu1 : u.1.1 ≠ u₁ := fun h ↦ hux (Subtype.ext (Subtype.ext h))
        simp only [y, ↓reduceIte, hu1] at hadjH
        rcases hadjH with h | h
        · exact Or.inl ⟨u, hu, h⟩
        · exact Or.inr ⟨u, hu, h⟩
      simp only [bu1, bu2, bw1, bw2, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨hu_ex, hw_ex⟩
    rcases bicBoth_aux_dichotomy bu1 bu2 bw1 bw2 hcov with
      ⟨s, iu, iw, hlift⟩ | ⟨s1, s2, s3, h12, h13, h23, iu, iw, hm3_b⟩ | ⟨iu, hno_u, s1, s2, h12, hw1s1, hw2s2⟩ | ⟨iw, hno_w, s1, s2, h12, hu1s1, hu2s2⟩
    · -- Branch 1: Direct lift with side s as side 1!
      let T₁ := match s with | 0 => T₀ | 1 => T₀.rot | 2 => T₀.rot.rot
      have hms1 : HasMatchingMinor T₁.piece1 H ∧ HasMatchingMinor T₁.piece2 H ∧ HasMatchingMinor T₁.piece3 H := by
        fin_cases s <;> [exact ⟨h1, h2, h3⟩; exact ⟨h2, h3, h1⟩; exact ⟨h3, h1, h2⟩]
      have hTu1_1 : T₁.u₁ = x := by dsimp only [T₁]; fin_cases s <;> exact hTu1
      have hTw1_1 : T₁.w₁ = y := by dsimp only [T₁]; fin_cases s <;> exact hTw1
      have hxS1 : x ∈ ({T₁.u₁, T₁.u₂} : Finset _) := by rw [← hTu1_1]; exact Finset.mem_insert_self _ _
      have hyS1 : y ∈ ({T₁.w₁, T₁.w₂} : Finset _) := by rw [← hTw1_1]; exact Finset.mem_insert_self _ _
      have hx_not2 : x ∉ T₁.U₂ := fun hm ↦ Finset.disjoint_left.mp T₁.hU_disjS (by simp [hm]) hxS1
      have hx_not3 : x ∉ T₁.U₃ := fun hm ↦ Finset.disjoint_left.mp T₁.hU_disjS (by simp [hm]) hxS1
      have hy_not2 : y ∉ T₁.W₂ := fun hm ↦ Finset.disjoint_left.mp T₁.hW_disjS (by simp [hm]) hyS1
      have hy_not3 : y ∉ T₁.W₃ := fun hm ↦ Finset.disjoint_left.mp T₁.hW_disjS (by simp [hm]) hyS1
      have hparse : ∀ k : Fin 3, k ≠ s →
          ((if iu then ∀ w ∈ Wk k, ¬ G.adj u₂ w.1.1 else ∀ w ∈ Wk k, ¬ G.adj u₁ w.1.1) ∧
           (if iw then ∀ u ∈ Uk k, ¬ G.adj u.1.1 w₂.1 else ∀ u ∈ Uk k, ¬ G.adj u.1.1 w₁.1)) := by
        intro k hk
        have h := hlift k hk
        cases iu <;> cases iw <;> simp only [bu1, bu2, bw1, bw2, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and] at h ⊢ <;> exact h
      have hu_av : (∀ w ∈ T₁.W₂, ¬ G.adj u₂ w.1.1) ∧ (∀ w ∈ T₁.W₃, ¬ G.adj u₂ w.1.1) ∨
                   (∀ w ∈ T₁.W₂, ¬ G.adj u₁ w.1.1) ∧ (∀ w ∈ T₁.W₃, ¬ G.adj u₁ w.1.1) := by
        cases iu
        · refine Or.inr ⟨?_, ?_⟩ <;> fin_cases s
          · exact (hparse 1 (by decide)).1
          · exact (hparse 2 (by decide)).1
          · exact (hparse 0 (by decide)).1
          · exact (hparse 2 (by decide)).1
          · exact (hparse 0 (by decide)).1
          · exact (hparse 1 (by decide)).1
        · refine Or.inl ⟨?_, ?_⟩ <;> fin_cases s
          · exact (hparse 1 (by decide)).1
          · exact (hparse 2 (by decide)).1
          · exact (hparse 0 (by decide)).1
          · exact (hparse 2 (by decide)).1
          · exact (hparse 0 (by decide)).1
          · exact (hparse 1 (by decide)).1
      have hw_av : (∀ u ∈ T₁.U₂, ¬ G.adj u.1.1 w₂.1) ∧ (∀ u ∈ T₁.U₃, ¬ G.adj u.1.1 w₂.1) ∨
                   (∀ u ∈ T₁.U₂, ¬ G.adj u.1.1 w₁.1) ∧ (∀ u ∈ T₁.U₃, ¬ G.adj u.1.1 w₁.1) := by
        cases iw
        · refine Or.inr ⟨?_, ?_⟩ <;> fin_cases s
          · exact (hparse 1 (by decide)).2
          · exact (hparse 2 (by decide)).2
          · exact (hparse 0 (by decide)).2
          · exact (hparse 2 (by decide)).2
          · exact (hparse 0 (by decide)).2
          · exact (hparse 1 (by decide)).2
        · refine Or.inl ⟨?_, ?_⟩ <;> fin_cases s
          · exact (hparse 1 (by decide)).2
          · exact (hparse 2 (by decide)).2
          · exact (hparse 0 (by decide)).2
          · exact (hparse 2 (by decide)).2
          · exact (hparse 0 (by decide)).2
          · exact (hparse 1 (by decide)).2
      exact trisector_lift_bicBoth_to_side1_gen hGbr hpf hadj hdegW hdegU hHbr T₁
        hms1.1 hms1.2.1 hms1.2.2 hx_not2 hx_not3 hy_not2 hy_not3 hu_av hw_av
    · -- Branch 2: Matching of size 3 → hcontra_bothCut_m3!
      let T₁ := trisectorPerm3 T₀ s1 s2
      have hms1 := trisectorPerm3_pieces h1 h2 h3 s1 s2
      have hTu1_1 : T₁.u₁ = x := (trisectorPerm3_u₁ T₀ s1 s2).trans hTu1
      have hTw1_1 : T₁.w₁ = y := (trisectorPerm3_w₁ T₀ s1 s2).trans hTw1
      have hU1_eq : T₁.U₁ = Uk s1 := by dsimp only [T₁, Uk]; exact trisectorPerm3_U₁ T₀ h12
      have hW1_eq : T₁.W₁ = Wk s1 := by dsimp only [T₁, Wk]; exact trisectorPerm3_W₁ T₀ h12
      have hU2_eq : T₁.U₂ = Uk s2 := by dsimp only [T₁, Uk]; exact trisectorPerm3_U₂ T₀ h12
      have hW2_eq : T₁.W₂ = Wk s2 := by dsimp only [T₁, Wk]; exact trisectorPerm3_W₂ T₀ h12
      have hU3_eq : T₁.U₃ = Uk s3 := by dsimp only [T₁, Uk]; exact trisectorPerm3_U₃ T₀ h12 h13 h23
      have hW3_eq : T₁.W₃ = Wk s3 := by dsimp only [T₁, Wk]; exact trisectorPerm3_W₃ T₀ h12 h13 h23
      -- Helper to invoke hcontra_bothCut_m3 after optional swapW and swapU
      have hm3_call : ∀ {u₁' u₂' : U} {hu₀' : u₀ ≠ u₂'} {w₁' w₂' : {w : W // w ≠ w₀}}
          (hdegW' : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁' u₂')
          (hdegU' : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁' u₂') ⟨u₀, hu₀'⟩ w₁' w₂')
          (hHbr' : (bicBothGraph G u₀ u₁' u₂' w₀ hu₀' w₁' w₂').IsBrace)
          (T' : Trisector (bicBothGraph G u₀ u₁' u₂' w₀ hu₀' w₁' w₂')),
          HasMatchingMinor T'.piece1 (bicBothGraph G u₀ u₁' u₂' w₀ hu₀' w₁' w₂') →
          HasMatchingMinor T'.piece2 (bicBothGraph G u₀ u₁' u₂' w₀ hu₀' w₁' w₂') →
          HasMatchingMinor T'.piece3 (bicBothGraph G u₀ u₁' u₂' w₀ hu₀' w₁' w₂') →
          T'.u₁ = ⟨⟨u₁', hdegW'.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW' (congrArg Subtype.val h).symm⟩ →
          T'.w₁ = ⟨w₁', hdegU'.1⟩ →
          (∃ w ∈ T'.W₁, G.adj u₁' w.1.1) → (∃ u ∈ T'.U₁, G.adj u.1.1 w₁'.1) →
          (∃ w ∈ T'.W₂, G.adj u₂' w.1.1) → (∃ u ∈ T'.U₂, G.adj u.1.1 w₂'.1) →
          (∃ w ∈ T'.W₃, G.adj u₁' w.1.1) → (∃ u ∈ T'.U₃, G.adj u.1.1 w₂'.1) →
          ∃ T' : Trisector G, HasMatchingMinor T'.piece1 G ∧ HasMatchingMinor T'.piece2 G ∧ HasMatchingMinor T'.piece3 G :=
        fun hdegW' hdegU' hHbr' T' a1 a2 a3 au aw e1 e2 e3 e4 e5 e6 ↦
          hcontra_bothCut_m3 h5 hGbr hpf hadj hdegW' hdegU' hHbr' T' a1 a2 a3 au aw e1 e2 e3 e4 e5 e6
      -- Apply swapU if iu = false, swapW if iw = false
      simp only [Bool.and_eq_true] at hm3_b
      rcases hm3_b with ⟨⟨⟨⟨⟨ha1, hb1⟩, ha2⟩, hb2⟩, ha3⟩, hb3⟩
      have hcallW : ∀ {u₁' u₂' : U} {hu₀' : u₀ ≠ u₂'}
          (hdegW' : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁' u₂')
          (hdegU' : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁' u₂') ⟨u₀, hu₀'⟩ w₁ w₂)
          (hHbr' : (bicBothGraph G u₀ u₁' u₂' w₀ hu₀' w₁ w₂).IsBrace)
          (T' : Trisector (bicBothGraph G u₀ u₁' u₂' w₀ hu₀' w₁ w₂)),
          HasMatchingMinor T'.piece1 (bicBothGraph G u₀ u₁' u₂' w₀ hu₀' w₁ w₂) →
          HasMatchingMinor T'.piece2 (bicBothGraph G u₀ u₁' u₂' w₀ hu₀' w₁ w₂) →
          HasMatchingMinor T'.piece3 (bicBothGraph G u₀ u₁' u₂' w₀ hu₀' w₁ w₂) →
          T'.u₁ = ⟨⟨u₁', hdegW'.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW' (congrArg Subtype.val h).symm⟩ →
          T'.w₁ = ⟨w₁, hdegU'.1⟩ →
          (∃ w ∈ T'.W₁, G.adj u₁' w.1.1) →
          (if iw then ∃ u ∈ T'.U₁, G.adj u.1.1 w₁.1 else ∃ u ∈ T'.U₁, G.adj u.1.1 w₂.1) →
          (∃ w ∈ T'.W₂, G.adj u₂' w.1.1) →
          (if iw then ∃ u ∈ T'.U₂, G.adj u.1.1 w₂.1 else ∃ u ∈ T'.U₂, G.adj u.1.1 w₁.1) →
          (∃ w ∈ T'.W₃, G.adj u₁' w.1.1) →
          (if iw then ∃ u ∈ T'.U₃, G.adj u.1.1 w₂.1 else ∃ u ∈ T'.U₃, G.adj u.1.1 w₁.1) →
          ∃ T' : Trisector G, HasMatchingMinor T'.piece1 G ∧ HasMatchingMinor T'.piece2 G ∧ HasMatchingMinor T'.piece3 G := by
        intro u₁' u₂' hu₀' hdegW' hdegU' hHbr' T' p1 p2 p3 au aw eu1 ew1 eu2 ew2 eu3 ew3
        cases iw
        · simp only [Bool.false_eq_true, ↓reduceIte] at ew1 ew2 ew3
          let isoW := bicBoth_swapW_iso hdegW' hdegU'
          have hdegU_sw : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁' u₂') ⟨u₀, hu₀'⟩ w₂ w₁ :=
            ⟨hdegU'.1.symm, fun w ↦ (hdegU'.2 w).trans or_comm⟩
          have hHbr_sw := isBrace_of_iso isoW hHbr'
          let T_sw := trisectorOfIso isoW T'
          have hms := trisector_pieces_of_iso isoW p1 p2 p3
          have hmapW : ∀ (S : Finset {w : {w : W // w ≠ w₀} // w ≠ w₂}) (u_x : U),
              (⟨w₁, hdegU'.1⟩ : {w : {w : W // w ≠ w₀} // w ≠ w₂}) ∉ S →
              (∃ w ∈ S, G.adj u_x w.1.1) → ∃ w ∈ S.map isoW.eW.toEmbedding, G.adj u_x w.1.1 := by
            intro S u_x hnot ⟨w, hw, hadjw⟩
            refine ⟨isoW.eW w, Finset.mem_map.mpr ⟨w, hw, rfl⟩, ?_⟩
            have hne : w.1 ≠ w₁ := fun h ↦ hnot (by have : w = ⟨w₁, hdegU'.1⟩ := Subtype.ext h; rwa [← this])
            simpa [isoW, bicBoth_swapW_iso, hne] using hadjw
          have hmapU : ∀ (S : Finset {u : {u : U // u ≠ u₂'} // u ≠ ⟨u₀, hu₀'⟩}) (w_x : W),
              (∃ u ∈ S, G.adj u.1.1 w_x) → ∃ u ∈ S.map isoW.eU.toEmbedding, G.adj u.1.1 w_x := by
            intro S w_x ⟨u, hu, hadju⟩
            exact ⟨isoW.eU u, Finset.mem_map.mpr ⟨u, hu, rfl⟩, hadju⟩
          have hy_n1 : (⟨w₁, hdegU'.1⟩ : _) ∉ T'.W₁ := fun hm ↦ Finset.disjoint_left.mp T'.hW_disjS (show (⟨w₁, hdegU'.1⟩ : {w : {w : W // w ≠ w₀} // w ≠ w₂}) ∈ T'.W₁ ∪ T'.W₂ ∪ T'.W₃ by simp [hm]) (by rw [← aw]; exact Finset.mem_insert_self _ _)
          have hy_n2 : (⟨w₁, hdegU'.1⟩ : _) ∉ T'.W₂ := fun hm ↦ Finset.disjoint_left.mp T'.hW_disjS (show (⟨w₁, hdegU'.1⟩ : {w : {w : W // w ≠ w₀} // w ≠ w₂}) ∈ T'.W₁ ∪ T'.W₂ ∪ T'.W₃ by simp [hm]) (by rw [← aw]; exact Finset.mem_insert_self _ _)
          have hy_n3 : (⟨w₁, hdegU'.1⟩ : _) ∉ T'.W₃ := fun hm ↦ Finset.disjoint_left.mp T'.hW_disjS (show (⟨w₁, hdegU'.1⟩ : {w : {w : W // w ≠ w₀} // w ≠ w₂}) ∈ T'.W₁ ∪ T'.W₂ ∪ T'.W₃ by simp [hm]) (by rw [← aw]; exact Finset.mem_insert_self _ _)
          exact hm3_call hdegW' hdegU_sw hHbr_sw T_sw hms.1 hms.2.1 hms.2.2
            (by simp [T_sw, trisectorOfIso, isoW, bicBoth_swapW_iso, au])
            (by simp [T_sw, trisectorOfIso, isoW, bicBoth_swapW_iso, aw])
            (hmapW T'.W₁ u₁' hy_n1 eu1) (hmapU T'.U₁ w₂.1 ew1)
            (hmapW T'.W₂ u₂' hy_n2 eu2) (hmapU T'.U₂ w₁.1 ew2)
            (hmapW T'.W₃ u₁' hy_n3 eu3) (hmapU T'.U₃ w₁.1 ew3)
        · simp only [↓reduceIte] at ew1 ew2 ew3
          exact hm3_call hdegW' hdegU' hHbr' T' p1 p2 p3 au aw eu1 ew1 eu2 ew2 eu3 ew3
      cases iu
      · simp only [Bool.false_eq_true, ↓reduceIte, bu1, bu2, bw1, bw2, decide_eq_true_eq] at ha1 hb1 ha2 hb2 ha3 hb3
        let isoU := bicBoth_swapU_iso (hu₀ := hu₀) (w₁ := w₁) (w₂ := w₂) hdegW
        have hdegW_sw : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₂ u₁ :=
          ⟨hdegW.1.symm, fun u ↦ (hdegW.2 u).trans or_comm⟩
        have hdegU_sw := hasDegTwoU_swapU hdegW hdegU
        have hHbr_sw := isBrace_of_iso isoU hHbr
        let T_sw := trisectorOfIso isoU T₁
        have hms := trisector_pieces_of_iso isoU hms1.1 hms1.2.1 hms1.2.2
        have hmapU : ∀ (S : Finset {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) (w_x : W),
            x ∉ S → (∃ u ∈ S, G.adj u.1.1 w_x) → ∃ u ∈ S.map isoU.eU.toEmbedding, G.adj u.1.1 w_x := by
          intro S w_x hnot ⟨u, hu, hadju⟩
          refine ⟨isoU.eU u, Finset.mem_map.mpr ⟨u, hu, rfl⟩, ?_⟩
          have hne : u.1.1 ≠ u₁ := fun h ↦ hnot (by have : u = x := Subtype.ext (Subtype.ext h); rwa [← this])
          simpa [isoU, bicBoth_swapU_iso, hne] using hadju
        have hmapW : ∀ (S : Finset {w : {w : W // w ≠ w₀} // w ≠ w₂}) (u_x : U),
            (∃ w ∈ S, G.adj u_x w.1.1) → ∃ w ∈ S.map isoU.eW.toEmbedding, G.adj u_x w.1.1 := by
          intro S u_x ⟨w, hw, hadjw⟩
          exact ⟨isoU.eW w, Finset.mem_map.mpr ⟨w, hw, rfl⟩, hadjw⟩
        have hx_n1 : x ∉ T₁.U₁ := fun hm ↦ Finset.disjoint_left.mp T₁.hU_disjS (show x ∈ T₁.U₁ ∪ T₁.U₂ ∪ T₁.U₃ by simp [hm]) (by rw [← hTu1_1]; exact Finset.mem_insert_self _ _)
        have hx_n2 : x ∉ T₁.U₂ := fun hm ↦ Finset.disjoint_left.mp T₁.hU_disjS (show x ∈ T₁.U₁ ∪ T₁.U₂ ∪ T₁.U₃ by simp [hm]) (by rw [← hTu1_1]; exact Finset.mem_insert_self _ _)
        have hx_n3 : x ∉ T₁.U₃ := fun hm ↦ Finset.disjoint_left.mp T₁.hU_disjS (show x ∈ T₁.U₁ ∪ T₁.U₂ ∪ T₁.U₃ by simp [hm]) (by rw [← hTu1_1]; exact Finset.mem_insert_self _ _)
        refine (hcallW hdegW_sw hdegU_sw hHbr_sw T_sw hms.1 hms.2.1 hms.2.2
          (by simp [T_sw, trisectorOfIso, isoU, bicBoth_swapU_iso, hTu1_1, x])
          (by simp [T_sw, trisectorOfIso, isoU, bicBoth_swapU_iso, hTw1_1, y])
          (hmapW T₁.W₁ u₂ (hW1_eq ▸ ha1)) ?_ (hmapW T₁.W₂ u₁ (hW2_eq ▸ ha2)) ?_
          (hmapW T₁.W₃ u₂ (hW3_eq ▸ ha3)) ?_)
        · cases iw <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hb1 ⊢
          · exact hmapU T₁.U₁ w₂.1 hx_n1 (hU1_eq ▸ hb1)
          · exact hmapU T₁.U₁ w₁.1 hx_n1 (hU1_eq ▸ hb1)
        · cases iw <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hb2 ⊢
          · exact hmapU T₁.U₂ w₁.1 hx_n2 (hU2_eq ▸ hb2)
          · exact hmapU T₁.U₂ w₂.1 hx_n2 (hU2_eq ▸ hb2)
        · cases iw <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hb3 ⊢
          · exact hmapU T₁.U₃ w₁.1 hx_n3 (hU3_eq ▸ hb3)
          · exact hmapU T₁.U₃ w₂.1 hx_n3 (hU3_eq ▸ hb3)
      · simp only [↓reduceIte, bu1, bu2, bw1, bw2, decide_eq_true_eq] at ha1 hb1 ha2 hb2 ha3 hb3
        refine (hcallW hdegW hdegU hHbr T₁ hms1.1 hms1.2.1 hms1.2.2 hTu1_1 hTw1_1
          (hW1_eq ▸ ha1) ?_ (hW2_eq ▸ ha2) ?_ (hW3_eq ▸ ha3) ?_)
        · cases iw <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hb1 ⊢ <;> exact hU1_eq ▸ hb1
        · cases iw <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hb2 ⊢ <;> exact hU2_eq ▸ hb2
        · cases iw <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hb3 ⊢ <;> exact hU3_eq ▸ hb3
    · -- Branch 3: Case 9 on U-side (u_i avoids all 3 sides, w₁ in s1, w₂ in s2)
      let T₁ := trisectorPerm3 T₀ s1 s2
      have hms1 := trisectorPerm3_pieces h1 h2 h3 s1 s2
      have hTu1_1 : T₁.u₁ = x := (trisectorPerm3_u₁ T₀ s1 s2).trans hTu1
      have hTw1_1 : T₁.w₁ = y := (trisectorPerm3_w₁ T₀ s1 s2).trans hTw1
      have hU1_eq : T₁.U₁ = Uk s1 := by dsimp only [T₁, Uk]; exact trisectorPerm3_U₁ T₀ h12
      have hU2_eq : T₁.U₂ = Uk s2 := by dsimp only [T₁, Uk]; exact trisectorPerm3_U₂ T₀ h12
      simp only [bw1, bw2, decide_eq_true_eq] at hw1s1 hw2s2
      cases iu
      · -- u₂ avoids all 3 sides → swap u₁ ↔ u₂!
        have hno_all : ∀ k : Fin 3, ∀ w ∈ Wk k, ¬ G.adj u₂ w.1.1 := fun k ↦ by
          have h := hno_u k; simp only [Bool.false_eq_true, ↓reduceIte, bu2, Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and] at h; exact h
        let isoU := bicBoth_swapU_iso (hu₀ := hu₀) (w₁ := w₁) (w₂ := w₂) hdegW
        have hdegW_sw : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₂ u₁ :=
          ⟨hdegW.1.symm, fun u ↦ (hdegW.2 u).trans or_comm⟩
        have hdegU_sw := hasDegTwoU_swapU hdegW hdegU
        have hHbr_sw := isBrace_of_iso isoU hHbr
        let T_sw := trisectorOfIso isoU T₁
        have hms := trisector_pieces_of_iso isoU hms1.1 hms1.2.1 hms1.2.2
        have hno1 : ∀ w ∈ T_sw.W₁, ¬ G.adj u₂ w.1.1 := fun w hw ↦ by
          rcases Finset.mem_map.mp hw with ⟨b, hb, rfl⟩
          have : b ∈ Wk 0 ∨ b ∈ Wk 1 ∨ b ∈ Wk 2 := by first | exact (trisectorPerm3_W_mem T₀ s1 s2).1 b hb | exact (trisectorPerm3_W_mem T₀ s1 s2).2.1 b hb | exact (trisectorPerm3_W_mem T₀ s1 s2).2.2 b hb
          rcases this with h | h | h <;> [exact hno_all 0 b h; exact hno_all 1 b h; exact hno_all 2 b h]
        have hno2 : ∀ w ∈ T_sw.W₂, ¬ G.adj u₂ w.1.1 := fun w hw ↦ by
          rcases Finset.mem_map.mp hw with ⟨b, hb, rfl⟩
          have : b ∈ Wk 0 ∨ b ∈ Wk 1 ∨ b ∈ Wk 2 := by first | exact (trisectorPerm3_W_mem T₀ s1 s2).1 b hb | exact (trisectorPerm3_W_mem T₀ s1 s2).2.1 b hb | exact (trisectorPerm3_W_mem T₀ s1 s2).2.2 b hb
          rcases this with h | h | h <;> [exact hno_all 0 b h; exact hno_all 1 b h; exact hno_all 2 b h]
        have hno3 : ∀ w ∈ T_sw.W₃, ¬ G.adj u₂ w.1.1 := fun w hw ↦ by
          rcases Finset.mem_map.mp hw with ⟨b, hb, rfl⟩
          have : b ∈ Wk 0 ∨ b ∈ Wk 1 ∨ b ∈ Wk 2 := by first | exact (trisectorPerm3_W_mem T₀ s1 s2).1 b hb | exact (trisectorPerm3_W_mem T₀ s1 s2).2.1 b hb | exact (trisectorPerm3_W_mem T₀ s1 s2).2.2 b hb
          rcases this with h | h | h <;> [exact hno_all 0 b h; exact hno_all 1 b h; exact hno_all 2 b h]
        have hTu1_sw : T_sw.u₁ = ⟨⟨u₂, hdegW_sw.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW_sw (congrArg Subtype.val h).symm⟩ := by
          simp [T_sw, trisectorOfIso, isoU, bicBoth_swapU_iso, hTu1_1, x]
        have hTw1_sw : T_sw.w₁ = ⟨w₁, hdegU_sw.1⟩ := by
          simp [T_sw, trisectorOfIso, isoU, bicBoth_swapU_iso, hTw1_1, y]
        have hadj_pair := bicBoth_u1_adj_w2_and_y h5 hGbr hadj hdegW_sw hdegU_sw T_sw hTw1_sw hno1 hno2 hno3
        have hx_n1 : x ∉ T₁.U₁ := fun hm ↦ Finset.disjoint_left.mp T₁.hU_disjS (show x ∈ T₁.U₁ ∪ T₁.U₂ ∪ T₁.U₃ by simp [hm]) (by rw [← hTu1_1]; exact Finset.mem_insert_self _ _)
        have hx_n2 : x ∉ T₁.U₂ := fun hm ↦ Finset.disjoint_left.mp T₁.hU_disjS (show x ∈ T₁.U₁ ∪ T₁.U₂ ∪ T₁.U₃ by simp [hm]) (by rw [← hTu1_1]; exact Finset.mem_insert_self _ _)
        have hew1 : ∃ u ∈ T_sw.U₁, G.adj u.1.1 w₁.1 := by
          rcases hU1_eq ▸ hw1s1 with ⟨u, hu, hadju⟩
          have hne : u.1.1 ≠ u₁ := fun h ↦ hx_n1 (by have : u = x := Subtype.ext (Subtype.ext h); rwa [← this])
          exact ⟨isoU.eU u, Finset.mem_map.mpr ⟨u, hu, rfl⟩, by simpa [isoU, bicBoth_swapU_iso, hne] using hadju⟩
        have hew2 : ∃ u ∈ T_sw.U₂, G.adj u.1.1 w₂.1 := by
          rcases hU2_eq ▸ hw2s2 with ⟨u, hu, hadju⟩
          have hne : u.1.1 ≠ u₁ := fun h ↦ hx_n2 (by have : u = x := Subtype.ext (Subtype.ext h); rwa [← this])
          exact ⟨isoU.eU u, Finset.mem_map.mpr ⟨u, hu, rfl⟩, by simpa [isoU, bicBoth_swapU_iso, hne] using hadju⟩
        exact False.elim (hcontra_bothCut_case9 h5 hGbr hpf hadj hdegW_sw hdegU_sw hHbr_sw T_sw
          hms.1 hms.2.1 hms.2.2 hTu1_sw hTw1_sw hno1 hno2 hno3 hadj_pair.1 hadj_pair.2 hew1 hew2)
      · -- u₁ avoids all 3 sides directly!
        have hno_all : ∀ k : Fin 3, ∀ w ∈ Wk k, ¬ G.adj u₁ w.1.1 := fun k ↦ by
          have h := hno_u k; simp only [↓reduceIte, bu1, Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and] at h; exact h
        have hno1 : ∀ w ∈ T₁.W₁, ¬ G.adj u₁ w.1.1 := fun w hw ↦ by
          have : w ∈ Wk 0 ∨ w ∈ Wk 1 ∨ w ∈ Wk 2 := by first | exact (trisectorPerm3_W_mem T₀ s1 s2).1 w hw | exact (trisectorPerm3_W_mem T₀ s1 s2).2.1 w hw | exact (trisectorPerm3_W_mem T₀ s1 s2).2.2 w hw
          rcases this with h | h | h <;> [exact hno_all 0 w h; exact hno_all 1 w h; exact hno_all 2 w h]
        have hno2 : ∀ w ∈ T₁.W₂, ¬ G.adj u₁ w.1.1 := fun w hw ↦ by
          have : w ∈ Wk 0 ∨ w ∈ Wk 1 ∨ w ∈ Wk 2 := by first | exact (trisectorPerm3_W_mem T₀ s1 s2).1 w hw | exact (trisectorPerm3_W_mem T₀ s1 s2).2.1 w hw | exact (trisectorPerm3_W_mem T₀ s1 s2).2.2 w hw
          rcases this with h | h | h <;> [exact hno_all 0 w h; exact hno_all 1 w h; exact hno_all 2 w h]
        have hno3 : ∀ w ∈ T₁.W₃, ¬ G.adj u₁ w.1.1 := fun w hw ↦ by
          have : w ∈ Wk 0 ∨ w ∈ Wk 1 ∨ w ∈ Wk 2 := by first | exact (trisectorPerm3_W_mem T₀ s1 s2).1 w hw | exact (trisectorPerm3_W_mem T₀ s1 s2).2.1 w hw | exact (trisectorPerm3_W_mem T₀ s1 s2).2.2 w hw
          rcases this with h | h | h <;> [exact hno_all 0 w h; exact hno_all 1 w h; exact hno_all 2 w h]
        have hadj_pair := bicBoth_u1_adj_w2_and_y h5 hGbr hadj hdegW hdegU T₁ hTw1_1 hno1 hno2 hno3
        exact False.elim (hcontra_bothCut_case9 h5 hGbr hpf hadj hdegW hdegU hHbr T₁
          hms1.1 hms1.2.1 hms1.2.2 hTu1_1 hTw1_1 hno1 hno2 hno3 hadj_pair.1 hadj_pair.2
          (hU1_eq ▸ hw1s1) (hU2_eq ▸ hw2s2))
    · -- Branch 4: Case 9 on W-side → dualize G to G.dual and invoke hcontra_bothCut_case9!
      let isoD := bicBoth_dual_iso hadj hdegW hdegU
      have hdegW_D := hasDegTwoW_dual hadj hdegW hdegU
      have hdegU_D := hasDegTwoU_dual (hu₀ := hu₀) (w₁ := w₁) (w₂ := w₂) hadj hdegW
      have h5D : 5 ≤ Fintype.card W := by rw [← hGbr.1]; exact h5
      have hGbrD : G.dual.IsBrace := isBrace_dual hGbr
      have hpfD : HasBipartitePfaffianSigning G.dual := hasBipartitePfaffianSigning_dual.mp hpf
      have hHbrD := isBrace_of_iso isoD (isBrace_dual hHbr)
      let T₁ := trisectorPerm3 T₀ s1 s2
      have hms1 := trisectorPerm3_pieces h1 h2 h3 s1 s2
      have hTu1_1 : T₁.u₁ = x := (trisectorPerm3_u₁ T₀ s1 s2).trans hTu1
      have hTw1_1 : T₁.w₁ = y := (trisectorPerm3_w₁ T₀ s1 s2).trans hTw1
      have hW1_eq : T₁.W₁ = Wk s1 := by dsimp only [T₁, Wk]; exact trisectorPerm3_W₁ T₀ h12
      have hW2_eq : T₁.W₂ = Wk s2 := by dsimp only [T₁, Wk]; exact trisectorPerm3_W₂ T₀ h12
      let T_D := trisectorOfIso isoD T₁.dual
      have hmsD0 := trisector_pieces_of_dual hms1.1 hms1.2.1 hms1.2.2
      have hmsD := trisector_pieces_of_iso isoD hmsD0.1 hmsD0.2.1 hmsD0.2.2
      simp only [bu1, bu2, decide_eq_true_eq] at hu1s1 hu2s2
      have hTu1_D : T_D.u₁ = ⟨⟨w₁.1, hdegW_D.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW_D (congrArg Subtype.val h).symm⟩ := by
        simp [T_D, trisectorOfIso, Trisector.dual, isoD, bicBoth_dual_iso, hTw1_1, y]
      have hTw1_D : T_D.w₁ = ⟨⟨u₁, (u0_ne_u1_of_degW hdegW).symm⟩, hdegU_D.1⟩ := by
        simp [T_D, trisectorOfIso, Trisector.dual, isoD, bicBoth_dual_iso, hTu1_1, x]
      cases iw
      · -- w₂ avoids all 3 sides → swap w₁ ↔ w₂ on G.dual!
        have hno_all : ∀ k : Fin 3, ∀ u ∈ Uk k, ¬ G.adj u.1.1 w₂.1 := fun k ↦ by
          have h := hno_w k; simp only [Bool.false_eq_true, ↓reduceIte, bw2, Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and] at h; exact h
        let isoUD := bicBoth_swapU_iso (hu₀ := w₂.2.symm)
          (w₁ := ⟨u₁, (u0_ne_u1_of_degW hdegW).symm⟩) (w₂ := ⟨u₂, hu₀.symm⟩) hdegW_D
        have hdegW_Dsw : HasDegTwoW (deleteEdge G.dual w₀ u₀) u₀ w₂.1 w₁.1 :=
          ⟨hdegW_D.1.symm, fun w ↦ (hdegW_D.2 w).trans or_comm⟩
        have hdegU_Dsw := hasDegTwoU_swapU hdegW_D hdegU_D
        have hHbr_Dsw := isBrace_of_iso isoUD hHbrD
        let T_Dsw := trisectorOfIso isoUD T_D
        have hmsDsw := trisector_pieces_of_iso isoUD hmsD.1 hmsD.2.1 hmsD.2.2
        have hno1 : ∀ u ∈ T_Dsw.W₁, ¬ G.dual.adj w₂.1 u.1.1 := fun u hu ↦ by
          rcases Finset.mem_map.mp hu with ⟨a, ha, rfl⟩
          rcases Finset.mem_map.mp ha with ⟨a0, ha0, rfl⟩
          have : a0 ∈ Uk 0 ∨ a0 ∈ Uk 1 ∨ a0 ∈ Uk 2 := by first | exact (trisectorPerm3_U_mem T₀ s1 s2).1 a0 ha0 | exact (trisectorPerm3_U_mem T₀ s1 s2).2.1 a0 ha0 | exact (trisectorPerm3_U_mem T₀ s1 s2).2.2 a0 ha0
          rcases this with h | h | h <;> [exact hno_all 0 a0 h; exact hno_all 1 a0 h; exact hno_all 2 a0 h]
        have hno2 : ∀ u ∈ T_Dsw.W₂, ¬ G.dual.adj w₂.1 u.1.1 := fun u hu ↦ by
          rcases Finset.mem_map.mp hu with ⟨a, ha, rfl⟩
          rcases Finset.mem_map.mp ha with ⟨a0, ha0, rfl⟩
          have : a0 ∈ Uk 0 ∨ a0 ∈ Uk 1 ∨ a0 ∈ Uk 2 := by first | exact (trisectorPerm3_U_mem T₀ s1 s2).1 a0 ha0 | exact (trisectorPerm3_U_mem T₀ s1 s2).2.1 a0 ha0 | exact (trisectorPerm3_U_mem T₀ s1 s2).2.2 a0 ha0
          rcases this with h | h | h <;> [exact hno_all 0 a0 h; exact hno_all 1 a0 h; exact hno_all 2 a0 h]
        have hno3 : ∀ u ∈ T_Dsw.W₃, ¬ G.dual.adj w₂.1 u.1.1 := fun u hu ↦ by
          rcases Finset.mem_map.mp hu with ⟨a, ha, rfl⟩
          rcases Finset.mem_map.mp ha with ⟨a0, ha0, rfl⟩
          have : a0 ∈ Uk 0 ∨ a0 ∈ Uk 1 ∨ a0 ∈ Uk 2 := by first | exact (trisectorPerm3_U_mem T₀ s1 s2).1 a0 ha0 | exact (trisectorPerm3_U_mem T₀ s1 s2).2.1 a0 ha0 | exact (trisectorPerm3_U_mem T₀ s1 s2).2.2 a0 ha0
          rcases this with h | h | h <;> [exact hno_all 0 a0 h; exact hno_all 1 a0 h; exact hno_all 2 a0 h]
        have hTu1_Dsw : T_Dsw.u₁ = ⟨⟨w₂.1, hdegW_Dsw.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW_Dsw (congrArg Subtype.val h).symm⟩ := by
          simp [T_Dsw, trisectorOfIso, isoUD, bicBoth_swapU_iso, hTu1_D]
        have hTw1_Dsw : T_Dsw.w₁ = ⟨⟨u₁, (u0_ne_u1_of_degW hdegW).symm⟩, hdegU_Dsw.1⟩ := by
          simp [T_Dsw, trisectorOfIso, isoUD, bicBoth_swapU_iso, hTw1_D]
        have hadj_pair := bicBoth_u1_adj_w2_and_y h5D hGbrD hadj hdegW_Dsw hdegU_Dsw T_Dsw hTw1_Dsw hno1 hno2 hno3
        have hy_n1 : y ∉ T₁.W₁ := fun hm ↦ Finset.disjoint_left.mp T₁.hW_disjS (show y ∈ T₁.W₁ ∪ T₁.W₂ ∪ T₁.W₃ by simp [hm]) (by rw [← hTw1_1]; exact Finset.mem_insert_self _ _)
        have hy_n2 : y ∉ T₁.W₂ := fun hm ↦ Finset.disjoint_left.mp T₁.hW_disjS (show y ∈ T₁.W₁ ∪ T₁.W₂ ∪ T₁.W₃ by simp [hm]) (by rw [← hTw1_1]; exact Finset.mem_insert_self _ _)
        have heu1 : ∃ w ∈ T_Dsw.U₁, G.dual.adj w.1.1 u₁ := by
          rcases hW1_eq ▸ hu1s1 with ⟨w, hw, hadjw⟩
          have hne : w.1.1 ≠ w₁.1 := fun h ↦ hy_n1 (by have : w = y := Subtype.ext (Subtype.ext h); rwa [← this])
          refine ⟨isoUD.eU (isoD.eU w), Finset.mem_map.mpr ⟨isoD.eU w, Finset.mem_map.mpr ⟨w, hw, rfl⟩, rfl⟩, ?_⟩
          simpa [BipGraph.dual, isoUD, bicBoth_swapU_iso, isoD, bicBoth_dual_iso, hne] using hadjw
        have heu2 : ∃ w ∈ T_Dsw.U₂, G.dual.adj w.1.1 u₂ := by
          rcases hW2_eq ▸ hu2s2 with ⟨w, hw, hadjw⟩
          have hne : w.1.1 ≠ w₁.1 := fun h ↦ hy_n2 (by have : w = y := Subtype.ext (Subtype.ext h); rwa [← this])
          refine ⟨isoUD.eU (isoD.eU w), Finset.mem_map.mpr ⟨isoD.eU w, Finset.mem_map.mpr ⟨w, hw, rfl⟩, rfl⟩, ?_⟩
          simpa [BipGraph.dual, isoUD, bicBoth_swapU_iso, isoD, bicBoth_dual_iso, hne] using hadjw
        exact False.elim (hcontra_bothCut_case9 h5D hGbrD hpfD hadj hdegW_Dsw hdegU_Dsw hHbr_Dsw T_Dsw
          hmsDsw.1 hmsDsw.2.1 hmsDsw.2.2 hTu1_Dsw hTw1_Dsw hno1 hno2 hno3 hadj_pair.1 hadj_pair.2 heu1 heu2)
      · -- w₁ avoids all 3 sides directly on G.dual!
        have hno_all : ∀ k : Fin 3, ∀ u ∈ Uk k, ¬ G.adj u.1.1 w₁.1 := fun k ↦ by
          have h := hno_w k; simp only [↓reduceIte, bw1, Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and] at h; exact h
        have hno1 : ∀ u ∈ T_D.W₁, ¬ G.dual.adj w₁.1 u.1.1 := fun u hu ↦ by
          rcases Finset.mem_map.mp hu with ⟨a0, ha0, rfl⟩
          have : a0 ∈ Uk 0 ∨ a0 ∈ Uk 1 ∨ a0 ∈ Uk 2 := by first | exact (trisectorPerm3_U_mem T₀ s1 s2).1 a0 ha0 | exact (trisectorPerm3_U_mem T₀ s1 s2).2.1 a0 ha0 | exact (trisectorPerm3_U_mem T₀ s1 s2).2.2 a0 ha0
          rcases this with h | h | h <;> [exact hno_all 0 a0 h; exact hno_all 1 a0 h; exact hno_all 2 a0 h]
        have hno2 : ∀ u ∈ T_D.W₂, ¬ G.dual.adj w₁.1 u.1.1 := fun u hu ↦ by
          rcases Finset.mem_map.mp hu with ⟨a0, ha0, rfl⟩
          have : a0 ∈ Uk 0 ∨ a0 ∈ Uk 1 ∨ a0 ∈ Uk 2 := by first | exact (trisectorPerm3_U_mem T₀ s1 s2).1 a0 ha0 | exact (trisectorPerm3_U_mem T₀ s1 s2).2.1 a0 ha0 | exact (trisectorPerm3_U_mem T₀ s1 s2).2.2 a0 ha0
          rcases this with h | h | h <;> [exact hno_all 0 a0 h; exact hno_all 1 a0 h; exact hno_all 2 a0 h]
        have hno3 : ∀ u ∈ T_D.W₃, ¬ G.dual.adj w₁.1 u.1.1 := fun u hu ↦ by
          rcases Finset.mem_map.mp hu with ⟨a0, ha0, rfl⟩
          have : a0 ∈ Uk 0 ∨ a0 ∈ Uk 1 ∨ a0 ∈ Uk 2 := by first | exact (trisectorPerm3_U_mem T₀ s1 s2).1 a0 ha0 | exact (trisectorPerm3_U_mem T₀ s1 s2).2.1 a0 ha0 | exact (trisectorPerm3_U_mem T₀ s1 s2).2.2 a0 ha0
          rcases this with h | h | h <;> [exact hno_all 0 a0 h; exact hno_all 1 a0 h; exact hno_all 2 a0 h]
        have hadj_pair := bicBoth_u1_adj_w2_and_y h5D hGbrD hadj hdegW_D hdegU_D T_D hTw1_D hno1 hno2 hno3
        have heu1 : ∃ w ∈ T_D.U₁, G.dual.adj w.1.1 u₁ := by
          rcases hW1_eq ▸ hu1s1 with ⟨w, hw, hadjw⟩
          exact ⟨isoD.eU w, Finset.mem_map.mpr ⟨w, hw, rfl⟩, hadjw⟩
        have heu2 : ∃ w ∈ T_D.U₂, G.dual.adj w.1.1 u₂ := by
          rcases hW2_eq ▸ hu2s2 with ⟨w, hw, hadjw⟩
          exact ⟨isoD.eU w, Finset.mem_map.mpr ⟨w, hw, rfl⟩, hadjw⟩
        exact False.elim (hcontra_bothCut_case9 h5D hGbrD hpfD hadj hdegW_D hdegU_D hHbrD T_D
          hmsD.1 hmsD.2.1 hmsD.2.2 hTu1_D hTw1_D hno1 hno2 hno3 hadj_pair.1 hadj_pair.2 heu1 heu2)
  -- Main dispatch on the positions of x and y in T!
  have hx_cov : x ∈ T.U₁ ∪ T.U₂ ∪ T.U₃ ∪ {T.u₁, T.u₂} := by rw [T.hU_cover]; exact Finset.mem_univ x
  have hy_cov : y ∈ T.W₁ ∪ T.W₂ ∪ T.W₃ ∪ {T.w₁, T.w₂} := by rw [T.hW_cover]; exact Finset.mem_univ y
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx_cov hy_cov
  -- Helper: given x ∈ T₀.U₁ and y ∈ T₀.W₁ ∪ T₀.W₂ ∪ T₀.W₃ ∪ {T₀.w₁, T₀.w₂}
  have hdispatch_xU1 : ∀ (T₀ : Trisector H),
      HasMatchingMinor T₀.piece1 H → HasMatchingMinor T₀.piece2 H → HasMatchingMinor T₀.piece3 H →
      x ∈ T₀.U₁ →
      ∃ T' : Trisector G, HasMatchingMinor T'.piece1 G ∧ HasMatchingMinor T'.piece2 G ∧ HasMatchingMinor T'.piece3 G := by
    intro T₀ h1 h2 h3 hx1
    have hyc : y ∈ T₀.W₁ ∪ T₀.W₂ ∪ T₀.W₃ ∪ {T₀.w₁, T₀.w₂} := by rw [T₀.hW_cover]; exact Finset.mem_univ y
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hyc
    rcases hyc with ((hy1 | hy2) | hy3) | (hyw1 | hyw2)
    · -- Both in side 1 → direct lift!
      exact trisector_lift_bicBoth_to_side1_gen hGbr hpf hadj hdegW hdegU hHbr T₀ h1 h2 h3
        (Finset.disjoint_left.mp T₀.hU_disj12 hx1) (Finset.disjoint_left.mp T₀.hU_disj13 hx1)
        (Finset.disjoint_left.mp T₀.hW_disj12 hy1) (Finset.disjoint_left.mp T₀.hW_disj13 hy1)
        (Or.inl (hxU1_no_u2 T₀ hx1)) (Or.inl (hyW1_no_w2 T₀ hy1))
    · -- x ∈ U₁, y ∈ W₂ → hcontra_diff!
      exact False.elim (hcontra_diff h5 hGbr hpf hadj hdegW hdegU hHbr T₀ h1 h2 h3 hx1 hy2)
    · -- x ∈ U₁, y ∈ W₃ → swap sides 2 & 3 → hcontra_diff!
      have hms := trisector_pieces_of_swap23 h1 h2 h3
      exact False.elim (hcontra_diff h5 hGbr hpf hadj hdegW hdegU hHbr (trisectorSwap23 T₀)
        hms.1 hms.2.1 hms.2.2 hx1 hy3)
    · -- x ∈ U₁, y = T₀.w₁ → dualize and call honeCut (Wait: we can call hcontra_oneCut on G.dual directly!)
      let isoD := bicBoth_dual_iso hadj hdegW hdegU
      have hdegW_D := hasDegTwoW_dual hadj hdegW hdegU
      have hdegU_D := hasDegTwoU_dual (hu₀ := hu₀) (w₁ := w₁) (w₂ := w₂) hadj hdegW
      have h5D : 5 ≤ Fintype.card W := by rw [← hGbr.1]; exact h5
      have hGbrD : G.dual.IsBrace := isBrace_dual hGbr
      have hpfD : HasBipartitePfaffianSigning G.dual := hasBipartitePfaffianSigning_dual.mp hpf
      have hHbrD := isBrace_of_iso isoD (isBrace_dual hHbr)
      -- Put side 1 into side 3 via T₀.rot
      let T_r := T₀.rot
      have hms_r : HasMatchingMinor T_r.piece1 H ∧ HasMatchingMinor T_r.piece2 H ∧ HasMatchingMinor T_r.piece3 H := ⟨h2, h3, h1⟩
      let T_D := trisectorOfIso isoD T_r.dual
      have hmsD0 := trisector_pieces_of_dual hms_r.1 hms_r.2.1 hms_r.2.2
      have hmsD := trisector_pieces_of_iso isoD hmsD0.1 hmsD0.2.1 hmsD0.2.2
      -- Now on G.dual, T_D.u₁ = y_D and x_D ∈ T_D.W₃!
      -- Either direct lift to side 1 of T₀ (if w₁ or w₂ avoids T₀.U₂ ∪ T₀.U₃) or hcontra_oneCut on G.dual!
      by_cases hw2_av : (∀ u ∈ T₀.U₂, ¬ G.adj u.1.1 w₂.1) ∧ (∀ u ∈ T₀.U₃, ¬ G.adj u.1.1 w₂.1)
      · exact trisector_lift_bicBoth_to_side1_gen hGbr hpf hadj hdegW hdegU hHbr T₀ h1 h2 h3
          (Finset.disjoint_left.mp T₀.hU_disj12 hx1) (Finset.disjoint_left.mp T₀.hU_disj13 hx1)
          (fun hm ↦ Finset.disjoint_left.mp T₀.hW_disjS (show y ∈ T₀.W₁ ∪ T₀.W₂ ∪ T₀.W₃ by simp [y, hm]) (by rw [hyw1]; exact Finset.mem_insert_self _ _))
          (fun hm ↦ Finset.disjoint_left.mp T₀.hW_disjS (show y ∈ T₀.W₁ ∪ T₀.W₂ ∪ T₀.W₃ by simp [y, hm]) (by rw [hyw1]; exact Finset.mem_insert_self _ _))
          (Or.inl (hxU1_no_u2 T₀ hx1)) (Or.inl hw2_av)
      · by_cases hw1_av : (∀ u ∈ T₀.U₂, ¬ G.adj u.1.1 w₁.1) ∧ (∀ u ∈ T₀.U₃, ¬ G.adj u.1.1 w₁.1)
        · exact trisector_lift_bicBoth_to_side1_gen hGbr hpf hadj hdegW hdegU hHbr T₀ h1 h2 h3
            (Finset.disjoint_left.mp T₀.hU_disj12 hx1) (Finset.disjoint_left.mp T₀.hU_disj13 hx1)
            (fun hm ↦ Finset.disjoint_left.mp T₀.hW_disjS (show y ∈ T₀.W₁ ∪ T₀.W₂ ∪ T₀.W₃ by simp [y, hm]) (by rw [hyw1]; exact Finset.mem_insert_self _ _))
            (fun hm ↦ Finset.disjoint_left.mp T₀.hW_disjS (show y ∈ T₀.W₁ ∪ T₀.W₂ ∪ T₀.W₃ by simp [y, hm]) (by rw [hyw1]; exact Finset.mem_insert_self _ _))
            (Or.inl (hxU1_no_u2 T₀ hx1)) (Or.inr hw1_av)
        · have hTu1_D : T_D.u₁ = ⟨⟨w₁.1, hdegW_D.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW_D (congrArg Subtype.val h).symm⟩ := by
            simp [T_D, T_r, trisectorOfIso, Trisector.dual, Trisector.rot, isoD, bicBoth_dual_iso, hyw1.symm, y]
          have hx3_D : (⟨⟨u₁, (u0_ne_u1_of_degW hdegW).symm⟩, hdegU_D.1⟩ : _) ∈ T_D.W₃ :=
            Finset.mem_map.mpr ⟨x, hx1, by simp [isoD, bicBoth_dual_iso, x]⟩
          have hU2_ex : ∃ u ∈ T₀.U₂, G.adj u.1.1 w₁.1 ∨ G.adj u.1.1 w₂.1 := by
            have hH4D : 4 ≤ Fintype.card {w : {w : W // w ≠ w₀} // w ≠ w₂} := by rw [← hHbr.1]; exact hH4
            rcases trisector_u1_has_neighbor_in_W1 (isBrace_dual hHbr) hH4D T₀.dual.rot with ⟨u, hu, hadjH⟩
            change H.adj u T₀.w₁ at hadjH
            rw [← hyw1, bicBoth_adj_iff hdegW] at hadjH
            have hux : u ≠ x := fun heq ↦ Finset.disjoint_left.mp T₀.hU_disj12 hx1 (heq ▸ hu)
            have hu1 : u.1.1 ≠ u₁ := fun h ↦ hux (Subtype.ext (Subtype.ext h))
            simp only [y, ↓reduceIte, hu1] at hadjH
            exact ⟨u, hu, hadjH⟩
          have hU3_ex : ∃ u ∈ T₀.U₃, G.adj u.1.1 w₁.1 ∨ G.adj u.1.1 w₂.1 := by
            have hH4D : 4 ≤ Fintype.card {w : {w : W // w ≠ w₀} // w ≠ w₂} := by rw [← hHbr.1]; exact hH4
            rcases trisector_u1_has_neighbor_in_W1 (isBrace_dual hHbr) hH4D T₀.dual.rot.rot with ⟨u, hu, hadjH⟩
            change H.adj u T₀.w₁ at hadjH
            rw [← hyw1, bicBoth_adj_iff hdegW] at hadjH
            have hux : u ≠ x := fun heq ↦ Finset.disjoint_left.mp T₀.hU_disj13 hx1 (heq ▸ hu)
            have hu1 : u.1.1 ≠ u₁ := fun h ↦ hux (Subtype.ext (Subtype.ext h))
            simp only [y, ↓reduceIte, hu1] at hadjH
            exact ⟨u, hu, hadjH⟩
          by_cases h11 : ∃ u ∈ T₀.U₂, G.adj u.1.1 w₁.1
          · by_cases h22 : ∃ u ∈ T₀.U₃, G.adj u.1.1 w₂.1
            · rcases h11 with ⟨u, hu, hadju⟩; rcases h22 with ⟨v, hv, hadjv⟩
              exact False.elim (hcontra_oneCut h5D hGbrD hpfD hadj hdegW_D hdegU_D hHbrD T_D
                hmsD.1 hmsD.2.1 hmsD.2.2 hTu1_D hx3_D
                ⟨isoD.eW u, Finset.mem_map.mpr ⟨u, hu, rfl⟩, hadju⟩
                ⟨isoD.eW v, Finset.mem_map.mpr ⟨v, hv, rfl⟩, hadjv⟩)
            · have h21 : ∃ u ∈ T₀.U₂, G.adj u.1.1 w₂.1 := by
                by_contra hnot; exact hw2_av ⟨fun u hu hadju ↦ hnot ⟨u, hu, hadju⟩, fun u hu hadju ↦ h22 ⟨u, hu, hadju⟩⟩
              have h12 : ∃ u ∈ T₀.U₃, G.adj u.1.1 w₁.1 := by
                rcases hU3_ex with ⟨u, hu, h | h⟩; exact ⟨u, hu, h⟩; exact False.elim (h22 ⟨u, hu, h⟩)
              rcases h12 with ⟨u, hu, hadju⟩; rcases h21 with ⟨v, hv, hadjv⟩
              let T_Dsw := trisectorSwap23 T_D.rot
              have hms_sw := trisector_pieces_of_swap23 hmsD.2.1 hmsD.2.2 hmsD.1
              exact False.elim (hcontra_oneCut h5D hGbrD hpfD hadj hdegW_D hdegU_D hHbrD T_Dsw
                hms_sw.1 hms_sw.2.1 hms_sw.2.2 hTu1_D hx3_D
                ⟨isoD.eW u, Finset.mem_map.mpr ⟨u, hu, rfl⟩, hadju⟩
                ⟨isoD.eW v, Finset.mem_map.mpr ⟨v, hv, rfl⟩, hadjv⟩)
          · have h12 : ∃ u ∈ T₀.U₃, G.adj u.1.1 w₁.1 := by
              by_contra hnot; exact hw1_av ⟨fun u hu hadju ↦ h11 ⟨u, hu, hadju⟩, fun u hu hadju ↦ hnot ⟨u, hu, hadju⟩⟩
            have h21 : ∃ u ∈ T₀.U₂, G.adj u.1.1 w₂.1 := by
              rcases hU2_ex with ⟨u, hu, h | h⟩; exact False.elim (h11 ⟨u, hu, h⟩); exact ⟨u, hu, h⟩
            rcases h12 with ⟨u, hu, hadju⟩; rcases h21 with ⟨v, hv, hadjv⟩
            let T_Dsw := trisectorSwap23 T_D.rot
            have hms_sw := trisector_pieces_of_swap23 hmsD.2.1 hmsD.2.2 hmsD.1
            exact False.elim (hcontra_oneCut h5D hGbrD hpfD hadj hdegW_D hdegU_D hHbrD T_Dsw
              hms_sw.1 hms_sw.2.1 hms_sw.2.2 hTu1_D hx3_D
              ⟨isoD.eW u, Finset.mem_map.mpr ⟨u, hu, rfl⟩, hadju⟩
              ⟨isoD.eW v, Finset.mem_map.mpr ⟨v, hv, rfl⟩, hadjv⟩)
    · -- x ∈ U₁, y = T₀.w₂ → swap W-cut vertices and recurse!
      let T_sw := trisectorSwapW T₀
      have hms := trisector_pieces_of_swapW h1 h2 h3
      -- Now T_sw.w₁ = y and x ∈ T_sw.U₁!
      by_cases hw2_av : (∀ u ∈ T_sw.U₂, ¬ G.adj u.1.1 w₂.1) ∧ (∀ u ∈ T_sw.U₃, ¬ G.adj u.1.1 w₂.1)
      · exact trisector_lift_bicBoth_to_side1_gen hGbr hpf hadj hdegW hdegU hHbr T_sw hms.1 hms.2.1 hms.2.2
          (Finset.disjoint_left.mp T_sw.hU_disj12 hx1) (Finset.disjoint_left.mp T_sw.hU_disj13 hx1)
          (fun hm ↦ Finset.disjoint_left.mp T_sw.hW_disjS (show y ∈ T_sw.W₁ ∪ T_sw.W₂ ∪ T_sw.W₃ by simp [y, hm]) (by rw [show y = T_sw.w₁ from hyw2]; exact Finset.mem_insert_self _ _))
          (fun hm ↦ Finset.disjoint_left.mp T_sw.hW_disjS (show y ∈ T_sw.W₁ ∪ T_sw.W₂ ∪ T_sw.W₃ by simp [y, hm]) (by rw [show y = T_sw.w₁ from hyw2]; exact Finset.mem_insert_self _ _))
          (Or.inl (hxU1_no_u2 T_sw hx1)) (Or.inl hw2_av)
      · by_cases hw1_av : (∀ u ∈ T_sw.U₂, ¬ G.adj u.1.1 w₁.1) ∧ (∀ u ∈ T_sw.U₃, ¬ G.adj u.1.1 w₁.1)
        · exact trisector_lift_bicBoth_to_side1_gen hGbr hpf hadj hdegW hdegU hHbr T_sw hms.1 hms.2.1 hms.2.2
            (Finset.disjoint_left.mp T_sw.hU_disj12 hx1) (Finset.disjoint_left.mp T_sw.hU_disj13 hx1)
            (fun hm ↦ Finset.disjoint_left.mp T_sw.hW_disjS (show y ∈ T_sw.W₁ ∪ T_sw.W₂ ∪ T_sw.W₃ by simp [y, hm]) (by rw [show y = T_sw.w₁ from hyw2]; exact Finset.mem_insert_self _ _))
            (fun hm ↦ Finset.disjoint_left.mp T_sw.hW_disjS (show y ∈ T_sw.W₁ ∪ T_sw.W₂ ∪ T_sw.W₃ by simp [y, hm]) (by rw [show y = T_sw.w₁ from hyw2]; exact Finset.mem_insert_self _ _))
            (Or.inl (hxU1_no_u2 T_sw hx1)) (Or.inr hw1_av)
        · let isoD := bicBoth_dual_iso hadj hdegW hdegU
          have hdegW_D := hasDegTwoW_dual hadj hdegW hdegU
          have hdegU_D := hasDegTwoU_dual (hu₀ := hu₀) (w₁ := w₁) (w₂ := w₂) hadj hdegW
          have h5D : 5 ≤ Fintype.card W := by rw [← hGbr.1]; exact h5
          have hGbrD : G.dual.IsBrace := isBrace_dual hGbr
          have hpfD : HasBipartitePfaffianSigning G.dual := hasBipartitePfaffianSigning_dual.mp hpf
          have hHbrD := isBrace_of_iso isoD (isBrace_dual hHbr)
          let T_r := T_sw.rot
          let T_D := trisectorOfIso isoD T_r.dual
          have hmsD0 := trisector_pieces_of_dual hms.2.1 hms.2.2 hms.1
          have hmsD := trisector_pieces_of_iso isoD hmsD0.1 hmsD0.2.1 hmsD0.2.2
          have hTu1_D : T_D.u₁ = ⟨⟨w₁.1, hdegW_D.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW_D (congrArg Subtype.val h).symm⟩ := by
            simp [T_D, T_r, T_sw, trisectorSwapW, trisectorOfIso, Trisector.dual, Trisector.rot, isoD, bicBoth_dual_iso, hyw2.symm, y]
          have hx3_D : (⟨⟨u₁, (u0_ne_u1_of_degW hdegW).symm⟩, hdegU_D.1⟩ : _) ∈ T_D.W₃ :=
            Finset.mem_map.mpr ⟨x, hx1, by simp [isoD, bicBoth_dual_iso, x]⟩
          have hU2_ex : ∃ u ∈ T_sw.U₂, G.adj u.1.1 w₁.1 ∨ G.adj u.1.1 w₂.1 := by
            have hH4D : 4 ≤ Fintype.card {w : {w : W // w ≠ w₀} // w ≠ w₂} := by rw [← hHbr.1]; exact hH4
            rcases trisector_u1_has_neighbor_in_W1 (isBrace_dual hHbr) hH4D T_sw.dual.rot with ⟨u, hu, hadjH⟩
            change H.adj u T_sw.w₁ at hadjH
            rw [show T_sw.w₁ = y from hyw2.symm, bicBoth_adj_iff hdegW] at hadjH
            have hux : u ≠ x := fun heq ↦ Finset.disjoint_left.mp T_sw.hU_disj12 hx1 (heq ▸ hu)
            have hu1 : u.1.1 ≠ u₁ := fun h ↦ hux (Subtype.ext (Subtype.ext h))
            simp only [y, ↓reduceIte, hu1] at hadjH
            exact ⟨u, hu, hadjH⟩
          have hU3_ex : ∃ u ∈ T_sw.U₃, G.adj u.1.1 w₁.1 ∨ G.adj u.1.1 w₂.1 := by
            have hH4D : 4 ≤ Fintype.card {w : {w : W // w ≠ w₀} // w ≠ w₂} := by rw [← hHbr.1]; exact hH4
            rcases trisector_u1_has_neighbor_in_W1 (isBrace_dual hHbr) hH4D T_sw.dual.rot.rot with ⟨u, hu, hadjH⟩
            change H.adj u T_sw.w₁ at hadjH
            rw [show T_sw.w₁ = y from hyw2.symm, bicBoth_adj_iff hdegW] at hadjH
            have hux : u ≠ x := fun heq ↦ Finset.disjoint_left.mp T_sw.hU_disj13 hx1 (heq ▸ hu)
            have hu1 : u.1.1 ≠ u₁ := fun h ↦ hux (Subtype.ext (Subtype.ext h))
            simp only [y, ↓reduceIte, hu1] at hadjH
            exact ⟨u, hu, hadjH⟩
          by_cases h11 : ∃ u ∈ T_sw.U₂, G.adj u.1.1 w₁.1
          · by_cases h22 : ∃ u ∈ T_sw.U₃, G.adj u.1.1 w₂.1
            · rcases h11 with ⟨u, hu, hadju⟩; rcases h22 with ⟨v, hv, hadjv⟩
              exact False.elim (hcontra_oneCut h5D hGbrD hpfD hadj hdegW_D hdegU_D hHbrD T_D
                hmsD.1 hmsD.2.1 hmsD.2.2 hTu1_D hx3_D
                ⟨isoD.eW u, Finset.mem_map.mpr ⟨u, hu, rfl⟩, hadju⟩
                ⟨isoD.eW v, Finset.mem_map.mpr ⟨v, hv, rfl⟩, hadjv⟩)
            · have h21 : ∃ u ∈ T_sw.U₂, G.adj u.1.1 w₂.1 := by
                by_contra hnot; exact hw2_av ⟨fun u hu hadju ↦ hnot ⟨u, hu, hadju⟩, fun u hu hadju ↦ h22 ⟨u, hu, hadju⟩⟩
              have h12 : ∃ u ∈ T_sw.U₃, G.adj u.1.1 w₁.1 := by
                rcases hU3_ex with ⟨u, hu, h | h⟩; exact ⟨u, hu, h⟩; exact False.elim (h22 ⟨u, hu, h⟩)
              rcases h12 with ⟨u, hu, hadju⟩; rcases h21 with ⟨v, hv, hadjv⟩
              let T_Dsw := trisectorSwap23 T_D.rot
              have hms_sw := trisector_pieces_of_swap23 hmsD.2.1 hmsD.2.2 hmsD.1
              exact False.elim (hcontra_oneCut h5D hGbrD hpfD hadj hdegW_D hdegU_D hHbrD T_Dsw
                hms_sw.1 hms_sw.2.1 hms_sw.2.2 hTu1_D hx3_D
                ⟨isoD.eW u, Finset.mem_map.mpr ⟨u, hu, rfl⟩, hadju⟩
                ⟨isoD.eW v, Finset.mem_map.mpr ⟨v, hv, rfl⟩, hadjv⟩)
          · have h12 : ∃ u ∈ T_sw.U₃, G.adj u.1.1 w₁.1 := by
              by_contra hnot; exact hw1_av ⟨fun u hu hadju ↦ h11 ⟨u, hu, hadju⟩, fun u hu hadju ↦ hnot ⟨u, hu, hadju⟩⟩
            have h21 : ∃ u ∈ T_sw.U₂, G.adj u.1.1 w₂.1 := by
              rcases hU2_ex with ⟨u, hu, h | h⟩; exact False.elim (h11 ⟨u, hu, h⟩); exact ⟨u, hu, h⟩
            rcases h12 with ⟨u, hu, hadju⟩; rcases h21 with ⟨v, hv, hadjv⟩
            let T_Dsw := trisectorSwap23 T_D.rot
            have hms_sw := trisector_pieces_of_swap23 hmsD.2.1 hmsD.2.2 hmsD.1
            exact False.elim (hcontra_oneCut h5D hGbrD hpfD hadj hdegW_D hdegU_D hHbrD T_Dsw
              hms_sw.1 hms_sw.2.1 hms_sw.2.2 hTu1_D hx3_D
              ⟨isoD.eW u, Finset.mem_map.mpr ⟨u, hu, rfl⟩, hadju⟩
              ⟨isoD.eW v, Finset.mem_map.mpr ⟨v, hv, rfl⟩, hadjv⟩)
  -- Helper: given T₀.u₁ = x, dispatch on y!
  have hdispatch_xCut : ∀ (T₀ : Trisector H),
      HasMatchingMinor T₀.piece1 H → HasMatchingMinor T₀.piece2 H → HasMatchingMinor T₀.piece3 H →
      T₀.u₁ = x →
      ∃ T' : Trisector G, HasMatchingMinor T'.piece1 G ∧ HasMatchingMinor T'.piece2 G ∧ HasMatchingMinor T'.piece3 G := by
    intro T₀ h1 h2 h3 hTu1
    have hyc : y ∈ T₀.W₁ ∪ T₀.W₂ ∪ T₀.W₃ ∪ {T₀.w₁, T₀.w₂} := by rw [T₀.hW_cover]; exact Finset.mem_univ y
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hyc
    rcases hyc with ((hy1 | hy2) | hy3) | (hyw1 | hyw2)
    · exact honeCut T₀.rot h2 h3 h1 hTu1 hy1
    · exact honeCut T₀.rot.rot h3 h1 h2 hTu1 hy2
    · exact honeCut T₀ h1 h2 h3 hTu1 hy3
    · exact hbothCut T₀ h1 h2 h3 hTu1 hyw1.symm
    · have hms := trisector_pieces_of_swapW h1 h2 h3
      exact hbothCut (trisectorSwapW T₀) hms.1 hms.2.1 hms.2.2 hTu1 hyw2.symm
  rcases hx_cov with ((hx1 | hx2) | hx3) | (hxu1 | hxu2)
  · exact hdispatch_xU1 T hm1 hm2 hm3 hx1
  · exact hdispatch_xU1 T.rot hm2 hm3 hm1 hx2
  · exact hdispatch_xU1 T.rot.rot hm3 hm1 hm2 hx3
  · exact hdispatch_xCut T hm1 hm2 hm3 hxu1.symm
  · have hms := trisector_pieces_of_swapU hm1 hm2 hm3
    exact hdispatch_xCut (trisectorSwapU T) hms.1 hms.2.1 hms.2.2 hxu2.symm

end CaseAReduction
end MathLean.Erdos151.D5.BicBoth

-- === Merged from hbicBoth_caseA.lean ===
/-!
# Phase D5: Case A of hbicBoth_strong (Closing all 4 Case A Contradictions)

Proves:
1. `hcontra_bothCut_case9`
2. `hcontra_bothCut_m3` (returns `∃ T' : Trisector G, ...`)
3. `hcontra_oneCut`
4. `hcontra_diff`
and instantiates `hbicBoth_caseA_of_contras` to obtain unconditional `hbicBoth_caseA`.
-/

namespace MathLean.Erdos151.D5.BicBoth

open MathLean.Erdos151.C4
open MathLean.Erdos151.D1
open MathLean.Erdos151.D2
open MathLean.Erdos151.D3
open MathLean.Erdos151.D4
open MathLean.Erdos151.D5
open MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.BicW

section Helpers

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- A simple directed chain inside `S` under `f : U → W`:
`L[0] = s`, each step `G.adj L[i] (f L[i+1])`, all vertices in `S`, and `L.Nodup`. -/
structure FinChain (G : BipGraph U W) (f : U → W) (S : Finset U) (s : U) (L : List U) : Prop where
  nodup : L.Nodup
  hne : 0 < L.length
  head_eq : L[0]'hne = s
  mem_S : ∀ v ∈ L, v ∈ S
  step : ∀ (i : ℕ) (hi : i + 1 < L.length), G.adj (L[i]'(by omega)) (f (L[i + 1]'hi))

/-- If every closed subset `R ⊆ S` containing `s` meets `P`, then there is a `FinChain` from `s`
to some vertex satisfying `P`. -/
lemma exists_finChain_of_closed {G : BipGraph U W} {f : U → W} {S : Finset U} {s : U}
    (hs : s ∈ S) {P : U → Prop}
    (hclosed : ∀ R : Finset U, R ⊆ S → s ∈ R →
      (∀ u ∈ R, ∀ v ∈ S, G.adj u (f v) → v ∈ R) → ∃ u ∈ R, P u) :
    ∃ L : List U, ∃ hL : FinChain G f S s L, P (L[L.length - 1]'(Nat.sub_lt hL.hne zero_lt_one)) := by
  classical
  let R : Finset U := S.filter fun v ↦ ∃ L : List U, ∃ hL : FinChain G f S s L, L[L.length - 1]'(Nat.sub_lt hL.hne zero_lt_one) = v
  have hR_sub : R ⊆ S := Finset.filter_subset _ _
  have hsR : s ∈ R := by
    refine Finset.mem_filter.mpr ⟨hs, [s], ?_, by simp⟩
    exact ⟨by simp, by simp, by simp, by simp [hs], fun i hi ↦ by simp at hi⟩
  have hR_cl : ∀ u ∈ R, ∀ v ∈ S, G.adj u (f v) → v ∈ R := by
    intro u hu v hv hadj
    obtain ⟨_, L, hL, hlast⟩ := Finset.mem_filter.mp hu
    by_cases hvL : v ∈ L
    · -- Truncate L at v!
      have hi : L.idxOf v < L.length := List.idxOf_lt_length_iff.mpr hvL
      let L' := L.take (L.idxOf v + 1)
      have hL'len : L'.length = L.idxOf v + 1 := by
        simp [L', List.length_take]; omega
      refine Finset.mem_filter.mpr ⟨hv, L', ?_, ?_⟩
      · refine ⟨hL.nodup.take, by omega, ?_, fun x hx ↦ hL.mem_S x (List.mem_of_mem_take hx), ?_⟩
        · simp [L', List.getElem_take]; exact hL.head_eq
        · intro k hk
          have hk' : k + 1 < L.length := by omega
          simpa [L', List.getElem_take] using hL.step k hk'
      · have : L'[L'.length - 1]'(by omega) = L[L.idxOf v]'hi := by
          simp [L', hL'len, List.getElem_take]
        rw [this]; exact List.getElem_idxOf hi
    · -- Append v to L!
      let L' := L ++ [v]
      have hL'len : L'.length = L.length + 1 := by simp [L']
      refine Finset.mem_filter.mpr ⟨hv, L', ?_, ?_⟩
      · refine ⟨List.nodup_append.mpr ⟨hL.nodup, List.nodup_singleton v, fun x hx y hy heq ↦
          hvL (by rw [← List.mem_singleton.mp hy, ← heq]; exact hx)⟩, by omega, ?_, ?_, ?_⟩
        · simp only [L', List.getElem_append_left hL.hne]; exact hL.head_eq
        · intro x hx
          rcases List.mem_append.mp hx with h | h
          · exact hL.mem_S x h
          · rw [List.mem_singleton.mp h]; exact hv
        · intro k hk
          by_cases hk2 : k + 1 < L.length
          · simp only [L', List.getElem_append_left (show k < L.length by omega),
              List.getElem_append_left hk2]
            exact hL.step k hk2
          · have hkeq : k = L.length - 1 := by omega
            have h1 : L'[k]'(by omega) = u := by
              have hlt' : k < L.length := by omega
              dsimp only [L']
              rw [List.getElem_append_left hlt']
              simpa [hkeq] using hlast
            have h2 : L'[k + 1]'hk = v := by
              have hk1 : k + 1 = L.length := by omega
              simp [L', hk1]
            rw [h1, h2]; exact hadj
      · simp [L']
  obtain ⟨u, huR, hPu⟩ := hclosed R hR_sub hsR hR_cl
  obtain ⟨_, L, hL, hlast⟩ := Finset.mem_filter.mp huR
  exact ⟨L, hL, hlast.symm ▸ hPu⟩

/-- Given two `FinChain`s `L₁, L₂` starting at the same vertex `s` and ending at neighbors of `t₁, t₂`,
split them at the last intersection `z = L₂[j] ∈ L₁` into:
- `Q : FinChain G f S s Q` ending at `z`
- `P₁' : AltChain G f z t₁ P₁'`
- `P₂' : AltChain G f z t₂ P₂'`
with `Q`, `P₁'`, `P₂'` pairwise disjoint and all in `S`. -/
lemma split_two_finChains {G : BipGraph U W} {f : U → W} {S : Finset U} {s : U} {t₁ t₂ : W}
    {L₁ L₂ : List U} (hL₁ : FinChain G f S s L₁) (hL₂ : FinChain G f S s L₂)
    (ht₁ : G.adj (L₁[L₁.length - 1]'(Nat.sub_lt hL₁.hne zero_lt_one)) t₁)
    (ht₂ : G.adj (L₂[L₂.length - 1]'(Nat.sub_lt hL₂.hne zero_lt_one)) t₂) :
    ∃ (z : U) (Q P₁' P₂' : List U),
      ∃ hQ : FinChain G f S s Q, Q[Q.length - 1]'(Nat.sub_lt hQ.hne zero_lt_one) = z ∧
      (∀ v ∈ P₁', v ∈ S ∧ v ∉ Q) ∧
      (∀ v ∈ P₂', v ∈ S ∧ v ∉ Q ∧ v ∉ P₁') ∧
      AltChain G f z t₁ P₁' ∧ AltChain G f z t₂ P₂' := by
  classical
  -- Find the largest index j < L₂.length such that L₂[j] ∈ L₁
  let js : Finset (Fin L₂.length) := Finset.univ.filter (fun j ↦ L₂[j.val]'j.isLt ∈ L₁)
  have hjs_ne : js.Nonempty := by
    refine ⟨⟨0, hL₂.hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [hL₂.head_eq, ← hL₁.head_eq]; exact List.getElem_mem _
  let jmax : Fin L₂.length := js.max' hjs_ne
  have hjmax_mem : L₂[jmax.val]'jmax.isLt ∈ L₁ := (Finset.mem_filter.mp (Finset.max'_mem js hjs_ne)).2
  have hjmax_max : ∀ k : Fin L₂.length, L₂[k.val]'k.isLt ∈ L₁ → k.val ≤ jmax.val := fun k hk ↦
    Finset.le_max' js k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
  let z : U := L₂[jmax.val]'jmax.isLt
  have hi : L₁.idxOf z < L₁.length := List.idxOf_lt_length_iff.mpr hjmax_mem
  let i : ℕ := L₁.idxOf z
  have hL1i : L₁[i]'hi = z := List.getElem_idxOf hi
  let Q := L₁.take (i + 1)
  let P₁' := L₁.drop (i + 1)
  let P₂' := L₂.drop (jmax.val + 1)
  have hQlen : Q.length = i + 1 := by simp [Q, List.length_take]; omega
  have hQ : FinChain G f S s Q := by
    refine ⟨hL₁.nodup.take, by omega, ?_, fun v hv ↦ hL₁.mem_S v (List.mem_of_mem_take hv), ?_⟩
    · simp [Q, List.getElem_take]; exact hL₁.head_eq
    · intro k hk
      have hk' : k + 1 < L₁.length := by omega
      simpa [Q, List.getElem_take] using hL₁.step k hk'
  have hQlast : Q[Q.length - 1]'(by omega) = z := by
    have : Q[Q.length - 1]'(by omega) = L₁[i]'hi := by simp [Q, hQlen, List.getElem_take]
    rw [this]; exact hL1i
  have hP1_disj : ∀ v ∈ P₁', v ∉ Q := by
    intro v hvP hvQ
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hvQ
    obtain ⟨b, hb, hba⟩ := List.getElem_of_mem hvP
    have h1 : Q[a]'ha = L₁[a]'(by omega) := by simp [Q, List.getElem_take]
    have h2 : P₁'[b]'hb = L₁[i + 1 + b]'(by simp [P₁'] at hb; omega) := by
      simp [P₁', List.getElem_drop]
    rw [h1, h2] at hba
    have heq := (List.Nodup.getElem_inj_iff hL₁.nodup).mp hba
    omega
  have hP2_not_L1 : ∀ v ∈ P₂', v ∉ L₁ := by
    intro v hvP hvL1
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hvP
    have hb2 : jmax.val + 1 + b < L₂.length := by simp [P₂'] at hb; omega
    have h2 : P₂'[b]'hb = L₂[jmax.val + 1 + b]'hb2 := by simp [P₂', List.getElem_drop]
    rw [h2] at hvL1
    have hle := hjmax_max ⟨jmax.val + 1 + b, hb2⟩ hvL1
    dsimp at hle; omega
  have hch1 : AltChain G f z t₁ P₁' := by
    refine ⟨hL₁.nodup.drop, ?_, ?_, ?_, ?_⟩
    · intro hlen0
      have hi_eq : i = L₁.length - 1 := by simp [P₁'] at hlen0; omega
      rw [← hL1i]; simpa [hi_eq] using ht₁
    · intro hpos
      have hi1 : i + 1 < L₁.length := by simp [P₁'] at hpos; omega
      have h0 : P₁'[0]'hpos = L₁[i + 1]'hi1 := by simp [P₁', List.getElem_drop]
      rw [h0, ← hL1i]; exact hL₁.step i hi1
    · intro k hk
      have hk1 : i + 1 + k + 1 < L₁.length := by simp [P₁'] at hk; omega
      have h1 : P₁'[k]'(by omega) = L₁[i + 1 + k]'(by omega) := by simp [P₁', List.getElem_drop]
      have h2 : P₁'[k + 1]'hk = L₁[i + 1 + k + 1]'hk1 := by
        simp [P₁', List.getElem_drop, Nat.add_assoc]
      rw [h1, h2]; exact hL₁.step (i + 1 + k) hk1
    · intro hpos
      have hP1len : P₁'.length = L₁.length - (i + 1) := List.length_drop
      have hlast : P₁'[P₁'.length - 1]'(by omega) = L₁[L₁.length - 1]'(Nat.sub_lt hL₁.hne zero_lt_one) := by
        simp [P₁', List.getElem_drop]; congr 1; omega
      rw [hlast]; exact ht₁
  have hch2 : AltChain G f z t₂ P₂' := by
    refine ⟨hL₂.nodup.drop, ?_, ?_, ?_, ?_⟩
    · intro hlen0
      have hj_eq : jmax.val = L₂.length - 1 := by simp [P₂'] at hlen0; omega
      dsimp only [z]; simpa [hj_eq] using ht₂
    · intro hpos
      have hj1 : jmax.val + 1 < L₂.length := by simp [P₂'] at hpos; omega
      have h0 : P₂'[0]'hpos = L₂[jmax.val + 1]'hj1 := by simp [P₂', List.getElem_drop]
      rw [h0]; exact hL₂.step jmax.val hj1
    · intro k hk
      have hk1 : jmax.val + 1 + k + 1 < L₂.length := by simp [P₂'] at hk; omega
      have h1 : P₂'[k]'(by omega) = L₂[jmax.val + 1 + k]'(by omega) := by simp [P₂', List.getElem_drop]
      have h2 : P₂'[k + 1]'hk = L₂[jmax.val + 1 + k + 1]'hk1 := by
        simp [P₂', List.getElem_drop, Nat.add_assoc]
      rw [h1, h2]; exact hL₂.step (jmax.val + 1 + k) hk1
    · intro hpos
      have hP2len : P₂'.length = L₂.length - (jmax.val + 1) := List.length_drop
      have hlast : P₂'[P₂'.length - 1]'(by omega) = L₂[L₂.length - 1]'(Nat.sub_lt hL₂.hne zero_lt_one) := by
        simp [P₂', List.getElem_drop]; congr 1; omega
      rw [hlast]; exact ht₂
  refine ⟨z, Q, P₁', P₂', hQ, hQlast,
    fun v hv ↦ ⟨hL₁.mem_S v (List.mem_of_mem_drop hv), hP1_disj v hv⟩,
    fun v hv ↦ ⟨hL₂.mem_S v (List.mem_of_mem_drop hv),
      fun h ↦ hP2_not_L1 v hv (List.mem_of_mem_take h),
      fun h ↦ hP2_not_L1 v hv (List.mem_of_mem_drop h)⟩,
    hch1, hch2⟩

/-- Shift a matching `M : S_U ≃ S_W` along a `FinChain` `Q` in `S_U` from `Q[0]` to `z = Q.last`,
inserting an external vertex `a ∉ S_U` (with `G.adj a (M Q[0])` and `G.adj a w_a`) and
leaving `z` unmatched. Produces:
- `M' : insert a (S_U.erase z) ≃ S_W` (all `G`-edges, agreeing with `M` outside `Q`)
- `L_rev : AltChain G f' z w_a` with `L_rev ⊆ Q.dropLast ∪ {a}`. -/
lemma shift_matching_along_finChain {G : BipGraph U W} {S_U : Finset U} {S_W : Finset W}
    (M : {u : U // u ∈ S_U} ≃ {w : W // w ∈ S_W})
    (hM : ∀ u, G.adj u.val (M u).val)
    (f : U → W) (hf : ∀ u (hu : u ∈ S_U), f u = (M ⟨u, hu⟩).val)
    {a : U} (ha_not : a ∉ S_U) {w_a : W} (ha_w : G.adj a w_a)
    {s z : U} {Q : List U} (hQ : FinChain G f S_U s Q)
    (hQ_last : Q[Q.length - 1]'(Nat.sub_lt hQ.hne zero_lt_one) = z)
    (ha_Q0 : G.adj a (f s)) :
    ∃ (M' : {u : U // u ∈ insert a (S_U.erase z)} ≃ {w : W // w ∈ S_W})
      (_ : ∀ u, G.adj u.val (M' u).val)
      (f' : U → W) (_ : ∀ u (hu : u ∈ insert a (S_U.erase z)), f' u = (M' ⟨u, hu⟩).val)
      (L_rev : List U),
      (∀ u, u ∈ S_U → u ∉ Q →
        f' u = f u ∧ u ∈ insert a (S_U.erase z)) ∧
      (∀ v ∈ L_rev, v ∈ insert a (S_U.erase z) ∧ (v = a ∨ v ∈ Q)) ∧
      AltChain G f' z w_a L_rev := by
  classical
  have hz_mem : z ∈ S_U := hQ_last ▸ hQ.mem_S _ (List.getElem_mem _)
  -- Define mFun : insert a (S_U.erase z) → S_W
  let mFun : {u : U // u ∈ insert a (S_U.erase z)} → {w : W // w ∈ S_W} := fun u ↦
    if h_a : u.val = a then M ⟨Q[0]'hQ.hne, hQ.mem_S _ (List.getElem_mem _)⟩
    else if h_Q : u.val ∈ Q then
      have hi : Q.idxOf u.val < Q.length := List.idxOf_lt_length_iff.mpr h_Q
      have hlt : Q.idxOf u.val + 1 < Q.length := by
        by_contra hge
        have hlast_idx : Q.idxOf u.val = Q.length - 1 := by omega
        have heq : u.val = z := by
          rw [← List.getElem_idxOf hi]; simpa [hlast_idx] using hQ_last
        rcases Finset.mem_insert.mp u.property with h | h
        · exact h_a h
        · exact (Finset.mem_erase.mp h).1 heq
      M ⟨Q[Q.idxOf u.val + 1]'hlt, hQ.mem_S _ (List.getElem_mem _)⟩
    else
      have huS : u.val ∈ S_U := by
        rcases Finset.mem_insert.mp u.property with h | h
        · exact absurd h h_a
        · exact Finset.mem_of_mem_erase h
      M ⟨u.val, huS⟩
  have hmFun_inj : Function.Injective mFun := by
    intro x y hxy
    have hpre : ∀ u : {u : U // u ∈ insert a (S_U.erase z)},
        ∃ v : {u : U // u ∈ S_U}, mFun u = M v ∧
          (u.val = a ∧ v.val = Q[0]'hQ.hne ∨
           (∃ (k : ℕ) (hk : k + 1 < Q.length), u.val = Q[k]'(by omega) ∧ v.val = Q[k + 1]'hk) ∨
           (u.val ∉ Q ∧ v.val = u.val)) := by
      intro u
      by_cases h_a : u.val = a
      · exact ⟨⟨Q[0]'hQ.hne, hQ.mem_S _ (List.getElem_mem _)⟩, by simp [mFun, h_a], Or.inl ⟨h_a, rfl⟩⟩
      · by_cases h_Q : u.val ∈ Q
        · have hi : Q.idxOf u.val < Q.length := List.idxOf_lt_length_iff.mpr h_Q
          have hlt : Q.idxOf u.val + 1 < Q.length := by
            by_contra hge
            have hlast_idx : Q.idxOf u.val = Q.length - 1 := by omega
            have heq : u.val = z := by
              rw [← List.getElem_idxOf hi]; simpa [hlast_idx] using hQ_last
            rcases Finset.mem_insert.mp u.property with h | h
            · exact h_a h
            · exact (Finset.mem_erase.mp h).1 heq
          refine ⟨⟨Q[Q.idxOf u.val + 1]'hlt, hQ.mem_S _ (List.getElem_mem _)⟩,
            by simp [mFun, h_a, h_Q], Or.inr (Or.inl ⟨Q.idxOf u.val, hlt, (List.getElem_idxOf hi).symm, rfl⟩)⟩
        · have huS : u.val ∈ S_U := (Finset.mem_insert.mp u.property).elim (fun h ↦ absurd h h_a) Finset.mem_of_mem_erase
          exact ⟨⟨u.val, huS⟩, by simp [mFun, h_a, h_Q], Or.inr (Or.inr ⟨h_Q, rfl⟩)⟩
    obtain ⟨vx, hvx_eq, hvx⟩ := hpre x
    obtain ⟨vy, hvy_eq, hvy⟩ := hpre y
    have hv_eq : vx.val = vy.val := congrArg Subtype.val (M.injective (hvx_eq.symm.trans (hxy.trans hvy_eq)))
    rcases hvx with ⟨hxa, hvx0⟩ | ⟨kx, hkx, hxk, hvxk⟩ | ⟨hxQ, hvxu⟩ <;>
    rcases hvy with ⟨hya, hvy0⟩ | ⟨ky, hky, hyk, hvyk⟩ | ⟨hyQ, hvyu⟩
    · exact Subtype.ext (hxa.trans hya.symm)
    · rw [hvx0, hvyk] at hv_eq
      have := (List.Nodup.getElem_inj_iff hQ.nodup).mp hv_eq; omega
    · rw [hvx0, hvyu] at hv_eq; exact absurd (hv_eq ▸ List.getElem_mem _) hyQ
    · rw [hvxk, hvy0] at hv_eq
      have := (List.Nodup.getElem_inj_iff hQ.nodup).mp hv_eq; omega
    · rw [hvxk, hvyk] at hv_eq
      have hkeq : kx = ky := by
        have := (List.Nodup.getElem_inj_iff hQ.nodup).mp hv_eq; omega
      exact Subtype.ext (hxk.trans (by subst hkeq; exact hyk.symm))
    · rw [hvxk, hvyu] at hv_eq; exact absurd (hv_eq ▸ List.getElem_mem _) hyQ
    · rw [hvxu, hvy0] at hv_eq; exact absurd (hv_eq.symm ▸ List.getElem_mem _) hxQ
    · rw [hvxu, hvyk] at hv_eq; exact absurd (hv_eq.symm ▸ List.getElem_mem _) hxQ
    · exact Subtype.ext (hvxu.symm.trans (hv_eq.trans hvyu))
  have hcard_eq : Fintype.card {u : U // u ∈ insert a (S_U.erase z)} = Fintype.card {w : W // w ∈ S_W} := by
    simp only [Fintype.card_coe]
    have ha_not_er : a ∉ S_U.erase z := fun h ↦ ha_not (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem ha_not_er, Finset.card_erase_of_mem hz_mem]
    have hpos : 0 < S_U.card := Finset.card_pos.mpr ⟨z, hz_mem⟩
    have hMc : S_U.card = S_W.card := by have := Fintype.card_congr M; simpa using this
    omega
  let M' : {u : U // u ∈ insert a (S_U.erase z)} ≃ {w : W // w ∈ S_W} :=
    Equiv.ofBijective mFun ((Fintype.bijective_iff_injective_and_card mFun).mpr ⟨hmFun_inj, hcard_eq⟩)
  have hM'_adj : ∀ u, G.adj u.val (M' u).val := fun u ↦ by
    change G.adj u.val (mFun u).val
    by_cases h_a : u.val = a
    · simp only [mFun, h_a, ↓reduceDIte]
      rw [← hf _ (hQ.mem_S _ (List.getElem_mem _)), hQ.head_eq]; exact ha_Q0
    · by_cases h_Q : u.val ∈ Q
      · simp only [mFun, h_a, h_Q, ↓reduceDIte]
        have hi : Q.idxOf u.val < Q.length := List.idxOf_lt_length_iff.mpr h_Q
        have hlt : Q.idxOf u.val + 1 < Q.length := by
          by_contra hge
          have hlast_idx : Q.idxOf u.val = Q.length - 1 := by omega
          have heq : u.val = z := by
            rw [← List.getElem_idxOf hi]; simpa [hlast_idx] using hQ_last
          rcases Finset.mem_insert.mp u.property with h | h
          · exact h_a h
          · exact (Finset.mem_erase.mp h).1 heq
        rw [← hf _ (hQ.mem_S _ (List.getElem_mem _))]
        have hst := hQ.step (Q.idxOf u.val) hlt
        rwa [List.getElem_idxOf hi] at hst
      · simp only [mFun, h_a, h_Q, ↓reduceDIte]
        exact hM ⟨u.val, _⟩
  let f' : U → W := fun u ↦ if hu : u ∈ insert a (S_U.erase z) then (M' ⟨u, hu⟩).val else w_a
  have hf' : ∀ u (hu : u ∈ insert a (S_U.erase z)), f' u = (M' ⟨u, hu⟩).val := fun u hu ↦ dite_eq_left hu
  have hf'_a : f' a = f (Q[0]'hQ.hne) := by
    rw [hf' a (Finset.mem_insert_self _ _)]
    change (mFun ⟨a, _⟩).val = _
    simp only [mFun, ↓reduceDIte]
    exact (hf _ (hQ.mem_S _ (List.getElem_mem _))).symm
  have hf'_Q : ∀ (k : ℕ) (hk : k + 1 < Q.length), f' (Q[k]'(by omega)) = f (Q[k + 1]'hk) := by
    intro k hk
    have hmem_S : Q[k]'(by omega) ∈ S_U := hQ.mem_S _ (List.getElem_mem _)
    have hne_z : Q[k]'(by omega) ≠ z := by
      intro heq
      rw [← hQ_last] at heq
      have := (List.Nodup.getElem_inj_iff hQ.nodup).mp heq; omega
    have hmem : Q[k]'(by omega) ∈ insert a (S_U.erase z) :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_z, hmem_S⟩)
    have hne_a : Q[k]'(by omega) ≠ a := fun h ↦ ha_not (h ▸ hmem_S)
    have hmem_Q : Q[k]'(by omega) ∈ Q := List.getElem_mem _
    rw [hf' _ hmem]
    change (mFun ⟨Q[k]'(by omega), hmem⟩).val = _
    simp only [mFun, hne_a, hmem_Q, ↓reduceDIte]
    have hidx : Q.idxOf (Q[k]'(by omega)) = k := List.Nodup.idxOf_getElem hQ.nodup k (by omega)
    rw [← hf _ (hQ.mem_S _ (List.getElem_mem _))]
    congr 1; congr 1; simp [hidx]
  have hf'_out : ∀ u (hu : u ∈ S_U) (hnot : u ∉ Q), f' u = f u ∧ u ∈ insert a (S_U.erase z) := by
    intro u hu hnot
    have hne_z : u ≠ z := fun h ↦ hnot (h ▸ hQ_last ▸ List.getElem_mem _)
    have hmem : u ∈ insert a (S_U.erase z) := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_z, hu⟩)
    have hne_a : u ≠ a := fun h ↦ ha_not (h ▸ hu)
    refine ⟨?_, hmem⟩
    rw [hf' u hmem]
    change (mFun ⟨u, hmem⟩).val = f u
    simp only [mFun, hne_a, hnot, ↓reduceDIte]
    exact (hf u hu).symm
  let L_rev : List U := Q.dropLast.reverse ++ [a]
  have hQpos : 0 < Q.length := hQ.hne
  have hLlen : L_rev.length = Q.length := by
    simp [L_rev, List.length_dropLast]; omega
  have hL_nodup : L_rev.Nodup := by
    have hdl_nd : Q.dropLast.Nodup := hQ.nodup.sublist (List.dropLast_sublist Q)
    refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr hdl_nd, List.nodup_singleton a, ?_⟩
    intro x hx y hy heq
    rw [List.mem_singleton.mp hy] at heq
    rw [heq] at hx
    exact ha_not (hQ.mem_S a (List.dropLast_subset Q (List.mem_reverse.mp hx)))
  have hL_get_lt : ∀ (j : ℕ) (hj : j + 1 < Q.length),
      L_rev[j]'(by omega) = Q[Q.length - 2 - j]'(by omega) := by
    intro j hj
    have hdl : Q.dropLast.reverse.length = Q.length - 1 := by simp [List.length_dropLast]
    have hj' : j < Q.dropLast.reverse.length := by omega
    simp only [L_rev, List.getElem_append_left hj', List.getElem_reverse, List.getElem_dropLast]
    congr 1; simp [List.length_dropLast]; omega
  have hL_get_last : L_rev[Q.length - 1]'(by omega) = a := by
    have hdl : Q.dropLast.reverse.length = Q.length - 1 := by simp [List.length_dropLast]
    simp [L_rev, hdl]
  have hL_ch : AltChain G f' z w_a L_rev := by
    refine ⟨hL_nodup, fun h0 ↦ by omega, ?_, ?_, ?_⟩
    · intro hpos
      by_cases hq1 : Q.length = 1
      · have h0 : L_rev[0]'hpos = a := by simpa [hq1] using hL_get_last
        rw [h0, hf'_a]
        have hz0 : Q[0]'hQ.hne = z := by simpa [hq1] using hQ_last
        rw [hz0, hf z hz_mem]; exact hM ⟨z, hz_mem⟩
      · have h0 : L_rev[0]'hpos = Q[Q.length - 2]'(by omega) := hL_get_lt 0 (by omega)
        rw [h0, hf'_Q (Q.length - 2) (by omega)]
        have hidx : Q.length - 2 + 1 = Q.length - 1 := by omega
        simp only [hidx, hQ_last, hf z hz_mem]
        exact hM ⟨z, hz_mem⟩
    · intro k hk
      have hk' : k + 1 < Q.length := by omega
      rw [hL_get_lt k hk']
      by_cases hlast2 : k + 2 < Q.length
      · rw [hL_get_lt (k + 1) hlast2, hf'_Q (Q.length - 2 - (k + 1)) (by omega)]
        have hidx : Q.length - 2 - (k + 1) + 1 = Q.length - 2 - k := by omega
        simp only [hidx, hf _ (hQ.mem_S _ (List.getElem_mem _))]
        exact hM ⟨Q[Q.length - 2 - k]'(by omega), _⟩
      · have hkeq : k + 1 = Q.length - 1 := by omega
        have h0eq : Q.length - 2 - k = 0 := by omega
        have hnext : L_rev[k + 1]'hk = a := by simpa [hkeq] using hL_get_last
        rw [hnext, hf'_a]
        simp only [h0eq, hf _ (hQ.mem_S _ (List.getElem_mem _))]
        exact hM ⟨Q[0]'hQpos, _⟩
    · intro hpos
      have hlast : L_rev[L_rev.length - 1]'(by omega) = a := by simpa [hLlen] using hL_get_last
      rw [hlast]; exact ha_w
  refine ⟨M', hM'_adj, f', hf', L_rev, hf'_out, ?_, hL_ch⟩
  intro v hv
  rcases List.mem_append.mp hv with h | h
  · have hmem_dl : v ∈ Q.dropLast := List.mem_reverse.mp h
    have hmem_Q : v ∈ Q := List.dropLast_subset Q hmem_dl
    have hne_z : v ≠ z := by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem_dl
      have hlen_dl : Q.dropLast.length = Q.length - 1 := List.length_dropLast
      rw [List.getElem_dropLast]
      intro heq; rw [← hQ_last] at heq
      have := (List.Nodup.getElem_inj_iff hQ.nodup).mp heq; omega
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_z, hQ.mem_S v hmem_Q⟩), Or.inr hmem_Q⟩
  · rw [List.mem_singleton.mp h]
    exact ⟨Finset.mem_insert_self _ _, Or.inl rfl⟩

/-- **Side 1 helper for bothCut_m3 & bothCut_case9:**
Given `T : Trisector H` with `T.u₁ = x`, `T.w₁ = y`, and `∃ u₁' ∈ T.U₁, G.adj u₁' w_target`
(where `w_target ∈ {w₁.1, w₂.1}`), builds:
- a matching `M₁ : (T.U₁ ∪ {T.u₂}) ≃ (T.W₁ ∪ {w_target})` of real `G`-edges
- an `AltChain G f₁ u₀ T.w₂.1.1 L₁` inside `T.U₁ ∪ {T.u₂}`. -/
lemma side1_path_u0_to_w2 {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂}
    {w₁ w₂ : {w : W // w ≠ w₀}}
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (T : Trisector (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hm1 : HasMatchingMinor T.piece1 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hTu1 : T.u₁ = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩)
    (hTw1 : T.w₁ = ⟨w₁, hdegU.1⟩)
    {w_target : W} (hwt : w_target = w₁.1 ∨ w_target = w₂.1)
    (hu1' : ∃ u ∈ T.U₁, G.adj u.1.1 w_target) :
    let SU1 : Finset U := insert T.u₂.1.1 (T.U₁.image fun u ↦ u.1.1)
    let SW1 : Finset W := insert w_target (T.W₁.image fun w ↦ w.1.1)
    ∃ (M₁ : {u : U // u ∈ SU1} ≃ {w : W // w ∈ SW1})
      (_ : ∀ u, G.adj u.val (M₁ u).val)
      (f₁ : U → W) (_ : ∀ u (hu : u ∈ SU1), f₁ u = (M₁ ⟨u, hu⟩).val)
      (L₁ : List U),
      (∀ v ∈ L₁, v ∈ SU1) ∧ AltChain G f₁ u₀ T.w₂.1.1 L₁ := by
  classical
  intro SU1 SW1
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  have hH4 : 4 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    card_U_ge_four_of_trisector hHbr T
  have hpfH : HasBipartitePfaffianSigning H :=
    hasBipartitePfaffianSigning_of_matchingMinor (hasMatchingMinor_bicBoth hGbr hadj hdegW hdegU) hpf
  have hbr1 : T.piece1.IsBrace := T.cut1.piece1_isBrace hHbr hH4
  have hpf1 : HasBipartitePfaffianSigning T.piece1 := hasBipartitePfaffianSigning_of_matchingMinor hm1 hpfH
  have h4_1 : 4 ≤ Fintype.card T.cut1.Piece1U :=
    four_le_card_of_isBrace_of_pfaffian (T.cut1.piece1_card hHbr hH4).1 hbr1 hpf1
  have hu1m : T.u₁ ∈ T.cut1.U₁ ∪ T.cut1.S_U := Finset.mem_union_right _ (by simp [FourCut.S_U, Trisector.cut1])
  have hu2m : T.u₂ ∈ T.cut1.U₁ ∪ T.cut1.S_U := Finset.mem_union_right _ (by simp [FourCut.S_U, Trisector.cut1])
  have hw1m : T.w₁ ∈ T.cut1.W₁ ∪ T.cut1.S_W := Finset.mem_union_right _ (by simp [FourCut.S_W, Trisector.cut1])
  have hw2m : T.w₂ ∈ T.cut1.W₁ ∪ T.cut1.S_W := Finset.mem_union_right _ (by simp [FourCut.S_W, Trisector.cut1])
  have hc11 : T.piece1.adj ⟨T.u₁, hu1m⟩ ⟨T.w₁, hw1m⟩ :=
    Or.inr ⟨by simp [FourCut.S_U, Trisector.cut1], by simp [FourCut.S_W, Trisector.cut1]⟩
  have hc22 : T.piece1.adj ⟨T.u₂, hu2m⟩ ⟨T.w₂, hw2m⟩ :=
    Or.inr ⟨by simp [FourCut.S_U, Trisector.cut1], by simp [FourCut.S_W, Trisector.cut1]⟩
  obtain ⟨M1p, hM1p, hM1u1, hM1u2⟩ := exists_pm_fixing_c4 hbr1 h4_1 _ _ _ _
    (fun h ↦ T.hu (congrArg Subtype.val h)) (fun h ↦ T.hw (congrArg Subtype.val h)) hc11 hc22
  obtain ⟨M1_0, hM1_0_eq, hM1_0_adj⟩ := restrict_pm_piece1 T M1p hM1p
    (Or.inl ⟨congrArg Subtype.val hM1u1, congrArg Subtype.val hM1u2⟩)
  -- Helper: edges in H between (T.U₁ ∪ {T.u₂}) and (T.W₁ ∪ {T.w₂}) are real G-edges!
  have hH_to_G : ∀ u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩},
      ∀ w : {w : {w : W // w ≠ w₀} // w ≠ w₂},
      u ≠ x → w ≠ y → H.adj u w → G.adj u.1.1 w.1.1 := by
    intro u w hux hwy hadjH
    rw [bicBoth_adj_iff hdegW] at hadjH
    have hu1 : u.1.1 ≠ u₁ := fun h ↦ hux (Subtype.ext (Subtype.ext h))
    have hw1 : w.1 ≠ w₁ := fun h ↦ hwy (Subtype.ext h)
    simpa [hu1, hw1] using hadjH
  have hU1_ne_x : ∀ u ∈ T.U₁, u ≠ x := fun u hu heq ↦
    Finset.disjoint_left.mp T.hU_disjS (show u ∈ _ by simp [hu]) (by rw [heq, show x = T.u₁ from hTu1.symm]; exact Finset.mem_insert_self _ _)
  have hW1_ne_y : ∀ w ∈ T.W₁, w ≠ y := fun w hw heq ↦
    Finset.disjoint_left.mp T.hW_disjS (show w ∈ _ by simp [hw]) (by rw [heq, show y = T.w₁ from hTw1.symm]; exact Finset.mem_insert_self _ _)
  have hTu2_ne_x : T.u₂ ≠ x := fun h ↦ T.hu (hTu1.trans h.symm)
  have hTw2_ne_y : T.w₂ ≠ y := fun h ↦ T.hw (hTw1.trans h.symm)
  -- Lift M1_0 to SU1_0 = T.U₁.image val ≃ SW1_0 = T.W₁.image val
  obtain ⟨u1', hu1'_mem, hu1'_adj⟩ := hu1'
  -- Find DirPath in T.piece1 from T.u₂ to u1' avoiding T.u₁
  let u1p : T.cut1.Piece1U := ⟨T.u₁, hu1m⟩
  let u2p : T.cut1.Piece1U := ⟨T.u₂, hu2m⟩
  let u1'p : T.cut1.Piece1U := ⟨u1', Finset.mem_union_left _ hu1'_mem⟩
  have hu2_ne_u1' : u2p ≠ u1'p := fun h ↦
    Finset.disjoint_left.mp T.hU_disjS (show u1' ∈ _ by simp [hu1'_mem])
      (by have : u1' = T.u₂ := (congrArg Subtype.val h).symm; rw [this]; simp)
  have hu1_ne_u1' : u1p ≠ u1'p := fun h ↦
    Finset.disjoint_left.mp T.hU_disjS (show u1' ∈ _ by simp [hu1'_mem])
      (by have : u1' = T.u₁ := (congrArg Subtype.val h).symm; rw [this]; simp)
  obtain ⟨D, hDh, hDl, hu1_notD⟩ := exists_dirPath_avoiding_one hbr1 M1p u1p u2p u1'p
    (fun h ↦ T.hu (congrArg Subtype.val h.symm)) hu1_ne_u1'.symm
  -- Shift M1p along D: T.u₂ ↦ M1p D[1], ..., D[k-1] ↦ M1p u1', u1' ↦ w_target (instead of T.w₂)!
  have hDlen : 2 ≤ D.verts.length := by
    by_contra hlt
    have hpos : 0 < D.verts.length := List.length_pos_of_ne_nil D.hne
    have h1 : D.verts.length = 1 := by omega
    have h0 : D.verts[0]'(by omega) = u2p := by simpa [DirPath.head, List.head_eq_getElem_zero] using hDh
    have hl : D.verts[0]'(by omega) = u1'p := by
      have := hDl; rw [DirPath.last, List.getLast_eq_getElem] at this; simpa [h1] using this
    exact hu2_ne_u1' (h0.symm.trans hl)
  -- Convert D.verts.drop 1 into a FinChain on T.U₁
  let Q_H : List {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := (D.verts.drop 1).map Subtype.val
  have hD_drop_in_U1 : ∀ v ∈ D.verts.drop 1, v.val ∈ T.U₁ := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
    have hk' : 1 + k < D.verts.length := by simp at hk; omega
    have hget : (D.verts.drop 1)[k]'hk = D.verts[1 + k]'hk' := List.getElem_drop
    rw [hget]
    have hne_u1 : D.verts[1 + k]'hk' ≠ u1p := fun h ↦ hu1_notD (h ▸ List.getElem_mem _)
    have hne_u2 : D.verts[1 + k]'hk' ≠ u2p := by
      intro h
      have h0 : D.verts[0]'(by omega) = u2p := by simpa [DirPath.head, List.head_eq_getElem_zero] using hDh
      have := (List.Nodup.getElem_inj_iff D.hnodup).mp (h.trans h0.symm); omega
    have hm := (D.verts[1 + k]'hk').property
    simp only [FourCut.S_U, Trisector.cut1, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h
    · exact h
    · exact absurd (Subtype.ext h) hne_u1
    · exact absurd (Subtype.ext h) hne_u2
  -- Build M1_U : T.U₁.image val ≃ T.W₁.image val
  let valU : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} → U := fun u ↦ u.1.1
  let valW : {w : {w : W // w ≠ w₀} // w ≠ w₂} → W := fun w ↦ w.1.1
  have hvalU_inj : Function.Injective valU := fun a b h ↦ Subtype.ext (Subtype.ext h)
  have hvalW_inj : Function.Injective valW := fun a b h ↦ Subtype.ext (Subtype.ext h)
  let eU1 : {u : U // u ∈ T.U₁.image valU} ≃ {u // u ∈ T.U₁} :=
    { toFun := fun u ↦ ⟨(Finset.mem_image.mp u.property).choose, (Finset.mem_image.mp u.property).choose_spec.1⟩
      invFun := fun u ↦ ⟨valU u.val, Finset.mem_image.mpr ⟨u.val, u.property, rfl⟩⟩
      left_inv := fun u ↦ Subtype.ext (Finset.mem_image.mp u.property).choose_spec.2
      right_inv := fun u ↦ Subtype.ext (hvalU_inj (Finset.mem_image.mp (Finset.mem_image.mpr ⟨u.val, u.property, rfl⟩)).choose_spec.2) }
  let eW1 : {w // w ∈ T.W₁} ≃ {w : W // w ∈ T.W₁.image valW} :=
    { toFun := fun w ↦ ⟨valW w.val, Finset.mem_image.mpr ⟨w.val, w.property, rfl⟩⟩
      invFun := fun w ↦ ⟨(Finset.mem_image.mp w.property).choose, (Finset.mem_image.mp w.property).choose_spec.1⟩
      left_inv := fun w ↦ Subtype.ext (hvalW_inj (Finset.mem_image.mp (Finset.mem_image.mpr ⟨w.val, w.property, rfl⟩)).choose_spec.2)
      right_inv := fun w ↦ Subtype.ext (Finset.mem_image.mp w.property).choose_spec.2 }
  let M1_G0 : {u : U // u ∈ T.U₁.image valU} ≃ {w : W // w ∈ T.W₁.image valW} :=
    (eU1.trans M1_0).trans eW1
  have hM1_G0_val : ∀ u (hu : u ∈ T.U₁),
      (M1_G0 ⟨valU u, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩).val = valW (M1_0 ⟨u, hu⟩).val := by
    intro u hu
    have h1 : eU1 ⟨valU u, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩ = ⟨u, hu⟩ := eU1.right_inv ⟨u, hu⟩
    simp [M1_G0, h1, eW1]
  have hM1_G0_adj : ∀ u, G.adj u.val (M1_G0 u).val := by
    intro u
    obtain ⟨uH, huH, hval⟩ := Finset.mem_image.mp u.property
    have hu_eq : u = ⟨valU uH, Finset.mem_image.mpr ⟨uH, huH, rfl⟩⟩ := Subtype.ext hval.symm
    rw [hu_eq, hM1_G0_val uH huH]
    exact hH_to_G uH (M1_0 ⟨uH, huH⟩).val (hU1_ne_x uH huH) (hW1_ne_y _ (M1_0 ⟨uH, huH⟩).property) (hM1_0_adj ⟨uH, huH⟩)
  let f1_0 : U → W := fun u ↦ if hu : u ∈ T.U₁.image valU then (M1_G0 ⟨u, hu⟩).val else w_target
  have hf1_0 : ∀ u (hu : u ∈ T.U₁.image valU), f1_0 u = (M1_G0 ⟨u, hu⟩).val := fun u hu ↦ dite_eq_left hu
  -- Q_G : FinChain on T.U₁.image valU from D.verts[1] to u1'
  let Q_G : List U := (D.verts.drop 1).map fun v ↦ valU v.val
  have hQ_G : FinChain G f1_0 (T.U₁.image valU) (valU (D.verts[1]'(by omega)).val) Q_G := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact List.Nodup.map (fun a b h ↦ Subtype.ext (hvalU_inj h)) D.hnodup.drop
    · simp [Q_G]; omega
    · simp [Q_G]
    · intro v hv
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      exact Finset.mem_image.mpr ⟨w.val, hD_drop_in_U1 w hw, rfl⟩
    · intro k hk
      have hk' : 1 + k + 1 < D.verts.length := by simp [Q_G] at hk; omega
      have h1 : Q_G[k]'(by omega) = valU (D.verts[1 + k]'(by omega)).val := by
        dsimp only [Q_G]; rw [List.getElem_map, List.getElem_drop]
      have h2 : Q_G[k + 1]'hk = valU (D.verts[1 + k + 1]'hk').val := by
        dsimp only [Q_G]; rw [List.getElem_map, List.getElem_drop]; simp only [Nat.add_assoc]
      have hmem1 : (D.verts[1 + k]'(by omega)).val ∈ T.U₁ := by
        have hlt : k < (D.verts.drop 1).length := by simp; omega
        have heq : (D.verts.drop 1)[k]'hlt = D.verts[1 + k]'(by omega) := List.getElem_drop
        exact hD_drop_in_U1 _ (heq ▸ List.getElem_mem hlt)
      have hmem2 : (D.verts[1 + k + 1]'hk').val ∈ T.U₁ := by
        have hlt : k + 1 < (D.verts.drop 1).length := by simp; omega
        have heq : (D.verts.drop 1)[k + 1]'hlt = D.verts[1 + k + 1]'hk' := List.getElem_drop
        exact hD_drop_in_U1 _ (heq ▸ List.getElem_mem hlt)
      rw [h1, h2, hf1_0 _ (Finset.mem_image.mpr ⟨_, hmem2, rfl⟩), hM1_G0_val _ hmem2]
      have hst := D.hstep (1 + k) hk'
      have hMeq : (M1p (D.verts[1 + k + 1]'hk')).val = (M1_0 ⟨(D.verts[1 + k + 1]'hk').val, hmem2⟩).val :=
        (hM1_0_eq ⟨(D.verts[1 + k + 1]'hk').val, hmem2⟩).symm
      rcases hst with hH | ⟨huS, _⟩
      · rw [hMeq] at hH
        exact hH_to_G _ _ (hU1_ne_x _ hmem1) (hW1_ne_y _ (M1_0 ⟨_, hmem2⟩).property) hH
      · exact absurd hmem1 (fun hm ↦ Finset.disjoint_left.mp T.hU_disjS (show (D.verts[1 + k]'(by omega)).val ∈ T.U₁ ∪ T.U₂ ∪ T.U₃ by simp [hm]) (by simpa [FourCut.S_U, Trisector.cut1] using huS))
  have hQ_G_len : Q_G.length = D.verts.length - 1 := by simp [Q_G]
  have hQ_G_last : Q_G[Q_G.length - 1]'(Nat.sub_lt hQ_G.hne zero_lt_one) = valU u1' := by
    have h1 : Q_G[Q_G.length - 1]'(Nat.sub_lt hQ_G.hne zero_lt_one) = valU (D.verts[D.verts.length - 1]'(by omega)).val := by
      dsimp only [Q_G]; rw [List.getElem_map, List.getElem_drop]; congr 2; congr 1; simp; omega
    have hl : D.verts[D.verts.length - 1]'(by omega) = u1'p := by
      simpa [DirPath.last, List.getLast_eq_getElem] using hDl
    rw [h1, hl]
  have hTu2_not : valU T.u₂ ∉ T.U₁.image valU := fun h ↦ by
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp h
    have : u = T.u₂ := hvalU_inj heq
    exact Finset.disjoint_left.mp T.hU_disjS (show T.u₂ ∈ _ by simp [this ▸ hu]) (by simp)
  have hTu2_Q0 : G.adj (valU T.u₂) (f1_0 (valU (D.verts[1]'(by omega)).val)) := by
    have hmem1 : (D.verts[1]'(by omega)).val ∈ T.U₁ := by
      have hlt : 0 < (D.verts.drop 1).length := by simp; omega
      have heq : (D.verts.drop 1)[0]'hlt = D.verts[1]'(by omega) := List.getElem_drop
      exact hD_drop_in_U1 _ (heq ▸ List.getElem_mem hlt)
    rw [hf1_0 _ (Finset.mem_image.mpr ⟨_, hmem1, rfl⟩), hM1_G0_val _ hmem1]
    have hst := D.hstep 0 (by omega)
    have h0 : D.verts[0]'(by omega) = u2p := by simpa [DirPath.head, List.head_eq_getElem_zero] using hDh
    rw [h0] at hst
    have hMeq : (M1p (D.verts[1]'(by omega))).val = (M1_0 ⟨(D.verts[1]'(by omega)).val, hmem1⟩).val :=
      (hM1_0_eq ⟨(D.verts[1]'(by omega)).val, hmem1⟩).symm
    rcases hst with hH | ⟨_, hwS⟩
    · rw [hMeq] at hH
      exact hH_to_G T.u₂ _ hTu2_ne_x (hW1_ne_y _ (M1_0 ⟨_, hmem1⟩).property) hH
    · rw [hMeq] at hwS
      exact absurd (M1_0 ⟨_, hmem1⟩).property (fun hm ↦ Finset.disjoint_left.mp T.hW_disjS (show (M1_0 ⟨_, hmem1⟩).val ∈ T.W₁ ∪ T.W₂ ∪ T.W₃ by simp [hm]) (by simpa [FourCut.S_W, Trisector.cut1] using hwS))
  -- Shift M1_G0 along Q_G to match insert T.u₂ (T.U₁.erase u1') ≃ T.W₁, then add u1' ↦ w_target!
  obtain ⟨M1_sh, hM1_sh_adj, _, _, _, _, _, _⟩ :=
    shift_matching_along_finChain M1_G0 hM1_G0_adj f1_0 hf1_0 hTu2_not hTu2_Q0 hQ_G hQ_G_last hTu2_Q0
  have hu1'_img : valU u1' ∈ T.U₁.image valU := Finset.mem_image.mpr ⟨u1', hu1'_mem, rfl⟩
  have hu1'_ne_Tu2 : valU u1' ≠ valU T.u₂ := fun h ↦ hu2_ne_u1' (Subtype.ext (hvalU_inj h.symm))
  have hwt_not_W1 : w_target ∉ T.W₁.image valW := by
    intro h
    obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp h
    rcases hwt with rfl | rfl
    · have : w = y := Subtype.ext (Subtype.ext heq)
      exact hW1_ne_y w hw this
    · exact w.2 (Subtype.ext heq)
  let m1Fun : {u : U // u ∈ SU1} → {w : W // w ∈ SW1} := fun u ↦
    if h : u.val = valU u1' then ⟨w_target, Finset.mem_insert_self _ _⟩
    else
      have hu' : u.val ∈ insert (valU T.u₂) ((T.U₁.image valU).erase (valU u1')) := by
        rcases Finset.mem_insert.mp u.property with heq | hm
        · exact heq ▸ Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, hm⟩)
      ⟨(M1_sh ⟨u.val, hu'⟩).val, Finset.mem_insert_of_mem (M1_sh ⟨u.val, hu'⟩).property⟩
  have hm1_inj : Function.Injective m1Fun := by
    intro a b hab
    have hval := congrArg Subtype.val hab
    by_cases ha : a.val = valU u1' <;> by_cases hb : b.val = valU u1'
    · exact Subtype.ext (ha.trans hb.symm)
    · have hb' : b.val ∈ insert (valU T.u₂) ((T.U₁.image valU).erase (valU u1')) :=
        (Finset.mem_insert.mp b.property).elim (fun h ↦ h ▸ Finset.mem_insert_self _ _) (fun h ↦ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hb, h⟩))
      simp only [m1Fun, ha, hb, ↓reduceDIte] at hval
      exact absurd (hval ▸ (M1_sh ⟨b.val, hb'⟩).property) hwt_not_W1
    · have ha' : a.val ∈ insert (valU T.u₂) ((T.U₁.image valU).erase (valU u1')) :=
        (Finset.mem_insert.mp a.property).elim (fun h ↦ h ▸ Finset.mem_insert_self _ _) (fun h ↦ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ha, h⟩))
      simp only [m1Fun, ha, hb, ↓reduceDIte] at hval
      exact absurd (hval.symm ▸ (M1_sh ⟨a.val, ha'⟩).property) hwt_not_W1
    · simp only [m1Fun, ha, hb, ↓reduceDIte] at hval
      have heq := M1_sh.injective (Subtype.ext hval)
      exact Subtype.ext (congrArg (fun x : {u : U // u ∈ insert (valU T.u₂) ((T.U₁.image valU).erase (valU u1'))} ↦ x.val) heq)
  have hcard1 : Fintype.card {u : U // u ∈ SU1} = Fintype.card {w : W // w ∈ SW1} := by
    simp only [Fintype.card_coe, SU1, SW1]
    rw [Finset.card_insert_of_notMem hTu2_not, Finset.card_insert_of_notMem hwt_not_W1]
    have hMc : (T.U₁.image valU).card = (T.W₁.image valW).card := by
      have := Fintype.card_congr M1_G0; simpa only [Fintype.card_coe] using this
    omega
  let M₁ : {u : U // u ∈ SU1} ≃ {w : W // w ∈ SW1} :=
    Equiv.ofBijective m1Fun ((Fintype.bijective_iff_injective_and_card m1Fun).mpr ⟨hm1_inj, hcard1⟩)
  have hM₁_adj : ∀ u, G.adj u.val (M₁ u).val := fun u ↦ by
    change G.adj u.val (m1Fun u).val
    by_cases h : u.val = valU u1'
    · simp only [m1Fun, h, ↓reduceDIte]; exact hu1'_adj
    · simp only [m1Fun, h, ↓reduceDIte]; exact hM1_sh_adj ⟨u.val, _⟩
  let f₁ : U → W := fun u ↦ if hu : u ∈ SU1 then (M₁ ⟨u, hu⟩).val else w_target
  have hf₁ : ∀ u (hu : u ∈ SU1), f₁ u = (M₁ ⟨u, hu⟩).val := fun u hu ↦ dite_eq_left hu
  have hu1'_SU1 : valU u1' ∈ SU1 := Finset.mem_insert_of_mem hu1'_img
  have hf1_u1' : f₁ (valU u1') = w_target := by
    rw [hf₁ _ hu1'_SU1]; change (m1Fun ⟨valU u1', hu1'_SU1⟩).val = w_target; simp [m1Fun]
  -- Find a FinChain in SU1 from valU u1' to a neighbor of T.w₂.1.1!
  obtain ⟨L₁, hL₁, hL₁_last⟩ := exists_finChain_of_closed (G := G) (f := f₁) (S := SU1) hu1'_SU1
    (P := fun u ↦ G.adj u (valW T.w₂)) (by
      intro R hR_sub hu1'_R hR_cl
      by_contra hno
      push Not at hno
      -- S_H = (R  {T.u₂}) lifted back to T.U₁
      let S_H : Finset {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
        T.U₁.filter fun u ↦ valU u ∈ R
      have hSH_ne : S_H.Nonempty := ⟨u1', Finset.mem_filter.mpr ⟨hu1'_mem, hu1'_R⟩⟩
      have hSH_sub_U1 : S_H ⊆ T.U₁ := Finset.filter_subset _ _
      have hSH_le : S_H.card + 2 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := by
        have hd : Disjoint T.U₁ ({T.u₁, T.u₂} : Finset _) :=
          Finset.disjoint_left.mpr fun a ha hS ↦ Finset.disjoint_left.mp T.hU_disjS (by simp [ha]) hS
        have h1 := Finset.card_le_univ (T.U₁ ∪ {T.u₁, T.u₂})
        rw [Finset.card_union_of_disjoint hd, Finset.card_pair T.hu] at h1
        have h2 := Finset.card_le_card hSH_sub_U1
        omega
      have hHall := hHbr.2 S_H hSH_ne hSH_le
      -- Every H-neighbor of S_H lies in M₁(R) (with w_target mapped to y)!
      let imgR : Finset {w : {w : W // w ≠ w₀} // w ≠ w₂} :=
        insert y (T.W₁.filter fun w ↦ ∃ u ∈ R, f₁ u = valW w)
      have hN_sub : Finset.univ.filter (fun w ↦ ∃ u ∈ S_H, H.adj u w) ⊆ imgR := by
        intro w hw
        obtain ⟨u, huS, hadjH⟩ := (Finset.mem_filter.mp hw).2
        obtain ⟨huU1, huR⟩ := Finset.mem_filter.mp huS
        have hcov : w ∈ T.W₁ ∪ T.W₂ ∪ T.W₃ ∪ {T.w₁, T.w₂} := by rw [T.hW_cover]; exact Finset.mem_univ _
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hcov
        rcases hcov with ((h1 | h2) | h3) | (rfl | rfl)
        · -- w ∈ T.W₁: H.adj u w → G.adj (valU u) (valW w), so M₁⁻¹(valW w) ∈ R!
          have hGw : G.adj (valU u) (valW w) := hH_to_G u w (hU1_ne_x u huU1) (hW1_ne_y w h1) hadjH
          have hw_SW1 : valW w ∈ SW1 := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨w, h1, rfl⟩)
          let v := M₁.symm ⟨valW w, hw_SW1⟩
          have hfv : f₁ v.val = valW w := by
            rw [hf₁ v.val v.property]; exact congrArg Subtype.val (M₁.apply_symm_apply ⟨valW w, hw_SW1⟩)
          have hvR : v.val ∈ R := hR_cl (valU u) huR v.val v.property (hfv.symm ▸ hGw)
          exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨h1, v.val, hvR, hfv⟩)
        · exact absurd hadjH (T.hno12 u huU1 w h2)
        · exact absurd hadjH (T.hno13 u huU1 w h3)
        · rw [hTw1]; exact Finset.mem_insert_self _ _
        · have hGw : G.adj (valU u) (valW T.w₂) := hH_to_G u T.w₂ (hU1_ne_x u huU1) hTw2_ne_y hadjH
          exact absurd hGw (hno (valU u) huR)
      -- Now bound imgR.card ≤ R.card ≤ S_H.card + 1!
      have himg_le : imgR.card ≤ R.card := by
        have hinj : imgR.card ≤ R.card := by
          let g : {w : {w : W // w ≠ w₀} // w ≠ w₂} → U := fun w ↦
            if h : w = y then valU u1'
            else if hw : valW w ∈ SW1 then (M₁.symm ⟨valW w, hw⟩).val
            else valU u1'
          refine Finset.card_le_card_of_injOn g ?_ ?_
          · intro w hw
            simp only [Finset.mem_coe] at hw ⊢
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · simp [g, hu1'_R]
            · obtain ⟨hw1, u, huR, hfu⟩ := Finset.mem_filter.mp hw'
              have hne : w ≠ y := hW1_ne_y w hw1
              have hwS : valW w ∈ SW1 := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨w, hw1, rfl⟩)
              simp only [g, hne, hwS, ↓reduceDIte]
              have huS : u ∈ SU1 := hR_sub huR
              have hM1u : M₁ ⟨u, huS⟩ = ⟨valW w, hwS⟩ := Subtype.ext (by rw [← hf₁ u huS, hfu])
              have hsymm : (M₁.symm ⟨valW w, hwS⟩).val = u := congrArg Subtype.val (M₁.symm_apply_eq.mpr hM1u.symm)
              rwa [hsymm]
          · intro a ha b hb hab
            simp only [Finset.mem_coe] at ha hb
            rcases Finset.mem_insert.mp ha with rfl | ha' <;>
            rcases Finset.mem_insert.mp hb with rfl | hb'
            · rfl
            · obtain ⟨hb1, _, _, _⟩ := Finset.mem_filter.mp hb'
              have hne : b ≠ y := hW1_ne_y b hb1
              have hbS : valW b ∈ SW1 := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨b, hb1, rfl⟩)
              simp only [g, hne, hbS, ↓reduceDIte] at hab
              have h1 : M₁ ⟨valU u1', hu1'_SU1⟩ = ⟨valW b, hbS⟩ := (M₁.symm_apply_eq.mp (Subtype.ext hab.symm)).symm
              have h2 : w_target = valW b := by
                have := congrArg Subtype.val h1; rwa [← hf₁ _ hu1'_SU1, hf1_u1'] at this
              exact absurd (h2 ▸ Finset.mem_image.mpr ⟨b, hb1, rfl⟩) hwt_not_W1
            · obtain ⟨ha1, _, _, _⟩ := Finset.mem_filter.mp ha'
              have hne : a ≠ y := hW1_ne_y a ha1
              have haS : valW a ∈ SW1 := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, ha1, rfl⟩)
              simp only [g, hne, haS, ↓reduceDIte] at hab
              have h1 : M₁ ⟨valU u1', hu1'_SU1⟩ = ⟨valW a, haS⟩ := (M₁.symm_apply_eq.mp (Subtype.ext hab)).symm
              have h2 : w_target = valW a := by
                have := congrArg Subtype.val h1; rwa [← hf₁ _ hu1'_SU1, hf1_u1'] at this
              exact absurd (h2 ▸ Finset.mem_image.mpr ⟨a, ha1, rfl⟩) hwt_not_W1
            · obtain ⟨ha1, _, _, _⟩ := Finset.mem_filter.mp ha'
              obtain ⟨hb1, _, _, _⟩ := Finset.mem_filter.mp hb'
              have hna : a ≠ y := hW1_ne_y a ha1
              have hnb : b ≠ y := hW1_ne_y b hb1
              have haS : valW a ∈ SW1 := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, ha1, rfl⟩)
              have hbS : valW b ∈ SW1 := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨b, hb1, rfl⟩)
              simp only [g, hna, hnb, haS, hbS, ↓reduceDIte] at hab
              exact hvalW_inj (congrArg (fun x : {w : W // w ∈ SW1} ↦ x.val) (M₁.symm.injective (Subtype.ext hab)))
        exact hinj
      have hR_le : R.card ≤ S_H.card + 1 := by
        have hsub' : R ⊆ insert (valU T.u₂) (S_H.image valU) := by
          intro u huR
          rcases Finset.mem_insert.mp (hR_sub huR) with rfl | huImg
          · exact Finset.mem_insert_self _ _
          · obtain ⟨uH, huH, rfl⟩ := Finset.mem_image.mp huImg
            exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨uH, Finset.mem_filter.mpr ⟨huH, huR⟩, rfl⟩)
        calc R.card ≤ (insert (valU T.u₂) (S_H.image valU)).card := Finset.card_le_card hsub'
          _ ≤ (S_H.image valU).card + 1 := Finset.card_insert_le _ _
          _ = S_H.card + 1 := by rw [Finset.card_image_of_injective _ hvalU_inj]
      have h1 := Finset.card_le_card hN_sub
      have h2 : S_H.card + 2 ≤ (Finset.univ.filter fun w ↦ ∃ u ∈ S_H, H.adj u w).card := hHall
      omega)
  have hu0_wt : G.adj u₀ w_target := by
    rw [bicBoth_u0_adj_iff hadj hdegW hdegU]; exact Or.inr hwt
  refine ⟨M₁, hM₁_adj, f₁, hf₁, L₁, hL₁.mem_S, ?_⟩
  refine ⟨hL₁.nodup, fun h0 ↦ by have := hL₁.hne; omega, ?_, hL₁.step, fun _ ↦ hL₁_last⟩
  intro hpos
  rw [hL₁.head_eq, hf1_u1']; exact hu0_wt


/-- **Helper: extract a K_{3,3} branch vertex `z` inside `T.U₁`** given `T.u₁ = x`, `T.w₁ = y`,
and `M1_G : T.U₁.image valU ≃ T.W₁.image valW` with a starting vertex `s ∈ T.U₁.image valU`
such that `G.adj u_src (f s)` (where `u_src ∈ {u₁, u₂}`) AND a `FinChain` `L₁` from `s` to a neighbor
of `w_end`. Produces `z ∈ T.U₁.image valU`, shifted matching `M'` on `insert u_src ((T.U₁.image valU).erase z) ≃ T.W₁.image valW`,
and 3 pairwise-disjoint `AltChain`s from `z` to `w₀`, `w_end`, and `T.w₂.1.1`. -/
lemma side_branch_of_finChain {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂}
    {w₁ w₂ : {w : W // w ≠ w₀}}
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (T : Trisector (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hTu1 : T.u₁ = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩)
    (hTw1 : T.w₁ = ⟨w₁, hdegU.1⟩)
    (M₁ : {u : U // u ∈ T.U₁.image fun u ↦ u.1.1} ≃ {w : W // w ∈ T.W₁.image fun w ↦ w.1.1})
    (hM₁ : ∀ u, G.adj u.val (M₁ u).val)
    (f₁ : U → W) (hf₁ : ∀ u (hu : u ∈ T.U₁.image fun u ↦ u.1.1), f₁ u = (M₁ ⟨u, hu⟩).val)
    {u_src : U} (hu_src : u_src = u₁ ∨ u_src = u₂)
    {s : U} (hs : s ∈ T.U₁.image fun u ↦ u.1.1) (hu_src_s : G.adj u_src (f₁ s))
    {w_end : W} {L₁ : List U}
    (hL₁ : FinChain G f₁ (T.U₁.image fun u ↦ u.1.1) s L₁)
    (hL₁_end : G.adj (L₁[L₁.length - 1]'(Nat.sub_lt hL₁.hne zero_lt_one)) w_end) :
    ∃ (z : U) (_ : z ∈ T.U₁.image fun u ↦ u.1.1)
      (M' : {u : U // u ∈ insert u_src ((T.U₁.image fun u ↦ u.1.1).erase z)} ≃
            {w : W // w ∈ T.W₁.image fun w ↦ w.1.1})
      (_ : ∀ u, G.adj u.val (M' u).val)
      (f' : U → W) (_ : ∀ u (hu : u ∈ insert u_src ((T.U₁.image fun u ↦ u.1.1).erase z)), f' u = (M' ⟨u, hu⟩).val)
      (Lw0 Lwe Lw2 : List U),
      (∀ v ∈ Lw0, v ∈ insert u_src ((T.U₁.image fun u ↦ u.1.1).erase z)) ∧
      (∀ v ∈ Lwe, v ∈ (T.U₁.image fun u ↦ u.1.1) ∧ v ≠ z) ∧
      (∀ v ∈ Lw2, v ∈ (T.U₁.image fun u ↦ u.1.1) ∧ v ≠ z) ∧
      AltChain G f' z w₀ Lw0 ∧ AltChain G f' z w_end Lwe ∧ AltChain G f' z T.w₂.1.1 Lw2 ∧
      (∀ v ∈ Lw0, v ∉ Lwe) ∧ (∀ v ∈ Lw0, v ∉ Lw2) ∧ (∀ v ∈ Lwe, v ∉ Lw2) := by
  classical
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let valU : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} → U := fun u ↦ u.1.1
  let valW : {w : {w : W // w ≠ w₀} // w ≠ w₂} → W := fun w ↦ w.1.1
  have hvalU_inj : Function.Injective valU := fun a b h ↦ Subtype.ext (Subtype.ext h)
  have hvalW_inj : Function.Injective valW := fun a b h ↦ Subtype.ext (Subtype.ext h)
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  have hU1_ne_x : ∀ u ∈ T.U₁, u ≠ x := fun u hu heq ↦
    Finset.disjoint_left.mp T.hU_disjS (show u ∈ _ by simp [hu]) (by rw [heq, show x = T.u₁ from hTu1.symm]; exact Finset.mem_insert_self _ _)
  have hW1_ne_y : ∀ w ∈ T.W₁, w ≠ y := fun w hw heq ↦
    Finset.disjoint_left.mp T.hW_disjS (show w ∈ _ by simp [hw]) (by rw [heq, show y = T.w₁ from hTw1.symm]; exact Finset.mem_insert_self _ _)
  have hTw2_ne_y : T.w₂ ≠ y := fun h ↦ T.hw (hTw1.trans h.symm)
  have hH_to_G : ∀ u w, u ≠ x → w ≠ y → H.adj u w → G.adj (valU u) (valW w) := by
    intro u w hux hwy hadjH
    rw [bicBoth_adj_iff hdegW] at hadjH
    have hu1 : u.1.1 ≠ u₁ := fun h ↦ hux (Subtype.ext (Subtype.ext h))
    have hw1 : w.1 ≠ w₁ := fun h ↦ hwy (Subtype.ext h)
    simpa [valU, valW, hu1, hw1] using hadjH
  -- 1. Find a FinChain L₂ from s to a neighbor of T.w₂.1.1 inside T.U₁.image valU
  obtain ⟨L₂, hL₂, hL₂_end⟩ := exists_finChain_of_closed (G := G) (f := f₁) (S := T.U₁.image valU) hs
    (P := fun u ↦ G.adj u (valW T.w₂)) (by
      intro R hR_sub hsR hR_cl
      by_contra hno
      push Not at hno
      let S_H : Finset _ := T.U₁.filter fun u ↦ valU u ∈ R
      have hSH_ne : S_H.Nonempty := by
        obtain ⟨sH, hsH, hsval⟩ := Finset.mem_image.mp hs
        exact ⟨sH, Finset.mem_filter.mpr ⟨hsH, by dsimp only [valU]; rw [hsval]; exact hsR⟩⟩
      have hSH_le : S_H.card + 2 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := by
        have hd : Disjoint T.U₁ ({T.u₁, T.u₂} : Finset _) :=
          Finset.disjoint_left.mpr fun a ha hS ↦ Finset.disjoint_left.mp T.hU_disjS (by simp [ha]) hS
        have h1 := Finset.card_le_univ (T.U₁ ∪ {T.u₁, T.u₂})
        rw [Finset.card_union_of_disjoint hd, Finset.card_pair T.hu] at h1
        have h2 : S_H.card ≤ T.U₁.card := Finset.card_le_card (Finset.filter_subset _ _)
        omega
      have hHall := hHbr.2 S_H hSH_ne hSH_le
      let imgR : Finset _ := insert y (T.W₁.filter fun w ↦ ∃ u ∈ R, f₁ u = valW w)
      have hN_sub : Finset.univ.filter (fun w ↦ ∃ u ∈ S_H, H.adj u w) ⊆ imgR := by
        intro w hw
        obtain ⟨u, huS, hadjH⟩ := (Finset.mem_filter.mp hw).2
        obtain ⟨huU1, huR⟩ := Finset.mem_filter.mp huS
        have hcov : w ∈ T.W₁ ∪ T.W₂ ∪ T.W₃ ∪ {T.w₁, T.w₂} := by rw [T.hW_cover]; exact Finset.mem_univ _
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hcov
        rcases hcov with ((h1 | h2) | h3) | (rfl | rfl)
        · have hGw : G.adj (valU u) (valW w) := hH_to_G u w (hU1_ne_x u huU1) (hW1_ne_y w h1) hadjH
          have hwS : valW w ∈ T.W₁.image valW := Finset.mem_image.mpr ⟨w, h1, rfl⟩
          let v := M₁.symm ⟨valW w, hwS⟩
          have hfv : f₁ v.val = valW w := by
            rw [hf₁ v.val v.property]; exact congrArg Subtype.val (M₁.apply_symm_apply ⟨valW w, hwS⟩)
          have hvR : v.val ∈ R := hR_cl (valU u) huR v.val v.property (hfv.symm ▸ hGw)
          exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨h1, v.val, hvR, hfv⟩)
        · exact absurd hadjH (T.hno12 u huU1 w h2)
        · exact absurd hadjH (T.hno13 u huU1 w h3)
        · rw [hTw1]; exact Finset.mem_insert_self _ _
        · exact absurd (hH_to_G u T.w₂ (hU1_ne_x u huU1) hTw2_ne_y hadjH) (hno (valU u) huR)
      have hW_le : (T.W₁.filter fun w ↦ ∃ u ∈ R, f₁ u = valW w).card ≤ R.card := by
        let g : {w : {w : W // w ≠ w₀} // w ≠ w₂} → U := fun w ↦
          if hw : valW w ∈ T.W₁.image valW then (M₁.symm ⟨valW w, hw⟩).val else s
        refine Finset.card_le_card_of_injOn g ?_ ?_
        · intro w hw
          simp only [Finset.mem_coe] at hw ⊢
          obtain ⟨hw1, u, huR, hfu⟩ := Finset.mem_filter.mp hw
          have hwS : valW w ∈ T.W₁.image valW := Finset.mem_image.mpr ⟨w, hw1, rfl⟩
          simp only [g, hwS, ↓reduceDIte]
          have hM1u : M₁ ⟨u, hR_sub huR⟩ = ⟨valW w, hwS⟩ := Subtype.ext (by rw [← hf₁ u (hR_sub huR), hfu])
          have hsymm : (M₁.symm ⟨valW w, hwS⟩).val = u := congrArg Subtype.val (M₁.symm_apply_eq.mpr hM1u.symm)
          rwa [hsymm]
        · intro a ha b hb hab
          simp only [Finset.mem_coe] at ha hb
          have haS : valW a ∈ T.W₁.image valW := Finset.mem_image.mpr ⟨a, (Finset.mem_filter.mp ha).1, rfl⟩
          have hbS : valW b ∈ T.W₁.image valW := Finset.mem_image.mpr ⟨b, (Finset.mem_filter.mp hb).1, rfl⟩
          simp only [g, haS, hbS, ↓reduceDIte] at hab
          exact hvalW_inj (congrArg (fun z : {w : W // w ∈ T.W₁.image valW} ↦ z.val) (M₁.symm.injective (Subtype.ext hab)))
      have hR_eq : R.card = S_H.card := by
        have h1 : R = S_H.image valU := by
          ext u; constructor
          · intro huR
            obtain ⟨uH, huH, rfl⟩ := Finset.mem_image.mp (hR_sub huR)
            exact Finset.mem_image.mpr ⟨uH, Finset.mem_filter.mpr ⟨huH, huR⟩, rfl⟩
          · intro hu
            obtain ⟨uH, huH, rfl⟩ := Finset.mem_image.mp hu
            exact (Finset.mem_filter.mp huH).2
        rw [h1, Finset.card_image_of_injective _ hvalU_inj]
      have h1 : (Finset.univ.filter fun w ↦ ∃ u ∈ S_H, H.adj u w).card ≤ imgR.card := Finset.card_le_card hN_sub
      have h2 : imgR.card ≤ (T.W₁.filter fun w ↦ ∃ u ∈ R, f₁ u = valW w).card + 1 := Finset.card_insert_le _ _
      have h3 : S_H.card + 2 ≤ (Finset.univ.filter fun w ↦ ∃ u ∈ S_H, H.adj u w).card := hHall
      omega)
  -- 2. Split L₁ and L₂ at last intersection z!
  obtain ⟨z, Q, P₁', P₂', hQ, hQlast, hP1_sub, hP2_sub, hch1, hch2⟩ :=
    split_two_finChains hL₁ hL₂ hL₁_end hL₂_end
  have hz_mem : z ∈ T.U₁.image valU := hQlast ▸ hQ.mem_S _ (List.getElem_mem _)
  have hu_src_not : u_src ∉ T.U₁.image valU := by
    intro h
    obtain ⟨uH, huH, heq⟩ := Finset.mem_image.mp h
    rcases hu_src with rfl | rfl
    · exact hU1_ne_x uH huH (Subtype.ext (Subtype.ext heq))
    · exact uH.1.2 heq
  have hu_src_w0 : G.adj u_src w₀ := by
    rw [bicBoth_w0_adj_iff hadj hdegW]; exact Or.inr hu_src
  -- 3. Shift M₁ along Q using u_src!
  obtain ⟨M', hM'_adj, f', hf', L_rev, hf'_out, hLrev_sub, hch_w0⟩ :=
    shift_matching_along_finChain M₁ hM₁ f₁ hf₁ hu_src_not hu_src_w0 hQ hQlast hu_src_s
  -- Transfer hch1 and hch2 from f₁ to f' (since P₁', P₂' are disjoint from Q!)
  have htr : ∀ {t : W} {L : List U}, (∀ v ∈ L, v ∈ T.U₁.image valU ∧ v ∉ Q) →
      AltChain G f₁ z t L → AltChain G f' z t L := by
    intro t L hsub hch
    refine ⟨hch.nodup, hch.empty_adj, ?_, ?_, hch.last_adj⟩
    · intro hpos
      have hm := hsub _ (List.getElem_mem hpos)
      rw [(hf'_out _ hm.1 hm.2).1]; exact hch.head_adj hpos
    · intro k hk
      have hm := hsub _ (List.getElem_mem hk)
      rw [(hf'_out _ hm.1 hm.2).1]; exact hch.mid_adj k hk
  refine ⟨z, hz_mem, M', hM'_adj, f', hf', L_rev, P₁', P₂',
    fun v hv ↦ (hLrev_sub v hv).1,
    fun v hv ↦ ⟨(hP1_sub v hv).1, fun heq ↦ (hP1_sub v hv).2 (heq ▸ hQlast ▸ List.getElem_mem _)⟩,
    fun v hv ↦ ⟨(hP2_sub v hv).1, fun heq ↦ (hP2_sub v hv).2.1 (heq ▸ hQlast ▸ List.getElem_mem _)⟩,
    hch_w0, htr hP1_sub hch1, htr (fun v hv ↦ ⟨(hP2_sub v hv).1, (hP2_sub v hv).2.1⟩) hch2,
    ?_, ?_, fun v hv hv2 ↦ (hP2_sub v hv2).2.2 hv⟩
  · intro v hv hv1
    rcases (hLrev_sub v hv).2 with rfl | hvQ
    · exact hu_src_not (hP1_sub v hv1).1
    · exact (hP1_sub v hv1).2 hvQ
  · intro v hv hv2
    rcases (hLrev_sub v hv).2 with rfl | hvQ
    · exact hu_src_not (hP2_sub v hv2).1
    · exact (hP2_sub v hv2).2.1 hvQ

/-- **Helper: lift a matching `M : T.U₁ ≃ T.W₁` of `T.piece1` to `G` (when `T.u₁ = x, T.w₁ = y`).** -/
lemma lift_side_pm {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂}
    {w₁ w₂ : {w : W // w ≠ w₀}}
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (T : Trisector (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hm1 : HasMatchingMinor T.piece1 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hTu1 : T.u₁ = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩)
    (hTw1 : T.w₁ = ⟨w₁, hdegU.1⟩) :
    ∃ (M₁ : {u : U // u ∈ T.U₁.image fun u ↦ u.1.1} ≃ {w : W // w ∈ T.W₁.image fun w ↦ w.1.1})
      (_ : ∀ u, G.adj u.val (M₁ u).val), True := by
  classical
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let valU : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} → U := fun u ↦ u.1.1
  let valW : {w : {w : W // w ≠ w₀} // w ≠ w₂} → W := fun w ↦ w.1.1
  have hvalU_inj : Function.Injective valU := fun a b h ↦ Subtype.ext (Subtype.ext h)
  have hvalW_inj : Function.Injective valW := fun a b h ↦ Subtype.ext (Subtype.ext h)
  have hH4 : 4 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    card_U_ge_four_of_trisector hHbr T
  have hpfH : HasBipartitePfaffianSigning H :=
    hasBipartitePfaffianSigning_of_matchingMinor (hasMatchingMinor_bicBoth hGbr hadj hdegW hdegU) hpf
  have hbr1 : T.piece1.IsBrace := T.cut1.piece1_isBrace hHbr hH4
  have hpf1 : HasBipartitePfaffianSigning T.piece1 := hasBipartitePfaffianSigning_of_matchingMinor hm1 hpfH
  have h4_1 : 4 ≤ Fintype.card T.cut1.Piece1U :=
    four_le_card_of_isBrace_of_pfaffian (T.cut1.piece1_card hHbr hH4).1 hbr1 hpf1
  have hc11 : T.piece1.adj ⟨T.u₁, Finset.mem_union_right _ (by simp [FourCut.S_U, Trisector.cut1])⟩
      ⟨T.w₁, Finset.mem_union_right _ (by simp [FourCut.S_W, Trisector.cut1])⟩ :=
    Or.inr ⟨by simp [FourCut.S_U, Trisector.cut1], by simp [FourCut.S_W, Trisector.cut1]⟩
  have hc22 : T.piece1.adj ⟨T.u₂, Finset.mem_union_right _ (by simp [FourCut.S_U, Trisector.cut1])⟩
      ⟨T.w₂, Finset.mem_union_right _ (by simp [FourCut.S_W, Trisector.cut1])⟩ :=
    Or.inr ⟨by simp [FourCut.S_U, Trisector.cut1], by simp [FourCut.S_W, Trisector.cut1]⟩
  obtain ⟨M1p, hM1p, hM1u1, hM1u2⟩ := exists_pm_fixing_c4 hbr1 h4_1 _ _ _ _
    (fun h ↦ T.hu (congrArg Subtype.val h)) (fun h ↦ T.hw (congrArg Subtype.val h)) hc11 hc22
  obtain ⟨M1_0, _, hM1_0_adj⟩ := restrict_pm_piece1 T M1p hM1p
    (Or.inl ⟨congrArg Subtype.val hM1u1, congrArg Subtype.val hM1u2⟩)
  let eU : {u : U // u ∈ T.U₁.image valU} ≃ {u // u ∈ T.U₁} :=
    { toFun := fun u ↦ ⟨(Finset.mem_image.mp u.property).choose, (Finset.mem_image.mp u.property).choose_spec.1⟩
      invFun := fun u ↦ ⟨valU u.val, Finset.mem_image.mpr ⟨u.val, u.property, rfl⟩⟩
      left_inv := fun u ↦ Subtype.ext (Finset.mem_image.mp u.property).choose_spec.2
      right_inv := fun u ↦ Subtype.ext (hvalU_inj (Finset.mem_image.mp (Finset.mem_image.mpr ⟨u.val, u.property, rfl⟩)).choose_spec.2) }
  let eW : {w // w ∈ T.W₁} ≃ {w : W // w ∈ T.W₁.image valW} :=
    { toFun := fun w ↦ ⟨valW w.val, Finset.mem_image.mpr ⟨w.val, w.property, rfl⟩⟩
      invFun := fun w ↦ ⟨(Finset.mem_image.mp w.property).choose, (Finset.mem_image.mp w.property).choose_spec.1⟩
      left_inv := fun w ↦ Subtype.ext (hvalW_inj (Finset.mem_image.mp (Finset.mem_image.mpr ⟨w.val, w.property, rfl⟩)).choose_spec.2)
      right_inv := fun w ↦ Subtype.ext (Finset.mem_image.mp w.property).choose_spec.2 }
  let M₁ := (eU.trans M1_0).trans eW
  refine ⟨M₁, fun u ↦ ?_, trivial⟩
  obtain ⟨uH, huH, hval⟩ := Finset.mem_image.mp u.property
  have hu_eq : u = ⟨valU uH, Finset.mem_image.mpr ⟨uH, huH, rfl⟩⟩ := Subtype.ext hval.symm
  rw [hu_eq]
  have h1 : eU ⟨valU uH, Finset.mem_image.mpr ⟨uH, huH, rfl⟩⟩ = ⟨uH, huH⟩ := eU.right_inv ⟨uH, huH⟩
  have hMeq : (M₁ ⟨valU uH, Finset.mem_image.mpr ⟨uH, huH, rfl⟩⟩).val = valW (M1_0 ⟨uH, huH⟩).val := by
    simp [M₁, h1, eW]
  rw [hMeq]
  have hadjH := hM1_0_adj ⟨uH, huH⟩
  rw [bicBoth_adj_iff hdegW] at hadjH
  have hu1 : uH.1.1 ≠ u₁ := fun h ↦ Finset.disjoint_left.mp T.hU_disjS (show uH ∈ _ by simp [huH])
    (by have : uH = T.u₁ := hTu1.symm ▸ Subtype.ext (Subtype.ext h); simp [this])
  have hw1 : (M1_0 ⟨uH, huH⟩).val.1 ≠ w₁ := fun h ↦ Finset.disjoint_left.mp T.hW_disjS
    (show (M1_0 ⟨uH, huH⟩).val ∈ _ by simp [(M1_0 ⟨uH, huH⟩).property])
    (by have : (M1_0 ⟨uH, huH⟩).val = T.w₁ := hTw1.symm ▸ Subtype.ext h; simp [this])
  simpa [valU, valW, hu1, hw1] using hadjH

/-- **Contradiction 4 (Case 9):** `hcontra_bothCut_case9`. -/
theorem hcontra_bothCut_case9_w2 {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂}
    {w₁ w₂ : {w : W // w ≠ w₀}}
    (_h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (T : Trisector (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hm1 : HasMatchingMinor T.piece1 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hm2 : HasMatchingMinor T.piece2 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hm3 : HasMatchingMinor T.piece3 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hTu1 : T.u₁ = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩)
    (hTw1 : T.w₁ = ⟨w₁, hdegU.1⟩)
    (hno2 : ∀ w ∈ T.W₂, ¬ G.adj u₁ w.1.1)
    (hu1_Tw2 : G.adj u₁ T.w₂.1.1) (hu1_w2 : G.adj u₁ w₂.1)
    (hu1' : ∃ u ∈ T.U₁, G.adj u.1.1 w₁.1)
    (hu2' : ∃ u ∈ T.U₂, G.adj u.1.1 w₂.1) : False := by
  classical
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let valU : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} → U := fun u ↦ u.1.1
  let valW : {w : {w : W // w ≠ w₀} // w ≠ w₂} → W := fun w ↦ w.1.1
  have hvalU_inj : Function.Injective valU := fun a b h ↦ Subtype.ext (Subtype.ext h)
  have hvalW_inj : Function.Injective valW := fun a b h ↦ Subtype.ext (Subtype.ext h)
  -- Side 1: M₁ : SU1 ≃ SW1 (with w₁.1) and L₁ : u₀ → T.w₂.1.1
  obtain ⟨M₁, hM₁_adj, f₁, hf₁, L₁, hL1_sub, hch_u0_Tw2⟩ :=
    side1_path_u0_to_w2 hadj hdegW hdegU hHbr T hm1 hGbr hpf hTu1 hTw1 (Or.inl rfl) hu1'
  -- Side 3: M₃ : T.U₃.image valU ≃ T.W₃.image valW
  obtain ⟨M₃, hM₃_adj, _⟩ := lift_side_pm hadj hdegW hdegU hGbr hpf hHbr T.rot.rot hm3 hTu1 hTw1
  -- Side 2: M₂ : T.U₂.image valU ≃ T.W₂.image valW
  obtain ⟨M₂, hM₂_adj, _⟩ := lift_side_pm hadj hdegW hdegU hGbr hpf hHbr T.rot hm2 hTu1 hTw1
  let f₂ : U → W := fun u ↦ if hu : u ∈ T.U₂.image valU then (M₂ ⟨u, hu⟩).val else w₀
  have hf₂ : ∀ u (hu : u ∈ T.U₂.image valU), f₂ u = (M₂ ⟨u, hu⟩).val := fun u hu ↦ dite_eq_left hu
  -- Backward reachability from u2' in T.U₂.image valU to find a u₂-neighbor w₂'' in T.W₂!
  obtain ⟨u2', hu2'_mem, hu2'_adj⟩ := hu2'
  -- Dual graph on T.W₂.image valW: use exists_finChain_of_closed on G.dual!
  -- Actually even simpler: directly define R_back = {v ∈ T.U₂.image valU | ∃ FinChain from v to u2'}
  let SU2 := T.U₂.image valU
  let SW2 := T.W₂.image valW
  let R_back : Finset U := SU2.filter fun s ↦ ∃ L : List U, ∃ hL : FinChain G f₂ SU2 s L,
    L[L.length - 1]'(Nat.sub_lt hL.hne zero_lt_one) = valU u2'
  have hu2'_R : valU u2' ∈ R_back := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨u2', hu2'_mem, rfl⟩, [valU u2'], ?_, by simp⟩
    exact ⟨by simp, by simp, by simp, fun v hv ↦ by rw [List.mem_singleton.mp hv]; exact Finset.mem_image.mpr ⟨u2', hu2'_mem, rfl⟩, fun i hi ↦ by simp at hi⟩
  have hR_back_cl : ∀ v ∈ SU2, ∀ u ∈ R_back, G.adj v (f₂ u) → v ∈ R_back := by
    intro v hv u hu hadjv
    obtain ⟨_, L, hL, hlast⟩ := Finset.mem_filter.mp hu
    by_cases hvL : v ∈ L
    · have hi : L.idxOf v < L.length := List.idxOf_lt_length_iff.mpr hvL
      let L' := L.drop (L.idxOf v)
      have hL'len : L'.length = L.length - L.idxOf v := List.length_drop
      refine Finset.mem_filter.mpr ⟨hv, L', ?_, ?_⟩
      · refine ⟨hL.nodup.drop, by omega, ?_, fun z hz ↦ hL.mem_S z (List.mem_of_mem_drop hz), ?_⟩
        · dsimp only [L']; rw [List.getElem_drop]; simp [List.getElem_idxOf hi]
        · intro k hk
          have hk' : L.idxOf v + k + 1 < L.length := by omega
          have h1 : L'[k]'(by omega) = L[L.idxOf v + k]'(by omega) := List.getElem_drop
          have h2 : L'[k + 1]'hk = L[L.idxOf v + k + 1]'hk' := by rw [List.getElem_drop]; simp [Nat.add_assoc]
          rw [h1, h2]; exact hL.step (L.idxOf v + k) hk'
      · have : L'[L'.length - 1]'(by omega) = L[L.length - 1]'(Nat.sub_lt hL.hne zero_lt_one) := by
          rw [List.getElem_drop]; congr 1; omega
        rw [this]; exact hlast
    · let L' := v :: L
      refine Finset.mem_filter.mpr ⟨hv, L', ?_, ?_⟩
      · refine ⟨List.nodup_cons.mpr ⟨hvL, hL.nodup⟩, by simp [L'], by simp [L'], ?_, ?_⟩
        · intro z hz; rcases List.mem_cons.mp hz with rfl | hz; exact hv; exact hL.mem_S z hz
        · intro k hk
          cases k with
          | zero => simp [L', hL.head_eq]; exact hadjv
          | succ m =>
            have hm : m + 1 < L.length := by simp [L'] at hk; omega
            simpa [L'] using hL.step m hm
      · have hpos := hL.hne
        have hlen : L'.length = L.length + 1 := rfl
        have : L'[L'.length - 1]'(by omega) = L[L.length - 1]'(Nat.sub_lt hpos zero_lt_one) := by
          have h1 : L'.length - 1 = (L.length - 1) + 1 := by omega
          simp only [L', h1, List.getElem_cons_succ]
        rw [this]; exact hlast
  -- By H.dual.IsBrace, some w ∈ M₂(R_back) is adjacent to T.u₁ in H → G.adj u₂ w!
  have hex_s : ∃ s ∈ R_back, G.adj u₂ (f₂ s) := by
    by_contra hno_u2
    push Not at hno_u2
    let S_W : Finset _ := T.W₂.filter fun w ↦ ∃ u ∈ R_back, f₂ u = valW w
    have hSW_ne : S_W.Nonempty := by
      obtain ⟨wH, hwH, hwval⟩ := Finset.mem_image.mp (M₂ ⟨valU u2', Finset.mem_image.mpr ⟨u2', hu2'_mem, rfl⟩⟩).property
      refine ⟨wH, Finset.mem_filter.mpr ⟨hwH, valU u2', hu2'_R, ?_⟩⟩
      rw [hf₂ _ (Finset.mem_image.mpr ⟨u2', hu2'_mem, rfl⟩)]; exact hwval.symm
    have hSW_le : S_W.card + 2 ≤ Fintype.card {w : {w : W // w ≠ w₀} // w ≠ w₂} := by
      have hd : Disjoint T.W₂ ({T.w₁, T.w₂} : Finset _) :=
        Finset.disjoint_left.mpr fun a ha hS ↦ Finset.disjoint_left.mp T.hW_disjS (by simp [ha]) hS
      have h1 := Finset.card_le_univ (T.W₂ ∪ {T.w₁, T.w₂})
      rw [Finset.card_union_of_disjoint hd, Finset.card_pair T.hw] at h1
      have h2 : S_W.card ≤ T.W₂.card := Finset.card_le_card (Finset.filter_subset _ _)
      omega
    have hHall := (isBrace_dual hHbr).2 S_W hSW_ne hSW_le
    let imgU : Finset _ := insert T.u₂ (T.U₂.filter fun u ↦ valU u ∈ R_back)
    have hN_sub : Finset.univ.filter (fun u ↦ ∃ w ∈ S_W, H.dual.adj w u) ⊆ imgU := by
      intro u hu
      obtain ⟨w, hwS, hadjH⟩ := (Finset.mem_filter.mp hu).2
      change H.adj u w at hadjH
      obtain ⟨hwW2, v, hvR, hfv⟩ := Finset.mem_filter.mp hwS
      have hcov : u ∈ T.U₁ ∪ T.U₂ ∪ T.U₃ ∪ {T.u₁, T.u₂} := by rw [T.hU_cover]; exact Finset.mem_univ _
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hcov
      rcases hcov with ((h1 | h2) | h3) | (rfl | rfl)
      · exact absurd hadjH (T.hno12 u h1 w hwW2)
      · have hGu : G.adj (valU u) (valW w) := by
          rw [bicBoth_adj_iff hdegW] at hadjH
          have hu1 : u.1.1 ≠ u₁ := fun h ↦ Finset.disjoint_left.mp T.hU_disjS (show u ∈ _ by simp [h2])
            (by have : u = T.u₁ := hTu1.symm ▸ Subtype.ext (Subtype.ext h); simp [this])
          have hw1 : w.1 ≠ w₁ := fun h ↦ Finset.disjoint_left.mp T.hW_disjS (show w ∈ _ by simp [hwW2])
            (by have : w = T.w₁ := hTw1.symm ▸ Subtype.ext h; simp [this])
          simpa [valU, valW, hu1, hw1] using hadjH
        have huR : valU u ∈ R_back := hR_back_cl (valU u) (Finset.mem_image.mpr ⟨u, h2, rfl⟩) v hvR (hfv.symm ▸ hGu)
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨h2, huR⟩)
      · exact absurd hadjH (T.hno32 u h3 w hwW2)
      · -- u = T.u₁ = x: H.adj x w → G.adj u₁ w ∨ G.adj u₂ w
        rw [hTu1, bicBoth_adj_iff hdegW] at hadjH
        have hw1 : w.1 ≠ w₁ := fun h ↦ Finset.disjoint_left.mp T.hW_disjS (show w ∈ _ by simp [hwW2])
          (by have : w = T.w₁ := hTw1.symm ▸ Subtype.ext h; simp [this])
        simp only [hw1, ↓reduceIte] at hadjH
        rcases hadjH with h1 | h2
        · exact absurd h1 (hno2 w hwW2)
        · exact absurd (hfv.symm ▸ h2) (hno_u2 v hvR)
      · exact Finset.mem_insert_self _ _
    have hcard_eq : S_W.card = R_back.card := by
      have h1 : S_W.image valW = R_back.image f₂ := by
        ext w; constructor
        · intro hw
          obtain ⟨wH, hwH, rfl⟩ := Finset.mem_image.mp hw
          obtain ⟨_, u, huR, hfu⟩ := Finset.mem_filter.mp hwH
          exact Finset.mem_image.mpr ⟨u, huR, hfu⟩
        · intro hw
          obtain ⟨u, huR, rfl⟩ := Finset.mem_image.mp hw
          have huS : u ∈ SU2 := (Finset.mem_filter.mp huR).1
          obtain ⟨wH, hwH, hwval⟩ := Finset.mem_image.mp (M₂ ⟨u, huS⟩).property
          exact Finset.mem_image.mpr ⟨wH, Finset.mem_filter.mpr ⟨hwH, u, huR, by rw [hf₂ u huS]; exact hwval.symm⟩, hwval.trans (hf₂ u huS).symm⟩
      have hf2_inj : Set.InjOn f₂ (R_back : Set U) := by
        intro a ha b hb hab
        have haS := (Finset.mem_filter.mp ha).1
        have hbS := (Finset.mem_filter.mp hb).1
        rw [hf₂ a haS, hf₂ b hbS] at hab
        exact congrArg Subtype.val (M₂.injective (Subtype.ext hab))
      have hcard_f2 : (R_back.image f₂).card = R_back.card := Finset.card_image_of_injOn (fun a ha b hb hab ↦ hf2_inj ha hb hab)
      rw [← Finset.card_image_of_injective S_W hvalW_inj, h1, hcard_f2]
    have hU_eq : (T.U₂.filter fun u ↦ valU u ∈ R_back).card = R_back.card := by
      have h1 : R_back = (T.U₂.filter fun u ↦ valU u ∈ R_back).image valU := by
        ext u; constructor
        · intro huR
          obtain ⟨uH, huH, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp huR).1
          exact Finset.mem_image.mpr ⟨uH, Finset.mem_filter.mpr ⟨huH, huR⟩, rfl⟩
        · intro hu
          obtain ⟨uH, huH, rfl⟩ := Finset.mem_image.mp hu
          exact (Finset.mem_filter.mp huH).2
      rw [← Finset.card_image_of_injective _ hvalU_inj, ← h1]
    have h1 : (Finset.univ.filter fun u ↦ ∃ w ∈ S_W, H.dual.adj w u).card ≤ imgU.card := Finset.card_le_card hN_sub
    have h2 : imgU.card ≤ (T.U₂.filter fun u ↦ valU u ∈ R_back).card + 1 := Finset.card_insert_le _ _
    have h3 : S_W.card + 2 ≤ (Finset.univ.filter fun u ↦ ∃ w ∈ S_W, H.dual.adj w u).card := hHall
    omega
  obtain ⟨s, hsR, hu2_s⟩ := hex_s
  obtain ⟨hsS, Ls, hLs, hLs_last⟩ := Finset.mem_filter.mp hsR
  -- Call side_branch_of_finChain on T.rot!
  obtain ⟨z₂, hz2_mem, M₂', hM₂'_adj, f₂', hf₂', Lw0, Lw2_p, LTw2,
    hLw0_sub, hLw2_sub, hLTw2_sub, hch_z_w0, hch_z_w2, hch_z_Tw2,
    hd_0_w2, hd_0_Tw2, hd_w2_Tw2⟩ :=
    side_branch_of_finChain hadj hdegW hHbr T.rot hdegU hTu1 hTw1
      M₂ hM₂_adj f₂ hf₂ (Or.inr rfl) hsS hu2_s hLs (by rw [hLs_last]; exact hu2'_adj)
  -- Assemble K_{3,3} on X = {u₀, u₁, z₂} and Y = {w₀, w₂.1, T.w₂.1.1}!
  let K₀ : BipGraph (Fin 3) (Fin 3) := { adj := fun _ _ ↦ False, decAdj := fun _ _ ↦ inferInstance }
  let ιU : Fin 3 → U := ![u₀, u₁, z₂]
  let ιW : Fin 3 → W := ![w₀, w₂.1, T.w₂.1.1]
  have hz2_ne_u0 : z₂ ≠ u₀ := by
    obtain ⟨uH, _, rfl⟩ := Finset.mem_image.mp hz2_mem
    exact fun h ↦ uH.2 (Subtype.ext h)
  have hz2_ne_u1 : z₂ ≠ u₁ := by
    obtain ⟨uH, huH, rfl⟩ := Finset.mem_image.mp hz2_mem
    change uH ∈ T.U₂ at huH
    exact fun h ↦ Finset.disjoint_left.mp T.hU_disjS (show uH ∈ _ by simp [huH])
      (by have : uH = T.u₁ := hTu1.symm ▸ Subtype.ext (Subtype.ext h); simp [this])
  have hιU_inj : Function.Injective ιU := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [ιU] at hij ⊢
    · exact absurd hij (u0_ne_u1_of_degW hdegW)
    · exact absurd hij.symm hz2_ne_u0
    · exact absurd hij.symm (u0_ne_u1_of_degW hdegW)
    · exact absurd hij.symm hz2_ne_u1
    · exact absurd hij hz2_ne_u0
    · exact absurd hij hz2_ne_u1
  have hιW_inj : Function.Injective ιW := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [ιW] at hij ⊢
    · exact absurd hij.symm w₂.2
    · exact absurd hij.symm T.w₂.1.2
    · exact absurd hij w₂.2
    · exact absurd hij.symm (fun h ↦ T.w₂.2 (Subtype.ext h))
    · exact absurd hij T.w₂.1.2
    · exact absurd hij (fun h ↦ T.w₂.2 (Subtype.ext h))
  -- Partition U  {u₀, u₁, z₂} into SU1 ⊔ (insert u₂ (SU2.erase z₂)) ⊔ SU3
  -- Partition W  {w₀, w₂.1, T.w₂.1.1} into SW1 ⊔ SW2 ⊔ SW3
  let SU1 : Finset U := insert T.u₂.1.1 (T.U₁.image valU)
  let SW1 : Finset W := insert w₁.1 (T.W₁.image valW)
  let SU2' : Finset U := insert u₂ (SU2.erase z₂)
  let SU3 : Finset U := T.U₃.image valU
  let SW3 : Finset W := T.W₃.image valW
  have hdisjU_12 : Disjoint SU1 SU2' := Finset.disjoint_left.mpr fun u h1 h2 ↦ by
    rcases Finset.mem_insert.mp h2 with rfl | h2'
    · rcases Finset.mem_insert.mp h1 with h | h
      · exact T.u₂.1.2 h.symm
      · obtain ⟨uH, _, heq⟩ := Finset.mem_image.mp h; exact uH.1.2 heq
    · obtain ⟨uH2, huH2, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h2')
      rcases Finset.mem_insert.mp h1 with h | h
      · exact Finset.disjoint_left.mp T.hU_disjS (show uH2 ∈ _ by simp [huH2]) (by have : uH2 = T.u₂ := hvalU_inj h; simp [this])
      · obtain ⟨uH1, huH1, heq⟩ := Finset.mem_image.mp h
        exact Finset.disjoint_left.mp T.hU_disj12 huH1 (hvalU_inj heq ▸ huH2)
  have hdisjU_13 : Disjoint SU1 SU3 := Finset.disjoint_left.mpr fun u h1 h3 ↦ by
    obtain ⟨uH3, huH3, rfl⟩ := Finset.mem_image.mp h3
    rcases Finset.mem_insert.mp h1 with h | h
    · exact Finset.disjoint_left.mp T.hU_disjS (show uH3 ∈ _ by simp [huH3]) (by have : uH3 = T.u₂ := hvalU_inj h; simp [this])
    · obtain ⟨uH1, huH1, heq⟩ := Finset.mem_image.mp h
      exact Finset.disjoint_left.mp T.hU_disj13 huH1 (hvalU_inj heq ▸ huH3)
  have hdisjU_23 : Disjoint SU2' SU3 := Finset.disjoint_left.mpr fun u h2 h3 ↦ by
    obtain ⟨uH3, huH3, rfl⟩ := Finset.mem_image.mp h3
    rcases Finset.mem_insert.mp h2 with h | h2'
    · exact uH3.1.2 h
    · obtain ⟨uH2, huH2, heq⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h2')
      exact Finset.disjoint_left.mp T.hU_disj23 huH2 (hvalU_inj heq ▸ huH3)
  have hdisjW_12 : Disjoint SW1 SW2 := Finset.disjoint_left.mpr fun w h1 h2 ↦ by
    obtain ⟨wH2, hwH2, rfl⟩ := Finset.mem_image.mp h2
    rcases Finset.mem_insert.mp h1 with h | h
    · exact Finset.disjoint_left.mp T.hW_disjS (show wH2 ∈ _ by simp [hwH2]) (by have : wH2 = T.w₁ := hTw1.symm ▸ Subtype.ext (Subtype.ext h); simp [this])
    · obtain ⟨wH1, hwH1, heq⟩ := Finset.mem_image.mp h
      exact Finset.disjoint_left.mp T.hW_disj12 hwH1 (hvalW_inj heq ▸ hwH2)
  have hdisjW_13 : Disjoint SW1 SW3 := Finset.disjoint_left.mpr fun w h1 h3 ↦ by
    obtain ⟨wH3, hwH3, rfl⟩ := Finset.mem_image.mp h3
    rcases Finset.mem_insert.mp h1 with h | h
    · exact Finset.disjoint_left.mp T.hW_disjS (show wH3 ∈ _ by simp [hwH3]) (by have : wH3 = T.w₁ := hTw1.symm ▸ Subtype.ext (Subtype.ext h); simp [this])
    · obtain ⟨wH1, hwH1, heq⟩ := Finset.mem_image.mp h
      exact Finset.disjoint_left.mp T.hW_disj13 hwH1 (hvalW_inj heq ▸ hwH3)
  have hdisjW_23 : Disjoint SW2 SW3 := Finset.disjoint_left.mpr fun w h2 h3 ↦ by
    obtain ⟨wH2, hwH2, rfl⟩ := Finset.mem_image.mp h2
    obtain ⟨wH3, hwH3, heq⟩ := Finset.mem_image.mp h3
    exact Finset.disjoint_left.mp T.hW_disj23 hwH2 (hvalW_inj heq.symm ▸ hwH3)
  have hU_rest : ∀ u : U, u ∉ Set.range ιU ↔ u ∈ SU1 ∨ u ∈ SU2' ∨ u ∈ SU3 := by
    intro u
    have hiff : u ∉ Set.range ιU ↔ u₀ ≠ u ∧ u₁ ≠ u ∧ z₂ ≠ u := by
      simp only [Set.mem_range, not_exists]
      exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨a, b, c⟩ i ↦ by fin_cases i <;> assumption⟩
    rw [hiff]
    constructor
    · rintro ⟨hu0, hu1, huz⟩
      by_cases hu2 : u = u₂
      · exact Or.inr (Or.inl (hu2 ▸ Finset.mem_insert_self _ _))
      · let uH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u, hu2⟩, fun h ↦ hu0 (congrArg Subtype.val h).symm⟩
        have hcov : uH ∈ T.U₁ ∪ T.U₂ ∪ T.U₃ ∪ {T.u₁, T.u₂} := by rw [T.hU_cover]; exact Finset.mem_univ _
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hcov
        rcases hcov with ((h1 | h2) | h3) | (hS1 | hS2)
        · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨uH, h1, rfl⟩))
        · exact Or.inr (Or.inl (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huz.symm, Finset.mem_image.mpr ⟨uH, h2, rfl⟩⟩)))
        · exact Or.inr (Or.inr (Finset.mem_image.mpr ⟨uH, h3, rfl⟩))
        · exact absurd (by have := congrArg valU (hS1.trans hTu1); exact this.symm) hu1
        · exact Or.inl (by have : u = T.u₂.1.1 := congrArg valU hS2; rw [this]; exact Finset.mem_insert_self _ _)
    · rintro (h1 | h2 | h3)
      · refine ⟨?_, ?_, ?_⟩
        · rcases Finset.mem_insert.mp h1 with rfl | h1'
          · exact fun h ↦ T.u₂.2 (Subtype.ext h.symm)
          · obtain ⟨uH, _, rfl⟩ := Finset.mem_image.mp h1'; exact fun h ↦ uH.2 (Subtype.ext h.symm)
        · rcases Finset.mem_insert.mp h1 with rfl | h1'
          · exact fun h ↦ T.hu (hTu1.trans (Subtype.ext (Subtype.ext h)))
          · obtain ⟨uH, huH, rfl⟩ := Finset.mem_image.mp h1'
            exact fun h ↦ Finset.disjoint_left.mp T.hU_disjS (show uH ∈ _ by simp [huH])
              (by have : uH = T.u₁ := hTu1.symm ▸ Subtype.ext (Subtype.ext h.symm); simp [this])
        · intro h
          obtain ⟨uH2, huH2, hval⟩ := Finset.mem_image.mp hz2_mem
          change uH2 ∈ T.U₂ at huH2
          rcases Finset.mem_insert.mp h1 with rfl | h1'
          · exact Finset.disjoint_left.mp T.hU_disjS (show uH2 ∈ _ by simp [huH2]) (by have : uH2 = T.u₂ := hvalU_inj (hval.trans h); simp [this])
          · obtain ⟨uH1, huH1, rfl⟩ := Finset.mem_image.mp h1'
            exact Finset.disjoint_left.mp T.hU_disj12 huH1 (hvalU_inj (hval.trans h) ▸ huH2)
      · rcases Finset.mem_insert.mp h2 with rfl | h2'
        · exact ⟨hu₀, hdegW.1, fun h ↦ by obtain ⟨uH, _, hval⟩ := Finset.mem_image.mp hz2_mem; exact uH.1.2 (hval.trans h)⟩
        · obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp h2'
          obtain ⟨uH, huH, rfl⟩ := Finset.mem_image.mp hmem
          exact ⟨fun h ↦ uH.2 (Subtype.ext h.symm),
            fun h ↦ Finset.disjoint_left.mp T.hU_disjS (show uH ∈ _ by simp [huH])
              (by have : uH = T.u₁ := hTu1.symm ▸ Subtype.ext (Subtype.ext h.symm); simp [this]),
            hne.symm⟩
      · obtain ⟨uH, huH, rfl⟩ := Finset.mem_image.mp h3
        refine ⟨fun h ↦ uH.2 (Subtype.ext h.symm),
          fun h ↦ Finset.disjoint_left.mp T.hU_disjS (show uH ∈ _ by simp [huH])
            (by have : uH = T.u₁ := hTu1.symm ▸ Subtype.ext (Subtype.ext h.symm); simp [this]),
          fun h ↦ ?_⟩
        obtain ⟨uH2, huH2, hval⟩ := Finset.mem_image.mp hz2_mem
        exact Finset.disjoint_left.mp T.hU_disj23 huH2 (hvalU_inj (hval.trans h) ▸ huH)
  have hW_rest : ∀ w : W, w ∉ Set.range ιW ↔ w ∈ SW1 ∨ w ∈ SW2 ∨ w ∈ SW3 := by
    intro w
    have hiff : w ∉ Set.range ιW ↔ w₀ ≠ w ∧ w₂.1 ≠ w ∧ T.w₂.1.1 ≠ w := by
      simp only [Set.mem_range, not_exists]
      exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨a, b, c⟩ i ↦ by fin_cases i <;> assumption⟩
    rw [hiff]
    constructor
    · rintro ⟨hw0, hw2, hTw2⟩
      let wH : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨⟨w, hw0.symm⟩, fun h ↦ hw2 (congrArg Subtype.val h).symm⟩
      have hcov : wH ∈ T.W₁ ∪ T.W₂ ∪ T.W₃ ∪ {T.w₁, T.w₂} := by rw [T.hW_cover]; exact Finset.mem_univ _
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hcov
      rcases hcov with ((h1 | h2) | h3) | (hS1 | hS2)
      · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨wH, h1, rfl⟩))
      · exact Or.inr (Or.inl (Finset.mem_image.mpr ⟨wH, h2, rfl⟩))
      · exact Or.inr (Or.inr (Finset.mem_image.mpr ⟨wH, h3, rfl⟩))
      · exact Or.inl (by have : w = w₁.1 := congrArg valW (hS1.trans hTw1); rw [this]; exact Finset.mem_insert_self _ _)
      · exact absurd (by have := congrArg valW hS2; exact this.symm) hTw2
    · rintro (h1 | h2 | h3)
      · rcases Finset.mem_insert.mp h1 with rfl | h1'
        · exact ⟨w₁.2.symm, fun h ↦ hdegU.1 (Subtype.ext h.symm),
            fun h ↦ T.hw (hTw1.trans (Subtype.ext (Subtype.ext h.symm)))⟩
        · obtain ⟨wH, hwH, rfl⟩ := Finset.mem_image.mp h1'
          exact ⟨wH.1.2.symm, fun h ↦ wH.2 (Subtype.ext h.symm),
            fun h ↦ Finset.disjoint_left.mp T.hW_disjS (show wH ∈ _ by simp [hwH]) (by have : wH = T.w₂ := hvalW_inj h.symm; simp [this])⟩
      · obtain ⟨wH, hwH, rfl⟩ := Finset.mem_image.mp h2
        exact ⟨wH.1.2.symm, fun h ↦ wH.2 (Subtype.ext h.symm),
          fun h ↦ Finset.disjoint_left.mp T.hW_disjS (show wH ∈ _ by simp [hwH]) (by have : wH = T.w₂ := hvalW_inj h.symm; simp [this])⟩
      · obtain ⟨wH, hwH, rfl⟩ := Finset.mem_image.mp h3
        exact ⟨wH.1.2.symm, fun h ↦ wH.2 (Subtype.ext h.symm),
          fun h ↦ Finset.disjoint_left.mp T.hW_disjS (show wH ∈ _ by simp [hwH]) (by have : wH = T.w₂ := hvalW_inj h.symm; simp [this])⟩
  let mRestFun : {u : U // u ∉ Set.range ιU} → {w : W // w ∉ Set.range ιW} := fun u ↦
    if h1 : u.val ∈ SU1 then ⟨(M₁ ⟨u.val, h1⟩).val, (hW_rest _).mpr (Or.inl (M₁ ⟨u.val, h1⟩).property)⟩
    else if h2 : u.val ∈ SU2' then ⟨(M₂' ⟨u.val, h2⟩).val, (hW_rest _).mpr (Or.inr (Or.inl (M₂' ⟨u.val, h2⟩).property))⟩
    else
      have h3 : u.val ∈ SU3 := ((hU_rest u.val).mp u.property).resolve_left h1 |>.resolve_left h2
      ⟨(M₃ ⟨u.val, h3⟩).val, (hW_rest _).mpr (Or.inr (Or.inr (M₃ ⟨u.val, h3⟩).property))⟩
  have hmRest_inj : Function.Injective mRestFun := by
    intro a b hab
    have hval := congrArg Subtype.val hab
    by_cases ha1 : a.val ∈ SU1 <;> by_cases hb1 : b.val ∈ SU1
    · simp only [mRestFun, ha1, hb1, ↓reduceDIte] at hval
      exact Subtype.ext (congrArg (fun x : {u : U // u ∈ SU1} ↦ x.val) (M₁.injective (Subtype.ext hval)))
    · by_cases hb2 : b.val ∈ SU2'
      · simp only [mRestFun, ha1, hb1, hb2, ↓reduceDIte] at hval
        exact absurd (hval ▸ (M₂' ⟨b.val, hb2⟩).property) (Finset.disjoint_left.mp hdisjW_12 (M₁ ⟨a.val, ha1⟩).property)
      · have hb3 : b.val ∈ SU3 := ((hU_rest b.val).mp b.property).resolve_left hb1 |>.resolve_left hb2
        simp only [mRestFun, ha1, hb1, hb2, ↓reduceDIte] at hval
        exact absurd (hval ▸ (M₃ ⟨b.val, hb3⟩).property) (Finset.disjoint_left.mp hdisjW_13 (M₁ ⟨a.val, ha1⟩).property)
    · by_cases ha2 : a.val ∈ SU2'
      · simp only [mRestFun, ha1, hb1, ha2, ↓reduceDIte] at hval
        exact absurd (hval.symm ▸ (M₂' ⟨a.val, ha2⟩).property) (Finset.disjoint_left.mp hdisjW_12 (M₁ ⟨b.val, hb1⟩).property)
      · have ha3 : a.val ∈ SU3 := ((hU_rest a.val).mp a.property).resolve_left ha1 |>.resolve_left ha2
        simp only [mRestFun, ha1, hb1, ha2, ↓reduceDIte] at hval
        exact absurd (hval.symm ▸ (M₃ ⟨a.val, ha3⟩).property) (Finset.disjoint_left.mp hdisjW_13 (M₁ ⟨b.val, hb1⟩).property)
    · by_cases ha2 : a.val ∈ SU2' <;> by_cases hb2 : b.val ∈ SU2'
      · simp only [mRestFun, ha1, hb1, ha2, hb2, ↓reduceDIte] at hval
        exact Subtype.ext (congrArg (fun x : {u : U // u ∈ SU2'} ↦ x.val) (M₂'.injective (Subtype.ext hval)))
      · have hb3 : b.val ∈ SU3 := ((hU_rest b.val).mp b.property).resolve_left hb1 |>.resolve_left hb2
        simp only [mRestFun, ha1, hb1, ha2, hb2, ↓reduceDIte] at hval
        exact absurd (hval ▸ (M₃ ⟨b.val, hb3⟩).property) (Finset.disjoint_left.mp hdisjW_23 (M₂' ⟨a.val, ha2⟩).property)
      · have ha3 : a.val ∈ SU3 := ((hU_rest a.val).mp a.property).resolve_left ha1 |>.resolve_left ha2
        simp only [mRestFun, ha1, hb1, ha2, hb2, ↓reduceDIte] at hval
        exact absurd (hval.symm ▸ (M₃ ⟨a.val, ha3⟩).property) (Finset.disjoint_left.mp hdisjW_23 (M₂' ⟨b.val, hb2⟩).property)
      · have ha3 : a.val ∈ SU3 := ((hU_rest a.val).mp a.property).resolve_left ha1 |>.resolve_left ha2
        have hb3 : b.val ∈ SU3 := ((hU_rest b.val).mp b.property).resolve_left hb1 |>.resolve_left hb2
        simp only [mRestFun, ha1, hb1, ha2, hb2, ↓reduceDIte] at hval
        exact Subtype.ext (congrArg (fun x : {u : U // u ∈ SU3} ↦ x.val) (M₃.injective (Subtype.ext hval)))
  have hcard_rest : Fintype.card {u : U // u ∉ Set.range ιU} = Fintype.card {w : W // w ∉ Set.range ιW} := by
    have h1 := Fintype.card_subtype_compl (fun u : U ↦ u ∈ Set.range ιU)
    have h2 := Fintype.card_subtype_compl (fun w : W ↦ w ∈ Set.range ιW)
    have h3 : Fintype.card {u : U // u ∈ Set.range ιU} = 3 := by
      rw [Fintype.card_congr (Equiv.ofInjective ιU hιU_inj).symm]; simp
    have h4 : Fintype.card {w : W // w ∈ Set.range ιW} = 3 := by
      rw [Fintype.card_congr (Equiv.ofInjective ιW hιW_inj).symm]; simp
    rw [h1, h2, h3, h4, hGbr.1]
  let M_rest := Equiv.ofBijective mRestFun ((Fintype.bijective_iff_injective_and_card mRestFun).mpr ⟨hmRest_inj, hcard_rest⟩)
  let cs : ConformalSubgraph K₀ G :=
    { ιU := ⟨ιU, hιU_inj⟩, ιW := ⟨ιW, hιW_inj⟩,
      map_adj := fun _ _ h ↦ False.elim h, M_rest := M_rest,
      M_rest_adj := fun u ↦ by
        change G.adj u.val (mRestFun u).val
        by_cases h1 : u.val ∈ SU1
        · simp only [mRestFun, h1, ↓reduceDIte]; exact hM₁_adj ⟨u.val, h1⟩
        · by_cases h2 : u.val ∈ SU2'
          · simp only [mRestFun, h1, h2, ↓reduceDIte]; exact hM₂'_adj ⟨u.val, h2⟩
          · simp only [mRestFun, h1, h2, ↓reduceDIte]; exact hM₃_adj ⟨u.val, _⟩ }
  -- Build the 9 AltPaths!
  have hsub1 : ∀ v ∈ L₁, v ∉ Set.range cs.ιU := fun v hv ↦ (hU_rest v).mpr (Or.inl (hL1_sub v hv))
  have hag1 : ∀ v (hv : v ∈ L₁), (cs.M_rest ⟨v, hsub1 v hv⟩).val = f₁ v := fun v hv ↦ by
    have h1 : v ∈ SU1 := hL1_sub v hv
    change (mRestFun ⟨v, hsub1 v hv⟩).val = f₁ v
    simp only [mRestFun, h1, ↓reduceDIte]; exact (hf₁ v h1).symm
  have hsub2_0 : ∀ v ∈ Lw0, v ∉ Set.range cs.ιU := fun v hv ↦ (hU_rest v).mpr (Or.inr (Or.inl (hLw0_sub v hv)))
  have hag2_0 : ∀ v (hv : v ∈ Lw0), (cs.M_rest ⟨v, hsub2_0 v hv⟩).val = f₂' v := fun v hv ↦ by
    have h2 : v ∈ SU2' := hLw0_sub v hv
    have h1 : v ∉ SU1 := Finset.disjoint_right.mp hdisjU_12 h2
    change (mRestFun ⟨v, hsub2_0 v hv⟩).val = f₂' v
    simp only [mRestFun, h1, h2, ↓reduceDIte]; exact (hf₂' v h2).symm
  have hsub2_w2 : ∀ v ∈ Lw2_p, v ∉ Set.range cs.ιU := fun v hv ↦
    (hU_rest v).mpr (Or.inr (Or.inl (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(hLw2_sub v hv).2, (hLw2_sub v hv).1⟩))))
  have hag2_w2 : ∀ v (hv : v ∈ Lw2_p), (cs.M_rest ⟨v, hsub2_w2 v hv⟩).val = f₂' v := fun v hv ↦ by
    have h2 : v ∈ SU2' := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(hLw2_sub v hv).2, (hLw2_sub v hv).1⟩)
    have h1 : v ∉ SU1 := Finset.disjoint_right.mp hdisjU_12 h2
    change (mRestFun ⟨v, hsub2_w2 v hv⟩).val = f₂' v
    simp only [mRestFun, h1, h2, ↓reduceDIte]; exact (hf₂' v h2).symm
  have hsub2_Tw2 : ∀ v ∈ LTw2, v ∉ Set.range cs.ιU := fun v hv ↦
    (hU_rest v).mpr (Or.inr (Or.inl (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(hLTw2_sub v hv).2, (hLTw2_sub v hv).1⟩))))
  have hag2_Tw2 : ∀ v (hv : v ∈ LTw2), (cs.M_rest ⟨v, hsub2_Tw2 v hv⟩).val = f₂' v := fun v hv ↦ by
    have h2 : v ∈ SU2' := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(hLTw2_sub v hv).2, (hLTw2_sub v hv).1⟩)
    have h1 : v ∉ SU1 := Finset.disjoint_right.mp hdisjU_12 h2
    change (mRestFun ⟨v, hsub2_Tw2 v hv⟩).val = f₂' v
    simp only [mRestFun, h1, h2, ↓reduceDIte]; exact (hf₂' v h2).symm
  have hu0_w2 : G.adj u₀ w₂.1 := (bicBoth_u0_adj_iff hadj hdegW hdegU w₂.1).mpr (Or.inr (Or.inr rfl))
  have hu1_w0 : G.adj u₁ w₀ := (bicBoth_w0_adj_iff hadj hdegW u₁).mpr (Or.inr (Or.inl rfl))
  let dirEdge : ∀ (i j : Fin 3), G.adj (cs.ιU i) (cs.ιW j) → AltPath cs i j := fun i j h ↦
    mkAltPathFromList cs i j [] List.nodup_nil (fun _ hm ↦ by simp at hm) (fun _ ↦ h)
      (fun hp ↦ by simp at hp) (fun _ hk ↦ by simp at hk) (fun hp ↦ by simp at hp)
  let Ps : ∀ (i j : Fin 3), AltPath cs i j := fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => dirEdge 0 0 hadj
    | ⟨0, _⟩, ⟨1, _⟩ => dirEdge 0 1 hu0_w2
    | ⟨0, _⟩, ⟨2, _⟩ => AltChain.toAltPath cs 0 2 f₁ L₁ hch_u0_Tw2 hsub1 hag1
    | ⟨1, _⟩, ⟨0, _⟩ => dirEdge 1 0 hu1_w0
    | ⟨1, _⟩, ⟨1, _⟩ => dirEdge 1 1 hu1_w2
    | ⟨1, _⟩, ⟨2, _⟩ => dirEdge 1 2 hu1_Tw2
    | ⟨2, _⟩, ⟨0, _⟩ => AltChain.toAltPath cs 2 0 f₂' Lw0 hch_z_w0 hsub2_0 hag2_0
    | ⟨2, _⟩, ⟨1, _⟩ => AltChain.toAltPath cs 2 1 f₂' Lw2_p hch_z_w2 hsub2_w2 hag2_w2
    | ⟨2, _⟩, ⟨2, _⟩ => AltChain.toAltPath cs 2 2 f₂' LTw2 hch_z_Tw2 hsub2_Tw2 hag2_Tw2
  have hdisj : ∀ (i₁ j₁ i₂ j₂ : Fin 3), (i₁, j₁) ≠ (i₂, j₂) → ∀ a b, (Ps i₁ j₁).us a ≠ (Ps i₂ j₂).us b := by
    intro i₁ j₁ i₂ j₂ hne a b hab
    -- Assign each (i, j) with nonempty path a tag in Fin 4: (0,2)->0, (2,0)->1, (2,1)->2, (2,2)->3
    have htag : ∀ (i j : Fin 3) (k : Fin (Ps i j).len),
        let v := ((Ps i j).us k).val
        (i = 0 ∧ j = 2 ∧ v ∈ L₁) ∨ (i = 2 ∧ j = 0 ∧ v ∈ Lw0) ∨
        (i = 2 ∧ j = 1 ∧ v ∈ Lw2_p) ∨ (i = 2 ∧ j = 2 ∧ v ∈ LTw2) := by
      intro i j k
      fin_cases i <;> fin_cases j <;> simp only [Ps, dirEdge, AltChain.toAltPath, mkAltPathFromList] at k ⊢
      · exact absurd k.isLt (by simp)
      · exact absurd k.isLt (by simp)
      · exact Or.inl ⟨rfl, rfl, List.getElem_mem k.isLt⟩
      · exact absurd k.isLt (by simp)
      · exact absurd k.isLt (by simp)
      · exact absurd k.isLt (by simp)
      · exact Or.inr (Or.inl ⟨rfl, rfl, List.getElem_mem k.isLt⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, List.getElem_mem k.isLt⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, List.getElem_mem k.isLt⟩))
    have h1 := htag i₁ j₁ a
    have h2 := htag i₂ j₂ b
    have hv : ((Ps i₁ j₁).us a).val = ((Ps i₂ j₂).us b).val := congrArg Subtype.val hab
    rw [hv] at h1
    rcases h1 with ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ <;>
    rcases h2 with ⟨rfl, rfl, h2⟩ | ⟨rfl, rfl, h2⟩ | ⟨rfl, rfl, h2⟩ | ⟨rfl, rfl, h2⟩
    · exact hne rfl
    · exact Finset.disjoint_left.mp hdisjU_12 (hL1_sub _ h1) (hLw0_sub _ h2)
    · exact Finset.disjoint_left.mp hdisjU_12 (hL1_sub _ h1) (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(hLw2_sub _ h2).2, (hLw2_sub _ h2).1⟩))
    · exact Finset.disjoint_left.mp hdisjU_12 (hL1_sub _ h1) (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(hLTw2_sub _ h2).2, (hLTw2_sub _ h2).1⟩))
    · exact Finset.disjoint_left.mp hdisjU_12 (hL1_sub _ h2) (hLw0_sub _ h1)
    · exact hne rfl
    · exact hd_0_w2 _ h1 h2
    · exact hd_0_Tw2 _ h1 h2
    · exact Finset.disjoint_left.mp hdisjU_12 (hL1_sub _ h2) (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(hLw2_sub _ h1).2, (hLw2_sub _ h1).1⟩))
    · exact hd_0_w2 _ h2 h1
    · exact hne rfl
    · exact hd_w2_Tw2 _ h1 h2
    · exact Finset.disjoint_left.mp hdisjU_12 (hL1_sub _ h2) (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(hLTw2_sub _ h1).2, (hLTw2_sub _ h1).1⟩))
    · exact hd_0_Tw2 _ h2 h1
    · exact hd_w2_Tw2 _ h2 h1
    · exact hne rfl
  exact not_pfaffian_of_k33_minor (hasMatchingMinor_k33_of_nine_altPaths K₀ cs Ps hdisj) hpf

/-- **Full Contradiction 4:** `hcontra_bothCut_case9` (handles both `G.adj u₁ w₁` and `G.adj u₁ w₂` via `bicBoth_swapW_iso`). -/
theorem hcontra_bothCut_case9 {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂}
    {w₁ w₂ : {w : W // w ≠ w₀}}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (T : Trisector (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hm1 : HasMatchingMinor T.piece1 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hm2 : HasMatchingMinor T.piece2 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hm3 : HasMatchingMinor T.piece3 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hTu1 : T.u₁ = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩)
    (hTw1 : T.w₁ = ⟨w₁, hdegU.1⟩)
    (hno1 : ∀ w ∈ T.W₁, ¬ G.adj u₁ w.1.1) (hno2 : ∀ w ∈ T.W₂, ¬ G.adj u₁ w.1.1)
    (_hno3 : ∀ w ∈ T.W₃, ¬ G.adj u₁ w.1.1)
    (hu1_Tw2 : G.adj u₁ T.w₂.1.1) (hu1_w12 : G.adj u₁ w₁.1 ∨ G.adj u₁ w₂.1)
    (hu1' : ∃ u ∈ T.U₁, G.adj u.1.1 w₁.1) (hu2' : ∃ u ∈ T.U₂, G.adj u.1.1 w₂.1) : False := by
  rcases hu1_w12 with hu1_w1 | hu1_w2
  · -- Swap w₁ ↔ w₂ and Side 1 ↔ Side 2!
    let isoW := bicBoth_swapW_iso hdegW hdegU
    have hdegU_sw : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₂ w₁ :=
      ⟨hdegU.1.symm, fun w ↦ (hdegU.2 w).trans or_comm⟩
    have hHbr_sw := isBrace_of_iso isoW hHbr
    have hms0 := trisector_pieces_of_iso isoW hm1 hm2 hm3
    let T1 := trisectorPerm3 (trisectorOfIso isoW T) (1 : Fin 3) (0 : Fin 3)
    have hms1 := trisectorPerm3_pieces hms0.1 hms0.2.1 hms0.2.2 1 0
    have hU1_eq : T1.U₁ = (trisectorOfIso isoW T).U₂ :=
      trisectorPerm3_U₁ (trisectorOfIso isoW T) (s1 := 1) (s2 := 0) (by decide)
    have hU2_eq : T1.U₂ = (trisectorOfIso isoW T).U₁ :=
      trisectorPerm3_U₂ (trisectorOfIso isoW T) (s1 := 1) (s2 := 0) (by decide)
    have hW2_eq : T1.W₂ = (trisectorOfIso isoW T).W₁ :=
      trisectorPerm3_W₂ (trisectorOfIso isoW T) (s1 := 1) (s2 := 0) (by decide)
    have hTu1_1 : T1.u₁ = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ := by
      change (trisectorOfIso isoW T).u₁ = _
      simp [trisectorOfIso, hTu1, isoW, bicBoth_swapW_iso]
    have hTw1_1 : T1.w₁ = ⟨w₂, hdegU_sw.1⟩ := by
      change (trisectorOfIso isoW T).w₁ = _
      simp [trisectorOfIso, hTw1, isoW, bicBoth_swapW_iso]
    have hTw2_val : T1.w₂.1.1 = T.w₂.1.1 := by
      change (isoW.eW T.w₂).1.1 = T.w₂.1.1
      have hne : T.w₂.1 ≠ w₁ := fun h ↦ T.hw (hTw1.trans (Subtype.ext h.symm))
      simp [isoW, bicBoth_swapW_iso, hne]
    exact hcontra_bothCut_case9_w2 h5 hGbr hpf hadj hdegW hdegU_sw hHbr_sw T1
      hms1.1 hms1.2.1 hms1.2.2 hTu1_1 hTw1_1
      (fun w hw ↦ by
        rw [hW2_eq] at hw
        simp only [trisectorOfIso, Finset.mem_map, Equiv.coe_toEmbedding] at hw
        obtain ⟨w', hw', rfl⟩ := hw
        have hne : w'.1 ≠ w₁ := fun h ↦ Finset.disjoint_left.mp T.hW_disjS (show w' ∈ T.W₁ ∪ T.W₂ ∪ T.W₃ by simp [hw']) (by rw [show w' = T.w₁ from (Subtype.ext h).trans hTw1.symm]; simp)
        have hval : (isoW.eW w').1.1 = w'.1.1 := by simp [isoW, bicBoth_swapW_iso, hne]
        rw [hval]; exact hno1 w' hw')
      (by rw [hTw2_val]; exact hu1_Tw2) hu1_w1
      (by
        obtain ⟨u, hu, hadj_u⟩ := hu2'
        refine ⟨isoW.eU u, ?_, by simpa [isoW, bicBoth_swapW_iso] using hadj_u⟩
        rw [hU1_eq]; simp [trisectorOfIso, hu])
      (by
        obtain ⟨u, hu, hadj_u⟩ := hu1'
        refine ⟨isoW.eU u, ?_, by simpa [isoW, bicBoth_swapW_iso] using hadj_u⟩
        rw [hU2_eq]; simp [trisectorOfIso, hu])
  · exact hcontra_bothCut_case9_w2 h5 hGbr hpf hadj hdegW hdegU hHbr T
      hm1 hm2 hm3 hTu1 hTw1 hno2 hu1_Tw2 hu1_w2 hu1' hu2'

end MathLean.Erdos151.D5.BicBoth.Helpers

-- === Merged from hbicBoth_caseA2.lean ===
/-!
# Phase D5: Case A of hbicBoth_strong (Part 2: Remaining 3 Contradictions + Unconditional hbicBoth_caseA)
-/

namespace MathLean.Erdos151.D5.BicBoth

open MathLean.Erdos151.C4
open MathLean.Erdos151.D1
open MathLean.Erdos151.D2
open MathLean.Erdos151.D3
open MathLean.Erdos151.D4
open MathLean.Erdos151.D5
open MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.BicW

set_option maxHeartbeats 800000

section ContraDiff

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- Unbicontract a trisector `T` of `H = bicBothGraph G ...` where `x ∈ T.U₁` and `y ∈ T.W₂`,
producing a trisector `T_un` of `deleteEdge G u₀ w₀` with `u₀ ∈ T_un.U₁` and `w₀ ∈ T_un.W₂`
(swapping Side 1 and Side 2 so Side 1 holds `u₀, w₂` and Side 2 holds `u₂, w₀`). -/
def unbicontractTrisectorBoth {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂}
    {w₁ w₂ : {w : W // w ≠ w₀}}
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (T : Trisector (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hx : (⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ :
      {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) ∈ T.U₁)
    (hy : (⟨w₁, hdegU.1⟩ : {w : {w : W // w ≠ w₀} // w ≠ w₂}) ∈ T.W₂) :
    Trisector (deleteEdge G u₀ w₀) := by
  classical
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  let valU : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} → U := fun u ↦ u.1.1
  let valW : {w : {w : W // w ≠ w₀} // w ≠ w₂} → W := fun w ↦ w.1.1
  have hvalU_inj : Function.Injective valU := fun a b h ↦ Subtype.ext (Subtype.ext h)
  have hvalW_inj : Function.Injective valW := fun a b h ↦ Subtype.ext (Subtype.ext h)
  have hu0_ne_u2 : u₀ ≠ u₂ := hu₀
  have hu0_not_im : ∀ S : Finset _, u₀ ∉ S.image valU := fun S h ↦ by
    rcases Finset.mem_image.mp h with ⟨a, _, ha⟩; exact a.2 (Subtype.ext ha)
  have hu2_not_im : ∀ S : Finset _, u₂ ∉ S.image valU := fun S h ↦ by
    rcases Finset.mem_image.mp h with ⟨a, _, ha⟩; exact a.1.2 ha
  have hw0_not_im : ∀ S : Finset _, w₀ ∉ S.image valW := fun S h ↦ by
    rcases Finset.mem_image.mp h with ⟨a, _, ha⟩; exact a.1.2 ha
  have hw2_not_im : ∀ S : Finset _, w₂.1 ∉ S.image valW := fun S h ↦ by
    rcases Finset.mem_image.mp h with ⟨a, _, ha⟩; exact a.2 (Subtype.ext ha)
  have hw0_ne_w2 : w₀ ≠ w₂.1 := w₂.2.symm
  have hH_lift : ∀ (a : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
      (b : {w : {w : W // w ≠ w₀} // w ≠ w₂}),
      G.adj a.1.1 b.1.1 → H.adj a b := by
    intro a b hab
    rw [bicBoth_adj_iff hdegW]
    by_cases ha : a.1.1 = u₁ <;> by_cases hb : b.1 = w₁
    · rw [ha, congrArg Subtype.val hb] at hab; simp [ha, hb, hab]
    · rw [ha] at hab; simp [ha, hb, hab]
    · rw [congrArg Subtype.val hb] at hab; simp [ha, hb, hab]
    · simp [ha, hb, hab]
  refine {
    u₁ := valU T.u₁
    u₂ := valU T.u₂
    w₁ := valW T.w₁
    w₂ := valW T.w₂
    hu := fun h ↦ T.hu (hvalU_inj h)
    hw := fun h ↦ T.hw (hvalW_inj h)
    U₁ := T.U₂.image valU ∪ {u₀}
    W₁ := T.W₂.image valW ∪ {w₂.1}
    U₂ := T.U₁.image valU ∪ {u₂}
    W₂ := T.W₁.image valW ∪ {w₀}
    U₃ := T.U₃.image valU
    W₃ := T.W₃.image valW
    hU_disj12 := by
      rw [Finset.disjoint_left]; intro u h1 h2
      rcases Finset.mem_union.mp h1 with h1 | h1
      · rcases Finset.mem_union.mp h2 with h2 | h2
        · rcases Finset.mem_image.mp h1 with ⟨a, ha, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨b, hb, hab⟩
          exact Finset.disjoint_left.mp T.hU_disj12 hb (hvalU_inj hab ▸ ha)
        · exact hu2_not_im T.U₂ (Finset.mem_singleton.mp h2 ▸ h1)
      · rw [Finset.mem_singleton.mp h1] at h2
        rcases Finset.mem_union.mp h2 with h2 | h2
        · exact hu0_not_im T.U₁ h2
        · exact hu0_ne_u2 (Finset.mem_singleton.mp h2)
    hU_disj13 := by
      rw [Finset.disjoint_left]; intro u h1 h3
      rcases Finset.mem_union.mp h1 with h1 | h1
      · rcases Finset.mem_image.mp h1 with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp h3 with ⟨b, hb, hab⟩
        exact Finset.disjoint_left.mp T.hU_disj23 ha (hvalU_inj hab.symm ▸ hb)
      · exact hu0_not_im T.U₃ (Finset.mem_singleton.mp h1 ▸ h3)
    hU_disj23 := by
      rw [Finset.disjoint_left]; intro u h2 h3
      rcases Finset.mem_union.mp h2 with h2 | h2
      · rcases Finset.mem_image.mp h2 with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp h3 with ⟨b, hb, hab⟩
        exact Finset.disjoint_left.mp T.hU_disj13 ha (hvalU_inj hab.symm ▸ hb)
      · exact hu2_not_im T.U₃ (Finset.mem_singleton.mp h2 ▸ h3)
    hU_disjS := by
      rw [Finset.disjoint_left]; intro u hu hS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      have hne0 : u ≠ u₀ := by
        rcases hS with rfl | rfl
        · exact fun h ↦ T.u₁.2 (Subtype.ext h)
        · exact fun h ↦ T.u₂.2 (Subtype.ext h)
      have hne2 : u ≠ u₂ := by
        rcases hS with rfl | rfl; exact T.u₁.1.2; exact T.u₂.1.2
      simp only [Finset.mem_union, Finset.mem_singleton] at hu
      rcases hu with (((h | h) | (h | h)) | h)
      · rcases Finset.mem_image.mp h with ⟨a, ha, rfl⟩
        have haS : a ∈ ({T.u₁, T.u₂} : Finset _) := by
          rcases hS with hS | hS <;> simp [hvalU_inj hS]
        exact Finset.disjoint_left.mp T.hU_disjS (by simp [ha]) haS
      · exact hne0 h
      · rcases Finset.mem_image.mp h with ⟨a, ha, rfl⟩
        have haS : a ∈ ({T.u₁, T.u₂} : Finset _) := by
          rcases hS with hS | hS <;> simp [hvalU_inj hS]
        exact Finset.disjoint_left.mp T.hU_disjS (by simp [ha]) haS
      · exact hne2 h
      · rcases Finset.mem_image.mp h with ⟨a, ha, rfl⟩
        have haS : a ∈ ({T.u₁, T.u₂} : Finset _) := by
          rcases hS with hS | hS <;> simp [hvalU_inj hS]
        exact Finset.disjoint_left.mp T.hU_disjS (by simp [ha]) haS
    hU_cover := by
      ext u; simp only [Finset.mem_univ, iff_true]
      by_cases hu2 : u = u₂
      · simp [hu2]
      · by_cases hu0' : u = u₀
        · simp [hu0']
        · let uH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
            ⟨⟨u, hu2⟩, fun h ↦ hu0' (congrArg Subtype.val h)⟩
          have hm : uH ∈ T.U₁ ∪ T.U₂ ∪ T.U₃ ∪ {T.u₁, T.u₂} := by rw [T.hU_cover]; exact Finset.mem_univ _
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with ((h | h) | h) | (h | h)
          · exact Or.inl (Or.inl (Or.inr (Or.inl (Finset.mem_image.mpr ⟨uH, h, rfl⟩))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image.mpr ⟨uH, h, rfl⟩))))
          · exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨uH, h, rfl⟩))
          · exact Or.inr (Or.inl (congrArg valU h))
          · exact Or.inr (Or.inr (congrArg valU h))
    hW_disj12 := by
      rw [Finset.disjoint_left]; intro w h1 h2
      rcases Finset.mem_union.mp h1 with h1 | h1
      · rcases Finset.mem_union.mp h2 with h2 | h2
        · rcases Finset.mem_image.mp h1 with ⟨a, ha, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨b, hb, hab⟩
          exact Finset.disjoint_left.mp T.hW_disj12 hb (hvalW_inj hab ▸ ha)
        · exact hw0_not_im T.W₂ (Finset.mem_singleton.mp h2 ▸ h1)
      · rw [Finset.mem_singleton.mp h1] at h2
        rcases Finset.mem_union.mp h2 with h2 | h2
        · exact hw2_not_im T.W₁ h2
        · exact hw0_ne_w2.symm (Finset.mem_singleton.mp h2)
    hW_disj13 := by
      rw [Finset.disjoint_left]; intro w h1 h3
      rcases Finset.mem_union.mp h1 with h1 | h1
      · rcases Finset.mem_image.mp h1 with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp h3 with ⟨b, hb, hab⟩
        exact Finset.disjoint_left.mp T.hW_disj23 ha (hvalW_inj hab.symm ▸ hb)
      · exact hw2_not_im T.W₃ (Finset.mem_singleton.mp h1 ▸ h3)
    hW_disj23 := by
      rw [Finset.disjoint_left]; intro w h2 h3
      rcases Finset.mem_union.mp h2 with h2 | h2
      · rcases Finset.mem_image.mp h2 with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp h3 with ⟨b, hb, hab⟩
        exact Finset.disjoint_left.mp T.hW_disj13 ha (hvalW_inj hab.symm ▸ hb)
      · exact hw0_not_im T.W₃ (Finset.mem_singleton.mp h2 ▸ h3)
    hW_disjS := by
      rw [Finset.disjoint_left]; intro w hw hS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      have hne0 : w ≠ w₀ := by rcases hS with rfl | rfl; exact T.w₁.1.2; exact T.w₂.1.2
      have hne2 : w ≠ w₂.1 := by rcases hS with rfl | rfl; exact fun h ↦ T.w₁.2 (Subtype.ext h); exact fun h ↦ T.w₂.2 (Subtype.ext h)
      simp only [Finset.mem_union, Finset.mem_singleton] at hw
      rcases hw with (((h | h) | (h | h)) | h)
      · rcases Finset.mem_image.mp h with ⟨a, ha, rfl⟩
        have haS : a ∈ ({T.w₁, T.w₂} : Finset _) := by
          rcases hS with hS | hS <;> simp [hvalW_inj hS]
        exact Finset.disjoint_left.mp T.hW_disjS (by simp [ha]) haS
      · exact hne2 h
      · rcases Finset.mem_image.mp h with ⟨a, ha, rfl⟩
        have haS : a ∈ ({T.w₁, T.w₂} : Finset _) := by
          rcases hS with hS | hS <;> simp [hvalW_inj hS]
        exact Finset.disjoint_left.mp T.hW_disjS (by simp [ha]) haS
      · exact hne0 h
      · rcases Finset.mem_image.mp h with ⟨a, ha, rfl⟩
        have haS : a ∈ ({T.w₁, T.w₂} : Finset _) := by
          rcases hS with hS | hS <;> simp [hvalW_inj hS]
        exact Finset.disjoint_left.mp T.hW_disjS (by simp [ha]) haS
    hW_cover := by
      ext w; simp only [Finset.mem_univ, iff_true]
      by_cases hw0' : w = w₀
      · simp [hw0']
      · by_cases hw2' : w = w₂.1
        · simp [hw2']
        · let wH : {w : {w : W // w ≠ w₀} // w ≠ w₂} :=
            ⟨⟨w, hw0'⟩, fun h ↦ hw2' (congrArg Subtype.val h)⟩
          have hm : wH ∈ T.W₁ ∪ T.W₂ ∪ T.W₃ ∪ {T.w₁, T.w₂} := by rw [T.hW_cover]; exact Finset.mem_univ _
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with ((h | h) | h) | (h | h)
          · exact Or.inl (Or.inl (Or.inr (Or.inl (Finset.mem_image.mpr ⟨wH, h, rfl⟩))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image.mpr ⟨wH, h, rfl⟩))))
          · exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨wH, h, rfl⟩))
          · exact Or.inr (Or.inl (congrArg valW h))
          · exact Or.inr (Or.inr (congrArg valW h))
    hne1 := Or.inl ⟨u₀, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
    hne2 := Or.inl ⟨u₂, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
    hne3 := T.hne3.imp (fun ⟨a, ha⟩ ↦ ⟨valU a, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩)
                        (fun ⟨a, ha⟩ ↦ ⟨valW a, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩)
    hno12 := fun u hu w hw hadjD ↦ by
      rcases Finset.mem_union.mp hu with hu | hu
      · rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
        rcases Finset.mem_union.mp hw with hw | hw
        · rcases Finset.mem_image.mp hw with ⟨b, hb, rfl⟩
          exact T.hno21 a ha b hb (hH_lift a b hadjD.1)
        · rw [Finset.mem_singleton.mp hw] at hadjD
          have h12 := (hdegW.2 a.1.1).mp hadjD
          rcases h12 with h1 | h2
          · have hax : a = x := Subtype.ext (Subtype.ext h1); rw [hax] at ha; exact Finset.disjoint_left.mp T.hU_disj12 hx ha
          · exact a.1.2 h2
      · rw [Finset.mem_singleton.mp hu] at hadjD
        rcases Finset.mem_union.mp hw with hw | hw
        · rcases Finset.mem_image.mp hw with ⟨b, hb, rfl⟩
          have h12 := (bicBoth_u0_adj_iff hadj hdegW hdegU b.1.1).mp hadjD.1
          rcases h12 with h0 | h1 | h2
          · exact b.1.2 h0
          · have hby : b = y := Subtype.ext (Subtype.ext h1); rw [hby] at hb; exact Finset.disjoint_left.mp T.hW_disj12 hb hy
          · exact b.2 (Subtype.ext h2)
        · exact hadjD.2 ⟨rfl, Finset.mem_singleton.mp hw⟩
    hno21 := fun u hu w hw hadjD ↦ by
      rcases Finset.mem_union.mp hu with hu | hu
      · rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
        rcases Finset.mem_union.mp hw with hw | hw
        · rcases Finset.mem_image.mp hw with ⟨b, hb, rfl⟩
          exact T.hno12 a ha b hb (hH_lift a b hadjD.1)
        · rw [Finset.mem_singleton.mp hw] at hadjD
          apply T.hno12 a ha y hy
          rw [bicBoth_adj_iff hdegW]
          dsimp only [valU] at hadjD
          by_cases ha1 : a.1.1 = u₁
          · rw [ha1] at hadjD; simp [y, ha1, hadjD.1]
          · simp [y, ha1, hadjD.1]
      · rw [Finset.mem_singleton.mp hu] at hadjD
        rcases Finset.mem_union.mp hw with hw | hw
        · rcases Finset.mem_image.mp hw with ⟨b, hb, rfl⟩
          apply T.hno12 x hx b hb
          rw [bicBoth_adj_iff hdegW]
          dsimp only [valW] at hadjD
          by_cases hb1 : b.1 = w₁
          · rw [congrArg Subtype.val hb1] at hadjD; simp [x, hb1, hadjD.1]
          · simp [x, hb1, hadjD.1]
        · rw [Finset.mem_singleton.mp hw] at hadjD
          apply T.hno12 x hx y hy
          rw [bicBoth_adj_iff hdegW]; simp [x, y, hadjD.1]
    hno13 := fun u hu w hw hadjD ↦ by
      rcases Finset.mem_image.mp hw with ⟨b, hb, rfl⟩
      rcases Finset.mem_union.mp hu with hu | hu
      · rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
        exact T.hno23 a ha b hb (hH_lift a b hadjD.1)
      · rw [Finset.mem_singleton.mp hu] at hadjD
        have h12 := (bicBoth_u0_adj_iff hadj hdegW hdegU b.1.1).mp hadjD.1
        rcases h12 with h0 | h1 | h2
        · exact b.1.2 h0
        · have hby : b = y := Subtype.ext (Subtype.ext h1); rw [hby] at hb; exact Finset.disjoint_left.mp T.hW_disj23 hy hb
        · exact b.2 (Subtype.ext h2)
    hno31 := fun u hu w hw hadjD ↦ by
      rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
      rcases Finset.mem_union.mp hw with hw | hw
      · rcases Finset.mem_image.mp hw with ⟨b, hb, rfl⟩
        exact T.hno32 a ha b hb (hH_lift a b hadjD.1)
      · rw [Finset.mem_singleton.mp hw] at hadjD
        apply T.hno32 a ha y hy
        rw [bicBoth_adj_iff hdegW]
        dsimp only [valU] at hadjD
        by_cases ha1 : a.1.1 = u₁
        · rw [ha1] at hadjD; simp [y, ha1, hadjD.1]
        · simp [y, ha1, hadjD.1]
    hno23 := fun u hu w hw hadjD ↦ by
      rcases Finset.mem_image.mp hw with ⟨b, hb, rfl⟩
      rcases Finset.mem_union.mp hu with hu | hu
      · rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
        exact T.hno13 a ha b hb (hH_lift a b hadjD.1)
      · rw [Finset.mem_singleton.mp hu] at hadjD
        apply T.hno13 x hx b hb
        rw [bicBoth_adj_iff hdegW]
        dsimp only [valW] at hadjD
        by_cases hb1 : b.1 = w₁
        · rw [congrArg Subtype.val hb1] at hadjD; simp [x, hb1, hadjD.1]
        · simp [x, hb1, hadjD.1]
    hno32 := fun u hu w hw hadjD ↦ by
      rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
      rcases Finset.mem_union.mp hw with hw | hw
      · rcases Finset.mem_image.mp hw with ⟨b, hb, rfl⟩
        exact T.hno31 a ha b hb (hH_lift a b hadjD.1)
      · rw [Finset.mem_singleton.mp hw] at hadjD
        have h12 := (hdegW.2 a.1.1).mp hadjD
        rcases h12 with h1 | h2
        · have hax : a = x := Subtype.ext (Subtype.ext h1); rw [hax] at ha; exact Finset.disjoint_left.mp T.hU_disj13 hx ha
        · exact a.1.2 h2
  }

/-- `T_un.piece3 ≃ T.piece3` when `x ∈ T.U₁` and `y ∈ T.W₂`. -/
noncomputable def unbicontractTrisectorBoth_piece3_iso {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂}
    {w₁ w₂ : {w : W // w ≠ w₀}}
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (T : Trisector (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hx : (⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ :
      {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) ∈ T.U₁)
    (hy : (⟨w₁, hdegU.1⟩ : {w : {w : W // w ≠ w₀} // w ≠ w₂}) ∈ T.W₂) :
    BipGraph.Iso (unbicontractTrisectorBoth hadj hdegW hdegU T hx hy).piece3 T.piece3 := by
  classical
  let T_un := unbicontractTrisectorBoth hadj hdegW hdegU T hx hy
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  let valU : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} → U := fun u ↦ u.1.1
  let valW : {w : {w : W // w ≠ w₀} // w ≠ w₂} → W := fun w ↦ w.1.1
  have hvalU_inj : Function.Injective valU := fun a b h ↦ Subtype.ext (Subtype.ext h)
  have hvalW_inj : Function.Injective valW := fun a b h ↦ Subtype.ext (Subtype.ext h)
  have hU_eq : T_un.cut3.U₁ ∪ T_un.cut3.S_U = (T.cut3.U₁ ∪ T.cut3.S_U).image valU := by
    ext u; simp [T_un, unbicontractTrisectorBoth, Trisector.cut3, Trisector.rot, Trisector.cut1, FourCut.S_U, valU]
  have hW_eq : T_un.cut3.W₁ ∪ T_un.cut3.S_W = (T.cut3.W₁ ∪ T.cut3.S_W).image valW := by
    ext w; simp [T_un, unbicontractTrisectorBoth, Trisector.cut3, Trisector.rot, Trisector.cut1, FourCut.S_W, valW]
  let eU : T_un.cut3.Piece1U ≃ T.cut3.Piece1U :=
    (Equiv.subtypeEquivRight (fun u ↦ by rw [hU_eq])).trans
      (Equiv.ofBijective (fun a : T.cut3.Piece1U ↦ ⟨valU a.1, Finset.mem_image.mpr ⟨a.1, a.2, rfl⟩⟩)
        ⟨fun a b h ↦ Subtype.ext (hvalU_inj (by simpa using congrArg Subtype.val h)),
         fun b ↦ let ⟨a, ha, hab⟩ := Finset.mem_image.mp b.2; ⟨⟨a, ha⟩, Subtype.ext hab⟩⟩).symm
  let eW : T_un.cut3.Piece1W ≃ T.cut3.Piece1W :=
    (Equiv.subtypeEquivRight (fun w ↦ by rw [hW_eq])).trans
      (Equiv.ofBijective (fun a : T.cut3.Piece1W ↦ ⟨valW a.1, Finset.mem_image.mpr ⟨a.1, a.2, rfl⟩⟩)
        ⟨fun a b h ↦ Subtype.ext (hvalW_inj (by simpa using congrArg Subtype.val h)),
         fun b ↦ let ⟨a, ha, hab⟩ := Finset.mem_image.mp b.2; ⟨⟨a, ha⟩, Subtype.ext hab⟩⟩).symm
  have heU_val : ∀ a : T_un.cut3.Piece1U, valU (eU a).1 = a.1 := fun a ↦ by
    have := (Equiv.ofBijective (fun a : T.cut3.Piece1U ↦ ⟨valU a.1, Finset.mem_image.mpr ⟨a.1, a.2, rfl⟩⟩)
      ⟨fun a b h ↦ Subtype.ext (hvalU_inj (by simpa using congrArg Subtype.val h)),
       fun b ↦ let ⟨a, ha, hab⟩ := Finset.mem_image.mp b.2; ⟨⟨a, ha⟩, Subtype.ext hab⟩⟩).apply_symm_apply
      ⟨a.1, hU_eq ▸ a.2⟩
    exact congrArg Subtype.val this
  have heW_val : ∀ b : T_un.cut3.Piece1W, valW (eW b).1 = b.1 := fun b ↦ by
    have := (Equiv.ofBijective (fun a : T.cut3.Piece1W ↦ ⟨valW a.1, Finset.mem_image.mpr ⟨a.1, a.2, rfl⟩⟩)
      ⟨fun a b h ↦ Subtype.ext (hvalW_inj (by simpa using congrArg Subtype.val h)),
       fun b ↦ let ⟨a, ha, hab⟩ := Finset.mem_image.mp b.2; ⟨⟨a, ha⟩, Subtype.ext hab⟩⟩).apply_symm_apply
      ⟨b.1, hW_eq ▸ b.2⟩
    exact congrArg Subtype.val this
  refine ⟨eU, eW, fun a b ↦ ?_⟩
  have ha_ne_x : (eU a).1 ≠ x := fun h ↦ by
    have hm := (eU a).2
    rw [h] at hm
    simp only [Trisector.cut3, Trisector.rot, Trisector.cut1, FourCut.S_U, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h3 | h1 | h2
    · exact Finset.disjoint_left.mp T.hU_disj13 hx h3
    · exact Finset.disjoint_left.mp T.hU_disjS (show x ∈ _ by simp [x, hx]) (by simp [h1])
    · exact Finset.disjoint_left.mp T.hU_disjS (show x ∈ _ by simp [x, hx]) (by simp [h2])
  have hb_ne_y : (eW b).1 ≠ y := fun h ↦ by
    have hm := (eW b).2
    rw [h] at hm
    simp only [Trisector.cut3, Trisector.rot, Trisector.cut1, FourCut.S_W, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h3 | h1 | h2
    · exact Finset.disjoint_left.mp T.hW_disj23 hy h3
    · exact Finset.disjoint_left.mp T.hW_disjS (show y ∈ _ by simp [y, hy]) (by simp [h1])
    · exact Finset.disjoint_left.mp T.hW_disjS (show y ∈ _ by simp [y, hy]) (by simp [h2])
  have ha_ne_u1 : (eU a).1.1.1 ≠ u₁ := fun h ↦ ha_ne_x (Subtype.ext (Subtype.ext h))
  have hb_ne_w1 : (eW b).1.1 ≠ w₁ := fun h ↦ hb_ne_y (Subtype.ext h)
  have ha_ne_u0 : (eU a).1.1.1 ≠ u₀ := fun h ↦ (eU a).1.2 (Subtype.ext h)
  have hSU : a.1 ∈ T_un.cut3.S_U ↔ (eU a).1 ∈ T.cut3.S_U := by
    simp only [Trisector.cut3, Trisector.rot, Trisector.cut1, FourCut.S_U, T_un, unbicontractTrisectorBoth, Finset.mem_insert, Finset.mem_singleton]
    rw [← heU_val a]; exact ⟨fun h ↦ h.imp (fun h' ↦ hvalU_inj h') (fun h' ↦ hvalU_inj h'), fun h ↦ h.imp (congrArg valU) (congrArg valU)⟩
  have hSW : b.1 ∈ T_un.cut3.S_W ↔ (eW b).1 ∈ T.cut3.S_W := by
    simp only [Trisector.cut3, Trisector.rot, Trisector.cut1, FourCut.S_W, T_un, unbicontractTrisectorBoth, Finset.mem_insert, Finset.mem_singleton]
    rw [← heW_val b]; exact ⟨fun h ↦ h.imp (fun h' ↦ hvalW_inj h') (fun h' ↦ hvalW_inj h'), fun h ↦ h.imp (congrArg valW) (congrArg valW)⟩
  show ((bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj (eU a).1 (eW b).1 ∨ ((eU a).1 ∈ T.cut3.S_U ∧ (eW b).1 ∈ T.cut3.S_W)) ↔
       ((deleteEdge G u₀ w₀).adj a.1 b.1 ∨ (a.1 ∈ T_un.cut3.S_U ∧ b.1 ∈ T_un.cut3.S_W))
  rw [bicBoth_adj_iff hdegW, if_neg hb_ne_w1, if_neg ha_ne_u1, hSU, hSW]
  dsimp only [deleteEdge]
  rw [← heU_val a, ← heW_val b]
  simp only [valU, valW, ha_ne_u0, false_and, not_false_eq_true, and_true]
  exact Iff.rfl


/-- Extract Side 2 matching and chains (`LS1, LS2, LQ`) on `T_un = unbicontractTrisectorBoth`
from `T.piece1` (which contains `x ∈ T.U₁` and avoids `y ∈ T.W₂`). -/
lemma extract_unbicontracted_side2_bicBoth {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂}
    {w₁ w₂ : {w : W // w ≠ w₀}}
    (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G) (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (T : Trisector (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hm1 : HasMatchingMinor T.piece1 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hx : (⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ :
      {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) ∈ T.U₁)
    (hy : (⟨w₁, hdegU.1⟩ : {w : {w : W // w ≠ w₀} // w ≠ w₂}) ∈ T.W₂) :
    let T_un := unbicontractTrisectorBoth hadj hdegW hdegU T hx hy
    have hw0 : w₀ ∈ T_un.W₂ := Finset.mem_union_right _ (Finset.mem_singleton_self _)
    ∃ (M₂ : {u : U // u ∈ T_un.U₂} ≃ {w : W // w ∈ T_un.W₂})
      (_ : ∀ u, G.adj u.val (M₂ u).val)
      (f₂ : U → W) (_ : ∀ u (hu : u ∈ T_un.U₂), f₂ u = (M₂ ⟨u, hu⟩).val)
      (LS1 LS2 LQ : List U),
      (∀ v ∈ LS1, v ∈ T_un.U₂ ∧ v ≠ (M₂.symm ⟨w₀, hw0⟩).val) ∧
      (∀ v ∈ LS2, v ∈ T_un.U₂ ∧ v ≠ (M₂.symm ⟨w₀, hw0⟩).val) ∧
      (∀ v ∈ LQ, v ∈ T_un.U₂ ∧ v ≠ (M₂.symm ⟨w₀, hw0⟩).val) ∧
      AltChain G f₂ (M₂.symm ⟨w₀, hw0⟩).val T_un.w₁ LS1 ∧
      AltChain G f₂ (M₂.symm ⟨w₀, hw0⟩).val T_un.w₂ LS2 ∧
      AltChain G f₂ T_un.u₁ w₀ LQ ∧
      (∀ v ∈ LS1, v ∉ LS2) := by
  classical
  intro T_un hw0
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  let valU : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} → U := fun u ↦ u.1.1
  let valW : {w : {w : W // w ≠ w₀} // w ≠ w₂} → W := fun w ↦ w.1.1
  have hvalU_inj : Function.Injective valU := fun a b h ↦ Subtype.ext (Subtype.ext h)
  have hvalW_inj : Function.Injective valW := fun a b h ↦ Subtype.ext (Subtype.ext h)
  have hH4 : 4 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    card_U_ge_four_of_trisector hHbr T
  have hpfH : HasBipartitePfaffianSigning H :=
    hasBipartitePfaffianSigning_of_matchingMinor (hasMatchingMinor_bicBoth hGbr hadj hdegW hdegU) hpf
  have hbr1 : T.piece1.IsBrace := T.cut1.piece1_isBrace hHbr hH4
  have hpf1 : HasBipartitePfaffianSigning T.piece1 := hasBipartitePfaffianSigning_of_matchingMinor hm1 hpfH
  have h4_1 : 4 ≤ Fintype.card T.cut1.Piece1U :=
    four_le_card_of_isBrace_of_pfaffian (T.cut1.piece1_card hHbr hH4).1 hbr1 hpf1
  have hu1m : T.u₁ ∈ T.cut1.U₁ ∪ T.cut1.S_U := Finset.mem_union_right _ (by simp [FourCut.S_U, Trisector.cut1])
  have hu2m : T.u₂ ∈ T.cut1.U₁ ∪ T.cut1.S_U := Finset.mem_union_right _ (by simp [FourCut.S_U, Trisector.cut1])
  have hw1m : T.w₁ ∈ T.cut1.W₁ ∪ T.cut1.S_W := Finset.mem_union_right _ (by simp [FourCut.S_W, Trisector.cut1])
  have hw2m : T.w₂ ∈ T.cut1.W₁ ∪ T.cut1.S_W := Finset.mem_union_right _ (by simp [FourCut.S_W, Trisector.cut1])
  have hc11 : T.piece1.adj ⟨T.u₁, hu1m⟩ ⟨T.w₁, hw1m⟩ :=
    Or.inr ⟨by simp [FourCut.S_U, Trisector.cut1], by simp [FourCut.S_W, Trisector.cut1]⟩
  have hc22 : T.piece1.adj ⟨T.u₂, hu2m⟩ ⟨T.w₂, hw2m⟩ :=
    Or.inr ⟨by simp [FourCut.S_U, Trisector.cut1], by simp [FourCut.S_W, Trisector.cut1]⟩
  have hu12 : (⟨T.u₁, hu1m⟩ : T.cut1.Piece1U) ≠ ⟨T.u₂, hu2m⟩ := fun h ↦ T.hu (congrArg Subtype.val h)
  have hw12 : (⟨T.w₁, hw1m⟩ : T.cut1.Piece1W) ≠ ⟨T.w₂, hw2m⟩ := fun h ↦ T.hw (congrArg Subtype.val h)
  obtain ⟨M_H, hM_H, hMHu1, hMHu2⟩ := exists_pm_fixing_c4 hbr1 h4_1 _ _ _ _ hu12 hw12 hc11 hc22
  obtain ⟨M_H1, hM_H1_eq, hM_H1_adj⟩ := restrict_pm_piece1 T M_H hM_H
    (Or.inl ⟨congrArg Subtype.val hMHu1, congrArg Subtype.val hMHu2⟩)
  have hW1_ne_y : ∀ w ∈ T.W₁, w ≠ y := fun w hw h ↦ by
    subst h; exact Finset.disjoint_left.mp T.hW_disj12 hw hy
  set wstar := (M_H1 ⟨x, hx⟩).val
  have hwstar_mem : wstar ∈ T.W₁ := (M_H1 ⟨x, hx⟩).property
  have hwstar_ne_w1 : wstar.1 ≠ w₁ := fun h ↦ hW1_ne_y wstar hwstar_mem (Subtype.ext h)
  have hH_x_wstar : H.adj x wstar := hM_H1_adj ⟨x, hx⟩
  have hG_or : G.adj u₁ wstar.1.1 ∨ G.adj u₂ wstar.1.1 := by
    rw [bicBoth_adj_iff hdegW] at hH_x_wstar
    simpa [x, hwstar_ne_w1] using hH_x_wstar
  have hu1_w0 : G.adj u₁ w₀ := ((hdegW.2 u₁).mpr (Or.inl rfl)).1
  have hu2_w0 : G.adj u₂ w₀ := ((hdegW.2 u₂).mpr (Or.inr rfl)).1
  let ua : U := if G.adj u₁ wstar.1.1 then u₁ else u₂
  let ub : U := if G.adj u₁ wstar.1.1 then u₂ else u₁
  have hua_wstar : G.adj ua wstar.1.1 := by
    dsimp only [ua]; split_ifs with h
    · exact h
    · exact hG_or.resolve_left h
  have hua_ne_ub : ua ≠ ub := by
    dsimp only [ua, ub]; split_ifs <;> [exact hdegW.1; exact hdegW.1.symm]
  have hua_w0 : G.adj ua w₀ := by dsimp only [ua]; split_ifs <;> assumption
  have hub_w0 : G.adj ub w₀ := by dsimp only [ub]; split_ifs <;> assumption
  have hua_mem : ua ∈ T_un.U₂ := by
    dsimp only [ua, T_un, unbicontractTrisectorBoth]; split_ifs
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have hub_mem : ub ∈ T_un.U₂ := by
    dsimp only [ub, T_un, unbicontractTrisectorBoth]; split_ifs
    · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  have hmem_other : ∀ u ∈ T_un.U₂, u ≠ ua → u ≠ ub →
      ∃ (a : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}), a.1.1 = u ∧ a ∈ T.U₁ ∧ a ≠ x := by
    intro u hu hna hnb
    have h12 : u ≠ u₁ ∧ u ≠ u₂ := by
      dsimp only [ua, ub] at hna hnb; split_ifs at hna hnb <;> exact ⟨by assumption, by assumption⟩
    rcases Finset.mem_union.mp hu with h | h
    · rcases Finset.mem_image.mp h with ⟨a, ha, rfl⟩
      exact ⟨a, rfl, ha, fun heq ↦ h12.1 (congrArg valU heq)⟩
    · exact absurd (Finset.mem_singleton.mp h) h12.2
  let m2Fun : {u : U // u ∈ T_un.U₂} → {w : W // w ∈ T_un.W₂} := fun u ↦
    if h1 : u.val = ua then ⟨wstar.1.1, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨wstar, hwstar_mem, rfl⟩)⟩
    else if h2 : u.val = ub then ⟨w₀, hw0⟩
    else
      let h := hmem_other u.val u.property h1 h2
      let w := M_H1 ⟨h.choose, h.choose_spec.2.1⟩
      ⟨w.val.1.1, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w.val, w.property, rfl⟩)⟩
  have hm2_inj : Function.Injective m2Fun := by
    intro a b hab
    have hval := congrArg Subtype.val hab
    by_cases ha1 : a.val = ua
    · rw [show (m2Fun a).val = wstar.1.1 by dsimp only [m2Fun]; rw [dif_pos ha1]] at hval
      by_cases hb1 : b.val = ua
      · exact Subtype.ext (ha1.trans hb1.symm)
      · by_cases hb2 : b.val = ub
        · rw [show (m2Fun b).val = w₀ by dsimp only [m2Fun]; rw [dif_neg hb1, dif_pos hb2]] at hval
          exact absurd hval wstar.1.2
        · exfalso
          have hb := hmem_other b.val b.property hb1 hb2
          rw [show (m2Fun b).val = (M_H1 ⟨hb.choose, hb.choose_spec.2.1⟩).val.1.1 by dsimp only [m2Fun]; rw [dif_neg hb1, dif_neg hb2]] at hval
          have heq : M_H1 ⟨x, hx⟩ = M_H1 ⟨hb.choose, hb.choose_spec.2.1⟩ := Subtype.ext (hvalW_inj hval)
          exact hb.choose_spec.2.2 (congrArg Subtype.val (M_H1.injective heq)).symm
    · by_cases ha2 : a.val = ub
      · rw [show (m2Fun a).val = w₀ by dsimp only [m2Fun]; rw [dif_neg ha1, dif_pos ha2]] at hval
        by_cases hb1 : b.val = ua
        · rw [show (m2Fun b).val = wstar.1.1 by dsimp only [m2Fun]; rw [dif_pos hb1]] at hval
          exact absurd hval.symm wstar.1.2
        · by_cases hb2 : b.val = ub
          · exact Subtype.ext (ha2.trans hb2.symm)
          · exfalso
            have hb := hmem_other b.val b.property hb1 hb2
            rw [show (m2Fun b).val = (M_H1 ⟨hb.choose, hb.choose_spec.2.1⟩).val.1.1 by dsimp only [m2Fun]; rw [dif_neg hb1, dif_neg hb2]] at hval
            exact (M_H1 ⟨hb.choose, hb.choose_spec.2.1⟩).val.1.2 hval.symm
      · have ha := hmem_other a.val a.property ha1 ha2
        rw [show (m2Fun a).val = (M_H1 ⟨ha.choose, ha.choose_spec.2.1⟩).val.1.1 by dsimp only [m2Fun]; rw [dif_neg ha1, dif_neg ha2]] at hval
        by_cases hb1 : b.val = ua
        · exfalso
          rw [show (m2Fun b).val = wstar.1.1 by dsimp only [m2Fun]; rw [dif_pos hb1]] at hval
          have heq : M_H1 ⟨ha.choose, ha.choose_spec.2.1⟩ = M_H1 ⟨x, hx⟩ := Subtype.ext (hvalW_inj hval)
          exact ha.choose_spec.2.2 (congrArg Subtype.val (M_H1.injective heq))
        · by_cases hb2 : b.val = ub
          · exfalso
            rw [show (m2Fun b).val = w₀ by dsimp only [m2Fun]; rw [dif_neg hb1, dif_pos hb2]] at hval
            exact (M_H1 ⟨ha.choose, ha.choose_spec.2.1⟩).val.1.2 hval
          · have hb := hmem_other b.val b.property hb1 hb2
            rw [show (m2Fun b).val = (M_H1 ⟨hb.choose, hb.choose_spec.2.1⟩).val.1.1 by dsimp only [m2Fun]; rw [dif_neg hb1, dif_neg hb2]] at hval
            have heq : M_H1 ⟨ha.choose, ha.choose_spec.2.1⟩ = M_H1 ⟨hb.choose, hb.choose_spec.2.1⟩ := Subtype.ext (hvalW_inj hval)
            have hch : ha.choose = hb.choose := congrArg Subtype.val (M_H1.injective heq)
            exact Subtype.ext (ha.choose_spec.1.symm.trans ((congrArg valU hch).trans hb.choose_spec.1))
  have hcard_T1 : T.U₁.card = T.W₁.card := by
    have := Fintype.card_congr M_H1; simpa only [Fintype.card_coe] using this
  have hcard_eq : Fintype.card {u : U // u ∈ T_un.U₂} = Fintype.card {w : W // w ∈ T_un.W₂} := by
    simp only [Fintype.card_coe, T_un, unbicontractTrisectorBoth]
    have hu2n : u₂ ∉ T.U₁.image valU := fun h ↦ by rcases Finset.mem_image.mp h with ⟨a, _, ha⟩; exact a.1.2 ha
    have hw0n : w₀ ∉ T.W₁.image valW := fun h ↦ by rcases Finset.mem_image.mp h with ⟨a, _, ha⟩; exact a.1.2 ha
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hu2n),
        Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hw0n),
        Finset.card_image_of_injective _ hvalU_inj,
        Finset.card_image_of_injective _ hvalW_inj]
    simp [hcard_T1]
  let M₂ : {u : U // u ∈ T_un.U₂} ≃ {w : W // w ∈ T_un.W₂} :=
    Equiv.ofBijective m2Fun ((Fintype.bijective_iff_injective_and_card m2Fun).mpr ⟨hm2_inj, hcard_eq⟩)
  have hM₂_ua : (M₂ ⟨ua, hua_mem⟩).val = wstar.1.1 := by simp [M₂, m2Fun]
  have hM₂_ub : (M₂ ⟨ub, hub_mem⟩).val = w₀ := by simp [M₂, m2Fun, hua_ne_ub.symm]
  have hM₂_symm_w0 : (M₂.symm ⟨w₀, hw0⟩).val = ub := by
    have : M₂.symm ⟨w₀, hw0⟩ = ⟨ub, hub_mem⟩ := M₂.symm_apply_eq.mpr (Subtype.ext hM₂_ub.symm)
    exact congrArg Subtype.val this
  have hM₂_other : ∀ (a : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) (ha : a ∈ T.U₁) (hne : a ≠ x),
      (M₂ ⟨a.1.1, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)⟩).val = (M_H1 ⟨a, ha⟩).val.1.1 := by
    intro a ha hne
    have h1 : a.1.1 ≠ ua := by
      dsimp only [ua]; split_ifs
      · exact fun h ↦ hne (Subtype.ext (Subtype.ext h))
      · exact a.1.2
    have h2 : a.1.1 ≠ ub := by
      dsimp only [ub]; split_ifs
      · exact a.1.2
      · exact fun h ↦ hne (Subtype.ext (Subtype.ext h))
    simp only [M₂, Equiv.ofBijective_apply, m2Fun, h1, h2, ↓reduceDIte]
    have hch : (⟨(hmem_other a.1.1 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)) h1 h2).choose,
        (hmem_other a.1.1 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)) h1 h2).choose_spec.2.1⟩ : {z // z ∈ T.U₁}) = ⟨a, ha⟩ :=
      Subtype.ext (hvalU_inj (hmem_other a.1.1 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)) h1 h2).choose_spec.1)
    exact congrArg (fun z ↦ (M_H1 z).val.1.1) hch
  have hM₂_adj : ∀ u : {u : U // u ∈ T_un.U₂}, G.adj u.val (M₂ u).val := by
    intro u
    by_cases h1 : u.val = ua
    · have : u = ⟨ua, hua_mem⟩ := Subtype.ext h1; subst this; rw [hM₂_ua]; exact hua_wstar
    · by_cases h2 : u.val = ub
      · have : u = ⟨ub, hub_mem⟩ := Subtype.ext h2; subst this; rw [hM₂_ub]; exact hub_w0
      · have ho := hmem_other u.val u.property h1 h2
        have hu_eq : u = ⟨ho.choose.1.1, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ho.choose, ho.choose_spec.2.1, rfl⟩)⟩ :=
          Subtype.ext ho.choose_spec.1.symm
        rw [hu_eq, hM₂_other ho.choose ho.choose_spec.2.1 ho.choose_spec.2.2]
        have hadjH := hM_H1_adj ⟨ho.choose, ho.choose_spec.2.1⟩
        have hne_u1 : ho.choose.1.1 ≠ u₁ := fun h ↦ ho.choose_spec.2.2 (Subtype.ext (Subtype.ext h))
        have hne_w1 : (M_H1 ⟨ho.choose, ho.choose_spec.2.1⟩).val.1 ≠ w₁ :=
          fun h ↦ hW1_ne_y _ (M_H1 ⟨ho.choose, ho.choose_spec.2.1⟩).property (Subtype.ext h)
        rw [bicBoth_adj_iff hdegW] at hadjH
        simpa [hne_u1, hne_w1] using hadjH
  let f₂ : U → W := fun u ↦ if hu : u ∈ T_un.U₂ then (M₂ ⟨u, hu⟩).val else w₀
  have hf₂ : ∀ u (hu : u ∈ T_un.U₂), f₂ u = (M₂ ⟨u, hu⟩).val := fun u hu ↦ dite_eq_left hu
  -- Build global bijection M_G : U ≃ W agreeing with M₂ on T_un.U₂ and sending T_un.u₁ ↦ T_un.w₁, T_un.u₂ ↦ T_un.w₂
  have hcard_T2 : T.U₂.card = T.W₂.card := by
    have hbr2 : T.rot.piece1.IsBrace := T.rot.cut1.piece1_isBrace hHbr hH4
    have hc := hbr2.1
    change Fintype.card {a // a ∈ T.U₂ ∪ {T.u₁, T.u₂}} = Fintype.card {a // a ∈ T.W₂ ∪ {T.w₁, T.w₂}} at hc
    simp only [Fintype.card_coe] at hc
    have hdU : Disjoint T.U₂ ({T.u₁, T.u₂} : Finset _) :=
      Finset.disjoint_left.mpr fun a ha hS ↦ Finset.disjoint_left.mp T.hU_disjS (by simp [ha]) hS
    have hdW : Disjoint T.W₂ ({T.w₁, T.w₂} : Finset _) :=
      Finset.disjoint_left.mpr fun a ha hS ↦ Finset.disjoint_left.mp T.hW_disjS (by simp [ha]) hS
    rw [Finset.card_union_of_disjoint hdU, Finset.card_union_of_disjoint hdW,
        Finset.card_pair T.hu, Finset.card_pair T.hw] at hc
    omega
  have hcard_T3 : T.U₃.card = T.W₃.card := by
    have hbr3 : T.rot.rot.piece1.IsBrace := T.rot.rot.cut1.piece1_isBrace hHbr hH4
    have hc := hbr3.1
    change Fintype.card {a // a ∈ T.U₃ ∪ {T.u₁, T.u₂}} = Fintype.card {a // a ∈ T.W₃ ∪ {T.w₁, T.w₂}} at hc
    simp only [Fintype.card_coe] at hc
    have hdU : Disjoint T.U₃ ({T.u₁, T.u₂} : Finset _) :=
      Finset.disjoint_left.mpr fun a ha hS ↦ Finset.disjoint_left.mp T.hU_disjS (by simp [ha]) hS
    have hdW : Disjoint T.W₃ ({T.w₁, T.w₂} : Finset _) :=
      Finset.disjoint_left.mpr fun a ha hS ↦ Finset.disjoint_left.mp T.hW_disjS (by simp [ha]) hS
    rw [Finset.card_union_of_disjoint hdU, Finset.card_union_of_disjoint hdW,
        Finset.card_pair T.hu, Finset.card_pair T.hw] at hc
    omega
  have e1 : {u : U // u ∈ T_un.U₁} ≃ {w : W // w ∈ T_un.W₁} :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_coe, T_un, unbicontractTrisectorBoth]
      have hu0n : u₀ ∉ T.U₂.image valU := fun h ↦ by rcases Finset.mem_image.mp h with ⟨a, _, ha⟩; exact a.2 (Subtype.ext ha)
      have hw2n : w₂.1 ∉ T.W₂.image valW := fun h ↦ by rcases Finset.mem_image.mp h with ⟨a, _, ha⟩; exact a.2 (Subtype.ext ha)
      rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hu0n),
          Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hw2n),
          Finset.card_image_of_injective _ hvalU_inj,
          Finset.card_image_of_injective _ hvalW_inj]
      simp [hcard_T2])
  have e3 : {u : U // u ∈ T_un.U₃} ≃ {w : W // w ∈ T_un.W₃} :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_coe, T_un, unbicontractTrisectorBoth]
      rw [Finset.card_image_of_injective _ hvalU_inj, Finset.card_image_of_injective _ hvalW_inj]
      exact hcard_T3)
  let mGFun : U → W := fun u ↦
    if h1 : u ∈ T_un.U₁ then (e1 ⟨u, h1⟩).val
    else if h2 : u ∈ T_un.U₂ then (M₂ ⟨u, h2⟩).val
    else if h3 : u ∈ T_un.U₃ then (e3 ⟨u, h3⟩).val
    else if u = T_un.u₁ then T_un.w₁
    else T_un.w₂
  let uBucket : U → Fin 5 := fun u ↦
    if u ∈ T_un.U₁ then 0
    else if u ∈ T_un.U₂ then 1
    else if u ∈ T_un.U₃ then 2
    else if u = T_un.u₁ then 3
    else 4
  let wBucket : W → Fin 5 := fun w ↦
    if w ∈ T_un.W₁ then 0
    else if w ∈ T_un.W₂ then 1
    else if w ∈ T_un.W₃ then 2
    else if w = T_un.w₁ then 3
    else 4
  have hwb0 : ∀ w ∈ T_un.W₁, wBucket w = 0 := fun w hw ↦ by simp [wBucket, hw]
  have hwb1 : ∀ w ∈ T_un.W₂, wBucket w = 1 := fun w hw ↦ by
    have h0 : w ∉ T_un.W₁ := Finset.disjoint_right.mp T_un.hW_disj12 hw
    simp [wBucket, h0, hw]
  have hwb2 : ∀ w ∈ T_un.W₃, wBucket w = 2 := fun w hw ↦ by
    have h0 : w ∉ T_un.W₁ := Finset.disjoint_right.mp T_un.hW_disj13 hw
    have h1 : w ∉ T_un.W₂ := Finset.disjoint_right.mp T_un.hW_disj23 hw
    simp [wBucket, h0, h1, hw]
  have hwb3 : wBucket T_un.w₁ = 3 := by
    have h0 : T_un.w₁ ∉ T_un.W₁ := fun h ↦ Finset.disjoint_left.mp T_un.hW_disjS (show T_un.w₁ ∈ _ by simp [h]) (by simp)
    have h1 : T_un.w₁ ∉ T_un.W₂ := fun h ↦ Finset.disjoint_left.mp T_un.hW_disjS (show T_un.w₁ ∈ _ by simp [h]) (by simp)
    have h2 : T_un.w₁ ∉ T_un.W₃ := fun h ↦ Finset.disjoint_left.mp T_un.hW_disjS (show T_un.w₁ ∈ _ by simp [h]) (by simp)
    simp [wBucket, h0, h1, h2]
  have hwb4 : wBucket T_un.w₂ = 4 := by
    have h0 : T_un.w₂ ∉ T_un.W₁ := fun h ↦ Finset.disjoint_left.mp T_un.hW_disjS (show T_un.w₂ ∈ _ by simp [h]) (by simp)
    have h1 : T_un.w₂ ∉ T_un.W₂ := fun h ↦ Finset.disjoint_left.mp T_un.hW_disjS (show T_un.w₂ ∈ _ by simp [h]) (by simp)
    have h2 : T_un.w₂ ∉ T_un.W₃ := fun h ↦ Finset.disjoint_left.mp T_un.hW_disjS (show T_un.w₂ ∈ _ by simp [h]) (by simp)
    simp [wBucket, h0, h1, h2, T_un.hw.symm]
  have hbucket_eq : ∀ u : U, wBucket (mGFun u) = uBucket u := fun u ↦ by
    by_cases h1 : u ∈ T_un.U₁
    · rw [show mGFun u = (e1 ⟨u, h1⟩).val by dsimp only [mGFun]; rw [dif_pos h1],
          show uBucket u = 0 by dsimp only [uBucket]; rw [if_pos h1]]; exact hwb0 _ (e1 ⟨u, h1⟩).2
    · by_cases h2 : u ∈ T_un.U₂
      · rw [show mGFun u = (M₂ ⟨u, h2⟩).val by dsimp only [mGFun]; rw [dif_neg h1, dif_pos h2],
            show uBucket u = 1 by dsimp only [uBucket]; rw [if_neg h1, if_pos h2]]; exact hwb1 _ (M₂ ⟨u, h2⟩).2
      · by_cases h3 : u ∈ T_un.U₃
        · rw [show mGFun u = (e3 ⟨u, h3⟩).val by dsimp only [mGFun]; rw [dif_neg h1, dif_neg h2, dif_pos h3],
              show uBucket u = 2 by dsimp only [uBucket]; rw [if_neg h1, if_neg h2, if_pos h3]]; exact hwb2 _ (e3 ⟨u, h3⟩).2
        · by_cases h4 : u = T_un.u₁
          · rw [show mGFun u = T_un.w₁ by dsimp only [mGFun]; rw [dif_neg h1, dif_neg h2, dif_neg h3, if_pos h4],
                show uBucket u = 3 by dsimp only [uBucket]; rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]]; exact hwb3
          · rw [show mGFun u = T_un.w₂ by dsimp only [mGFun]; rw [dif_neg h1, dif_neg h2, dif_neg h3, if_neg h4],
                show uBucket u = 4 by dsimp only [uBucket]; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]]; exact hwb4
  have hmG_inj : Function.Injective mGFun := by
    intro a b hab
    have hbk : uBucket a = uBucket b := by rw [← hbucket_eq a, ← hbucket_eq b, hab]
    have hcov : ∀ u : U, u ∈ T_un.U₁ ∨ u ∈ T_un.U₂ ∨ u ∈ T_un.U₃ ∨ u = T_un.u₁ ∨ u = T_un.u₂ := fun u ↦ by
      have hm : u ∈ T_un.U₁ ∪ T_un.U₂ ∪ T_un.U₃ ∪ {T_un.u₁, T_un.u₂} := by rw [T_un.hU_cover]; exact Finset.mem_univ _
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with ((h | h) | h) | (h | h) <;> tauto
    by_cases ha1 : a ∈ T_un.U₁
    · have hba : uBucket a = 0 := by dsimp only [uBucket]; rw [if_pos ha1]
      have hb1 : b ∈ T_un.U₁ := by
        by_contra h; rw [hba] at hbk; dsimp only [uBucket] at hbk; rw [if_neg h] at hbk
        split_ifs at hbk <;> exact absurd hbk (by decide)
      rw [show mGFun a = (e1 ⟨a, ha1⟩).val by dsimp only [mGFun]; rw [dif_pos ha1],
          show mGFun b = (e1 ⟨b, hb1⟩).val by dsimp only [mGFun]; rw [dif_pos hb1]] at hab
      exact congrArg Subtype.val (e1.injective (Subtype.ext hab))
    · by_cases ha2 : a ∈ T_un.U₂
      · have hba : uBucket a = 1 := by dsimp only [uBucket]; rw [if_neg ha1, if_pos ha2]
        have hb1 : b ∉ T_un.U₁ := fun h ↦ by
          have : uBucket b = 0 := by dsimp only [uBucket]; rw [if_pos h]
          rw [hba, this] at hbk; exact absurd hbk (by decide)
        have hb2 : b ∈ T_un.U₂ := by
          by_contra h; rw [hba] at hbk; dsimp only [uBucket] at hbk; rw [if_neg hb1, if_neg h] at hbk
          split_ifs at hbk <;> exact absurd hbk (by decide)
        rw [show mGFun a = (M₂ ⟨a, ha2⟩).val by dsimp only [mGFun]; rw [dif_neg ha1, dif_pos ha2],
            show mGFun b = (M₂ ⟨b, hb2⟩).val by dsimp only [mGFun]; rw [dif_neg hb1, dif_pos hb2]] at hab
        exact congrArg Subtype.val (M₂.injective (Subtype.ext hab))
      · by_cases ha3 : a ∈ T_un.U₃
        · have hba : uBucket a = 2 := by dsimp only [uBucket]; rw [if_neg ha1, if_neg ha2, if_pos ha3]
          have hb1 : b ∉ T_un.U₁ := fun h ↦ by
            have : uBucket b = 0 := by dsimp only [uBucket]; rw [if_pos h]
            rw [hba, this] at hbk; exact absurd hbk (by decide)
          have hb2 : b ∉ T_un.U₂ := fun h ↦ by
            have : uBucket b = 1 := by dsimp only [uBucket]; rw [if_neg hb1, if_pos h]
            rw [hba, this] at hbk; exact absurd hbk (by decide)
          have hb3 : b ∈ T_un.U₃ := by
            by_contra h; rw [hba] at hbk; dsimp only [uBucket] at hbk; rw [if_neg hb1, if_neg hb2, if_neg h] at hbk
            split_ifs at hbk <;> exact absurd hbk (by decide)
          rw [show mGFun a = (e3 ⟨a, ha3⟩).val by dsimp only [mGFun]; rw [dif_neg ha1, dif_neg ha2, dif_pos ha3],
              show mGFun b = (e3 ⟨b, hb3⟩).val by dsimp only [mGFun]; rw [dif_neg hb1, dif_neg hb2, dif_pos hb3]] at hab
          exact congrArg Subtype.val (e3.injective (Subtype.ext hab))
        · by_cases ha4 : a = T_un.u₁
          · have hba : uBucket a = 3 := by dsimp only [uBucket]; rw [if_neg ha1, if_neg ha2, if_neg ha3, if_pos ha4]
            have hb1 : b ∉ T_un.U₁ := fun h ↦ by
              have : uBucket b = 0 := by dsimp only [uBucket]; rw [if_pos h]
              rw [hba, this] at hbk; exact absurd hbk (by decide)
            have hb2 : b ∉ T_un.U₂ := fun h ↦ by
              have : uBucket b = 1 := by dsimp only [uBucket]; rw [if_neg hb1, if_pos h]
              rw [hba, this] at hbk; exact absurd hbk (by decide)
            have hb3 : b ∉ T_un.U₃ := fun h ↦ by
              have : uBucket b = 2 := by dsimp only [uBucket]; rw [if_neg hb1, if_neg hb2, if_pos h]
              rw [hba, this] at hbk; exact absurd hbk (by decide)
            have hb4 : b = T_un.u₁ := by
              by_contra h; rw [hba] at hbk; dsimp only [uBucket] at hbk; rw [if_neg hb1, if_neg hb2, if_neg hb3, if_neg h] at hbk
              exact absurd hbk (by decide)
            exact ha4.trans hb4.symm
          · have ha' : a = T_un.u₂ := by rcases hcov a with h | h | h | h | h <;> first | exact h | contradiction
            have hba : uBucket a = 4 := by dsimp only [uBucket]; rw [if_neg ha1, if_neg ha2, if_neg ha3, if_neg ha4]
            have hb1 : b ∉ T_un.U₁ := fun h ↦ by
              have : uBucket b = 0 := by dsimp only [uBucket]; rw [if_pos h]
              rw [hba, this] at hbk; exact absurd hbk (by decide)
            have hb2 : b ∉ T_un.U₂ := fun h ↦ by
              have : uBucket b = 1 := by dsimp only [uBucket]; rw [if_neg hb1, if_pos h]
              rw [hba, this] at hbk; exact absurd hbk (by decide)
            have hb3 : b ∉ T_un.U₃ := fun h ↦ by
              have : uBucket b = 2 := by dsimp only [uBucket]; rw [if_neg hb1, if_neg hb2, if_pos h]
              rw [hba, this] at hbk; exact absurd hbk (by decide)
            have hb4 : b ≠ T_un.u₁ := fun h ↦ by
              have : uBucket b = 3 := by dsimp only [uBucket]; rw [if_neg hb1, if_neg hb2, if_neg hb3, if_pos h]
              rw [hba, this] at hbk; exact absurd hbk (by decide)
            have hb' : b = T_un.u₂ := by rcases hcov b with h | h | h | h | h <;> first | exact h | contradiction
            exact ha'.trans hb'.symm
  let M_G : U ≃ W := Equiv.ofBijective mGFun ((Fintype.bijective_iff_injective_and_card mGFun).mpr ⟨hmG_inj, hGbr.1⟩)
  have hMG_U2 : ∀ u (hu : u ∈ T_un.U₂), M_G u = f₂ u := fun u hu ↦ by
    have hnot1 : u ∉ T_un.U₁ := Finset.disjoint_right.mp T_un.hU_disj12 hu
    simp only [M_G, Equiv.ofBijective_apply, mGFun, hnot1, hu, ↓reduceDIte, hf₂ u hu]
  have hMG_u1 : M_G T_un.u₁ = T_un.w₁ := by
    have hnot : T_un.u₁ ∉ T_un.U₁ ∧ T_un.u₁ ∉ T_un.U₂ ∧ T_un.u₁ ∉ T_un.U₃ :=
      ⟨fun h ↦ Finset.disjoint_left.mp T_un.hU_disjS (show T_un.u₁ ∈ _ by simp [h]) (by simp),
       fun h ↦ Finset.disjoint_left.mp T_un.hU_disjS (show T_un.u₁ ∈ _ by simp [h]) (by simp),
       fun h ↦ Finset.disjoint_left.mp T_un.hU_disjS (show T_un.u₁ ∈ _ by simp [h]) (by simp)⟩
    simp [M_G, mGFun, hnot.1, hnot.2.1, hnot.2.2]
  have hMG_u2 : M_G T_un.u₂ = T_un.w₂ := by
    have hnot : T_un.u₂ ∉ T_un.U₁ ∧ T_un.u₂ ∉ T_un.U₂ ∧ T_un.u₂ ∉ T_un.U₃ :=
      ⟨fun h ↦ Finset.disjoint_left.mp T_un.hU_disjS (show T_un.u₂ ∈ _ by simp [h]) (by simp),
       fun h ↦ Finset.disjoint_left.mp T_un.hU_disjS (show T_un.u₂ ∈ _ by simp [h]) (by simp),
       fun h ↦ Finset.disjoint_left.mp T_un.hU_disjS (show T_un.u₂ ∈ _ by simp [h]) (by simp)⟩
    simp [M_G, mGFun, hnot.1, hnot.2.1, hnot.2.2, T_un.hu.symm]
  have hstep_stay : ∀ a b : U, a ∈ T_un.U₂ → G.adj a (M_G b) → b ∈ T_un.U₂ ∨ b = T_un.u₁ ∨ b = T_un.u₂ := by
    intro a b ha hadjG
    have ha_ne_u0 : a ≠ u₀ := fun h ↦
      Finset.disjoint_left.mp T_un.hU_disj12 (Finset.mem_union_right _ (Finset.mem_singleton_self _)) (h ▸ ha)
    have hadjDel : (deleteEdge G u₀ w₀).adj a (M_G b) := ⟨hadjG, fun ⟨h, _⟩ ↦ ha_ne_u0 h⟩
    by_contra hno; push Not at hno
    have hcov : b ∈ T_un.U₁ ∪ T_un.U₂ ∪ T_un.U₃ ∪ {T_un.u₁, T_un.u₂} := by
      rw [T_un.hU_cover]; exact Finset.mem_univ b
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hcov
    rcases hcov with ((hb1 | hb2) | hb3) | (hb4 | hb5)
    · have hw1 : M_G b ∈ T_un.W₁ := by simp only [M_G, Equiv.ofBijective_apply, mGFun, hb1, ↓reduceDIte]; exact (e1 ⟨b, hb1⟩).2
      exact T_un.hno21 a ha (M_G b) hw1 hadjDel
    · exact hno.1 hb2
    · have hnot1 : b ∉ T_un.U₁ := Finset.disjoint_right.mp T_un.hU_disj13 hb3
      have hnot2 : b ∉ T_un.U₂ := Finset.disjoint_right.mp T_un.hU_disj23 hb3
      have hw3 : M_G b ∈ T_un.W₃ := by simp only [M_G, Equiv.ofBijective_apply, mGFun, hnot1, hnot2, hb3, ↓reduceDIte]; exact (e3 ⟨b, hb3⟩).2
      exact T_un.hno23 a ha (M_G b) hw3 hadjDel
    · exact hno.2.1 hb4
    · exact hno.2.2 hb5
  have hub_ne_u1 : ub ≠ T_un.u₁ := fun h ↦ Finset.disjoint_left.mp T_un.hU_disjS (show ub ∈ _ by simp [hub_mem]) (by simp [h])
  have hub_ne_u2 : ub ≠ T_un.u₂ := fun h ↦ Finset.disjoint_left.mp T_un.hU_disjS (show ub ∈ _ by simp [hub_mem]) (by simp [h])
  obtain ⟨P₁, P₂, hP1h, hP1l, hu2NotP1, hP2h, hP2l, hu1NotP2, hPdisj⟩ :=
    exists_two_disjoint_dirPaths hGbr M_G ub T_un.u₁ T_un.u₂ hub_ne_u1 hub_ne_u2 T_un.hu
  have hconv : ∀ (P : DirPath G M_G) (t : U) (wt : W),
      P.head = ub → P.last = t → M_G t = wt →
      (t = T_un.u₁ ∧ T_un.u₂ ∉ P.verts ∨ t = T_un.u₂ ∧ T_un.u₁ ∉ P.verts) →
      (∀ v ∈ P.verts.dropLast.tail, v ∈ T_un.U₂ ∧ v ≠ ub) ∧
      AltChain G f₂ ub wt P.verts.dropLast.tail := by
    intro P t wt hPh hPl hMt hta
    have hlen2 : 2 ≤ P.verts.length := by
      by_contra hlt
      have hpos := List.length_pos_of_ne_nil P.hne
      have h1 : P.verts.length = 1 := by omega
      have h0 : P.verts[0]'(by omega) = ub := by simpa [DirPath.head, List.head_eq_getElem_zero] using hPh
      have hl : P.verts[0]'(by omega) = t := by
        have := hPl; rw [DirPath.last, List.getLast_eq_getElem] at this; simpa [h1] using this
      rcases hta with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hub_ne_u1 (h0.symm.trans hl)
      · exact hub_ne_u2 (h0.symm.trans hl)
    have hU2_at : ∀ i (hi : i < P.verts.length - 1), P.verts[i]'(by omega) ∈ T_un.U₂ := by
      intro i
      induction i with
      | zero =>
        intro hi
        have h0 : P.verts[0]'(by omega) = ub := by simpa [DirPath.head, List.head_eq_getElem_zero] using hPh
        rw [h0]; exact hub_mem
      | succ k ih =>
        intro hi
        have hk : P.verts[k]'(by omega) ∈ T_un.U₂ := ih (by omega)
        have hst := P.hstep k (by omega)
        rcases hstep_stay _ _ hk hst with h | h | h
        · exact h
        · exfalso
          rcases hta with ⟨rfl, _⟩ | ⟨_, hnot⟩
          · have hlast : P.verts[P.verts.length - 1]'(by omega) = T_un.u₁ := by
              rw [← List.getLast_eq_getElem]; exact hPl
            have heq := (List.Nodup.getElem_inj_iff P.hnodup).mp (h.trans hlast.symm)
            omega
          · exact hnot (h ▸ List.getElem_mem (by omega))
        · exfalso
          rcases hta with ⟨_, hnot⟩ | ⟨rfl, _⟩
          · exact hnot (h ▸ List.getElem_mem (by omega))
          · have hlast : P.verts[P.verts.length - 1]'(by omega) = T_un.u₂ := by
              rw [← List.getLast_eq_getElem]; exact hPl
            have heq := (List.Nodup.getElem_inj_iff P.hnodup).mp (h.trans hlast.symm)
            omega
    have hLlen : P.verts.dropLast.tail.length = P.verts.length - 2 := by simp; omega
    have hLget : ∀ (k : ℕ) (hk : k < P.verts.dropLast.tail.length),
        P.verts.dropLast.tail[k]'hk = P.verts[k + 1]'(by omega) := by
      intro k hk; simp [List.getElem_tail, List.getElem_dropLast]
    refine ⟨?_, ?_⟩
    · intro v hv
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
      rw [hLget k hk]
      refine ⟨hU2_at (k + 1) (by omega), fun heq ↦ ?_⟩
      have h0 : P.verts[0]'(by omega) = ub := by simpa [DirPath.head, List.head_eq_getElem_zero] using hPh
      have := (List.Nodup.getElem_inj_iff P.hnodup).mp (heq.trans h0.symm)
      omega
    · refine ⟨(P.hnodup.sublist (List.dropLast_sublist _)).sublist (List.tail_sublist _), ?_, ?_, ?_, ?_⟩
      · intro h0
        have hl2 : P.verts.length = 2 := by omega
        have hst := P.hstep 0 (by omega)
        have hv0' : P.verts[0]'(by omega) = ub := by simpa [DirPath.head, List.head_eq_getElem_zero] using hPh
        have hv1' : P.verts[1]'(by omega) = t := by
          have := hPl; rw [DirPath.last, List.getLast_eq_getElem] at this; simpa [hl2] using this
        rw [hv0', hv1', hMt] at hst; exact hst
      · intro hpos
        rw [hLget 0 hpos, ← hMG_U2 _ (hU2_at 1 (by omega))]
        have hst := P.hstep 0 (by omega)
        have hv0' : P.verts[0]'(by omega) = ub := by simpa [DirPath.head, List.head_eq_getElem_zero] using hPh
        rwa [hv0'] at hst
      · intro k hk
        rw [hLget k (by omega), hLget (k + 1) hk, ← hMG_U2 _ (hU2_at (k + 2) (by omega))]
        exact P.hstep (k + 1) (by omega)
      · intro hpos
        rw [hLget (P.verts.dropLast.tail.length - 1) (by omega)]
        have hidx : P.verts.dropLast.tail.length - 1 + 1 = P.verts.length - 2 := by omega
        have hst := P.hstep (P.verts.length - 2) (by omega)
        have hlast : P.verts[P.verts.length - 1]'(by omega) = t := by
          rw [← List.getLast_eq_getElem]; exact hPl
        have hlast' : P.verts[P.verts.length - 2 + 1]'(by omega) = t := by
          simpa [show P.verts.length - 2 + 1 = P.verts.length - 1 by omega] using hlast
        simp only [hidx]
        rw [hlast', hMt] at hst; exact hst
  obtain ⟨hLS1_sub, hLS1_ch⟩ := hconv P₁ T_un.u₁ T_un.w₁ hP1h hP1l hMG_u1 (Or.inl ⟨rfl, hu2NotP1⟩)
  obtain ⟨hLS2_sub, hLS2_ch⟩ := hconv P₂ T_un.u₂ T_un.w₂ hP2h hP2l hMG_u2 (Or.inr ⟨rfl, hu1NotP2⟩)
  have hx_m : x ∈ T.cut1.U₁ ∪ T.cut1.S_U := Finset.mem_union_left _ hx
  have hu1_ne_x : (⟨T.u₁, hu1m⟩ : T.cut1.Piece1U) ≠ ⟨x, hx_m⟩ := fun h ↦
    Finset.disjoint_left.mp T.hU_disjS (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
      (Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val h).symm))
  have hu2_ne_x : (⟨T.u₂, hu2m⟩ : T.cut1.Piece1U) ≠ ⟨x, hx_m⟩ := fun h ↦
    Finset.disjoint_left.mp T.hU_disjS (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
      (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (congrArg Subtype.val h).symm)))
  obtain ⟨Q₁, _, hQ1h, hQ1l, hu2NotQ1, _, _, _, _⟩ :=
    exists_two_disjoint_dirPaths_in hbr1 M_H ⟨T.u₁, hu1m⟩ ⟨T.u₂, hu2m⟩ ⟨x, hx_m⟩ hu1_ne_x hu2_ne_x hu12
  have hQlen2 : 2 ≤ Q₁.verts.length := by
    by_contra hlt
    have hpos := List.length_pos_of_ne_nil Q₁.hne
    have h1 : Q₁.verts.length = 1 := by omega
    have h0 : Q₁.verts[0]'(by omega) = ⟨T.u₁, hu1m⟩ := by simpa [DirPath.head, List.head_eq_getElem_zero] using hQ1h
    have hl : Q₁.verts[0]'(by omega) = ⟨x, hx_m⟩ := by
      have := hQ1l; rw [DirPath.last, List.getLast_eq_getElem] at this; simpa [h1] using this
    exact hu1_ne_x (h0.symm.trans hl)
  let Qint : List T.cut1.Piece1U := Q₁.verts.dropLast.tail
  have hQint_sub : ∀ a ∈ Qint, a.val ∈ T.U₁ ∧ a.val ≠ x := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    have hk' : k + 1 < Q₁.verts.length - 1 := by simp [Qint] at hk; omega
    have hget : Qint[k]'hk = Q₁.verts[k + 1]'(by omega) := by simp [Qint, List.getElem_tail, List.getElem_dropLast]
    rw [hget]
    have hne_u1 : Q₁.verts[k + 1]'(by omega) ≠ ⟨T.u₁, hu1m⟩ := fun h ↦ by
      have h0 : Q₁.verts[0]'(by omega) = ⟨T.u₁, hu1m⟩ := by simpa [DirPath.head, List.head_eq_getElem_zero] using hQ1h
      have := (List.Nodup.getElem_inj_iff Q₁.hnodup).mp (h.trans h0.symm); omega
    have hne_u2 : Q₁.verts[k + 1]'(by omega) ≠ ⟨T.u₂, hu2m⟩ := fun h ↦
      hu2NotQ1 (h ▸ List.getElem_mem (by omega))
    have hne_x : Q₁.verts[k + 1]'(by omega) ≠ ⟨x, hx_m⟩ := fun h ↦ by
      have hl : Q₁.verts[Q₁.verts.length - 1]'(by omega) = ⟨x, hx_m⟩ := by
        rw [← List.getLast_eq_getElem]; exact hQ1l
      have := (List.Nodup.getElem_inj_iff Q₁.hnodup).mp (h.trans hl.symm); omega
    have hm := (Q₁.verts[k + 1]'(by omega)).property
    simp only [FourCut.S_U, Trisector.cut1, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
    refine ⟨?_, fun h ↦ hne_x (Subtype.ext h)⟩
    rcases hm with h | h | h
    · exact h
    · exact absurd (Subtype.ext h) hne_u1
    · exact absurd (Subtype.ext h) hne_u2
  let LQ : List U := Qint.map (fun a ↦ a.val.1.1) ++ [ua]
  have hQint_not_ua : ua ∉ Qint.map (fun a ↦ a.val.1.1) := by
    intro h
    obtain ⟨a, ha, hae⟩ := List.mem_map.mp h
    dsimp only [ua] at hae; split_ifs at hae
    · exact (hQint_sub a ha).2 (Subtype.ext (Subtype.ext hae))
    · exact a.val.1.2 hae
  have hLQ_sub : ∀ v ∈ LQ, v ∈ T_un.U₂ ∧ v ≠ ub := by
    intro v hv
    rcases List.mem_append.mp hv with h | h
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      refine ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a.val, (hQint_sub a ha).1, rfl⟩), ?_⟩
      dsimp only [ub]; split_ifs
      · exact a.val.1.2
      · exact fun h' ↦ (hQint_sub a ha).2 (Subtype.ext (Subtype.ext h'))
    · rw [List.mem_singleton.mp h]; exact ⟨hua_mem, hua_ne_ub⟩
  have hQ_step_G : ∀ (a b : T.cut1.Piece1U), a.val ≠ x → (hb : b.val ∈ T.U₁) →
      T.piece1.adj a (M_H b) → G.adj a.val.1.1 (M_H1 ⟨b.val, hb⟩).val.1.1 := by
    intro a b hane hb hadjP
    have hMHb : (M_H b).val = (M_H1 ⟨b.val, hb⟩).val := (hM_H1_eq ⟨b.val, hb⟩).symm
    have hnotSW : (M_H b).val ∉ ({T.w₁, T.w₂} : Finset _) := fun h ↦
      Finset.disjoint_left.mp T.hW_disjS (show (M_H b).val ∈ _ by rw [hMHb]; simp [(M_H1 ⟨b.val, hb⟩).2]) h
    rcases hadjP with h1 | ⟨_, h2⟩
    · have hane' : a.val.1.1 ≠ u₁ := fun h ↦ hane (Subtype.ext (Subtype.ext h))
      have hbw1 : (M_H b).val.1 ≠ w₁ := fun h ↦ hW1_ne_y _ (hMHb ▸ (M_H1 ⟨b.val, hb⟩).2) (Subtype.ext h)
      rw [bicBoth_adj_iff hdegW] at h1
      rw [← hMHb]
      simpa [hane', hbw1] using h1
    · exact absurd h2 hnotSW
  have hLQ_ch : AltChain G f₂ T_un.u₁ w₀ LQ := by
    have hnd : LQ.Nodup := by
      refine List.nodup_append.mpr ⟨?_, List.nodup_singleton _, fun a ha b hb ↦ ?_⟩
      · exact ((Q₁.hnodup.sublist (List.dropLast_sublist _)).sublist (List.tail_sublist _)).map
          (fun a b h ↦ Subtype.ext (hvalU_inj h))
      · rw [List.mem_singleton.mp hb]; exact fun heq ↦ hQint_not_ua (heq ▸ ha)
    have hLQlen : LQ.length = Qint.length + 1 := by simp [LQ]
    have hQintlen : Qint.length = Q₁.verts.length - 2 := by simp [Qint]; omega
    have hQintget : ∀ (k : ℕ) (hk : k < Qint.length), Qint[k]'hk = Q₁.verts[k + 1]'(by omega) := by
      intro k hk; simp [Qint, List.getElem_tail, List.getElem_dropLast]
    have hu1_ne_x' : T.u₁ ≠ x := fun h ↦ hu1_ne_x (Subtype.ext h)
    refine ⟨hnd, fun h0 ↦ by omega, ?_, ?_, ?_⟩
    · intro hpos
      by_cases hq0 : Qint.length = 0
      · have hL0 : LQ[0]'hpos = ua := by simp [LQ, List.length_eq_zero_iff.mp hq0]
        rw [hL0, hf₂ ua hua_mem, hM₂_ua]
        have hst := Q₁.hstep 0 (by omega)
        have hv0' : Q₁.verts[0]'(by omega) = ⟨T.u₁, hu1m⟩ := by simpa [DirPath.head, List.head_eq_getElem_zero] using hQ1h
        have hv1' : Q₁.verts[1]'(by omega) = ⟨x, hx_m⟩ := by
          have := hQ1l; rw [DirPath.last, List.getLast_eq_getElem] at this; simpa [show Q₁.verts.length = 2 by omega] using this
        rw [hv0', hv1'] at hst
        exact hQ_step_G ⟨T.u₁, hu1m⟩ ⟨x, hx_m⟩ hu1_ne_x' hx hst
      · have hqpos : 0 < Qint.length := by omega
        have hL0 : LQ[0]'hpos = (Qint[0]'hqpos).val.1.1 := by simp [LQ, hqpos]
        have hsub0 := hQint_sub _ (List.getElem_mem hqpos)
        rw [hL0, hf₂ _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hsub0.1, rfl⟩)),
            hM₂_other _ hsub0.1 hsub0.2]
        have hst := Q₁.hstep 0 (by omega)
        have hv0' : Q₁.verts[0]'(by omega) = ⟨T.u₁, hu1m⟩ := by simpa [DirPath.head, List.head_eq_getElem_zero] using hQ1h
        rw [hv0', ← hQintget 0 hqpos] at hst
        exact hQ_step_G ⟨T.u₁, hu1m⟩ (Qint[0]'hqpos) hu1_ne_x' hsub0.1 hst
    · intro i hi
      have hi1 : i < Qint.length := by omega
      have hLi : LQ[i]'(by omega) = (Qint[i]'hi1).val.1.1 := by
        simp [LQ, List.getElem_append_left (show i < (Qint.map (fun a ↦ a.val.1.1)).length by simpa)]
      have hsubi := hQint_sub _ (List.getElem_mem hi1)
      by_cases hi2 : i + 1 < Qint.length
      · have hLi1 : LQ[i + 1]'hi = (Qint[i + 1]'hi2).val.1.1 := by
          simp [LQ, List.getElem_append_left (show i + 1 < (Qint.map (fun a ↦ a.val.1.1)).length by simpa)]
        have hsubi1 := hQint_sub _ (List.getElem_mem hi2)
        rw [hLi, hLi1, hf₂ _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hsubi1.1, rfl⟩)),
            hM₂_other _ hsubi1.1 hsubi1.2]
        have hst := Q₁.hstep (i + 1) (by omega)
        rw [← hQintget i hi1, ← hQintget (i + 1) hi2] at hst
        exact hQ_step_G (Qint[i]'hi1) (Qint[i + 1]'hi2) hsubi.2 hsubi1.1 hst
      · have hieq : i + 1 = Qint.length := by omega
        have hLi1 : LQ[i + 1]'hi = ua := by
          simp [LQ, List.getElem_append_right (show (Qint.map (fun a ↦ a.val.1.1)).length ≤ i + 1 by simpa [hieq]), hieq]
        rw [hLi, hLi1, hf₂ ua hua_mem, hM₂_ua]
        have hst := Q₁.hstep (i + 1) (by omega)
        have hlast : Q₁.verts[Q₁.verts.length - 1]'(by omega) = ⟨x, hx_m⟩ := by
          rw [← List.getLast_eq_getElem]; exact hQ1l
        have hlast' : Q₁.verts[i + 1 + 1]'(by omega) = ⟨x, hx_m⟩ := by
          simpa [show i + 1 + 1 = Q₁.verts.length - 1 by omega] using hlast
        rw [← hQintget i hi1, hlast'] at hst
        exact hQ_step_G (Qint[i]'hi1) ⟨x, hx_m⟩ hsubi.2 hx hst
    · intro hpos
      have hlast : LQ[LQ.length - 1]'(by omega) = ua := by
        simp [LQ, List.getElem_append_right (show (Qint.map (fun a ↦ a.val.1.1)).length ≤ LQ.length - 1 by simp [LQ])]
      rw [hlast]; exact hua_w0
  refine ⟨M₂, hM₂_adj, f₂, hf₂, P₁.verts.dropLast.tail, P₂.verts.dropLast.tail, LQ,
    by simpa [hM₂_symm_w0] using hLS1_sub,
    by simpa [hM₂_symm_w0] using hLS2_sub,
    by simpa [hM₂_symm_w0] using hLQ_sub,
    by simpa [hM₂_symm_w0] using hLS1_ch,
    by simpa [hM₂_symm_w0] using hLS2_ch,
    hLQ_ch, ?_⟩
  intro v h1 h2
  exact (hLS1_sub v h1).2 (hPdisj v (List.mem_of_mem_dropLast (List.mem_of_mem_tail h1))
    (List.mem_of_mem_dropLast (List.mem_of_mem_tail h2)))


/-- Contradiction 1 of Case A (`hcontra_diff`):
When `x ∈ T.U₁` and `y ∈ T.W₂`, `G` cannot be Pfaffian. -/
theorem hcontra_diff {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂}
    {w₁ w₂ : {w : W // w ≠ w₀}}
    (_h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (T : Trisector (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hm1 : HasMatchingMinor T.piece1 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hm2 : HasMatchingMinor T.piece2 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hm3 : HasMatchingMinor T.piece3 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hx : (⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ :
      {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) ∈ T.U₁)
    (hy : (⟨w₁, hdegU.1⟩ : {w : {w : W // w ≠ w₀} // w ≠ w₂}) ∈ T.W₂) :
    False := by
  classical
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  have hH4 : 4 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    card_U_ge_four_of_trisector hHbr T
  have hpfH : HasBipartitePfaffianSigning H :=
    hasBipartitePfaffianSigning_of_matchingMinor (hasMatchingMinor_bicBoth hGbr hadj hdegW hdegU) hpf
  let T_un := unbicontractTrisectorBoth hadj hdegW hdegU T hx hy
  have hu0 : u₀ ∈ T_un.U₁ := Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have hw0 : w₀ ∈ T_un.W₂ := Finset.mem_union_right _ (Finset.mem_singleton_self _)
  let iso3 := unbicontractTrisectorBoth_piece3_iso hadj hdegW hdegU T hx hy
  have hbr3_H : T.piece3.IsBrace := T.cut3.piece1_isBrace hHbr hH4
  have hpf3_H : HasBipartitePfaffianSigning T.piece3 := hasBipartitePfaffianSigning_of_matchingMinor hm3 hpfH
  have h4_3_H : 4 ≤ Fintype.card T.cut3.Piece1U :=
    four_le_card_of_isBrace_of_pfaffian (T.cut3.piece1_card hHbr hH4).1 hbr3_H hpf3_H
  have hbr3 : T_un.piece3.IsBrace := isBrace_of_iso (bipIso_symm iso3) hbr3_H
  have hpf3 : HasBipartitePfaffianSigning T_un.piece3 :=
    hasBipartitePfaffianSigning_of_matchingMinor (HasMatchingMinor.iso iso3) hpf3_H
  have h4_3 : 4 ≤ Fintype.card T_un.cut3.Piece1U := by rw [Fintype.card_congr iso3.eU]; exact h4_3_H
  -- Extract Side 2 of T_un (containing w₀)
  obtain ⟨M₂, hM₂_adj, f₂, hf₂, LS1, LS2, LQ, hLS1_sub, hLS2_sub, hLQ_sub, hLS1_ch, hLS2_ch, hLQ_ch, hd2⟩ :=
    extract_unbicontracted_side2_bicBoth hGbr hpf hadj hdegW hdegU hHbr T hm1 hx hy
  -- Extract Side 1 of T_un (containing u₀) by duality on G.dual!
  let isoD := bicBoth_dual_iso hadj hdegW hdegU
  have hdegW_D := hasDegTwoW_dual hadj hdegW hdegU
  have hdegU_D := hasDegTwoU_dual (hu₀ := hu₀) (w₁ := w₁) (w₂ := w₂) hadj hdegW
  have hGbrD : G.dual.IsBrace := isBrace_dual hGbr
  have hpfD : HasBipartitePfaffianSigning G.dual := hasBipartitePfaffianSigning_dual.mp hpf
  have hHbrD := isBrace_of_iso isoD (isBrace_dual hHbr)
  let T_sw := trisectorSwap23 T.rot
  have hms_rot := trisector_pieces_of_rot hm1 hm2 hm3
  have hms_sw := trisector_pieces_of_swap23 hms_rot.1 hms_rot.2.1 hms_rot.2.2
  let T_D := trisectorOfIso isoD T_sw.dual
  have hmsD0 := trisector_pieces_of_dual hms_sw.1 hms_sw.2.1 hms_sw.2.2
  have hmsD := trisector_pieces_of_iso isoD hmsD0.1 hmsD0.2.1 hmsD0.2.2
  have hy_D : (⟨⟨w₁.1, hdegW_D.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW_D (congrArg Subtype.val h).symm⟩ : _) ∈ T_D.U₁ := by
    refine Finset.mem_map.mpr ⟨⟨w₁, hdegU.1⟩, ?_, by simp [isoD, bicBoth_dual_iso]⟩
    simpa [T_sw, Trisector.dual, Trisector.rot, trisectorSwap23] using hy
  have hx_D : (⟨⟨u₁, (u0_ne_u1_of_degW hdegW).symm⟩, hdegU_D.1⟩ : _) ∈ T_D.W₂ := by
    refine Finset.mem_map.mpr ⟨⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ?_, by simp [isoD, bicBoth_dual_iso]⟩
    simpa [T_sw, Trisector.dual, Trisector.rot, trisectorSwap23] using hx
  obtain ⟨M₁D_raw, hM₁D_raw_adj, f₁D_raw, hf₁D_raw, LP1_D, LP2_D, LE1_D,
    hLP1D_sub, hLP2D_sub, hLE1D_sub, hLP1D_ch, hLP2D_ch, hLE1D_ch, hd1D⟩ :=
    extract_unbicontracted_side2_bicBoth hGbrD hpfD (show G.dual.adj w₀ u₀ from hadj) hdegW_D hdegU_D hHbrD T_D hmsD.1 hy_D hx_D
  let T_un_D := unbicontractTrisectorBoth (show G.dual.adj w₀ u₀ from hadj) hdegW_D hdegU_D T_D hy_D hx_D
  have hU2_D_eq : T_un_D.U₂ = T_un.W₁ := by
    ext w
    simp only [T_un_D, T_un, unbicontractTrisectorBoth, T_D, T_sw, trisectorOfIso, Trisector.dual,
      Trisector.rot, trisectorSwap23, Finset.mem_union, Finset.mem_image, Finset.mem_map, Finset.mem_singleton,
      isoD, bicBoth_dual_iso]
    constructor
    · rintro (⟨a, ⟨b, hb, rfl⟩, rfl⟩ | rfl)
      · exact Or.inl ⟨b, hb, rfl⟩
      · exact Or.inr rfl
    · rintro (⟨b, hb, rfl⟩ | rfl)
      · exact Or.inl ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      · exact Or.inr rfl
  have hW2_D_eq : T_un_D.W₂ = T_un.U₁ := by
    ext u
    simp only [T_un_D, T_un, unbicontractTrisectorBoth, T_D, T_sw, trisectorOfIso, Trisector.dual,
      Trisector.rot, trisectorSwap23, Finset.mem_union, Finset.mem_image, Finset.mem_map, Finset.mem_singleton,
      isoD, bicBoth_dual_iso]
    constructor
    · rintro (⟨a, ⟨b, hb, rfl⟩, rfl⟩ | rfl)
      · exact Or.inl ⟨b, hb, rfl⟩
      · exact Or.inr rfl
    · rintro (⟨b, hb, rfl⟩ | rfl)
      · exact Or.inl ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      · exact Or.inr rfl
  have hu1_D_eq : T_un_D.u₁ = T_un.w₁ := by simp [T_un_D, T_un, unbicontractTrisectorBoth, T_D, T_sw, trisectorOfIso, Trisector.dual, Trisector.rot, trisectorSwap23, isoD, bicBoth_dual_iso]
  have hw1_D_eq : T_un_D.w₁ = T_un.u₁ := by simp [T_un_D, T_un, unbicontractTrisectorBoth, T_D, T_sw, trisectorOfIso, Trisector.dual, Trisector.rot, trisectorSwap23, isoD, bicBoth_dual_iso]
  have hw2_D_eq : T_un_D.w₂ = T_un.u₂ := by simp [T_un_D, T_un, unbicontractTrisectorBoth, T_D, T_sw, trisectorOfIso, Trisector.dual, Trisector.rot, trisectorSwap23, isoD, bicBoth_dual_iso]
  -- Transfer M₁D_raw to M₁ : T_un.U₁ ≃ T_un.W₁
  let eW1 : {w // w ∈ T_un.W₁} ≃ {w // w ∈ T_un_D.U₂} := Equiv.subtypeEquivRight (fun _ ↦ by rw [hU2_D_eq])
  let eU1 : {u // u ∈ T_un.U₁} ≃ {u // u ∈ T_un_D.W₂} := Equiv.subtypeEquivRight (fun _ ↦ by rw [hW2_D_eq])
  let M₁ : {u : U // u ∈ T_un.U₁} ≃ {w : W // w ∈ T_un.W₁} := (eU1.trans M₁D_raw.symm).trans eW1.symm
  have hM₁_adj : ∀ u : {u : U // u ∈ T_un.U₁}, G.adj u.val (M₁ u).val := fun u ↦ by
    have h := hM₁D_raw_adj (M₁D_raw.symm (eU1 u))
    rw [M₁D_raw.apply_symm_apply] at h
    exact h
  let f₁ : U → W := fun u ↦ if hu : u ∈ T_un.U₁ then (M₁ ⟨u, hu⟩).val else T_un.w₁
  have hf₁ : ∀ u (hu : u ∈ T_un.U₁), f₁ u = (M₁ ⟨u, hu⟩).val := fun u hu ↦ dite_eq_left hu
  have hinv_D : ∀ w ∈ T_un_D.U₂, f₁ (f₁D_raw w) = w := fun w hw ↦ by
    rw [hf₁D_raw w hw]
    have hm : (M₁D_raw ⟨w, hw⟩).val ∈ T_un.U₁ := hW2_D_eq ▸ (M₁D_raw ⟨w, hw⟩).property
    rw [hf₁ _ hm]
    have : eU1 ⟨(M₁D_raw ⟨w, hw⟩).val, hm⟩ = M₁D_raw ⟨w, hw⟩ := rfl
    simp [M₁, this, eW1]
  have hM1_u0 : (M₁ ⟨u₀, hu0⟩).val = (M₁D_raw.symm ⟨u₀, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩).val := rfl
  -- Reverse LP1_D, LP2_D, LE1_D to G!
  let LP1 : List U := (LP1_D.map f₁D_raw).reverse
  let LP2 : List U := (LP2_D.map f₁D_raw).reverse
  let LE1 : List U := (LE1_D.map f₁D_raw).reverse
  have hLP1_ch : AltChain G f₁ T_un.u₁ (M₁ ⟨u₀, hu0⟩).val LP1 := by
    have h : AltChain G f₁ T_un_D.w₁ (M₁D_raw.symm ⟨u₀, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩).val LP1 :=
      altChain_reverse_to_dual (fun w hw ↦ (hLP1D_sub w hw).1) hinv_D hLP1D_ch
    rwa [hw1_D_eq, ← hM1_u0] at h
  have hLP2_ch : AltChain G f₁ T_un.u₂ (M₁ ⟨u₀, hu0⟩).val LP2 := by
    have h : AltChain G f₁ T_un_D.w₂ (M₁D_raw.symm ⟨u₀, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩).val LP2 :=
      altChain_reverse_to_dual (fun w hw ↦ (hLP2D_sub w hw).1) hinv_D hLP2D_ch
    rwa [hw2_D_eq, ← hM1_u0] at h
  have hLE1_ch : AltChain G f₁ u₀ T_un.w₁ LE1 := by
    have h : AltChain G f₁ u₀ T_un_D.u₁ LE1 :=
      altChain_reverse_to_dual (fun w hw ↦ (hLE1D_sub w hw).1) hinv_D hLE1D_ch
    rwa [hu1_D_eq] at h
  have hmap_sub1 : ∀ {L : List W}, (∀ w ∈ L, w ∈ T_un_D.U₂ ∧ w ≠ (M₁D_raw.symm ⟨u₀, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩).val) →
      ∀ v ∈ (L.map f₁D_raw).reverse, v ∈ T_un.U₁ ∧ v ≠ u₀ := by
    intro L hL v hv
    rw [List.mem_reverse, List.mem_map] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    rw [hf₁D_raw w (hL w hw).1]
    refine ⟨hW2_D_eq ▸ (M₁D_raw ⟨w, (hL w hw).1⟩).property, fun heq ↦ (hL w hw).2 ?_⟩
    have : M₁D_raw ⟨w, (hL w hw).1⟩ = ⟨u₀, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩ := Subtype.ext heq
    exact congrArg Subtype.val (M₁D_raw.symm_apply_eq.mpr this.symm).symm
  have hLP1_sub : ∀ v ∈ LP1, v ∈ T_un.U₁ ∧ v ≠ u₀ := hmap_sub1 hLP1D_sub
  have hLP2_sub : ∀ v ∈ LP2, v ∈ T_un.U₁ ∧ v ≠ u₀ := hmap_sub1 hLP2D_sub
  have hLE1_sub : ∀ v ∈ LE1, v ∈ T_un.U₁ ∧ v ≠ u₀ := hmap_sub1 hLE1D_sub
  have hd_P12 : ∀ v ∈ LP1, v ∉ LP2 := by
    intro v h1 h2
    rw [List.mem_reverse, List.mem_map] at h1 h2
    obtain ⟨a, ha, rfl⟩ := h1; obtain ⟨b, hb, heq⟩ := h2
    have hab : b = a := by
      have := congrArg f₁ heq
      rwa [hinv_D b (hLP2D_sub b hb).1, hinv_D a (hLP1D_sub a ha).1] at this
    exact hd1D a ha (hab ▸ hb)
  -- Helper to close via not_pfaffian_addEdge_crossSide_of_ne on T₀ (either T_un or trisectorSwapU T_un)
  have hclose_ne : ∀ (T₀ : Trisector (deleteEdge G u₀ w₀)),
      T₀.U₁ = T_un.U₁ → T₀.W₁ = T_un.W₁ → T₀.U₂ = T_un.U₂ → T₀.W₂ = T_un.W₂ →
      T₀.w₁ = T_un.w₁ → T₀.w₂ = T_un.w₂ →
      T₀.piece3.IsBrace → HasBipartitePfaffianSigning T₀.piece3 → 4 ≤ Fintype.card T₀.cut3.Piece1U →
      ∀ (z₁ : U) (hz1_mem : z₁ ∈ T_un.U₁) (hz1_ne : z₁ ≠ u₀) (LP1_pre LP1_suf LP2' LE1' : List U),
      LP1_pre.Nodup → (∃ hne : 0 < LP1_pre.length,
        G.adj T₀.u₁ (f₁ (LP1_pre[0]'hne)) ∧
        (∀ (i : ℕ) (hi : i + 1 < LP1_pre.length), G.adj (LP1_pre[i]'(by omega)) (f₁ (LP1_pre[i + 1]'hi))) ∧
        LP1_pre[LP1_pre.length - 1]'(by omega) = z₁) →
      (∀ v ∈ LP1_suf, v ∈ T_un.U₁ ∧ v ≠ u₀ ∧ v ≠ z₁) →
      (∀ v ∈ LP2', v ∈ T_un.U₁ ∧ v ≠ u₀ ∧ v ≠ z₁) →
      (∀ v ∈ LE1', v ∈ T_un.U₁ ∧ v ≠ u₀ ∧ v ≠ z₁) →
      (∀ v ∈ LP1_pre, v ∈ T_un.U₁ ∧ v ≠ u₀) →
      AltChain G f₁ z₁ (M₁ ⟨u₀, hu0⟩).val LP1_suf →
      AltChain G f₁ T₀.u₂ (M₁ ⟨u₀, hu0⟩).val LP2' →
      AltChain G f₁ z₁ T_un.w₁ LE1' →
      (∀ v ∈ LP1_pre, v ∉ LP1_suf) → (∀ v ∈ LP1_pre, v ∉ LP2') → (∀ v ∈ LP1_pre, v ∉ LE1') →
      (∀ v ∈ LP1_suf, v ∉ LP2') → (∀ v ∈ LP1_suf, v ∉ LE1') → (∀ v ∈ LP2', v ∉ LE1') → False := by
    intro T₀ hU1 hW1 hU2 hW2 hw1e hw2e hbr3₀ hpf3₀ h4_3₀ z₁ hz1m hz1ne LP1_pre LP1_suf LP2' LE1'
      hnd ⟨hne, hhead, hmid, hlast⟩ hsuf_s hP2_s hE1_s hpre_s hsuf hP2 hE1 d1 d2 d3 d4 d5 d6
    obtain ⟨M₃, hM₃_adj, f₃, hf₃, p₂, q₁, hp2m, hq1m, hpq, LQ2_pre, LQ2_suf, LQ1_pre, LQ1_suf, LR,
      hQ2pre_nd, ⟨hQ2pre_ne, hQ2pre_head, hQ2pre_mid, hQ2pre_last⟩,
      hQ2pre_sub, hQ2suf_sub, hQ1pre_sub,
      hQ1suf_nd, ⟨hQ1suf_ne, hQ1suf_head, hQ1suf_mid, hQ1suf_last⟩, hQ1suf_sub, hR_sub,
      hQ2suf, hQ1pre, hR,
      hd3_2p2s, hd3_2p1p, hd3_2p1s, hd3_2pR, hd3_2s1p, hd3_2s1s, hd3_2sR, hd3_1p1s, hd3_1pR, hd3_1sR⟩ :=
      extract_side3_chains_ne T₀ hbr3₀ hpf3₀ h4_3₀
    let eU1₀ : {u // u ∈ T₀.U₁} ≃ {u // u ∈ T_un.U₁} := Equiv.subtypeEquivRight (fun _ ↦ by rw [hU1])
    let eW1₀ : {w // w ∈ T₀.W₁} ≃ {w // w ∈ T_un.W₁} := Equiv.subtypeEquivRight (fun _ ↦ by rw [hW1])
    let eU2₀ : {u // u ∈ T₀.U₂} ≃ {u // u ∈ T_un.U₂} := Equiv.subtypeEquivRight (fun _ ↦ by rw [hU2])
    let eW2₀ : {w // w ∈ T₀.W₂} ≃ {w // w ∈ T_un.W₂} := Equiv.subtypeEquivRight (fun _ ↦ by rw [hW2])
    let M₁₀ := eU1₀.trans (M₁.trans eW1₀.symm)
    let M₂₀ := eU2₀.trans (M₂.trans eW2₀.symm)
    exact not_pfaffian_addEdge_crossSide_of_ne hadj hpf T₀ (hU1 ▸ hu0) (hW2 ▸ hw0)
      M₁₀ (fun u ↦ hM₁_adj (eU1₀ u)) M₂₀ (fun u ↦ hM₂_adj (eU2₀ u)) M₃ hM₃_adj
      f₁ (fun u hu ↦ hf₁ u (hU1 ▸ hu)) f₂ (fun u hu ↦ hf₂ u (hU2 ▸ hu)) f₃ hf₃
      z₁ (hU1 ▸ hz1m) hz1ne LP1_pre LP1_suf LP2' LE1' hnd hne
      (fun v hv ↦ by simpa [hU1] using hpre_s v hv) hhead hmid hlast
      (fun v hv ↦ by simpa [hU1] using hsuf_s v hv)
      (fun v hv ↦ by simpa [hU1] using hP2_s v hv)
      (fun v hv ↦ by simpa [hU1] using hE1_s v hv)
      hsuf hP2 (hw1e ▸ hE1) d1 d2 d3 d4 d5 d6
      LS1 LS2
      (fun v hv ↦ by
        have hv2 : (M₂₀.symm ⟨w₀, hW2 ▸ hw0⟩).val = (M₂.symm ⟨w₀, hw0⟩).val := rfl
        rw [hv2, hU2]; exact hLS1_sub v hv)
      (fun v hv ↦ by
        have hv2 : (M₂₀.symm ⟨w₀, hW2 ▸ hw0⟩).val = (M₂.symm ⟨w₀, hw0⟩).val := rfl
        rw [hv2, hU2]; exact hLS2_sub v hv)
      (by
        have hv2 : (M₂₀.symm ⟨w₀, hW2 ▸ hw0⟩).val = (M₂.symm ⟨w₀, hw0⟩).val := rfl
        rw [hv2, hw1e]; exact hLS1_ch)
      (by
        have hv2 : (M₂₀.symm ⟨w₀, hW2 ▸ hw0⟩).val = (M₂.symm ⟨w₀, hw0⟩).val := rfl
        rw [hv2, hw2e]; exact hLS2_ch) hd2
      p₂ q₁ hp2m hq1m hpq LQ2_pre LQ2_suf LQ1_pre LQ1_suf LR
      hQ2pre_nd hQ2pre_ne hQ2pre_sub hQ2pre_head hQ2pre_mid hQ2pre_last
      hQ2suf_sub hQ1pre_sub hQ1suf_nd hQ1suf_ne hQ1suf_sub hQ1suf_head hQ1suf_mid hQ1suf_last
      hR_sub hQ2suf hQ1pre hR
      hd3_2p2s hd3_2p1p hd3_2p1s hd3_2pR hd3_2s1p hd3_2s1s hd3_2sR hd3_1p1s hd3_1pR hd3_1sR
  -- Case 1: LE1 hits LP1 ∪ LP2 (take the LAST hit in LE1 = FIRST hit in LE1_D!)
  by_cases hhit1 : ∃ v ∈ LE1, v ∈ LP1 ∨ v ∈ LP2
  · have hex_rev : ∃ k : ℕ, ∃ hk : k < LE1.length,
        LE1[LE1.length - 1 - k]'(by omega) ∈ LP1 ∨ LE1[LE1.length - 1 - k]'(by omega) ∈ LP2 := by
      obtain ⟨v, hvE, hvP⟩ := hhit1
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hvE
      refine ⟨LE1.length - 1 - j, by omega, ?_⟩
      simpa [show LE1.length - 1 - (LE1.length - 1 - j) = j by omega] using hvP
    let r := Nat.find hex_rev
    obtain ⟨hr_lt, hr_mem⟩ := Nat.find_spec hex_rev
    have hr_min : ∀ j (hj : j < r), LE1[LE1.length - 1 - j]'(by omega) ∉ LP1 ∧ LE1[LE1.length - 1 - j]'(by omega) ∉ LP2 := fun j hj ↦ by
      have h := Nat.find_min hex_rev hj; push Not at h; exact h (by omega)
    let k := LE1.length - 1 - r
    have hk_lt : k < LE1.length := by omega
    set z₁ := LE1[k]'hk_lt
    have hz1_mem_LE1 : z₁ ∈ LE1 := List.getElem_mem hk_lt
    have hz1_sub := hLE1_sub z₁ hz1_mem_LE1
    obtain ⟨_, _, hE1_suf_ch, _, hE1_suf_in, _⟩ := altChain_split_at hLE1_ch hz1_mem_LE1
    have hidx_k : LE1.idxOf z₁ = k := by
      have h := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hz1_mem_LE1)
      exact (List.Nodup.getElem_inj_iff hLE1_ch.nodup).mp h
    let LE1' := LE1.drop (LE1.idxOf z₁ + 1)
    have hLE1'_avoid : ∀ v ∈ LE1', v ∉ LP1 ∧ v ∉ LP2 := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      simp only [LE1', List.getElem_drop, hidx_k]
      have hlt_r : LE1.length - 1 - (k + 1 + j) < r := by
        have : j < LE1.length - (k + 1) := by simpa [LE1', hidx_k] using hj
        omega
      have h := hr_min (LE1.length - 1 - (k + 1 + j)) hlt_r
      simpa [show LE1.length - 1 - (LE1.length - 1 - (k + 1 + j)) = k + 1 + j by
        have : j < LE1.length - (k + 1) := by simpa [LE1', hidx_k] using hj
        omega] using h
    rcases hr_mem with hzP1 | hzP2
    · obtain ⟨hpre_nd, ⟨hpre_ne, hpre_head, hpre_mid, hpre_last⟩, hsuf_ch, hpre_in, hsuf_in, hd_ps⟩ :=
        altChain_split_at hLP1_ch hzP1
      exact hclose_ne T_un rfl rfl rfl rfl rfl rfl hbr3 hpf3 h4_3
        z₁ hz1_sub.1 hz1_sub.2 (LP1.take (LP1.idxOf z₁ + 1)) (LP1.drop (LP1.idxOf z₁ + 1)) LP2 LE1'
        hpre_nd ⟨hpre_ne, hpre_head, hpre_mid, hpre_last⟩
        (fun v hv ↦ ⟨(hLP1_sub v (hsuf_in v hv).1).1, (hLP1_sub v (hsuf_in v hv).1).2, (hsuf_in v hv).2⟩)
        (fun v hv ↦ ⟨(hLP2_sub v hv).1, (hLP2_sub v hv).2, fun h ↦ hd_P12 z₁ hzP1 (h ▸ hv)⟩)
        (fun v hv ↦ ⟨(hLE1_sub v (hE1_suf_in v hv).1).1, (hLE1_sub v (hE1_suf_in v hv).1).2, (hE1_suf_in v hv).2⟩)
        (fun v hv ↦ hLP1_sub v (hpre_in v hv))
        hsuf_ch hLP2_ch hE1_suf_ch
        hd_ps (fun v hv ↦ hd_P12 v (hpre_in v hv)) (fun v hv hE ↦ (hLE1'_avoid v hE).1 (hpre_in v hv))
        (fun v hv ↦ hd_P12 v (hsuf_in v hv).1) (fun v hv hE ↦ (hLE1'_avoid v hE).1 (hsuf_in v hv).1)
        (fun v hv hE ↦ (hLE1'_avoid v hE).2 hv)
    · let T_swU := trisectorSwapU T_un
      have hiso3' : BipGraph.Iso T_swU.piece3 T_un.piece3 := trisectorSwapU_piece3_iso T_un
      have hbr3' : T_swU.piece3.IsBrace := isBrace_of_iso (bipIso_symm hiso3') hbr3
      have hpf3' : HasBipartitePfaffianSigning T_swU.piece3 :=
        hasBipartitePfaffianSigning_of_matchingMinor (HasMatchingMinor.iso hiso3') hpf3
      have h4_3' : 4 ≤ Fintype.card T_swU.cut3.Piece1U := by rw [Fintype.card_congr hiso3'.eU]; exact h4_3
      obtain ⟨hpre_nd, ⟨hpre_ne, hpre_head, hpre_mid, hpre_last⟩, hsuf_ch, hpre_in, hsuf_in, hd_ps⟩ :=
        altChain_split_at hLP2_ch hzP2
      exact hclose_ne T_swU rfl rfl rfl rfl rfl rfl hbr3' hpf3' h4_3'
        z₁ hz1_sub.1 hz1_sub.2 (LP2.take (LP2.idxOf z₁ + 1)) (LP2.drop (LP2.idxOf z₁ + 1)) LP1 LE1'
        hpre_nd ⟨hpre_ne, hpre_head, hpre_mid, hpre_last⟩
        (fun v hv ↦ ⟨(hLP2_sub v (hsuf_in v hv).1).1, (hLP2_sub v (hsuf_in v hv).1).2, (hsuf_in v hv).2⟩)
        (fun v hv ↦ ⟨(hLP1_sub v hv).1, (hLP1_sub v hv).2, fun h ↦ hd_P12 v hv (h ▸ hzP2)⟩)
        (fun v hv ↦ ⟨(hLE1_sub v (hE1_suf_in v hv).1).1, (hLE1_sub v (hE1_suf_in v hv).1).2, (hE1_suf_in v hv).2⟩)
        (fun v hv ↦ hLP2_sub v (hpre_in v hv))
        hsuf_ch hLP1_ch hE1_suf_ch
        hd_ps (fun v hv h1 ↦ hd_P12 v h1 (hpre_in v hv)) (fun v hv hE ↦ (hLE1'_avoid v hE).2 (hpre_in v hv))
        (fun v hv h1 ↦ hd_P12 v h1 (hsuf_in v hv).1) (fun v hv hE ↦ (hLE1'_avoid v hE).2 (hsuf_in v hv).1)
        (fun v hv hE ↦ (hLE1'_avoid v hE).1 hv)
  -- Case 2: LE1 avoids LP1 ∪ LP2, so LP1, LP2, LE1 are pairwise disjoint!
  · push Not at hhit1
    by_cases hhit : ∃ v ∈ LQ, v ∈ LS1 ∨ v ∈ LS2
    · have hex_idx : ∃ k : ℕ, ∃ hk : k < LQ.length, LQ[k]'hk ∈ LS1 ∨ LQ[k]'hk ∈ LS2 := by
        obtain ⟨v, hvQ, hvS⟩ := hhit
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hvQ
        exact ⟨k, hk, hvS⟩
      let k := Nat.find hex_idx
      obtain ⟨hk_lt, hk_mem⟩ := Nat.find_spec hex_idx
      have hk_min : ∀ j (hj : j < k), LQ[j]'(by omega) ∉ LS1 ∧ LQ[j]'(by omega) ∉ LS2 := fun j hj ↦ by
        have h := Nat.find_min hex_idx hj; push Not at h; exact h (by omega)
      set z := LQ[k]'hk_lt
      have hz_sub := hLQ_sub z (List.getElem_mem hk_lt)
      let TD : Trisector (deleteEdge G.dual w₀ u₀) := trisectorDualSwap12Del T_un
      have hiso3D : BipGraph.Iso TD.piece3 T_un.piece3.dual :=
        ⟨Equiv.refl _, Equiv.refl _, fun w u ↦ by
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact Or.inl ⟨h1, fun ⟨a, b⟩ ↦ h2 ⟨b, a⟩⟩
            · exact Or.inr ⟨h2, h1⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact Or.inl ⟨h1, fun ⟨a, b⟩ ↦ h2 ⟨b, a⟩⟩
            · exact Or.inr ⟨h2, h1⟩⟩
      have hbr3D : TD.piece3.IsBrace := isBrace_of_iso (bipIso_symm hiso3D) (isBrace_dual hbr3)
      have hpf3D : HasBipartitePfaffianSigning TD.piece3 :=
        hasBipartitePfaffianSigning_of_matchingMinor (HasMatchingMinor.iso hiso3D) (hasBipartitePfaffianSigning_dual.mp hpf3)
      have h4_3D : 4 ≤ Fintype.card TD.cut3.Piece1U := by
        rw [Fintype.card_congr hiso3D.eU, ← hbr3.1]; exact h4_3
      let M₁D : {w : W // w ∈ TD.U₁} ≃ {u : U // u ∈ TD.W₁} := M₂.symm
      let M₂D : {w : W // w ∈ TD.U₂} ≃ {u : U // u ∈ TD.W₂} := M₁.symm
      have hM₁D_adj : ∀ w, G.dual.adj w.val (M₁D w).val := fun w ↦ by
        have h := hM₂_adj (M₂.symm w); rwa [Equiv.apply_symm_apply M₂ w] at h
      have hM₂D_adj : ∀ w, G.dual.adj w.val (M₂D w).val := fun w ↦ by
        have h := hM₁_adj (M₁.symm w); rwa [Equiv.apply_symm_apply M₁ w] at h
      let f₁D : W → U := fun w ↦ if hw : w ∈ TD.U₁ then (M₁D ⟨w, hw⟩).val else T_un.u₁
      have hf₁D : ∀ w (hw : w ∈ TD.U₁), f₁D w = (M₁D ⟨w, hw⟩).val := fun w hw ↦ dite_eq_left hw
      let f₂D : W → U := fun w ↦ if hw : w ∈ TD.U₂ then (M₂D ⟨w, hw⟩).val else T_un.u₁
      have hf₂D : ∀ w (hw : w ∈ TD.U₂), f₂D w = (M₂D ⟨w, hw⟩).val := fun w hw ↦ dite_eq_left hw
      have hinv2 : ∀ x ∈ T_un.U₂, f₁D (f₂ x) = x := fun x hx ↦ by
        rw [hf₂ x hx, hf₁D _ (M₂ ⟨x, hx⟩).2]
        exact congrArg Subtype.val (M₂.symm_apply_apply ⟨x, hx⟩)
      have hinv1 : ∀ x ∈ T_un.U₁, f₂D (f₁ x) = x := fun x hx ↦ by
        rw [hf₁ x hx, hf₂D _ (M₁ ⟨x, hx⟩).2]
        exact congrArg Subtype.val (M₁.symm_apply_apply ⟨x, hx⟩)
      let LS1_D := (LS1.map f₂).reverse
      let LS2_D := (LS2.map f₂).reverse
      let LP1_D' := (LP1.map f₁).reverse
      let LP2_D' := (LP2.map f₁).reverse
      let LE_D := ((LQ.take k).map f₂).reverse
      have hLS1_D_ch : AltChain G.dual f₁D TD.u₁ (M₁D ⟨w₀, hw0⟩).val LS1_D :=
        altChain_reverse_to_dual (fun x hx ↦ (hLS1_sub x hx).1) hinv2 hLS1_ch
      have hLS2_D_ch : AltChain G.dual f₁D TD.u₂ (M₁D ⟨w₀, hw0⟩).val LS2_D :=
        altChain_reverse_to_dual (fun x hx ↦ (hLS2_sub x hx).1) hinv2 hLS2_ch
      have hLP1_D_ch : AltChain G.dual f₂D (M₂D.symm ⟨u₀, hu0⟩).val TD.w₁ LP1_D' :=
        altChain_reverse_to_dual (fun x hx ↦ (hLP1_sub x hx).1) hinv1 hLP1_ch
      have hLP2_D_ch : AltChain G.dual f₂D (M₂D.symm ⟨u₀, hu0⟩).val TD.w₂ LP2_D' :=
        altChain_reverse_to_dual (fun x hx ↦ (hLP2_sub x hx).1) hinv1 hLP2_ch
      let zD : W := f₂ z
      have hzD_mem : zD ∈ TD.U₁ := by dsimp only [zD]; rw [hf₂ z hz_sub.1]; exact (M₂ ⟨z, hz_sub.1⟩).2
      have hzD_ne : zD ≠ w₀ := fun h ↦ hz_sub.2 (by
        dsimp only [zD] at h; rw [hf₂ z hz_sub.1] at h
        have : M₂ ⟨z, hz_sub.1⟩ = ⟨w₀, hw0⟩ := Subtype.ext h
        exact congrArg Subtype.val (M₂.symm_apply_eq.mpr this.symm).symm)
      have hLQ_take_ch : AltChain G f₂ T_un.u₁ zD (LQ.take k) := by
        refine ⟨hLQ_ch.nodup.sublist (List.take_sublist _ _), ?_, ?_, ?_, ?_⟩
        · intro h0
          have hk0 : k = 0 := by
            rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk_lt)] at h0; exact h0
          have hz0 : LQ[0]'(by omega) = z := by simp [z, hk0]
          dsimp only [zD]; rw [← hz0]; exact hLQ_ch.head_adj (by omega)
        · intro hpos; simp only [List.getElem_take]; exact hLQ_ch.head_adj (by omega)
        · intro i hi; simp only [List.getElem_take]; exact hLQ_ch.mid_adj i (by simp at hi; omega)
        · intro hpos
          have hlen_t : (LQ.take k).length = k := by
            rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk_lt)]
          have hk_pos : 0 < k := by rw [← hlen_t]; exact hpos
          have hstep : G.adj (LQ[k - 1]'(by omega)) zD := by
            simpa [zD, z, show k - 1 + 1 = k by omega] using hLQ_ch.mid_adj (k - 1) (by omega)
          have hmin : min k LQ.length = k := Nat.min_eq_left (Nat.le_of_lt hk_lt)
          simp only [List.getElem_take, List.length_take, hmin]
          exact hstep
      have hLE_D_ch : AltChain G.dual f₁D zD TD.w₁ LE_D :=
        altChain_reverse_to_dual (fun x hx ↦ (hLQ_sub x (List.mem_of_mem_take hx)).1) hinv2 hLQ_take_ch
      have hmap_sub2 : ∀ {L : List U}, (∀ x ∈ L, x ∈ T_un.U₂ ∧ x ≠ (M₂.symm ⟨w₀, hw0⟩).val) →
          ∀ w ∈ (L.map f₂).reverse, w ∈ TD.U₁ ∧ w ≠ w₀ := by
        intro L hL w hw
        rw [List.mem_reverse, List.mem_map] at hw
        obtain ⟨x, hx, rfl⟩ := hw
        rw [hf₂ x (hL x hx).1]
        refine ⟨(M₂ ⟨x, (hL x hx).1⟩).2, fun h ↦ (hL x hx).2 ?_⟩
        have : M₂ ⟨x, (hL x hx).1⟩ = ⟨w₀, hw0⟩ := Subtype.ext h
        exact congrArg Subtype.val (M₂.symm_apply_eq.mpr this.symm).symm
      have hLS1_D_sub : ∀ w ∈ LS1_D, w ∈ TD.U₁ ∧ w ≠ w₀ := hmap_sub2 hLS1_sub
      have hLS2_D_sub : ∀ w ∈ LS2_D, w ∈ TD.U₁ ∧ w ≠ w₀ := hmap_sub2 hLS2_sub
      have hLE_D_sub : ∀ w ∈ LE_D, w ∈ TD.U₁ ∧ w ≠ w₀ ∧ w ≠ zD := by
        intro w hw
        have h12 := hmap_sub2 (fun x hx ↦ hLQ_sub x (List.mem_of_mem_take hx)) w hw
        refine ⟨h12.1, h12.2, fun heq ↦ ?_⟩
        rw [List.mem_reverse, List.mem_map] at hw
        obtain ⟨x, hx, rfl⟩ := hw
        have hxz : x = z := by
          have := congrArg f₁D heq
          rwa [hinv2 x (hLQ_sub x (List.mem_of_mem_take hx)).1, hinv2 z hz_sub.1] at this
        obtain ⟨j, hj, hxj⟩ := List.getElem_of_mem hx
        simp only [List.getElem_take] at hxj
        have hjlt : j < k := by simp at hj; omega
        have := (List.Nodup.getElem_inj_iff hLQ_ch.nodup).mp (hxj.trans hxz)
        omega
      have hmap_sub1' : ∀ {L : List U}, (∀ x ∈ L, x ∈ T_un.U₁ ∧ x ≠ u₀) →
          ∀ w ∈ (L.map f₁).reverse, w ∈ TD.U₂ ∧ w ≠ (M₂D.symm ⟨u₀, hu0⟩).val := by
        intro L hL w hw
        rw [List.mem_reverse, List.mem_map] at hw
        obtain ⟨x, hx, rfl⟩ := hw
        rw [hf₁ x (hL x hx).1]
        refine ⟨(M₁ ⟨x, (hL x hx).1⟩).2, fun h ↦ (hL x hx).2 ?_⟩
        have : M₁ ⟨x, (hL x hx).1⟩ = M₁ ⟨u₀, hu0⟩ := Subtype.ext h
        exact congrArg Subtype.val (M₁.injective this)
      have hLP1_D_sub : ∀ w ∈ LP1_D', w ∈ TD.U₂ ∧ w ≠ (M₂D.symm ⟨u₀, hu0⟩).val := hmap_sub1' hLP1_sub
      have hLP2_D_sub : ∀ w ∈ LP2_D', w ∈ TD.U₂ ∧ w ≠ (M₂D.symm ⟨u₀, hu0⟩).val := hmap_sub1' hLP2_sub
      have hdisj_f2 : ∀ {A B : List U}, (∀ x ∈ A, x ∈ T_un.U₂) → (∀ x ∈ B, x ∈ T_un.U₂) →
          (∀ x ∈ A, x ∉ B) → ∀ w ∈ (A.map f₂).reverse, w ∉ (B.map f₂).reverse := by
        intro A B hA hB hAB w h1 h2
        rw [List.mem_reverse, List.mem_map] at h1 h2
        obtain ⟨a, ha, rfl⟩ := h1; obtain ⟨b, hb, heq⟩ := h2
        have hab : b = a := by have := congrArg f₁D heq; rwa [hinv2 b (hB b hb), hinv2 a (hA a ha)] at this
        exact hAB a ha (hab ▸ hb)
      have hd_S12_D : ∀ w ∈ LS1_D, w ∉ LS2_D :=
        hdisj_f2 (fun x hx ↦ (hLS1_sub x hx).1) (fun x hx ↦ (hLS2_sub x hx).1) hd2
      have hd_S1E_D : ∀ w ∈ LS1_D, w ∉ LE_D :=
        hdisj_f2 (fun x hx ↦ (hLS1_sub x hx).1) (fun x hx ↦ (hLQ_sub x (List.mem_of_mem_take hx)).1)
          (fun x hx1 hxE ↦ by
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxE
            have hjlt : j < k := by simp at hj; omega
            simp only [List.getElem_take] at hx1
            exact (hk_min j hjlt).1 hx1)
      have hd_S2E_D : ∀ w ∈ LS2_D, w ∉ LE_D :=
        hdisj_f2 (fun x hx ↦ (hLS2_sub x hx).1) (fun x hx ↦ (hLQ_sub x (List.mem_of_mem_take hx)).1)
          (fun x hx2 hxE ↦ by
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxE
            have hjlt : j < k := by simp at hj; omega
            simp only [List.getElem_take] at hx2
            exact (hk_min j hjlt).2 hx2)
      have hd_P12_D : ∀ w ∈ LP1_D', w ∉ LP2_D' := fun w h1 h2 ↦ by
        rw [List.mem_reverse, List.mem_map] at h1 h2
        obtain ⟨a, ha, rfl⟩ := h1; obtain ⟨b, hb, heq⟩ := h2
        have hab : b = a := by have := congrArg f₂D heq; rwa [hinv1 b (hLP2_sub b hb).1, hinv1 a (hLP1_sub a ha).1] at this
        exact hd_P12 a ha (hab ▸ hb)
      rcases hk_mem with hzS1 | hzS2
      · have hzD_S1 : zD ∈ LS1_D := List.mem_reverse.mpr (List.mem_map.mpr ⟨z, hzS1, rfl⟩)
        obtain ⟨hpre_nd, ⟨hpre_ne, hpre_head, hpre_mid, hpre_last⟩, hsuf_ch, hpre_in, hsuf_in, hd_ps⟩ :=
          altChain_split_at hLS1_D_ch hzD_S1
        obtain ⟨M₃D, hM₃D_adj, f₃D, hf₃D, p₂, q₁, hp2m, hq1m, hpq, LQ2_pre, LQ2_suf, LQ1_pre, LQ1_suf, LR,
          hQ2pre_nd, ⟨hQ2pre_ne, hQ2pre_head, hQ2pre_mid, hQ2pre_last⟩,
          hQ2pre_sub, hQ2suf_sub, hQ1pre_sub,
          hQ1suf_nd, ⟨hQ1suf_ne, hQ1suf_head, hQ1suf_mid, hQ1suf_last⟩, hQ1suf_sub, hR_sub,
          hQ2suf, hQ1pre, hR,
          hd3_2p2s, hd3_2p1p, hd3_2p1s, hd3_2pR, hd3_2s1p, hd3_2s1s, hd3_2sR, hd3_1p1s, hd3_1pR, hd3_1sR⟩ :=
          extract_side3_chains_ne TD hbr3D hpf3D h4_3D
        exact not_pfaffian_addEdge_crossSide_of_ne (show G.dual.adj w₀ u₀ from hadj) hpfD TD hw0 hu0
          M₁D hM₁D_adj M₂D hM₂D_adj M₃D hM₃D_adj f₁D hf₁D f₂D hf₂D f₃D hf₃D
          zD hzD_mem hzD_ne (LS1_D.take (LS1_D.idxOf zD + 1)) (LS1_D.drop (LS1_D.idxOf zD + 1)) LS2_D LE_D
          hpre_nd hpre_ne (fun v hv ↦ hLS1_D_sub v (hpre_in v hv)) hpre_head hpre_mid hpre_last
          (fun v hv ↦ ⟨(hLS1_D_sub v (hsuf_in v hv).1).1, (hLS1_D_sub v (hsuf_in v hv).1).2, (hsuf_in v hv).2⟩)
          (fun v hv ↦ ⟨(hLS2_D_sub v hv).1, (hLS2_D_sub v hv).2, fun h ↦ hd_S12_D zD hzD_S1 (h ▸ hv)⟩)
          hLE_D_sub hsuf_ch hLS2_D_ch hLE_D_ch
          hd_ps (fun v hv ↦ hd_S12_D v (hpre_in v hv)) (fun v hv ↦ hd_S1E_D v (hpre_in v hv))
          (fun v hv ↦ hd_S12_D v (hsuf_in v hv).1) (fun v hv ↦ hd_S1E_D v (hsuf_in v hv).1) hd_S2E_D
          LP1_D' LP2_D' hLP1_D_sub hLP2_D_sub hLP1_D_ch hLP2_D_ch hd_P12_D
          p₂ q₁ hp2m hq1m hpq LQ2_pre LQ2_suf LQ1_pre LQ1_suf LR
          hQ2pre_nd hQ2pre_ne hQ2pre_sub hQ2pre_head hQ2pre_mid hQ2pre_last
          hQ2suf_sub hQ1pre_sub hQ1suf_nd hQ1suf_ne hQ1suf_sub hQ1suf_head hQ1suf_mid hQ1suf_last
          hR_sub hQ2suf hQ1pre hR
          hd3_2p2s hd3_2p1p hd3_2p1s hd3_2pR hd3_2s1p hd3_2s1s hd3_2sR hd3_1p1s hd3_1pR hd3_1sR
      · let TD' := trisectorSwapU TD
        have hiso3D' : BipGraph.Iso TD'.piece3 TD.piece3 := trisectorSwapU_piece3_iso TD
        have hbr3D' : TD'.piece3.IsBrace := isBrace_of_iso (bipIso_symm hiso3D') hbr3D
        have hpf3D' : HasBipartitePfaffianSigning TD'.piece3 :=
          hasBipartitePfaffianSigning_of_matchingMinor (HasMatchingMinor.iso hiso3D') hpf3D
        have h4_3D' : 4 ≤ Fintype.card TD'.cut3.Piece1U := by rw [Fintype.card_congr hiso3D'.eU]; exact h4_3D
        have hzD_S2 : zD ∈ LS2_D := List.mem_reverse.mpr (List.mem_map.mpr ⟨z, hzS2, rfl⟩)
        obtain ⟨hpre_nd, ⟨hpre_ne, hpre_head, hpre_mid, hpre_last⟩, hsuf_ch, hpre_in, hsuf_in, hd_ps⟩ :=
          altChain_split_at hLS2_D_ch hzD_S2
        obtain ⟨M₃D, hM₃D_adj, f₃D, hf₃D, p₂, q₁, hp2m, hq1m, hpq, LQ2_pre, LQ2_suf, LQ1_pre, LQ1_suf, LR,
          hQ2pre_nd, ⟨hQ2pre_ne, hQ2pre_head, hQ2pre_mid, hQ2pre_last⟩,
          hQ2pre_sub, hQ2suf_sub, hQ1pre_sub,
          hQ1suf_nd, ⟨hQ1suf_ne, hQ1suf_head, hQ1suf_mid, hQ1suf_last⟩, hQ1suf_sub, hR_sub,
          hQ2suf, hQ1pre, hR,
          hd3_2p2s, hd3_2p1p, hd3_2p1s, hd3_2pR, hd3_2s1p, hd3_2s1s, hd3_2sR, hd3_1p1s, hd3_1pR, hd3_1sR⟩ :=
          extract_side3_chains_ne TD' hbr3D' hpf3D' h4_3D'
        exact not_pfaffian_addEdge_crossSide_of_ne (show G.dual.adj w₀ u₀ from hadj) hpfD TD' hw0 hu0
          M₁D hM₁D_adj M₂D hM₂D_adj M₃D hM₃D_adj f₁D hf₁D f₂D hf₂D f₃D hf₃D
          zD hzD_mem hzD_ne (LS2_D.take (LS2_D.idxOf zD + 1)) (LS2_D.drop (LS2_D.idxOf zD + 1)) LS1_D LE_D
          hpre_nd hpre_ne (fun v hv ↦ hLS2_D_sub v (hpre_in v hv)) hpre_head hpre_mid hpre_last
          (fun v hv ↦ ⟨(hLS2_D_sub v (hsuf_in v hv).1).1, (hLS2_D_sub v (hsuf_in v hv).1).2, (hsuf_in v hv).2⟩)
          (fun v hv ↦ ⟨(hLS1_D_sub v hv).1, (hLS1_D_sub v hv).2, fun h ↦ hd_S12_D v hv (h ▸ hzD_S2)⟩)
          hLE_D_sub hsuf_ch hLS1_D_ch hLE_D_ch
          hd_ps (fun v hv h1 ↦ hd_S12_D v h1 (hpre_in v hv)) (fun v hv ↦ hd_S2E_D v (hpre_in v hv))
          (fun v hv h1 ↦ hd_S12_D v h1 (hsuf_in v hv).1) (fun v hv ↦ hd_S2E_D v (hsuf_in v hv).1) hd_S1E_D
          LP1_D' LP2_D' hLP1_D_sub hLP2_D_sub hLP1_D_ch hLP2_D_ch hd_P12_D
          p₂ q₁ hp2m hq1m hpq LQ2_pre LQ2_suf LQ1_pre LQ1_suf LR
          hQ2pre_nd hQ2pre_ne hQ2pre_sub hQ2pre_head hQ2pre_mid hQ2pre_last
          hQ2suf_sub hQ1pre_sub hQ1suf_nd hQ1suf_ne hQ1suf_sub hQ1suf_head hQ1suf_mid hQ1suf_last
          hR_sub hQ2suf hQ1pre hR
          hd3_2p2s hd3_2p1p hd3_2p1s hd3_2pR hd3_2s1p hd3_2s1s hd3_2sR hd3_1p1s hd3_1pR hd3_1sR
    · push Not at hhit
      obtain ⟨M₃, hM₃_adj, f₃, hf₃, LQ1, LQ2, hLQ2_ne, hLQ1_sub, hLQ2_sub, hQ1, hQ2, hd3⟩ :=
        extract_side3_chains_eq T_un hbr3 hpf3 h4_3
      exact not_pfaffian_addEdge_crossSide_of_eq hadj hpf T_un hu0 hw0
        M₁ hM₁_adj M₂ hM₂_adj M₃ hM₃_adj f₁ hf₁ f₂ hf₂ f₃ hf₃
        LP1 LP2 LE1 hLP1_sub hLP2_sub hLE1_sub hLP1_ch hLP2_ch hLE1_ch
        hd_P12 (fun v hv1 hvE ↦ (hhit1 v hvE).1 hv1) (fun v hv2 hvE ↦ (hhit1 v hvE).2 hv2)
        LS1 LS2 LQ hLS1_sub hLS2_sub hLQ_sub hLS1_ch hLS2_ch hLQ_ch
        hd2 (fun v hv1 hvQ ↦ (hhit v hvQ).1 hv1) (fun v hv2 hvQ ↦ (hhit v hvQ).2 hv2)
        LQ1 LQ2 hLQ2_ne hLQ1_sub hLQ2_sub hQ1 hQ2 hd3

end ContraDiff

end MathLean.Erdos151.D5.BicBoth

-- === Merged from hbicBoth_caseA3.lean ===
/-!
# Phase D5: Case A of hbicBoth_strong (Part 3: hcontra_oneCut, hcontra_bothCut_m3, and Unconditional hbicBoth_caseA)
-/

namespace MathLean.Erdos151.D5.BicBoth

open MathLean.Erdos151.C4
open MathLean.Erdos151.D1
open MathLean.Erdos151.D2
open MathLean.Erdos151.D3
open MathLean.Erdos151.D4
open MathLean.Erdos151.D5
open MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.BicW

set_option maxHeartbeats 800000

section ContraOneCut

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- Generalization of `split_two_finChains` when two `FinChain`s `L₁` (from `s₁`) and `L₂` (from `s₂`)
share at least one vertex. Returns `z ∈ L₁ ∩ L₂`, prefix `Q` of `L₁` from `s₁` to `z`,
suffix `P₁'` of `L₁` from `z` to `t₁`, and suffix `P₂'` of `L₂` from `z` to `t₂`,
all pairwise disjoint and in `S`. -/
lemma split_two_finChains_inter {G : BipGraph U W} {f : U → W} {S : Finset U} {s₁ s₂ : U} {t₁ t₂ : W}
    {L₁ L₂ : List U} (hL₁ : FinChain G f S s₁ L₁) (hL₂ : FinChain G f S s₂ L₂)
    (ht₁ : G.adj (L₁[L₁.length - 1]'(Nat.sub_lt hL₁.hne zero_lt_one)) t₁)
    (ht₂ : G.adj (L₂[L₂.length - 1]'(Nat.sub_lt hL₂.hne zero_lt_one)) t₂)
    (hinter : ∃ v, v ∈ L₁ ∧ v ∈ L₂) :
    ∃ (z : U) (Q P₁' P₂' : List U),
      ∃ hQ : FinChain G f S s₁ Q, Q[Q.length - 1]'(Nat.sub_lt hQ.hne zero_lt_one) = z ∧
      (∀ v ∈ P₁', v ∈ S ∧ v ∉ Q) ∧
      (∀ v ∈ P₂', v ∈ S ∧ v ∉ Q ∧ v ∉ P₁') ∧
      AltChain G f z t₁ P₁' ∧ AltChain G f z t₂ P₂' := by
  classical
  let js : Finset (Fin L₂.length) := Finset.univ.filter (fun j ↦ L₂[j.val]'j.isLt ∈ L₁)
  have hjs_ne : js.Nonempty := by
    obtain ⟨v, hv1, hv2⟩ := hinter
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv2
    exact ⟨⟨j, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩⟩
  let jmax : Fin L₂.length := js.max' hjs_ne
  have hjmax_mem : L₂[jmax.val]'jmax.isLt ∈ L₁ := (Finset.mem_filter.mp (Finset.max'_mem js hjs_ne)).2
  have hjmax_max : ∀ k : Fin L₂.length, L₂[k.val]'k.isLt ∈ L₁ → k.val ≤ jmax.val := fun k hk ↦
    Finset.le_max' js k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
  let z : U := L₂[jmax.val]'jmax.isLt
  have hi : L₁.idxOf z < L₁.length := List.idxOf_lt_length_iff.mpr hjmax_mem
  let i : ℕ := L₁.idxOf z
  have hL1i : L₁[i]'hi = z := List.getElem_idxOf hi
  let Q := L₁.take (i + 1)
  let P₁' := L₁.drop (i + 1)
  let P₂' := L₂.drop (jmax.val + 1)
  have hQlen : Q.length = i + 1 := by simp [Q, List.length_take]; omega
  have hQ : FinChain G f S s₁ Q := by
    refine ⟨hL₁.nodup.take, by omega, ?_, fun v hv ↦ hL₁.mem_S v (List.mem_of_mem_take hv), ?_⟩
    · simp [Q, List.getElem_take]; exact hL₁.head_eq
    · intro k hk
      have hk' : k + 1 < L₁.length := by omega
      simpa [Q, List.getElem_take] using hL₁.step k hk'
  have hQlast : Q[Q.length - 1]'(by omega) = z := by
    have : Q[Q.length - 1]'(by omega) = L₁[i]'hi := by simp [Q, hQlen, List.getElem_take]
    rw [this]; exact hL1i
  have hP1_disj : ∀ v ∈ P₁', v ∉ Q := by
    intro v hvP hvQ
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hvQ
    obtain ⟨b, hb, hbeq⟩ := List.getElem_of_mem hvP
    have ha' : a < i + 1 := by omega
    have h1 : Q[a]'ha = L₁[a]'(by omega) := List.getElem_take
    have h2 : P₁'[b]'hb = L₁[i + 1 + b]'(by simp [P₁'] at hb; omega) := List.getElem_drop
    rw [h1, h2] at hbeq
    have := (List.Nodup.getElem_inj_iff hL₁.nodup).mp hbeq
    omega
  have hP2_not_L1 : ∀ v ∈ P₂', v ∉ L₁ := by
    intro v hvP hvL1
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hvP
    have hb2 : jmax.val + 1 + b < L₂.length := by simp [P₂'] at hb; omega
    have h2 : P₂'[b]'hb = L₂[jmax.val + 1 + b]'hb2 := by simp [P₂', List.getElem_drop]
    rw [h2] at hvL1
    have hle := hjmax_max ⟨jmax.val + 1 + b, hb2⟩ hvL1
    dsimp at hle; omega
  have hch1 : AltChain G f z t₁ P₁' := by
    refine ⟨hL₁.nodup.drop, ?_, ?_, ?_, ?_⟩
    · intro hlen0
      have hi_eq : i = L₁.length - 1 := by simp [P₁'] at hlen0; omega
      rw [← hL1i]; simpa [hi_eq] using ht₁
    · intro hpos
      have hi1 : i + 1 < L₁.length := by simp [P₁'] at hpos; omega
      have h0 : P₁'[0]'hpos = L₁[i + 1]'hi1 := by simp [P₁', List.getElem_drop]
      rw [h0, ← hL1i]; exact hL₁.step i hi1
    · intro k hk
      have hk1 : i + 1 + k + 1 < L₁.length := by simp [P₁'] at hk; omega
      have h1 : P₁'[k]'(by omega) = L₁[i + 1 + k]'(by omega) := by simp [P₁', List.getElem_drop]
      have h2 : P₁'[k + 1]'hk = L₁[i + 1 + k + 1]'hk1 := by
        simp [P₁', List.getElem_drop, Nat.add_assoc]
      rw [h1, h2]; exact hL₁.step (i + 1 + k) hk1
    · intro hpos
      have hP1len : P₁'.length = L₁.length - (i + 1) := List.length_drop
      have hlast : P₁'[P₁'.length - 1]'(by omega) = L₁[L₁.length - 1]'(Nat.sub_lt hL₁.hne zero_lt_one) := by
        simp [P₁', List.getElem_drop]; congr 1; omega
      rw [hlast]; exact ht₁
  have hch2 : AltChain G f z t₂ P₂' := by
    refine ⟨hL₂.nodup.drop, ?_, ?_, ?_, ?_⟩
    · intro hlen0
      have hj_eq : jmax.val = L₂.length - 1 := by simp [P₂'] at hlen0; omega
      dsimp only [z]; simpa [hj_eq] using ht₂
    · intro hpos
      have hj1 : jmax.val + 1 < L₂.length := by simp [P₂'] at hpos; omega
      have h0 : P₂'[0]'hpos = L₂[jmax.val + 1]'hj1 := by simp [P₂', List.getElem_drop]
      rw [h0]; exact hL₂.step jmax.val hj1
    · intro k hk
      have hk1 : jmax.val + 1 + k + 1 < L₂.length := by simp [P₂'] at hk; omega
      have h1 : P₂'[k]'(by omega) = L₂[jmax.val + 1 + k]'(by omega) := by simp [P₂', List.getElem_drop]
      have h2 : P₂'[k + 1]'hk = L₂[jmax.val + 1 + k + 1]'hk1 := by
        simp [P₂', List.getElem_drop, Nat.add_assoc]
      rw [h1, h2]; exact hL₂.step (jmax.val + 1 + k) hk1
    · intro hpos
      have hP2len : P₂'.length = L₂.length - (jmax.val + 1) := List.length_drop
      have hlast : P₂'[P₂'.length - 1]'(by omega) = L₂[L₂.length - 1]'(Nat.sub_lt hL₂.hne zero_lt_one) := by
        simp [P₂', List.getElem_drop]; congr 1; omega
      rw [hlast]; exact ht₂
  exact ⟨z, Q, P₁', P₂', hQ, hQlast,
    fun v hv ↦ ⟨hL₁.mem_S v (List.mem_of_mem_drop hv), hP1_disj v hv⟩,
    fun v hv ↦ ⟨hL₂.mem_S v (List.mem_of_mem_drop hv),
      fun hQ' ↦ hP2_not_L1 v hv (List.mem_of_mem_take hQ'),
      fun hP1' ↦ hP2_not_L1 v hv (List.mem_of_mem_drop hP1')⟩,
    hch1, hch2⟩

/-- Lift a side perfect matching `T.U₁ ≃ T.W₁` to `G` when `T.u₁ = x` and `y ∉ T.W₁`. -/
lemma lift_side_pm_of_y_not_mem {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂}
    {w₁ w₂ : {w : W // w ≠ w₀}}
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (T : Trisector (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hm1 : HasMatchingMinor T.piece1 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hTu1 : T.u₁ = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩)
    (hy_not : (⟨w₁, hdegU.1⟩ : {w : {w : W // w ≠ w₀} // w ≠ w₂}) ∉ T.W₁) :
    ∃ (M₁ : {u : U // u ∈ T.U₁.image fun u ↦ u.1.1} ≃ {w : W // w ∈ T.W₁.image fun w ↦ w.1.1}),
      ∀ u, G.adj u.val (M₁ u).val := by
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let valU : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} → U := fun u ↦ u.1.1
  let valW : {w : {w : W // w ≠ w₀} // w ≠ w₂} → W := fun w ↦ w.1.1
  have hvalU_inj : Function.Injective valU := fun a b h ↦ Subtype.ext (Subtype.ext h)
  have hvalW_inj : Function.Injective valW := fun a b h ↦ Subtype.ext (Subtype.ext h)
  have hH4 : 4 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    card_U_ge_four_of_trisector hHbr T
  have hpfH : HasBipartitePfaffianSigning H :=
    hasBipartitePfaffianSigning_of_matchingMinor (hasMatchingMinor_bicBoth hGbr hadj hdegW hdegU) hpf
  have hbr1 : T.piece1.IsBrace := T.cut1.piece1_isBrace hHbr hH4
  have hpf1 : HasBipartitePfaffianSigning T.piece1 := hasBipartitePfaffianSigning_of_matchingMinor hm1 hpfH
  have h4_1 : 4 ≤ Fintype.card T.cut1.Piece1U :=
    four_le_card_of_isBrace_of_pfaffian (T.cut1.piece1_card hHbr hH4).1 hbr1 hpf1
  have hc11 : T.piece1.adj ⟨T.u₁, Finset.mem_union_right _ (by simp [FourCut.S_U, Trisector.cut1])⟩
      ⟨T.w₁, Finset.mem_union_right _ (by simp [FourCut.S_W, Trisector.cut1])⟩ :=
    Or.inr ⟨by simp [FourCut.S_U, Trisector.cut1], by simp [FourCut.S_W, Trisector.cut1]⟩
  have hc22 : T.piece1.adj ⟨T.u₂, Finset.mem_union_right _ (by simp [FourCut.S_U, Trisector.cut1])⟩
      ⟨T.w₂, Finset.mem_union_right _ (by simp [FourCut.S_W, Trisector.cut1])⟩ :=
    Or.inr ⟨by simp [FourCut.S_U, Trisector.cut1], by simp [FourCut.S_W, Trisector.cut1]⟩
  obtain ⟨M1p, hM1p, hM1u1, hM1u2⟩ := exists_pm_fixing_c4 hbr1 h4_1 _ _ _ _
    (fun h ↦ T.hu (congrArg Subtype.val h)) (fun h ↦ T.hw (congrArg Subtype.val h)) hc11 hc22
  obtain ⟨M1_0, _, hM1_0_adj⟩ := restrict_pm_piece1 T M1p hM1p
    (Or.inl ⟨congrArg Subtype.val hM1u1, congrArg Subtype.val hM1u2⟩)
  let eU : {u : U // u ∈ T.U₁.image valU} ≃ {u // u ∈ T.U₁} :=
    { toFun := fun u ↦ ⟨(Finset.mem_image.mp u.property).choose, (Finset.mem_image.mp u.property).choose_spec.1⟩
      invFun := fun u ↦ ⟨valU u.val, Finset.mem_image.mpr ⟨u.val, u.property, rfl⟩⟩
      left_inv := fun u ↦ Subtype.ext (Finset.mem_image.mp u.property).choose_spec.2
      right_inv := fun u ↦ Subtype.ext (hvalU_inj (Finset.mem_image.mp (Finset.mem_image.mpr ⟨u.val, u.property, rfl⟩)).choose_spec.2) }
  let eW : {w // w ∈ T.W₁} ≃ {w : W // w ∈ T.W₁.image valW} :=
    { toFun := fun w ↦ ⟨valW w.val, Finset.mem_image.mpr ⟨w.val, w.property, rfl⟩⟩
      invFun := fun w ↦ ⟨(Finset.mem_image.mp w.property).choose, (Finset.mem_image.mp w.property).choose_spec.1⟩
      left_inv := fun w ↦ Subtype.ext (hvalW_inj (Finset.mem_image.mp (Finset.mem_image.mpr ⟨w.val, w.property, rfl⟩)).choose_spec.2)
      right_inv := fun w ↦ Subtype.ext (Finset.mem_image.mp w.property).choose_spec.2 }
  let M₁ := (eU.trans M1_0).trans eW
  refine ⟨M₁, fun u ↦ ?_⟩
  obtain ⟨uH, huH, hval⟩ := Finset.mem_image.mp u.property
  have hu_eq : u = ⟨valU uH, Finset.mem_image.mpr ⟨uH, huH, rfl⟩⟩ := Subtype.ext hval.symm
  rw [hu_eq]
  have h1 : eU ⟨valU uH, Finset.mem_image.mpr ⟨uH, huH, rfl⟩⟩ = ⟨uH, huH⟩ := eU.right_inv ⟨uH, huH⟩
  have hMeq : (M₁ ⟨valU uH, Finset.mem_image.mpr ⟨uH, huH, rfl⟩⟩).val = valW (M1_0 ⟨uH, huH⟩).val := by
    simp [M₁, h1, eW]
  rw [hMeq]
  have hadjH := hM1_0_adj ⟨uH, huH⟩
  rw [bicBoth_adj_iff hdegW] at hadjH
  have hu1 : uH.1.1 ≠ u₁ := fun h ↦ Finset.disjoint_left.mp T.hU_disjS (show uH ∈ _ by simp [huH])
    (by have : uH = T.u₁ := hTu1.symm ▸ Subtype.ext (Subtype.ext h); simp [this])
  have hw1 : (M1_0 ⟨uH, huH⟩).val.1 ≠ w₁ := fun h ↦ hy_not (by
    have : (M1_0 ⟨uH, huH⟩).val = ⟨w₁, hdegU.1⟩ := Subtype.ext h
    exact this ▸ (M1_0 ⟨uH, huH⟩).property)
  simpa [valU, valW, hu1, hw1] using hadjH

/-- Branch extraction on Side 1 when `T.u₁ = x`, `y ∉ T.W₁ ∪ {T.w₁, T.w₂}`, and `u_src ∈ {u₁, u₂}`
has a neighbor in `T.W₁`. Produces `z ∈ SU1`, shifted matching `M' : insert u_src (SU1.erase z) ≃ SW1`,
and 3 pairwise-disjoint `AltChain`s from `z` to `w₀`, `T.w₁.1.1`, and `T.w₂.1.1`. -/
lemma side_branch_oneCut {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂}
    {w₁ w₂ : {w : W // w ≠ w₀}}
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (T : Trisector (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hm1 : HasMatchingMinor T.piece1 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hTu1 : T.u₁ = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩)
    (hy_not1 : (⟨w₁, hdegU.1⟩ : {w : {w : W // w ≠ w₀} // w ≠ w₂}) ∉ T.W₁)
    (hy_notw1 : T.w₁ ≠ ⟨w₁, hdegU.1⟩)
    (hy_notw2 : T.w₂ ≠ ⟨w₁, hdegU.1⟩)
    {u_src : U} (hu_src : u_src = u₁ ∨ u_src = u₂)
    (hw_ex : ∃ w ∈ T.W₁, G.adj u_src w.1.1) :
    ∃ (z : U) (_ : z ∈ T.U₁.image fun u ↦ u.1.1)
      (M' : {u : U // u ∈ insert u_src ((T.U₁.image fun u ↦ u.1.1).erase z)} ≃
            {w : W // w ∈ T.W₁.image fun w ↦ w.1.1})
      (_ : ∀ u, G.adj u.val (M' u).val)
      (f' : U → W) (_ : ∀ u (hu : u ∈ insert u_src ((T.U₁.image fun u ↦ u.1.1).erase z)), f' u = (M' ⟨u, hu⟩).val)
      (Lw0 Lw1 Lw2 : List U),
      (∀ v ∈ Lw0, v ∈ insert u_src ((T.U₁.image fun u ↦ u.1.1).erase z)) ∧
      (∀ v ∈ Lw1, v ∈ (T.U₁.image fun u ↦ u.1.1) ∧ v ≠ z) ∧
      (∀ v ∈ Lw2, v ∈ (T.U₁.image fun u ↦ u.1.1) ∧ v ≠ z) ∧
      AltChain G f' z w₀ Lw0 ∧ AltChain G f' z T.w₁.1.1 Lw1 ∧ AltChain G f' z T.w₂.1.1 Lw2 ∧
      (∀ v ∈ Lw0, v ∉ Lw1) ∧ (∀ v ∈ Lw0, v ∉ Lw2) ∧ (∀ v ∈ Lw1, v ∉ Lw2) := by
  classical
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let valU : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} → U := fun u ↦ u.1.1
  let valW : {w : {w : W // w ≠ w₀} // w ≠ w₂} → W := fun w ↦ w.1.1
  have hvalU_inj : Function.Injective valU := fun a b h ↦ Subtype.ext (Subtype.ext h)
  have hvalW_inj : Function.Injective valW := fun a b h ↦ Subtype.ext (Subtype.ext h)
  obtain ⟨M₁, hM₁⟩ := lift_side_pm_of_y_not_mem hadj hdegW hdegU hGbr hpf hHbr T hm1 hTu1 hy_not1
  let SU1 := T.U₁.image valU
  let SW1 := T.W₁.image valW
  let f₁ : U → W := fun u ↦ if hu : u ∈ SU1 then (M₁ ⟨u, hu⟩).val else w₀
  have hf₁ : ∀ u (hu : u ∈ SU1), f₁ u = (M₁ ⟨u, hu⟩).val := fun u hu ↦ dite_eq_left hu
  obtain ⟨w_star, hw_star_mem, hw_star_adj⟩ := hw_ex
  let s_sub := M₁.symm ⟨valW w_star, Finset.mem_image.mpr ⟨w_star, hw_star_mem, rfl⟩⟩
  let s := s_sub.val
  have hs : s ∈ SU1 := s_sub.property
  have hf1_s : f₁ s = valW w_star := by
    rw [hf₁ s hs]; exact congrArg Subtype.val (M₁.apply_symm_apply _)
  have hu_src_s : G.adj u_src (f₁ s) := hf1_s ▸ hw_star_adj
  let R : Finset U := SU1.filter fun v ↦ ∃ L : List U, ∃ hL : FinChain G f₁ SU1 s L,
    L[L.length - 1]'(Nat.sub_lt hL.hne zero_lt_one) = v
  have hs_R : s ∈ R := Finset.mem_filter.mpr ⟨hs, [s], ⟨by simp, by simp, by simp,
    fun z hz ↦ by rw [List.mem_singleton.mp hz]; exact hs, fun i hi ↦ by simp at hi⟩, by simp⟩
  have hR_cl : ∀ u ∈ R, ∀ v ∈ SU1, G.adj u (f₁ v) → v ∈ R := by
    intro u hu v hv hadjuv
    obtain ⟨_, L, hL, hlast⟩ := Finset.mem_filter.mp hu
    by_cases hvL : v ∈ L
    · have hi : L.idxOf v < L.length := List.idxOf_lt_length_iff.mpr hvL
      let L' := L.take (L.idxOf v + 1)
      have hL'len : L'.length = L.idxOf v + 1 := by simp [L', List.length_take]; omega
      refine Finset.mem_filter.mpr ⟨hv, L', ?_, ?_⟩
      · refine ⟨hL.nodup.take, by omega, ?_, fun z hz ↦ hL.mem_S z (List.mem_of_mem_take hz), ?_⟩
        · simp [L', List.getElem_take]; exact hL.head_eq
        · intro k hk; have hk' : k + 1 < L.length := by omega
          simpa [L', List.getElem_take] using hL.step k hk'
      · have : L'[L'.length - 1]'(by omega) = L[L.idxOf v]'hi := by simp [L', hL'len, List.getElem_take]
        rw [this]; exact List.getElem_idxOf hi
    · let L' := L ++ [v]
      have hL'len : L'.length = L.length + 1 := by simp [L']
      refine Finset.mem_filter.mpr ⟨hv, L', ?_, ?_⟩
      · refine ⟨List.nodup_append.mpr ⟨hL.nodup, List.nodup_singleton v, fun a ha b hb ↦ by
            rw [List.mem_singleton.mp hb]; exact fun h ↦ hvL (h ▸ ha)⟩, by omega, ?_, ?_, ?_⟩
        · rw [List.getElem_append_left hL.hne]; exact hL.head_eq
        · intro z hz
          rcases List.mem_append.mp hz with h | h
          · exact hL.mem_S z h
          · rw [List.mem_singleton.mp h]; exact hv
        · intro k hk
          by_cases hkl : k + 1 < L.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hkl]
            exact hL.step k hkl
          · have hk_eq : k = L.length - 1 := by omega
            have h1 : L'[k]'(by omega) = L[L.length - 1]'(Nat.sub_lt hL.hne zero_lt_one) := by
              rw [List.getElem_append_left (by omega)]; congr 1
            have h2 : L'[k + 1]'hk = v := by
              have : k + 1 = L.length := by omega
              simp [L', this]
            rw [h1, h2, hlast]; exact hadjuv
      · simp [L']
  let RH : Finset {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := T.U₁.filter (fun u ↦ valU u ∈ R)
  have hRH_card : RH.card = R.card := by
    have h1 : RH.image valU = R := by
      ext u; simp only [RH, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨uH, ⟨_, huR⟩, rfl⟩; exact huR
      · intro huR
        obtain ⟨uH, huH, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp huR).1
        exact ⟨uH, ⟨huH, huR⟩, rfl⟩
    rw [← h1, Finset.card_image_of_injective _ hvalU_inj]
  have hRH_ne : RH.Nonempty := by
    have : 0 < RH.card := by rw [hRH_card]; exact Finset.card_pos.mpr ⟨s, hs_R⟩
    exact Finset.card_pos.mp this
  have hRH_le : RH.card + 2 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := by
    have hsub : RH ⊆ T.U₁ := Finset.filter_subset _ _
    have hdisj : Disjoint RH ({T.u₁, T.u₂} : Finset _) :=
      Disjoint.mono_left hsub (Disjoint.mono_left (Finset.subset_union_left.trans Finset.subset_union_left) T.hU_disjS)
    have hle := Finset.card_le_univ (RH ∪ {T.u₁, T.u₂})
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair T.hu] at hle
    exact hle
  have hNH_card : RH.card + 2 ≤ (Finset.univ.filter (fun w ↦ ∃ u ∈ RH, H.adj u w)).card :=
    hHbr.2 RH hRH_ne hRH_le
  let MRH : Finset {w : {w : W // w ≠ w₀} // w ≠ w₂} := T.W₁.filter (fun w ↦ ∃ u ∈ R, f₁ u = valW w)
  have hMRH_card : MRH.card ≤ R.card := by
    have hsub : MRH.image valW ⊆ R.image f₁ := by
      intro w hw
      obtain ⟨wH, hwH, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨_, u, huR, hfu⟩ := Finset.mem_filter.mp hwH
      exact Finset.mem_image.mpr ⟨u, huR, hfu⟩
    calc MRH.card = (MRH.image valW).card := (Finset.card_image_of_injective _ hvalW_inj).symm
      _ ≤ (R.image f₁).card := Finset.card_le_card hsub
      _ ≤ R.card := Finset.card_image_le
  have hNH_sub : Finset.univ.filter (fun w ↦ ∃ u ∈ RH, H.adj u w) ⊆ MRH ∪ {T.w₁, T.w₂} := by
    intro w hw
    obtain ⟨uH, huH_RH, hadjH⟩ := (Finset.mem_filter.mp hw).2
    have huH_U1 : uH ∈ T.U₁ := (Finset.mem_filter.mp huH_RH).1
    have huR : valU uH ∈ R := (Finset.mem_filter.mp huH_RH).2
    have hw_cov : w ∈ T.W₁ ∪ T.W₂ ∪ T.W₃ ∪ {T.w₁, T.w₂} := by rw [T.hW_cover]; exact Finset.mem_univ w
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw_cov
    rcases hw_cov with ((hw1 | hw2) | hw3) | (rfl | rfl)
    · apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨hw1, ?_⟩
      have hu1_ne : uH.1.1 ≠ u₁ := fun h ↦ Finset.disjoint_left.mp T.hU_disjS (show uH ∈ _ by simp [huH_U1])
        (by have : uH = T.u₁ := hTu1.symm ▸ Subtype.ext (Subtype.ext h); simp [this])
      have hw1_ne : w.1 ≠ w₁ := fun h ↦ hy_not1 (by have : w = ⟨w₁, hdegU.1⟩ := Subtype.ext h; exact this ▸ hw1)
      have hadjG : G.adj (valU uH) (valW w) := by
        rw [bicBoth_adj_iff hdegW] at hadjH; simpa [valU, valW, hu1_ne, hw1_ne] using hadjH
      let v_sub := M₁.symm ⟨valW w, Finset.mem_image.mpr ⟨w, hw1, rfl⟩⟩
      have hv_f : f₁ v_sub.val = valW w := by rw [hf₁ _ v_sub.property]; exact congrArg Subtype.val (M₁.apply_symm_apply _)
      have hv_R : v_sub.val ∈ R := hR_cl _ huR _ v_sub.property (hv_f.symm ▸ hadjG)
      exact ⟨v_sub.val, hv_R, hv_f⟩
    · exact absurd hadjH (T.hno12 uH huH_U1 w hw2)
    · exact absurd hadjH (T.hno13 uH huH_U1 w hw3)
    · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hTw1_in : T.w₁ ∈ Finset.univ.filter (fun w ↦ ∃ u ∈ RH, H.adj u w) := by
    by_contra hnot
    have hsub' : Finset.univ.filter (fun w ↦ ∃ u ∈ RH, H.adj u w) ⊆ MRH ∪ {T.w₂} := by
      intro w hw
      rcases Finset.mem_union.mp (hNH_sub hw) with h | h
      · exact Finset.mem_union_left _ h
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl
        · exact absurd hw hnot
        · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    have hle := (Finset.card_le_card hsub').trans (Finset.card_union_le _ _)
    simp only [Finset.card_singleton] at hle
    omega
  have hTw2_in : T.w₂ ∈ Finset.univ.filter (fun w ↦ ∃ u ∈ RH, H.adj u w) := by
    by_contra hnot
    have hsub' : Finset.univ.filter (fun w ↦ ∃ u ∈ RH, H.adj u w) ⊆ MRH ∪ {T.w₁} := by
      intro w hw
      rcases Finset.mem_union.mp (hNH_sub hw) with h | h
      · exact Finset.mem_union_left _ h
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl
        · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
        · exact absurd hw hnot
    have hle := (Finset.card_le_card hsub').trans (Finset.card_union_le _ _)
    simp only [Finset.card_singleton] at hle
    omega
  obtain ⟨u1H, hu1H_RH, hadj1H⟩ := (Finset.mem_filter.mp hTw1_in).2
  have hu1_G : G.adj (valU u1H) T.w₁.1.1 := by
    rw [bicBoth_adj_iff hdegW] at hadj1H
    have hu1_ne : u1H.1.1 ≠ u₁ := fun h ↦ Finset.disjoint_left.mp T.hU_disjS (show u1H ∈ _ by simp [(Finset.mem_filter.mp hu1H_RH).1])
      (by have : u1H = T.u₁ := hTu1.symm ▸ Subtype.ext (Subtype.ext h); simp [this])
    have hw1_ne : T.w₁.1 ≠ w₁ := fun h ↦ hy_notw1 (Subtype.ext h)
    simpa [valU, hu1_ne, hw1_ne] using hadj1H
  obtain ⟨_, L₁, hL₁, hL₁_last⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hu1H_RH).2
  obtain ⟨u2H, hu2H_RH, hadj2H⟩ := (Finset.mem_filter.mp hTw2_in).2
  have hu2_G : G.adj (valU u2H) T.w₂.1.1 := by
    rw [bicBoth_adj_iff hdegW] at hadj2H
    have hu2_ne : u2H.1.1 ≠ u₁ := fun h ↦ Finset.disjoint_left.mp T.hU_disjS (show u2H ∈ _ by simp [(Finset.mem_filter.mp hu2H_RH).1])
      (by have : u2H = T.u₁ := hTu1.symm ▸ Subtype.ext (Subtype.ext h); simp [this])
    have hw2_ne : T.w₂.1 ≠ w₁ := fun h ↦ hy_notw2 (Subtype.ext h)
    simpa [valU, hu2_ne, hw2_ne] using hadj2H
  obtain ⟨_, L₂, hL₂, hL₂_last⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hu2H_RH).2
  obtain ⟨z, Q, P₁', P₂', hQ, hQ_last, hP1_prop, hP2_prop, hAlt1, hAlt2⟩ :=
    split_two_finChains hL₁ hL₂ (hL₁_last.symm ▸ hu1_G) (hL₂_last.symm ▸ hu2_G)
  have hu_src_not_SU1 : u_src ∉ SU1 := by
    intro hm
    obtain ⟨uH, huH, heq⟩ := Finset.mem_image.mp hm
    rcases hu_src with rfl | rfl
    · exact Finset.disjoint_left.mp T.hU_disjS (show uH ∈ _ by simp [huH])
        (by have : uH = T.u₁ := hTu1.symm ▸ Subtype.ext (Subtype.ext heq); simp [this])
    · exact uH.1.2 heq
  have hu_src_w0 : G.adj u_src w₀ := by
    rw [bicBoth_w0_adj_iff hadj hdegW]; exact Or.inr hu_src
  obtain ⟨M', hM', f', hf', L_rev, hagree, hLrev_prop, hAlt0⟩ :=
    shift_matching_along_finChain M₁ hM₁ f₁ hf₁ hu_src_not_SU1 hu_src_w0 hQ hQ_last hu_src_s
  have hz_SU1 : z ∈ SU1 := hQ_last ▸ hQ.mem_S _ (List.getElem_mem _)
  have htr : ∀ {t : W} {L : List U}, (∀ v ∈ L, v ∈ SU1 ∧ v ∉ Q) →
      AltChain G f₁ z t L → AltChain G f' z t L := by
    intro t L hsub hch
    refine ⟨hch.nodup, hch.empty_adj, ?_, ?_, hch.last_adj⟩
    · intro hpos
      have hm := hsub _ (List.getElem_mem hpos)
      rw [(hagree _ hm.1 hm.2).1]; exact hch.head_adj hpos
    · intro k hk
      have hm := hsub _ (List.getElem_mem hk)
      rw [(hagree _ hm.1 hm.2).1]; exact hch.mid_adj k hk
  have hAlt1' : AltChain G f' z T.w₁.1.1 P₁' := htr hP1_prop hAlt1
  have hAlt2' : AltChain G f' z T.w₂.1.1 P₂' := htr (fun v hv ↦ ⟨(hP2_prop v hv).1, (hP2_prop v hv).2.1⟩) hAlt2
  refine ⟨z, hz_SU1, M', hM', f', hf', L_rev, P₁', P₂',
    fun v hv ↦ (hLrev_prop v hv).1,
    fun v hv ↦ ⟨(hP1_prop v hv).1, fun h ↦ (hP1_prop v hv).2 (h ▸ hQ_last ▸ List.getElem_mem _)⟩,
    fun v hv ↦ ⟨(hP2_prop v hv).1, fun h ↦ (hP2_prop v hv).2.1 (h ▸ hQ_last ▸ List.getElem_mem _)⟩,
    hAlt0, hAlt1', hAlt2', ?_, ?_, fun v hv1 hv2 ↦ (hP2_prop v hv2).2.2 hv1⟩
  · intro v hv0 hv1
    rcases (hLrev_prop v hv0).2 with rfl | hvQ
    · exact hu_src_not_SU1 (hP1_prop _ hv1).1
    · exact (hP1_prop v hv1).2 hvQ
  · intro v hv0 hv2
    rcases (hLrev_prop v hv0).2 with rfl | hvQ
    · exact hu_src_not_SU1 (hP2_prop _ hv2).1
    · exact (hP2_prop v hv2).2.1 hvQ

/-- Side 3 branch extraction in `hcontra_oneCut`: when `T.u₁ = x` and `y ∈ T.W₃`,
produces `z₃ ∈ insert u₀ (T.U₃.image valU)`, a matching
`M₃' : (insert u₀ (insert T.u₂.1.1 (T.U₃.image valU))).erase z₃ ≃ insert w₂.1 (T.W₃.image valW)`,
and 3 pairwise-disjoint `AltChain`s from `z₃` to `w₀`, `T.w₁.1.1`, and `T.w₂.1.1`. -/
lemma side3_branch_oneCut {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂}
    {w₁ w₂ : {w : W // w ≠ w₀}}
    (hGbr : G.IsBrace) (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (T : Trisector (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hTu1 : T.u₁ = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩)
    (hy3 : (⟨w₁, hdegU.1⟩ : {w : {w : W // w ≠ w₀} // w ≠ w₂}) ∈ T.W₃) :
    let SU3_all : Finset U := insert u₀ (insert T.u₂.1.1 (T.U₃.image fun u ↦ u.1.1))
    let SW3_all : Finset W := insert w₂.1 (T.W₃.image fun w ↦ w.1.1)
    ∃ (z₃ : U) (_ : z₃ ∈ insert u₀ (T.U₃.image fun u ↦ u.1.1))
      (M₃' : {u : U // u ∈ SU3_all.erase z₃} ≃ {w : W // w ∈ SW3_all})
      (_ : ∀ u, G.adj u.val (M₃' u).val)
      (f₃' : U → W) (_ : ∀ u (hu : u ∈ SU3_all.erase z₃), f₃' u = (M₃' ⟨u, hu⟩).val)
      (Lw0 Lw1 Lw2 : List U),
      (∀ v ∈ Lw0, v ∈ SU3_all.erase z₃) ∧
      (∀ v ∈ Lw1, v ∈ SU3_all.erase z₃) ∧
      (∀ v ∈ Lw2, v ∈ SU3_all.erase z₃) ∧
      AltChain G f₃' z₃ w₀ Lw0 ∧ AltChain G f₃' z₃ T.w₁.1.1 Lw1 ∧ AltChain G f₃' z₃ T.w₂.1.1 Lw2 ∧
      (∀ v ∈ Lw0, v ∉ Lw1) ∧ (∀ v ∈ Lw0, v ∉ Lw2) ∧ (∀ v ∈ Lw1, v ∉ Lw2) := by
  classical
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let valU : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} → U := fun u ↦ u.1.1
  let valW : {w : {w : W // w ≠ w₀} // w ≠ w₂} → W := fun w ↦ w.1.1
  have hvalU_inj : Function.Injective valU := fun a b h ↦ Subtype.ext (Subtype.ext h)
  have hvalW_inj : Function.Injective valW := fun a b h ↦ Subtype.ext (Subtype.ext h)
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  let SU3 := T.U₃.image valU
  let SU3_r := insert T.u₂.1.1 SU3
  let SW3_G := insert w₂.1 (T.W₃.image valW)
  have hTu2_not_SU3 : T.u₂.1.1 ∉ SU3 := by
    intro hm; obtain ⟨uH, huH, heq⟩ := Finset.mem_image.mp hm
    have h1 : uH ∈ T.U₁ ∪ T.U₂ ∪ T.U₃ := Finset.mem_union_right _ huH
    have h2 : uH ∈ ({T.u₁, T.u₂} : Finset _) := by rw [hvalU_inj heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact Finset.disjoint_left.mp T.hU_disjS h1 h2
  have hw2_not_SW3 : w₂.1 ∉ T.W₃.image valW := by
    intro hm; obtain ⟨wH, _, heq⟩ := Finset.mem_image.mp hm
    exact wH.2 (Subtype.ext heq)
  have hu0_not_SU3_r : u₀ ∉ SU3_r := by
    intro hm
    rcases Finset.mem_insert.mp hm with h | h
    · exact T.u₂.2 (Subtype.ext h.symm)
    · obtain ⟨uH, _, heq⟩ := Finset.mem_image.mp h
      exact uH.2 (Subtype.ext heq)
  have hy_notw1 : T.w₁ ≠ y := fun h ↦ Finset.disjoint_left.mp T.hW_disjS (Finset.mem_union_right _ hy3)
    (by change y ∈ _; rw [← h]; exact Finset.mem_insert_self _ _)
  have hy_notw2 : T.w₂ ≠ y := fun h ↦ Finset.disjoint_left.mp T.hW_disjS (Finset.mem_union_right _ hy3)
    (by change y ∈ _; rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  -- 1. Hall's matching M₃r : SU3_r ≃ SW3_G
  have hcard_eq : SU3_r.card = SW3_G.card := by
    have h3 : T.U₃.card = T.W₃.card := (T.cut3.card_eq_sides hHbr (card_U_ge_four_of_trisector hHbr T)).1
    rw [Finset.card_insert_of_notMem hTu2_not_SU3, Finset.card_insert_of_notMem hw2_not_SW3,
      Finset.card_image_of_injective _ hvalU_inj, Finset.card_image_of_injective _ hvalW_inj, h3]
  have hGbrD : G.dual.IsBrace := isBrace_dual hGbr
  have hHall : ∀ A ⊆ SW3_G, A.card ≤ (A.biUnion (fun w ↦ SU3_r.filter (fun u ↦ G.adj u w))).card := by
    intro A hA
    by_cases hAne : A.Nonempty
    · let B := insert w₀ A
      have hw0_not_A : w₀ ∉ A := by
        intro hm
        rcases Finset.mem_insert.mp (hA hm) with h | h
        · exact w₂.2 h.symm
        · obtain ⟨wH, _, heq⟩ := Finset.mem_image.mp h
          exact wH.1.2 heq
      have hB_card : B.card = A.card + 1 := Finset.card_insert_of_notMem hw0_not_A
      have hB_ne : B.Nonempty := ⟨w₀, Finset.mem_insert_self _ _⟩
      have hTw1_not_B : T.w₁.1.1 ∉ B := by
        intro hm
        rcases Finset.mem_insert.mp hm with h | h
        · exact T.w₁.1.2 h
        · rcases Finset.mem_insert.mp (hA h) with h2 | h2
          · exact T.w₁.2 (Subtype.ext h2)
          · obtain ⟨wH, hwH, heq⟩ := Finset.mem_image.mp h2
            exact Finset.disjoint_left.mp T.hW_disjS (show wH ∈ _ by simp [hwH])
              (by have : wH = T.w₁ := hvalW_inj heq; simp [this])
      have hTw2_not_B : T.w₂.1.1 ∉ B := by
        intro hm
        rcases Finset.mem_insert.mp hm with h | h
        · exact T.w₂.1.2 h
        · rcases Finset.mem_insert.mp (hA h) with h2 | h2
          · exact T.w₂.2 (Subtype.ext h2)
          · obtain ⟨wH, hwH, heq⟩ := Finset.mem_image.mp h2
            exact Finset.disjoint_left.mp T.hW_disjS (show wH ∈ _ by simp [hwH])
              (by have : wH = T.w₂ := hvalW_inj heq; simp [this])
      have hB_le : B.card + 2 ≤ Fintype.card W := by
        have hdisj : Disjoint B ({T.w₁.1.1, T.w₂.1.1} : Finset W) := by
          rw [Finset.disjoint_right]; intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact hTw1_not_B
          · exact hTw2_not_B
        have hle := Finset.card_le_univ (B ∪ {T.w₁.1.1, T.w₂.1.1})
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair (fun h ↦ T.hw (hvalW_inj h))] at hle
        exact hle
      have hNB_card : B.card + 2 ≤ (Finset.univ.filter (fun u ↦ ∃ w ∈ B, G.dual.adj w u)).card :=
        hGbrD.2 B hB_ne hB_le
      have hNB_sub : Finset.univ.filter (fun u ↦ ∃ w ∈ B, G.dual.adj w u) ⊆
          (A.biUnion (fun w ↦ SU3_r.filter (fun u ↦ G.adj u w))) ∪ {u₀, u₁, u₂} := by
        intro u hu
        obtain ⟨w, hwB, hadjuw⟩ := (Finset.mem_filter.mp hu).2
        change G.adj u w at hadjuw
        by_cases hu_spec : u = u₀ ∨ u = u₁ ∨ u = u₂
        · apply Finset.mem_union_right
          rcases hu_spec with rfl | rfl | rfl <;> simp
        · push Not at hu_spec
          rcases Finset.mem_insert.mp hwB with hw0_eq | hwA
          · rw [hw0_eq] at hadjuw
            have hdel : (deleteEdge G u₀ w₀).adj u w₀ := ⟨hadjuw, fun h ↦ hu_spec.1 h.1⟩
            rcases (hdegW.2 u).mp hdel with rfl | rfl
            · exact absurd rfl hu_spec.2.1
            · exact absurd rfl hu_spec.2.2
          · apply Finset.mem_union_left
            refine Finset.mem_biUnion.mpr ⟨w, hwA, Finset.mem_filter.mpr ⟨?_, hadjuw⟩⟩
            let uH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
              ⟨⟨u, hu_spec.2.2⟩, fun h ↦ hu_spec.1 (congrArg Subtype.val h)⟩
            have hcov : uH ∈ T.U₁ ∪ T.U₂ ∪ T.U₃ ∪ {T.u₁, T.u₂} := by rw [T.hU_cover]; exact Finset.mem_univ _
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hcov
            have hwH_ex : ∃ wH ∈ T.W₃, H.adj uH wH := by
              rcases Finset.mem_insert.mp (hA hwA) with rfl | hw_im
              · refine ⟨y, hy3, ?_⟩
                rw [bicBoth_adj_iff hdegW]
                simp [uH, y, hu_spec.2.1, hadjuw]
              · obtain ⟨wH, hwH, rfl⟩ := Finset.mem_image.mp hw_im
                refine ⟨wH, hwH, ?_⟩
                rw [bicBoth_adj_iff hdegW]
                change G.adj u wH.1.1 at hadjuw
                by_cases hbw : wH.1 = w₁
                · rw [hbw] at hadjuw; simp [uH, hbw, hu_spec.2.1, hadjuw]
                · simp [uH, hbw, hu_spec.2.1, hadjuw]
            obtain ⟨wH, hwH, hadjH⟩ := hwH_ex
            rcases hcov with ((h1 | h2) | h3) | (hS1 | hS2)
            · exact absurd hadjH (T.hno13 uH h1 wH hwH)
            · exact absurd hadjH (T.hno23 uH h2 wH hwH)
            · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨uH, h3, rfl⟩)
            · exact absurd (congrArg valU (hS1.trans hTu1)) hu_spec.2.1
            · exact Finset.mem_insert.mpr (Or.inl (congrArg valU hS2))
      have hle := (Finset.card_le_card hNB_sub).trans (Finset.card_union_le _ _)
      have h3 : ({u₀, u₁, u₂} : Finset U).card ≤ 3 := by
        calc ({u₀, u₁, u₂} : Finset U).card ≤ ({u₁, u₂} : Finset U).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({u₂} : Finset U).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ = 3 := by simp
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hAne]; simp
  have hHall_sub : ∀ s : Finset {w : W // w ∈ SW3_G},
      s.card ≤ (s.biUnion (fun w ↦ SU3_r.filter (fun u ↦ G.adj u w.val))).card := by
    intro s
    let A : Finset W := s.image Subtype.val
    have hA_sub : A ⊆ SW3_G := fun w hw ↦ by obtain ⟨w', _, rfl⟩ := Finset.mem_image.mp hw; exact w'.property
    have hA_card : A.card = s.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hbi : A.biUnion (fun w ↦ SU3_r.filter (fun u ↦ G.adj u w)) =
        s.biUnion (fun w ↦ SU3_r.filter (fun u ↦ G.adj u w.val)) := by
      ext u; simp [A]
    rw [← hA_card, ← hbi]; exact hHall A hA_sub
  obtain ⟨g, hg_inj, hg_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun (w : {w : W // w ∈ SW3_G}) ↦ SU3_r.filter (fun u ↦ G.adj u w.val))).mp hHall_sub
  let gFun : {w : W // w ∈ SW3_G} → {u : U // u ∈ SU3_r} :=
    fun w ↦ ⟨g w, (Finset.mem_filter.mp (hg_mem w)).1⟩
  have hgFun_inj : Function.Injective gFun := fun a b hab ↦ hg_inj (congrArg Subtype.val hab)
  have hgFun_bij : Function.Bijective gFun := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hgFun_inj, by simp [hcard_eq]⟩
  have hM₃r_ex : ∃ M₃r : {u : U // u ∈ SU3_r} ≃ {w : W // w ∈ SW3_G}, ∀ u, G.adj u.val (M₃r u).val := by
    refine ⟨(Equiv.ofBijective gFun hgFun_bij).symm, fun u ↦ ?_⟩
    have h1 := (Finset.mem_filter.mp (hg_mem ((Equiv.ofBijective gFun hgFun_bij).symm u))).2
    have h2 : g ((Equiv.ofBijective gFun hgFun_bij).symm u) = u.val :=
      congrArg Subtype.val ((Equiv.ofBijective gFun hgFun_bij).apply_symm_apply u)
    rwa [h2] at h1
  obtain ⟨M₃r, hM₃r⟩ := hM₃r_ex
  let f₃ : U → W := fun u ↦ if hu : u ∈ SU3_r then (M₃r ⟨u, hu⟩).val else w₀
  have hf₃ : ∀ u (hu : u ∈ SU3_r), f₃ u = (M₃r ⟨u, hu⟩).val := fun u hu ↦ dite_eq_left hu
  -- 2. Starting vertices s_a = M₃r⁻¹ w₁.1, s_b = M₃r⁻¹ w₂.1
  have hw1_SW3 : w₁.1 ∈ SW3_G := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨y, hy3, rfl⟩)
  have hw2_SW3 : w₂.1 ∈ SW3_G := Finset.mem_insert_self _ _
  let sa_sub := M₃r.symm ⟨w₁.1, hw1_SW3⟩
  let sb_sub := M₃r.symm ⟨w₂.1, hw2_SW3⟩
  have hfa : f₃ sa_sub.val = w₁.1 := by rw [hf₃ _ sa_sub.property]; exact congrArg Subtype.val (M₃r.apply_symm_apply _)
  have hfb : f₃ sb_sub.val = w₂.1 := by rw [hf₃ _ sb_sub.property]; exact congrArg Subtype.val (M₃r.apply_symm_apply _)
  have hsa_ne_sb : sa_sub.val ≠ sb_sub.val := fun h ↦ by
    have : w₁.1 = w₂.1 := hfa.symm.trans ((congrArg f₃ h).trans hfb)
    exact hdegU.1 (Subtype.ext this)
  have hu0_w1 : G.adj u₀ w₁.1 := by
    have h := (hdegU.2 w₁).mpr (Or.inl rfl)
    simp only [bicontractW, deleteEdge, u0_ne_u1_of_degW hdegW, ↓reduceIte] at h
    exact h.1
  have hu0_w2 : G.adj u₀ w₂.1 := by
    have h := (hdegU.2 w₂).mpr (Or.inr rfl)
    simp only [bicontractW, deleteEdge, u0_ne_u1_of_degW hdegW, ↓reduceIte] at h
    exact h.1
  let S_start : Finset U := ({sa_sub.val, sb_sub.val} : Finset U).filter (· ∈ SU3)
  have hS_start_ne : S_start.Nonempty := by
    by_cases ha : sa_sub.val ∈ SU3
    · exact ⟨sa_sub.val, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, ha⟩⟩
    · have ha_eq : sa_sub.val = T.u₂.1.1 := (Finset.mem_insert.mp sa_sub.property).resolve_right ha
      have hb : sb_sub.val ∈ SU3 := (Finset.mem_insert.mp sb_sub.property).resolve_left (fun h ↦ hsa_ne_sb (ha_eq.trans h.symm))
      exact ⟨sb_sub.val, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hb⟩⟩
  let R : Finset U := SU3.filter fun v ↦ ∃ s ∈ S_start, ∃ L : List U, ∃ hL : FinChain G f₃ SU3 s L,
    L[L.length - 1]'(Nat.sub_lt hL.hne zero_lt_one) = v
  have hS_sub_R : S_start ⊆ R := by
    intro s hs
    have hs_SU3 : s ∈ SU3 := (Finset.mem_filter.mp hs).2
    refine Finset.mem_filter.mpr ⟨hs_SU3, s, hs, [s], ⟨by simp, by simp, by simp,
      fun z hz ↦ by rw [List.mem_singleton.mp hz]; exact hs_SU3, fun i hi ↦ by simp at hi⟩, by simp⟩
  have hR_cl : ∀ u ∈ R, ∀ v ∈ SU3, G.adj u (f₃ v) → v ∈ R := by
    intro u hu v hv hadjuv
    obtain ⟨_, s, hs, L, hL, hlast⟩ := Finset.mem_filter.mp hu
    by_cases hvL : v ∈ L
    · have hi : L.idxOf v < L.length := List.idxOf_lt_length_iff.mpr hvL
      let L' := L.take (L.idxOf v + 1)
      have hL'len : L'.length = L.idxOf v + 1 := by simp [L', List.length_take]; omega
      refine Finset.mem_filter.mpr ⟨hv, s, hs, L', ?_, ?_⟩
      · refine ⟨hL.nodup.take, by omega, ?_, fun z hz ↦ hL.mem_S z (List.mem_of_mem_take hz), ?_⟩
        · simp [L', List.getElem_take]; exact hL.head_eq
        · intro k hk; have hk' : k + 1 < L.length := by omega
          simpa [L', List.getElem_take] using hL.step k hk'
      · have : L'[L'.length - 1]'(by omega) = L[L.idxOf v]'hi := by simp [L', hL'len, List.getElem_take]
        rw [this]; exact List.getElem_idxOf hi
    · let L' := L ++ [v]
      have hL'len : L'.length = L.length + 1 := by simp [L']
      refine Finset.mem_filter.mpr ⟨hv, s, hs, L', ?_, ?_⟩
      · refine ⟨List.nodup_append.mpr ⟨hL.nodup, List.nodup_singleton v, fun a ha b hb ↦ by
            rw [List.mem_singleton.mp hb]; exact fun h ↦ hvL (h ▸ ha)⟩, by omega, ?_, ?_, ?_⟩
        · rw [List.getElem_append_left hL.hne]; exact hL.head_eq
        · intro z hz
          rcases List.mem_append.mp hz with h | h
          · exact hL.mem_S z h
          · rw [List.mem_singleton.mp h]; exact hv
        · intro k hk
          by_cases hkl : k + 1 < L.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hkl]
            exact hL.step k hkl
          · have hk_eq : k = L.length - 1 := by omega
            have h1 : L'[k]'(by omega) = L[L.length - 1]'(Nat.sub_lt hL.hne zero_lt_one) := by
              rw [List.getElem_append_left (by omega)]; congr 1
            have h2 : L'[k + 1]'hk = v := by
              have : k + 1 = L.length := by omega
              simp [L', this]
            rw [h1, h2, hlast]; exact hadjuv
      · simp [L']
  let RH : Finset {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := T.U₃.filter (fun u ↦ valU u ∈ R)
  have hRH_card : RH.card = R.card := by
    have h1 : RH.image valU = R := by
      ext u; simp only [RH, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨uH, ⟨_, huR⟩, rfl⟩; exact huR
      · intro huR
        obtain ⟨uH, huH, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp huR).1
        exact ⟨uH, ⟨huH, huR⟩, rfl⟩
    rw [← h1, Finset.card_image_of_injective _ hvalU_inj]
  have hRH_ne : RH.Nonempty := by
    obtain ⟨s, hs⟩ := hS_start_ne
    have : 0 < RH.card := by rw [hRH_card]; exact Finset.card_pos.mpr ⟨s, hS_sub_R hs⟩
    exact Finset.card_pos.mp this
  have hRH_le : RH.card + 2 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := by
    have hsub : RH ⊆ T.U₃ := Finset.filter_subset _ _
    have hdisj : Disjoint RH ({T.u₁, T.u₂} : Finset _) :=
      Disjoint.mono_left hsub (Disjoint.mono_left Finset.subset_union_right T.hU_disjS)
    have hle := Finset.card_le_univ (RH ∪ {T.u₁, T.u₂})
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair T.hu] at hle
    exact hle
  have hNH_card : RH.card + 2 ≤ (Finset.univ.filter (fun w ↦ ∃ u ∈ RH, H.adj u w)).card :=
    hHbr.2 RH hRH_ne hRH_le
  let projW : W → {w : {w : W // w ≠ w₀} // w ≠ w₂} := fun w ↦
    if hw : w ∈ T.W₃.image valW then (Finset.mem_image.mp hw).choose else y
  have hprojW_valW : ∀ wH ∈ T.W₃, projW (valW wH) = wH := by
    intro wH hwH
    have hm : valW wH ∈ T.W₃.image valW := Finset.mem_image.mpr ⟨wH, hwH, rfl⟩
    simp only [projW, hm, ↓reduceDIte]
    exact hvalW_inj (Finset.mem_image.mp hm).choose_spec.2
  have hprojW_w1 : projW w₁.1 = y := hprojW_valW y hy3
  have hprojW_w2 : projW w₂.1 = y := by simp only [projW, hw2_not_SW3, ↓reduceDIte]
  let MR_plus : Finset U := insert T.u₂.1.1 R
  let MRH : Finset {w : {w : W // w ≠ w₀} // w ≠ w₂} := MR_plus.image (fun u ↦ projW (f₃ u))
  have hsa_MR : sa_sub.val ∈ MR_plus := by
    rcases Finset.mem_insert.mp sa_sub.property with h | h
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert_of_mem (hS_sub_R (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, h⟩))
  have hsb_MR : sb_sub.val ∈ MR_plus := by
    rcases Finset.mem_insert.mp sb_sub.property with h | h
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert_of_mem (hS_sub_R (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h⟩))
  have hMRH_card : MRH.card ≤ R.card := by
    have hMR_eq : MRH = (MR_plus.erase sb_sub.val).image (fun u ↦ projW (f₃ u)) := by
      ext w; simp only [MRH, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨u, hu, rfl⟩
        by_cases hub : u = sb_sub.val
        · refine ⟨sa_sub.val, ⟨hsa_ne_sb, hsa_MR⟩, ?_⟩
          rw [hub, hfa, hfb, hprojW_w1, hprojW_w2]
        · exact ⟨u, ⟨hub, hu⟩, rfl⟩
      · rintro ⟨u, ⟨_, hu⟩, rfl⟩; exact ⟨u, hu, rfl⟩
    rw [hMR_eq]
    have hTu2_not_R : T.u₂.1.1 ∉ R := fun h ↦ hTu2_not_SU3 (Finset.mem_filter.mp h).1
    have hcard_er : (MR_plus.erase sb_sub.val).card = R.card := by
      rw [Finset.card_erase_of_mem hsb_MR, Finset.card_insert_of_notMem hTu2_not_R]; omega
    exact Finset.card_image_le.trans (le_of_eq hcard_er)
  have hNH_sub : Finset.univ.filter (fun w ↦ ∃ u ∈ RH, H.adj u w) ⊆ MRH ∪ {T.w₁, T.w₂} := by
    intro w hw
    obtain ⟨uH, huH_RH, hadjH⟩ := (Finset.mem_filter.mp hw).2
    have huH_U3 : uH ∈ T.U₃ := (Finset.mem_filter.mp huH_RH).1
    have huR : valU uH ∈ R := (Finset.mem_filter.mp huH_RH).2
    have hu1_ne : uH.1.1 ≠ u₁ := fun h ↦ Finset.disjoint_left.mp T.hU_disjS (show uH ∈ _ by simp [huH_U3])
      (by have : uH = T.u₁ := hTu1.symm ▸ Subtype.ext (Subtype.ext h); simp [this])
    have hw_cov : w ∈ T.W₁ ∪ T.W₂ ∪ T.W₃ ∪ {T.w₁, T.w₂} := by rw [T.hW_cover]; exact Finset.mem_univ w
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw_cov
    rcases hw_cov with ((hw1 | hw2) | hw3) | (rfl | rfl)
    · exact absurd hadjH (T.hno31 uH huH_U3 w hw1)
    · exact absurd hadjH (T.hno32 uH huH_U3 w hw2)
    · apply Finset.mem_union_left
      rw [bicBoth_adj_iff hdegW] at hadjH
      by_cases hbw : w.1 = w₁
      · have hwy : w = y := Subtype.ext hbw
        rw [hwy]
        refine Finset.mem_image.mpr ⟨sa_sub.val, hsa_MR, ?_⟩
        rw [hfa, hprojW_w1]
      · simp only [hu1_ne, hbw, ↓reduceIte] at hadjH
        let v_sub := M₃r.symm ⟨valW w, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨w, hw3, rfl⟩)⟩
        have hfv : f₃ v_sub.val = valW w := by rw [hf₃ _ v_sub.property]; exact congrArg Subtype.val (M₃r.apply_symm_apply _)
        have hv_MR : v_sub.val ∈ MR_plus := by
          rcases Finset.mem_insert.mp v_sub.property with h | h
          · exact Finset.mem_insert.mpr (Or.inl h)
          · exact Finset.mem_insert_of_mem (hR_cl _ huR _ h (hfv.symm ▸ hadjH))
        exact Finset.mem_image.mpr ⟨v_sub.val, hv_MR, by rw [hfv, hprojW_valW w hw3]⟩
    · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hTw1_in : T.w₁ ∈ Finset.univ.filter (fun w ↦ ∃ u ∈ RH, H.adj u w) := by
    by_contra hnot
    have hsub' : Finset.univ.filter (fun w ↦ ∃ u ∈ RH, H.adj u w) ⊆ MRH ∪ {T.w₂} := by
      intro w hw
      rcases Finset.mem_union.mp (hNH_sub hw) with h | h
      · exact Finset.mem_union_left _ h
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl
        · exact absurd hw hnot
        · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    have hle := (Finset.card_le_card hsub').trans (Finset.card_union_le _ _)
    simp only [Finset.card_singleton] at hle
    omega
  have hTw2_in : T.w₂ ∈ Finset.univ.filter (fun w ↦ ∃ u ∈ RH, H.adj u w) := by
    by_contra hnot
    have hsub' : Finset.univ.filter (fun w ↦ ∃ u ∈ RH, H.adj u w) ⊆ MRH ∪ {T.w₁} := by
      intro w hw
      rcases Finset.mem_union.mp (hNH_sub hw) with h | h
      · exact Finset.mem_union_left _ h
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl
        · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
        · exact absurd hw hnot
    have hle := (Finset.card_le_card hsub').trans (Finset.card_union_le _ _)
    simp only [Finset.card_singleton] at hle
    omega
  obtain ⟨u1H, hu1H_RH, hadj1H⟩ := (Finset.mem_filter.mp hTw1_in).2
  have hu1_G : G.adj (valU u1H) T.w₁.1.1 := by
    rw [bicBoth_adj_iff hdegW] at hadj1H
    have hu1_ne : u1H.1.1 ≠ u₁ := fun h ↦ Finset.disjoint_left.mp T.hU_disjS (show u1H ∈ _ by simp [(Finset.mem_filter.mp hu1H_RH).1])
      (by have : u1H = T.u₁ := hTu1.symm ▸ Subtype.ext (Subtype.ext h); simp [this])
    have hw1_ne : T.w₁.1 ≠ w₁ := fun h ↦ hy_notw1 (Subtype.ext h)
    simpa [valU, hu1_ne, hw1_ne] using hadj1H
  obtain ⟨_, s₁, hs₁, L₁, hL₁, hL₁_last⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hu1H_RH).2
  obtain ⟨u2H, hu2H_RH, hadj2H⟩ := (Finset.mem_filter.mp hTw2_in).2
  have hu2_G : G.adj (valU u2H) T.w₂.1.1 := by
    rw [bicBoth_adj_iff hdegW] at hadj2H
    have hu2_ne : u2H.1.1 ≠ u₁ := fun h ↦ Finset.disjoint_left.mp T.hU_disjS (show u2H ∈ _ by simp [(Finset.mem_filter.mp hu2H_RH).1])
      (by have : u2H = T.u₁ := hTu1.symm ▸ Subtype.ext (Subtype.ext h); simp [this])
    have hw2_ne : T.w₂.1 ≠ w₁ := fun h ↦ hy_notw2 (Subtype.ext h)
    simpa [valU, hu2_ne, hw2_ne] using hadj2H
  obtain ⟨_, s₂, hs₂, L₂, hL₂, hL₂_last⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hu2H_RH).2
  have hu0_f3_s : ∀ s ∈ S_start, G.adj u₀ (f₃ s) := by
    intro s hs
    have hmem := (Finset.mem_filter.mp hs).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · rw [hfa]; exact hu0_w1
    · rw [hfb]; exact hu0_w2
  by_cases hinter : ∃ v, v ∈ L₁ ∧ v ∈ L₂
  · obtain ⟨z, Q, P₁', P₂', hQ, hQ_last, hP1_prop, hP2_prop, hAlt1, hAlt2⟩ :=
      split_two_finChains_inter hL₁ hL₂ (hL₁_last.symm ▸ hu1_G) (hL₂_last.symm ▸ hu2_G) hinter
    have hz_SU3 : z ∈ SU3 := hQ_last ▸ hQ.mem_S _ (List.getElem_mem _)
    have hz_ne_u0 : z ≠ u₀ := fun h ↦ hu0_not_SU3_r (h ▸ Finset.mem_insert_of_mem hz_SU3)
    have hQ_r : FinChain G f₃ SU3_r s₁ Q :=
      ⟨hQ.nodup, hQ.hne, hQ.head_eq, fun v hv ↦ Finset.mem_insert_of_mem (hQ.mem_S v hv), hQ.step⟩
    obtain ⟨M_sh, hM_sh, f', hf', L_rev, hagree, hLrev_prop, hAlt0⟩ :=
      shift_matching_along_finChain M₃r hM₃r f₃ hf₃ hu0_not_SU3_r hadj hQ_r hQ_last (hu0_f3_s s₁ hs₁)
    have hset_eq : (insert u₀ SU3_r).erase z = insert u₀ (SU3_r.erase z) :=
      Finset.erase_insert_of_ne hz_ne_u0.symm
    let eEq : {u : U // u ∈ (insert u₀ SU3_r).erase z} ≃ {u : U // u ∈ insert u₀ (SU3_r.erase z)} :=
      Equiv.subtypeEquivRight (fun u ↦ by rw [hset_eq])
    let M₃' := eEq.trans M_sh
    have hM₃' : ∀ u, G.adj u.val (M₃' u).val := fun u ↦ hM_sh (eEq u)
    have hf₃' : ∀ u (hu : u ∈ (insert u₀ SU3_r).erase z), f' u = (M₃' ⟨u, hu⟩).val := fun u hu ↦ by
      have hu' : u ∈ insert u₀ (SU3_r.erase z) := hset_eq ▸ hu
      exact hf' u hu'
    have htr : ∀ {t : W} {L : List U}, (∀ v ∈ L, v ∈ SU3 ∧ v ∉ Q) →
        AltChain G f₃ z t L → AltChain G f' z t L := by
      intro t L hsub hch
      refine ⟨hch.nodup, hch.empty_adj, ?_, ?_, hch.last_adj⟩
      · intro hpos
        have hm := hsub _ (List.getElem_mem hpos)
        rw [(hagree _ (Finset.mem_insert_of_mem hm.1) hm.2).1]; exact hch.head_adj hpos
      · intro k hk
        have hm := hsub _ (List.getElem_mem hk)
        rw [(hagree _ (Finset.mem_insert_of_mem hm.1) hm.2).1]; exact hch.mid_adj k hk
    have hAlt1' : AltChain G f' z T.w₁.1.1 P₁' := htr hP1_prop hAlt1
    have hAlt2' : AltChain G f' z T.w₂.1.1 P₂' := htr (fun v hv ↦ ⟨(hP2_prop v hv).1, (hP2_prop v hv).2.1⟩) hAlt2
    refine ⟨z, Finset.mem_insert_of_mem hz_SU3, M₃', hM₃', f', hf₃', L_rev, P₁', P₂',
      fun v hv ↦ hset_eq.symm ▸ (hLrev_prop v hv).1,
      fun v hv ↦ hset_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨fun h ↦ (hP1_prop v hv).2 (h ▸ hQ_last ▸ List.getElem_mem _), Finset.mem_insert_of_mem (hP1_prop v hv).1⟩),
      fun v hv ↦ hset_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨fun h ↦ (hP2_prop v hv).2.1 (h ▸ hQ_last ▸ List.getElem_mem _), Finset.mem_insert_of_mem (hP2_prop v hv).1⟩),
      hAlt0, hAlt1', hAlt2', ?_, ?_, fun v hv1 hv2 ↦ (hP2_prop v hv2).2.2 hv1⟩
    · intro v hv0 hv1
      rcases (hLrev_prop v hv0).2 with rfl | hvQ
      · exact hu0_not_SU3_r (Finset.mem_insert_of_mem (hP1_prop _ hv1).1)
      · exact (hP1_prop v hv1).2 hvQ
    · intro v hv0 hv2
      rcases (hLrev_prop v hv0).2 with rfl | hvQ
      · exact hu0_not_SU3_r (Finset.mem_insert_of_mem (hP2_prop _ hv2).1)
      · exact (hP2_prop v hv2).2.1 hvQ
  · have hset_eq : (insert u₀ SU3_r).erase u₀ = SU3_r := Finset.erase_insert hu0_not_SU3_r
    let eEq : {u : U // u ∈ (insert u₀ SU3_r).erase u₀} ≃ {u : U // u ∈ SU3_r} :=
      Equiv.subtypeEquivRight (fun u ↦ by rw [hset_eq])
    let M₃' := eEq.trans M₃r
    have hM₃' : ∀ u, G.adj u.val (M₃' u).val := fun u ↦ hM₃r (eEq u)
    have hf₃' : ∀ u (hu : u ∈ (insert u₀ SU3_r).erase u₀), f₃ u = (M₃' ⟨u, hu⟩).val := fun u hu ↦ by
      have hu' : u ∈ SU3_r := hset_eq ▸ hu
      exact hf₃ u hu'
    have hAlt0 : AltChain G f₃ u₀ w₀ [] := ⟨List.nodup_nil, fun _ ↦ hadj, by simp, by simp, by simp⟩
    have hAlt1 : AltChain G f₃ u₀ T.w₁.1.1 L₁ := by
      refine ⟨hL₁.nodup, fun h0 ↦ absurd h0 (Nat.ne_of_gt hL₁.hne), ?_, hL₁.step, ?_⟩
      · intro _; rw [hL₁.head_eq]; exact hu0_f3_s s₁ hs₁
      · intro _; exact hL₁_last.symm ▸ hu1_G
    have hAlt2 : AltChain G f₃ u₀ T.w₂.1.1 L₂ := by
      refine ⟨hL₂.nodup, fun h0 ↦ absurd h0 (Nat.ne_of_gt hL₂.hne), ?_, hL₂.step, ?_⟩
      · intro _; rw [hL₂.head_eq]; exact hu0_f3_s s₂ hs₂
      · intro _; exact hL₂_last.symm ▸ hu2_G
    refine ⟨u₀, Finset.mem_insert_self _ _, M₃', hM₃', f₃, hf₃', [], L₁, L₂,
      by simp,
      fun v hv ↦ hset_eq.symm ▸ Finset.mem_insert_of_mem (hL₁.mem_S v hv),
      fun v hv ↦ hset_eq.symm ▸ Finset.mem_insert_of_mem (hL₂.mem_S v hv),
      hAlt0, hAlt1, hAlt2, by simp, by simp, fun v hv1 hv2 ↦ hinter ⟨v, hv1, hv2⟩⟩


/-- **Contradiction 2 (One cut vertex):** When `T.u₁ = x`, `y ∈ T.W₃`, `u₁` has a neighbor in `T.W₁`,
and `u₂` has a neighbor in `T.W₂`, `G` contains a `K_{3,3}` matching minor, contradicting `hpf`. -/
theorem hcontra_oneCut {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂}
    {w₁ w₂ : {w : W // w ≠ w₀}}
    (_h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (T : Trisector (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hm1 : HasMatchingMinor T.piece1 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hm2 : HasMatchingMinor T.piece2 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (_hm3 : HasMatchingMinor T.piece3 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hTu1 : T.u₁ = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩)
    (hy3 : (⟨w₁, hdegU.1⟩ : {w : {w : W // w ≠ w₀} // w ≠ w₂}) ∈ T.W₃)
    (h11 : ∃ w ∈ T.W₁, G.adj u₁ w.1.1)
    (h22 : ∃ w ∈ T.W₂, G.adj u₂ w.1.1) : False := by
  classical
  let valU : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} → U := fun u ↦ u.1.1
  let valW : {w : {w : W // w ≠ w₀} // w ≠ w₂} → W := fun w ↦ w.1.1
  have hvalU_inj : Function.Injective valU := fun a b h ↦ Subtype.ext (Subtype.ext h)
  have hvalW_inj : Function.Injective valW := fun a b h ↦ Subtype.ext (Subtype.ext h)
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  have hy_not1 : y ∉ T.W₁ := fun h ↦ Finset.disjoint_left.mp T.hW_disj13 h hy3
  have hy_not2 : y ∉ T.W₂ := fun h ↦ Finset.disjoint_left.mp T.hW_disj23 h hy3
  have hy_notw1 : T.w₁ ≠ y := fun h ↦ Finset.disjoint_left.mp T.hW_disjS (Finset.mem_union_right _ hy3)
    (by change y ∈ _; rw [← h]; exact Finset.mem_insert_self _ _)
  have hy_notw2 : T.w₂ ≠ y := fun h ↦ Finset.disjoint_left.mp T.hW_disjS (Finset.mem_union_right _ hy3)
    (by change y ∈ _; rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  -- 1. Extract branch vertices & shifted matchings on Sides 1, 2, 3
  obtain ⟨z₁, hz1_mem, M₁', hM₁', f₁', hf₁', L1_0, L1_1, L1_2,
    hL1_0_sub, hL1_1_sub, hL1_2_sub, hch1_0, hch1_1, hch1_2, hd1_01, hd1_02, hd1_12⟩ :=
    side_branch_oneCut hadj hdegW hdegU hGbr hpf hHbr T hm1 hTu1 hy_not1 hy_notw1 hy_notw2 (Or.inl rfl) h11
  obtain ⟨z₂, hz2_mem, M₂', hM₂', f₂', hf₂', L2_0, L2_1, L2_2,
    hL2_0_sub, hL2_1_sub, hL2_2_sub, hch2_0, hch2_1, hch2_2, hd2_01, hd2_02, hd2_12⟩ :=
    side_branch_oneCut hadj hdegW hdegU hGbr hpf hHbr T.rot hm2 hTu1 hy_not2 hy_notw1 hy_notw2 (Or.inr rfl) h22
  obtain ⟨z₃, hz3_mem, M₃', hM₃', f₃', hf₃', L3_0, L3_1, L3_2,
    hL3_0_sub, hL3_1_sub, hL3_2_sub, hch3_0, hch3_1, hch3_2, hd3_01, hd3_02, hd3_12⟩ :=
    side3_branch_oneCut hGbr hadj hdegW hdegU hHbr T hTu1 hy3
  -- 2. Define the 3×3 branch sets ιU = {z₁, z₂, z₃}, ιW = {w₀, T.w₁.1.1, T.w₂.1.1}
  let ιU : Fin 3 → U := ![z₁, z₂, z₃]
  let ιW : Fin 3 → W := ![w₀, T.w₁.1.1, T.w₂.1.1]
  have hz1_ne_z2 : z₁ ≠ z₂ := by
    intro h
    obtain ⟨u1, hu1, hv1⟩ := Finset.mem_image.mp hz1_mem
    obtain ⟨u2, hu2, hv2⟩ := Finset.mem_image.mp hz2_mem
    exact Finset.disjoint_left.mp T.hU_disj12 hu1 (hvalU_inj (hv1.trans (h.trans hv2.symm)) ▸ hu2)
  have hz1_ne_z3 : z₁ ≠ z₃ := by
    intro h
    obtain ⟨u1, hu1, hv1⟩ := Finset.mem_image.mp hz1_mem
    rcases Finset.mem_insert.mp hz3_mem with hz3_u0 | hz3_U3
    · exact u1.2 (Subtype.ext (hv1.trans (h.trans hz3_u0)))
    · obtain ⟨u3, hu3, hv3⟩ := Finset.mem_image.mp hz3_U3
      exact Finset.disjoint_left.mp T.hU_disj13 hu1 (hvalU_inj (hv1.trans (h.trans hv3.symm)) ▸ hu3)
  have hz2_ne_z3 : z₂ ≠ z₃ := by
    intro h
    obtain ⟨u2, hu2, hv2⟩ := Finset.mem_image.mp hz2_mem
    rcases Finset.mem_insert.mp hz3_mem with hz3_u0 | hz3_U3
    · exact u2.2 (Subtype.ext (hv2.trans (h.trans hz3_u0)))
    · obtain ⟨u3, hu3, hv3⟩ := Finset.mem_image.mp hz3_U3
      exact Finset.disjoint_left.mp T.hU_disj23 hu2 (hvalU_inj (hv2.trans (h.trans hv3.symm)) ▸ hu3)
  have hιU_inj : Function.Injective ιU := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [ιU] at hab ⊢
    · exact absurd hab hz1_ne_z2
    · exact absurd hab hz1_ne_z3
    · exact absurd hab.symm hz1_ne_z2
    · exact absurd hab hz2_ne_z3
    · exact absurd hab.symm hz1_ne_z3
    · exact absurd hab.symm hz2_ne_z3
  have hιW_inj : Function.Injective ιW := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [ιW] at hab ⊢
    · exact absurd hab.symm T.w₁.1.2
    · exact absurd hab.symm T.w₂.1.2
    · exact absurd hab T.w₁.1.2
    · exact absurd (hvalW_inj hab) T.hw
    · exact absurd hab T.w₂.1.2
    · exact absurd (hvalW_inj hab.symm) T.hw
  -- 3. Partition U \ range ιU and W \ range ιW into the 3 disjoint matched blocks
  let SU1' := insert u₁ ((T.U₁.image valU).erase z₁)
  let SU2' := insert u₂ ((T.U₂.image valU).erase z₂)
  let SU3' := (insert u₀ (insert T.u₂.1.1 (T.U₃.image valU))).erase z₃
  let SW1 := T.W₁.image valW
  let SW2 := T.W₂.image valW
  let SW3 := insert w₂.1 (T.W₃.image valW)
  have hu1_not_U : ∀ S : Finset {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩},
      Disjoint S ({T.u₁, T.u₂} : Finset _) → u₁ ∉ S.image valU := by
    intro S hS hm
    obtain ⟨uH, huH, heq⟩ := Finset.mem_image.mp hm
    exact Finset.disjoint_left.mp hS huH (by have : uH = T.u₁ := hTu1.symm ▸ Subtype.ext (Subtype.ext heq); simp [this])
  have hu2_not_U : ∀ S : Finset {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}, u₂ ∉ S.image valU := by
    intro S hm; obtain ⟨uH, _, heq⟩ := Finset.mem_image.mp hm; exact uH.1.2 heq
  have hu0_not_U : ∀ S : Finset {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}, u₀ ∉ S.image valU := by
    intro S hm; obtain ⟨uH, _, heq⟩ := Finset.mem_image.mp hm; exact uH.2 (Subtype.ext heq)
  have hdisjU_12 : Disjoint SU1' SU2' := by
    rw [Finset.disjoint_left]; intro u h1 h2
    rcases Finset.mem_insert.mp h1 with rfl | h1'
    · rcases Finset.mem_insert.mp h2 with h | h2'
      · exact hdegW.1 h
      · exact hu1_not_U T.U₂ (Disjoint.mono_left (Finset.subset_union_right.trans Finset.subset_union_left) T.hU_disjS) (Finset.mem_of_mem_erase h2')
    · rcases Finset.mem_insert.mp h2 with heq | h2'
      · obtain ⟨uH1, _, hv1⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h1')
        exact uH1.1.2 (hv1.trans heq)
      · obtain ⟨uH1, huH1, hv1⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h1')
        obtain ⟨uH2, huH2, hv2⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h2')
        exact Finset.disjoint_left.mp T.hU_disj12 huH1 (hvalU_inj (hv1.trans hv2.symm) ▸ huH2)
  have hdisjU_13 : Disjoint SU1' SU3' := by
    rw [Finset.disjoint_left]; intro u h1 h3
    have h3' := Finset.mem_of_mem_erase h3
    rcases Finset.mem_insert.mp h1 with rfl | h1'
    · rcases Finset.mem_insert.mp h3' with h | h3''
      · exact u0_ne_u1_of_degW hdegW h.symm
      · rcases Finset.mem_insert.mp h3'' with h | h3'''
        · exact T.hu (hTu1.trans (Subtype.ext (Subtype.ext h)))
        · exact hu1_not_U T.U₃ (Disjoint.mono_left Finset.subset_union_right T.hU_disjS) h3'''
    · rcases Finset.mem_insert.mp h3' with heq | h3''
      · obtain ⟨uH1, _, hv1⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h1')
        exact uH1.2 (Subtype.ext (hv1.trans heq))
      · rcases Finset.mem_insert.mp h3'' with heq | h3'''
        · obtain ⟨uH1, huH1, hv1⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h1')
          exact Finset.disjoint_left.mp T.hU_disjS (show uH1 ∈ _ by simp [huH1]) (by have : uH1 = T.u₂ := hvalU_inj (hv1.trans heq); simp [this])
        · obtain ⟨uH1, huH1, hv1⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h1')
          obtain ⟨uH3, huH3, hv3⟩ := Finset.mem_image.mp h3'''
          exact Finset.disjoint_left.mp T.hU_disj13 huH1 (hvalU_inj (hv1.trans hv3.symm) ▸ huH3)
  have hdisjU_23 : Disjoint SU2' SU3' := by
    rw [Finset.disjoint_left]; intro u h2 h3
    have h3' := Finset.mem_of_mem_erase h3
    rcases Finset.mem_insert.mp h2 with heq | h2'
    · rcases Finset.mem_insert.mp h3' with h | h3''
      · exact hu₀ (h.symm.trans heq)
      · rcases Finset.mem_insert.mp h3'' with h | h3'''
        · exact T.u₂.1.2 (h.symm.trans heq)
        · obtain ⟨uH3, _, hv3⟩ := Finset.mem_image.mp h3'''
          exact uH3.1.2 (hv3.trans heq)
    · rcases Finset.mem_insert.mp h3' with heq | h3''
      · obtain ⟨uH2, _, hv2⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h2')
        exact uH2.2 (Subtype.ext (hv2.trans heq))
      · rcases Finset.mem_insert.mp h3'' with heq | h3'''
        · obtain ⟨uH2, huH2, hv2⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h2')
          exact Finset.disjoint_left.mp T.hU_disjS (show uH2 ∈ _ by simp [huH2]) (by have : uH2 = T.u₂ := hvalU_inj (hv2.trans heq); simp [this])
        · obtain ⟨uH2, huH2, hv2⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h2')
          obtain ⟨uH3, huH3, hv3⟩ := Finset.mem_image.mp h3'''
          exact Finset.disjoint_left.mp T.hU_disj23 huH2 (hvalU_inj (hv2.trans hv3.symm) ▸ huH3)
  have hdisjW_12 : Disjoint SW1 SW2 := by
    rw [Finset.disjoint_left]; intro w h1 h2
    obtain ⟨wH1, hwH1, hv1⟩ := Finset.mem_image.mp h1
    obtain ⟨wH2, hwH2, hv2⟩ := Finset.mem_image.mp h2
    exact Finset.disjoint_left.mp T.hW_disj12 hwH1 (hvalW_inj (hv1.trans hv2.symm) ▸ hwH2)
  have hdisjW_13 : Disjoint SW1 SW3 := by
    rw [Finset.disjoint_left]; intro w h1 h3
    obtain ⟨wH1, hwH1, hv1⟩ := Finset.mem_image.mp h1
    rcases Finset.mem_insert.mp h3 with h | h3'
    · exact wH1.2 (Subtype.ext (hv1.trans h))
    · obtain ⟨wH3, hwH3, hv3⟩ := Finset.mem_image.mp h3'
      exact Finset.disjoint_left.mp T.hW_disj13 hwH1 (hvalW_inj (hv1.trans hv3.symm) ▸ hwH3)
  have hdisjW_23 : Disjoint SW2 SW3 := by
    rw [Finset.disjoint_left]; intro w h2 h3
    obtain ⟨wH2, hwH2, hv2⟩ := Finset.mem_image.mp h2
    rcases Finset.mem_insert.mp h3 with h | h3'
    · exact wH2.2 (Subtype.ext (hv2.trans h))
    · obtain ⟨wH3, hwH3, hv3⟩ := Finset.mem_image.mp h3'
      exact Finset.disjoint_left.mp T.hW_disj23 hwH2 (hvalW_inj (hv2.trans hv3.symm) ▸ hwH3)
  have hU_rest : ∀ u : U, u ∉ Set.range ιU ↔ u ∈ SU1' ∨ u ∈ SU2' ∨ u ∈ SU3' := by
    intro u
    have hiff : u ∉ Set.range ιU ↔ z₁ ≠ u ∧ z₂ ≠ u ∧ z₃ ≠ u := by
      simp only [Set.mem_range, not_exists]
      exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨a, b, c⟩ i ↦ by fin_cases i <;> assumption⟩
    rw [hiff]
    constructor
    · rintro ⟨hz1, hz2, hz3⟩
      by_cases hu0 : u = u₀
      · exact Or.inr (Or.inr (Finset.mem_erase.mpr ⟨hz3.symm, by rw [hu0]; exact Finset.mem_insert_self _ _⟩))
      · by_cases hu2 : u = u₂
        · exact Or.inr (Or.inl (by rw [hu2]; exact Finset.mem_insert_self _ _))
        · let uH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u, hu2⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩
          have hcov : uH ∈ T.U₁ ∪ T.U₂ ∪ T.U₃ ∪ {T.u₁, T.u₂} := by rw [T.hU_cover]; exact Finset.mem_univ _
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hcov
          rcases hcov with ((h1 | h2) | h3) | (hS1 | hS2)
          · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hz1.symm, Finset.mem_image.mpr ⟨uH, h1, rfl⟩⟩))
          · exact Or.inr (Or.inl (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hz2.symm, Finset.mem_image.mpr ⟨uH, h2, rfl⟩⟩)))
          · exact Or.inr (Or.inr (Finset.mem_erase.mpr ⟨hz3.symm, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨uH, h3, rfl⟩))⟩))
          · exact Or.inl (by have : u = u₁ := congrArg valU (hS1.trans hTu1); rw [this]; exact Finset.mem_insert_self _ _)
          · exact Or.inr (Or.inr (Finset.mem_erase.mpr ⟨hz3.symm, Finset.mem_insert_of_mem (by have : u = T.u₂.1.1 := congrArg valU hS2; rw [this]; exact Finset.mem_insert_self _ _)⟩))
    · rintro (h1 | h2 | h3)
      · refine ⟨?_, ?_, ?_⟩
        · rcases Finset.mem_insert.mp h1 with rfl | h1'
          · exact fun h ↦ hu1_not_U T.U₁ (Disjoint.mono_left (Finset.subset_union_left.trans Finset.subset_union_left) T.hU_disjS) (h ▸ hz1_mem)
          · exact (Finset.mem_erase.mp h1').1.symm
        · intro h; rcases Finset.mem_insert.mp h1 with rfl | h1'
          · exact hu1_not_U T.U₂ (Disjoint.mono_left (Finset.subset_union_right.trans Finset.subset_union_left) T.hU_disjS) (h ▸ hz2_mem)
          · obtain ⟨uH1, huH1, hv1⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h1')
            obtain ⟨uH2, huH2, hv2⟩ := Finset.mem_image.mp hz2_mem
            exact Finset.disjoint_left.mp T.hU_disj12 huH1 (hvalU_inj (hv1.trans (h.symm.trans hv2.symm)) ▸ huH2)
        · intro h; rcases Finset.mem_insert.mp h1 with rfl | h1'
          · rcases Finset.mem_insert.mp hz3_mem with hz3_u0 | hz3_U3
            · exact u0_ne_u1_of_degW hdegW (hz3_u0.symm.trans h)
            · exact hu1_not_U T.U₃ (Disjoint.mono_left Finset.subset_union_right T.hU_disjS) (h ▸ hz3_U3)
          · obtain ⟨uH1, huH1, hv1⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h1')
            rcases Finset.mem_insert.mp hz3_mem with hz3_u0 | hz3_U3
            · exact uH1.2 (Subtype.ext (hv1.trans (h.symm.trans hz3_u0)))
            · obtain ⟨uH3, huH3, hv3⟩ := Finset.mem_image.mp hz3_U3
              exact Finset.disjoint_left.mp T.hU_disj13 huH1 (hvalU_inj (hv1.trans (h.symm.trans hv3.symm)) ▸ huH3)
      · refine ⟨?_, ?_, ?_⟩
        · intro h; rcases Finset.mem_insert.mp h2 with heq | h2'
          · obtain ⟨uH1, _, hv1⟩ := Finset.mem_image.mp hz1_mem
            exact uH1.1.2 (hv1.trans (h.trans heq))
          · obtain ⟨uH2, huH2, hv2⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h2')
            obtain ⟨uH1, huH1, hv1⟩ := Finset.mem_image.mp hz1_mem
            exact Finset.disjoint_left.mp T.hU_disj12 huH1 (hvalU_inj (hv1.trans (h.trans hv2.symm)) ▸ huH2)
        · rcases Finset.mem_insert.mp h2 with heq | h2'
          · intro h; obtain ⟨uH2, _, hv2⟩ := Finset.mem_image.mp hz2_mem
            exact uH2.1.2 (hv2.trans (h.trans heq))
          · exact (Finset.mem_erase.mp h2').1.symm
        · intro h; rcases Finset.mem_insert.mp h2 with heq | h2'
          · rcases Finset.mem_insert.mp hz3_mem with hz3_u0 | hz3_U3
            · exact hu₀ (hz3_u0.symm.trans (h.trans heq))
            · obtain ⟨uH3, _, hv3⟩ := Finset.mem_image.mp hz3_U3
              exact uH3.1.2 (hv3.trans (h.trans heq))
          · obtain ⟨uH2, huH2, hv2⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h2')
            rcases Finset.mem_insert.mp hz3_mem with hz3_u0 | hz3_U3
            · exact uH2.2 (Subtype.ext (hv2.trans (h.symm.trans hz3_u0)))
            · obtain ⟨uH3, huH3, hv3⟩ := Finset.mem_image.mp hz3_U3
              exact Finset.disjoint_left.mp T.hU_disj23 huH2 (hvalU_inj (hv2.trans (h.symm.trans hv3.symm)) ▸ huH3)
      · have h3' := Finset.mem_of_mem_erase h3
        refine ⟨?_, ?_, (Finset.mem_erase.mp h3).1.symm⟩
        · intro h; rcases Finset.mem_insert.mp h3' with heq | h3''
          · obtain ⟨uH1, _, hv1⟩ := Finset.mem_image.mp hz1_mem
            exact uH1.2 (Subtype.ext (hv1.trans (h.trans heq)))
          · rcases Finset.mem_insert.mp h3'' with heq | h3'''
            · obtain ⟨uH1, huH1, hv1⟩ := Finset.mem_image.mp hz1_mem
              exact Finset.disjoint_left.mp T.hU_disjS (show uH1 ∈ _ by simp [huH1]) (by have : uH1 = T.u₂ := hvalU_inj (hv1.trans (h.trans heq)); simp [this])
            · obtain ⟨uH3, huH3, hv3⟩ := Finset.mem_image.mp h3'''
              obtain ⟨uH1, huH1, hv1⟩ := Finset.mem_image.mp hz1_mem
              exact Finset.disjoint_left.mp T.hU_disj13 huH1 (hvalU_inj (hv1.trans (h.trans hv3.symm)) ▸ huH3)
        · intro h; rcases Finset.mem_insert.mp h3' with heq | h3''
          · obtain ⟨uH2, _, hv2⟩ := Finset.mem_image.mp hz2_mem
            exact uH2.2 (Subtype.ext (hv2.trans (h.trans heq)))
          · rcases Finset.mem_insert.mp h3'' with heq | h3'''
            · obtain ⟨uH2, huH2, hv2⟩ := Finset.mem_image.mp hz2_mem
              change uH2 ∈ T.U₂ at huH2
              exact Finset.disjoint_left.mp T.hU_disjS (show uH2 ∈ _ by simp [huH2]) (by have : uH2 = T.u₂ := hvalU_inj (hv2.trans (h.trans heq)); simp [this])
            · obtain ⟨uH3, huH3, hv3⟩ := Finset.mem_image.mp h3'''
              obtain ⟨uH2, huH2, hv2⟩ := Finset.mem_image.mp hz2_mem
              change uH2 ∈ T.U₂ at huH2
              exact Finset.disjoint_left.mp T.hU_disj23 huH2 (hvalU_inj (hv2.trans (h.trans hv3.symm)) ▸ huH3)
  have hW_rest : ∀ w : W, w ∉ Set.range ιW ↔ w ∈ SW1 ∨ w ∈ SW2 ∨ w ∈ SW3 := by
    intro w
    have hiff : w ∉ Set.range ιW ↔ w₀ ≠ w ∧ T.w₁.1.1 ≠ w ∧ T.w₂.1.1 ≠ w := by
      simp only [Set.mem_range, not_exists]
      exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨a, b, c⟩ i ↦ by fin_cases i <;> assumption⟩
    rw [hiff]
    constructor
    · rintro ⟨hw0, hTw1, hTw2⟩
      by_cases hw2 : w = w₂.1
      · exact Or.inr (Or.inr (hw2 ▸ Finset.mem_insert_self _ _))
      · let wH : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨⟨w, hw0.symm⟩, fun h ↦ hw2 (congrArg Subtype.val h)⟩
        have hcov : wH ∈ T.W₁ ∪ T.W₂ ∪ T.W₃ ∪ {T.w₁, T.w₂} := by rw [T.hW_cover]; exact Finset.mem_univ _
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hcov
        rcases hcov with ((h1 | h2) | h3) | (hS1 | hS2)
        · exact Or.inl (Finset.mem_image.mpr ⟨wH, h1, rfl⟩)
        · exact Or.inr (Or.inl (Finset.mem_image.mpr ⟨wH, h2, rfl⟩))
        · exact Or.inr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨wH, h3, rfl⟩)))
        · exact absurd (congrArg valW hS1).symm hTw1
        · exact absurd (congrArg valW hS2).symm hTw2
    · rintro (h1 | h2 | h3)
      · obtain ⟨wH, hwH, rfl⟩ := Finset.mem_image.mp h1
        exact ⟨wH.1.2.symm,
          fun h ↦ Finset.disjoint_left.mp T.hW_disjS (show wH ∈ _ by simp [hwH]) (by have : wH = T.w₁ := hvalW_inj h.symm; simp [this]),
          fun h ↦ Finset.disjoint_left.mp T.hW_disjS (show wH ∈ _ by simp [hwH]) (by have : wH = T.w₂ := hvalW_inj h.symm; simp [this])⟩
      · obtain ⟨wH, hwH, rfl⟩ := Finset.mem_image.mp h2
        exact ⟨wH.1.2.symm,
          fun h ↦ Finset.disjoint_left.mp T.hW_disjS (show wH ∈ _ by simp [hwH]) (by have : wH = T.w₁ := hvalW_inj h.symm; simp [this]),
          fun h ↦ Finset.disjoint_left.mp T.hW_disjS (show wH ∈ _ by simp [hwH]) (by have : wH = T.w₂ := hvalW_inj h.symm; simp [this])⟩
      · rcases Finset.mem_insert.mp h3 with rfl | h3'
        · exact ⟨w₂.2.symm, fun h ↦ T.w₁.2 (Subtype.ext h), fun h ↦ T.w₂.2 (Subtype.ext h)⟩
        · obtain ⟨wH, hwH, rfl⟩ := Finset.mem_image.mp h3'
          exact ⟨wH.1.2.symm,
            fun h ↦ Finset.disjoint_left.mp T.hW_disjS (show wH ∈ _ by simp [hwH]) (by have : wH = T.w₁ := hvalW_inj h.symm; simp [this]),
            fun h ↦ Finset.disjoint_left.mp T.hW_disjS (show wH ∈ _ by simp [hwH]) (by have : wH = T.w₂ := hvalW_inj h.symm; simp [this])⟩
  -- 4. Glue M₁', M₂', M₃' into mRest : {u // u ∉ range ιU} ≃ {w // w ∉ range ιW}
  let mRestFun : {u : U // u ∉ Set.range ιU} → {w : W // w ∉ Set.range ιW} := fun u ↦
    if h1 : u.val ∈ SU1' then ⟨(M₁' ⟨u.val, h1⟩).val, (hW_rest _).mpr (Or.inl (M₁' ⟨u.val, h1⟩).property)⟩
    else if h2 : u.val ∈ SU2' then ⟨(M₂' ⟨u.val, h2⟩).val, (hW_rest _).mpr (Or.inr (Or.inl (M₂' ⟨u.val, h2⟩).property))⟩
    else
      have h3 : u.val ∈ SU3' := ((hU_rest u.val).mp u.property).resolve_left h1 |>.resolve_left h2
      ⟨(M₃' ⟨u.val, h3⟩).val, (hW_rest _).mpr (Or.inr (Or.inr (M₃' ⟨u.val, h3⟩).property))⟩
  have hmRest_inj : Function.Injective mRestFun := by
    intro a b hab
    have hval := congrArg Subtype.val hab
    by_cases ha1 : a.val ∈ SU1' <;> by_cases hb1 : b.val ∈ SU1'
    · simp only [mRestFun, ha1, hb1, ↓reduceDIte] at hval
      exact Subtype.ext (congrArg (fun x : {u : U // u ∈ SU1'} ↦ x.val) (M₁'.injective (Subtype.ext hval)))
    · by_cases hb2 : b.val ∈ SU2'
      · simp only [mRestFun, ha1, hb1, hb2, ↓reduceDIte] at hval
        exact absurd (hval ▸ (M₂' ⟨b.val, hb2⟩).property) (Finset.disjoint_left.mp hdisjW_12 (M₁' ⟨a.val, ha1⟩).property)
      · have hb3 : b.val ∈ SU3' := ((hU_rest b.val).mp b.property).resolve_left hb1 |>.resolve_left hb2
        simp only [mRestFun, ha1, hb1, hb2, ↓reduceDIte] at hval
        exact absurd (hval ▸ (M₃' ⟨b.val, hb3⟩).property) (Finset.disjoint_left.mp hdisjW_13 (M₁' ⟨a.val, ha1⟩).property)
    · by_cases ha2 : a.val ∈ SU2'
      · simp only [mRestFun, ha1, hb1, ha2, ↓reduceDIte] at hval
        exact absurd (hval.symm ▸ (M₂' ⟨a.val, ha2⟩).property) (Finset.disjoint_left.mp hdisjW_12 (M₁' ⟨b.val, hb1⟩).property)
      · have ha3 : a.val ∈ SU3' := ((hU_rest a.val).mp a.property).resolve_left ha1 |>.resolve_left ha2
        simp only [mRestFun, ha1, hb1, ha2, ↓reduceDIte] at hval
        exact absurd (hval.symm ▸ (M₃' ⟨a.val, ha3⟩).property) (Finset.disjoint_left.mp hdisjW_13 (M₁' ⟨b.val, hb1⟩).property)
    · by_cases ha2 : a.val ∈ SU2' <;> by_cases hb2 : b.val ∈ SU2'
      · simp only [mRestFun, ha1, hb1, ha2, hb2, ↓reduceDIte] at hval
        exact Subtype.ext (congrArg (fun x : {u : U // u ∈ SU2'} ↦ x.val) (M₂'.injective (Subtype.ext hval)))
      · have hb3 : b.val ∈ SU3' := ((hU_rest b.val).mp b.property).resolve_left hb1 |>.resolve_left hb2
        simp only [mRestFun, ha1, hb1, ha2, hb2, ↓reduceDIte] at hval
        exact absurd (hval ▸ (M₃' ⟨b.val, hb3⟩).property) (Finset.disjoint_left.mp hdisjW_23 (M₂' ⟨a.val, ha2⟩).property)
      · have ha3 : a.val ∈ SU3' := ((hU_rest a.val).mp a.property).resolve_left ha1 |>.resolve_left ha2
        simp only [mRestFun, ha1, hb1, ha2, hb2, ↓reduceDIte] at hval
        exact absurd (hval.symm ▸ (M₃' ⟨a.val, ha3⟩).property) (Finset.disjoint_left.mp hdisjW_23 (M₂' ⟨b.val, hb2⟩).property)
      · have ha3 : a.val ∈ SU3' := ((hU_rest a.val).mp a.property).resolve_left ha1 |>.resolve_left ha2
        have hb3 : b.val ∈ SU3' := ((hU_rest b.val).mp b.property).resolve_left hb1 |>.resolve_left hb2
        simp only [mRestFun, ha1, hb1, ha2, hb2, ↓reduceDIte] at hval
        exact Subtype.ext (congrArg (fun x : {u : U // u ∈ SU3'} ↦ x.val) (M₃'.injective (Subtype.ext hval)))
  have hcard_rest : Fintype.card {u : U // u ∉ Set.range ιU} = Fintype.card {w : W // w ∉ Set.range ιW} := by
    have h1 := Fintype.card_subtype_compl (fun u : U ↦ u ∈ Set.range ιU)
    have h2 := Fintype.card_subtype_compl (fun w : W ↦ w ∈ Set.range ιW)
    have h3 : Fintype.card {u : U // u ∈ Set.range ιU} = 3 := by
      rw [Fintype.card_congr (Equiv.ofInjective ιU hιU_inj).symm]; simp
    have h4 : Fintype.card {w : W // w ∈ Set.range ιW} = 3 := by
      rw [Fintype.card_congr (Equiv.ofInjective ιW hιW_inj).symm]; simp
    rw [h1, h2, h3, h4, hGbr.1]
  let M_rest : {u : U // u ∉ Set.range ιU} ≃ {w : W // w ∉ Set.range ιW} :=
    Equiv.ofBijective mRestFun ((Fintype.bijective_iff_injective_and_card mRestFun).mpr ⟨hmRest_inj, hcard_rest⟩)
  let K₀ : BipGraph (Fin 3) (Fin 3) := { adj := fun _ _ ↦ False, decAdj := inferInstance }
  let cs : ConformalSubgraph K₀ G :=
    { ιU := ⟨ιU, hιU_inj⟩, ιW := ⟨ιW, hιW_inj⟩,
      map_adj := fun _ _ h ↦ False.elim h, M_rest := M_rest,
      M_rest_adj := fun u ↦ by
        change G.adj u.val (mRestFun u).val
        by_cases h1 : u.val ∈ SU1'
        · simp only [mRestFun, h1, ↓reduceDIte]; exact hM₁' ⟨u.val, h1⟩
        · by_cases h2 : u.val ∈ SU2'
          · simp only [mRestFun, h1, h2, ↓reduceDIte]; exact hM₂' ⟨u.val, h2⟩
          · simp only [mRestFun, h1, h2, ↓reduceDIte]; exact hM₃' ⟨u.val, ((hU_rest u.val).mp u.property).resolve_left h1 |>.resolve_left h2⟩ }
  -- 5. Build the 9 AltPaths from the 3×3 AltChains
  have hcs_m1 : ∀ u (hu : u ∈ SU1'), (cs.M_rest ⟨u, (hU_rest u).mpr (Or.inl hu)⟩).val = f₁' u := fun u hu ↦ by
    change (mRestFun ⟨u, _⟩).val = f₁' u
    simp only [mRestFun, hu, ↓reduceDIte]; exact (hf₁' u hu).symm
  have hcs_m2 : ∀ u (hu : u ∈ SU2'), (cs.M_rest ⟨u, (hU_rest u).mpr (Or.inr (Or.inl hu))⟩).val = f₂' u := fun u hu ↦ by
    have h1 : u ∉ SU1' := Finset.disjoint_right.mp hdisjU_12 hu
    change (mRestFun ⟨u, _⟩).val = f₂' u
    simp only [mRestFun, h1, hu, ↓reduceDIte]; exact (hf₂' u hu).symm
  have hcs_m3 : ∀ u (hu : u ∈ SU3'), (cs.M_rest ⟨u, (hU_rest u).mpr (Or.inr (Or.inr hu))⟩).val = f₃' u := fun u hu ↦ by
    have h1 : u ∉ SU1' := Finset.disjoint_right.mp hdisjU_13 hu
    have h2 : u ∉ SU2' := Finset.disjoint_right.mp hdisjU_23 hu
    change (mRestFun ⟨u, _⟩).val = f₃' u
    simp only [mRestFun, h1, h2, ↓reduceDIte]; exact (hf₃' u hu).symm
  let mkP1 : ∀ (j : Fin 3) (L : List U), (∀ v ∈ L, v ∈ SU1') → AltChain G f₁' z₁ (ιW j) L → AltPath cs 0 j :=
    fun j L hsub hch ↦ AltChain.toAltPath cs 0 j f₁' L hch
      (fun v hv ↦ (hU_rest v).mpr (Or.inl (hsub v hv)))
      (fun v hv ↦ hcs_m1 v (hsub v hv))
  let mkP2 : ∀ (j : Fin 3) (L : List U), (∀ v ∈ L, v ∈ SU2') → AltChain G f₂' z₂ (ιW j) L → AltPath cs 1 j :=
    fun j L hsub hch ↦ AltChain.toAltPath cs 1 j f₂' L hch
      (fun v hv ↦ (hU_rest v).mpr (Or.inr (Or.inl (hsub v hv))))
      (fun v hv ↦ hcs_m2 v (hsub v hv))
  let mkP3 : ∀ (j : Fin 3) (L : List U), (∀ v ∈ L, v ∈ SU3') → AltChain G f₃' z₃ (ιW j) L → AltPath cs 2 j :=
    fun j L hsub hch ↦ AltChain.toAltPath cs 2 j f₃' L hch
      (fun v hv ↦ (hU_rest v).mpr (Or.inr (Or.inr (hsub v hv))))
      (fun v hv ↦ hcs_m3 v (hsub v hv))
  let Ps : ∀ (i j : Fin 3), AltPath cs i j := fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => mkP1 0 L1_0 hL1_0_sub hch1_0
    | ⟨0, _⟩, ⟨1, _⟩ => mkP1 1 L1_1 (fun v hv ↦ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(hL1_1_sub v hv).2, (hL1_1_sub v hv).1⟩)) hch1_1
    | ⟨0, _⟩, ⟨2, _⟩ => mkP1 2 L1_2 (fun v hv ↦ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(hL1_2_sub v hv).2, (hL1_2_sub v hv).1⟩)) hch1_2
    | ⟨1, _⟩, ⟨0, _⟩ => mkP2 0 L2_0 hL2_0_sub hch2_0
    | ⟨1, _⟩, ⟨1, _⟩ => mkP2 1 L2_1 (fun v hv ↦ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(hL2_1_sub v hv).2, (hL2_1_sub v hv).1⟩)) hch2_1
    | ⟨1, _⟩, ⟨2, _⟩ => mkP2 2 L2_2 (fun v hv ↦ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(hL2_2_sub v hv).2, (hL2_2_sub v hv).1⟩)) hch2_2
    | ⟨2, _⟩, ⟨0, _⟩ => mkP3 0 L3_0 hL3_0_sub hch3_0
    | ⟨2, _⟩, ⟨1, _⟩ => mkP3 1 L3_1 hL3_1_sub hch3_1
    | ⟨2, _⟩, ⟨2, _⟩ => mkP3 2 L3_2 hL3_2_sub hch3_2
  have hdisj : ∀ (i₁ j₁ i₂ j₂ : Fin 3), (i₁, j₁) ≠ (i₂, j₂) →
      ∀ (a : Fin (Ps i₁ j₁).len) (b : Fin (Ps i₂ j₂).len), (Ps i₁ j₁).us a ≠ (Ps i₂ j₂).us b := by
    intro i₁ j₁ i₂ j₂ hne a b hab
    have hv : ((Ps i₁ j₁).us a).val = ((Ps i₂ j₂).us b).val := congrArg Subtype.val hab
    have hmem_row : ∀ (i j : Fin 3) (k : Fin (Ps i j).len),
        (i = 0 ∧ ((Ps i j).us k).val ∈ SU1') ∨
        (i = 1 ∧ ((Ps i j).us k).val ∈ SU2') ∨
        (i = 2 ∧ ((Ps i j).us k).val ∈ SU3') := by
      intro i j k; fin_cases i <;> fin_cases j
      · exact Or.inl ⟨rfl, hL1_0_sub _ (List.getElem_mem k.isLt)⟩
      · exact Or.inl ⟨rfl, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(hL1_1_sub _ (List.getElem_mem k.isLt)).2, (hL1_1_sub _ (List.getElem_mem k.isLt)).1⟩)⟩
      · exact Or.inl ⟨rfl, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(hL1_2_sub _ (List.getElem_mem k.isLt)).2, (hL1_2_sub _ (List.getElem_mem k.isLt)).1⟩)⟩
      · exact Or.inr (Or.inl ⟨rfl, hL2_0_sub _ (List.getElem_mem k.isLt)⟩)
      · exact Or.inr (Or.inl ⟨rfl, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(hL2_1_sub _ (List.getElem_mem k.isLt)).2, (hL2_1_sub _ (List.getElem_mem k.isLt)).1⟩)⟩)
      · exact Or.inr (Or.inl ⟨rfl, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(hL2_2_sub _ (List.getElem_mem k.isLt)).2, (hL2_2_sub _ (List.getElem_mem k.isLt)).1⟩)⟩)
      · exact Or.inr (Or.inr ⟨rfl, hL3_0_sub _ (List.getElem_mem k.isLt)⟩)
      · exact Or.inr (Or.inr ⟨rfl, hL3_1_sub _ (List.getElem_mem k.isLt)⟩)
      · exact Or.inr (Or.inr ⟨rfl, hL3_2_sub _ (List.getElem_mem k.isLt)⟩)
    by_cases hi : i₁ = i₂
    · subst hi
      have hj : j₁ ≠ j₂ := fun h ↦ hne (by rw [h])
      fin_cases i₁ <;> fin_cases j₁ <;> fin_cases j₂
      all_goals try exact absurd rfl hj
      all_goals dsimp only [Ps, mkP1, mkP2, mkP3, AltChain.toAltPath, mkAltPathFromList] at hv
      · exact hd1_01 _ (List.getElem_mem a.isLt) (hv ▸ List.getElem_mem b.isLt)
      · exact hd1_02 _ (List.getElem_mem a.isLt) (hv ▸ List.getElem_mem b.isLt)
      · exact hd1_01 _ (List.getElem_mem b.isLt) (hv.symm ▸ List.getElem_mem a.isLt)
      · exact hd1_12 _ (List.getElem_mem a.isLt) (hv ▸ List.getElem_mem b.isLt)
      · exact hd1_02 _ (List.getElem_mem b.isLt) (hv.symm ▸ List.getElem_mem a.isLt)
      · exact hd1_12 _ (List.getElem_mem b.isLt) (hv.symm ▸ List.getElem_mem a.isLt)
      · exact hd2_01 _ (List.getElem_mem a.isLt) (hv ▸ List.getElem_mem b.isLt)
      · exact hd2_02 _ (List.getElem_mem a.isLt) (hv ▸ List.getElem_mem b.isLt)
      · exact hd2_01 _ (List.getElem_mem b.isLt) (hv.symm ▸ List.getElem_mem a.isLt)
      · exact hd2_12 _ (List.getElem_mem a.isLt) (hv ▸ List.getElem_mem b.isLt)
      · exact hd2_02 _ (List.getElem_mem b.isLt) (hv.symm ▸ List.getElem_mem a.isLt)
      · exact hd2_12 _ (List.getElem_mem b.isLt) (hv.symm ▸ List.getElem_mem a.isLt)
      · exact hd3_01 _ (List.getElem_mem a.isLt) (hv ▸ List.getElem_mem b.isLt)
      · exact hd3_02 _ (List.getElem_mem a.isLt) (hv ▸ List.getElem_mem b.isLt)
      · exact hd3_01 _ (List.getElem_mem b.isLt) (hv.symm ▸ List.getElem_mem a.isLt)
      · exact hd3_12 _ (List.getElem_mem a.isLt) (hv ▸ List.getElem_mem b.isLt)
      · exact hd3_02 _ (List.getElem_mem b.isLt) (hv.symm ▸ List.getElem_mem a.isLt)
      · exact hd3_12 _ (List.getElem_mem b.isLt) (hv.symm ▸ List.getElem_mem a.isLt)
    · rcases hmem_row i₁ j₁ a with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
      rcases hmem_row i₂ j₂ b with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
      · exact hi rfl
      · exact Finset.disjoint_left.mp hdisjU_12 h1 (hv ▸ h2)
      · exact Finset.disjoint_left.mp hdisjU_13 h1 (hv ▸ h2)
      · exact Finset.disjoint_left.mp hdisjU_12 h2 (hv.symm ▸ h1)
      · exact hi rfl
      · exact Finset.disjoint_left.mp hdisjU_23 h1 (hv ▸ h2)
      · exact Finset.disjoint_left.mp hdisjU_13 h2 (hv.symm ▸ h1)
      · exact Finset.disjoint_left.mp hdisjU_23 h2 (hv.symm ▸ h1)
      · exact hi rfl
  exact not_pfaffian_of_k33_minor (hasMatchingMinor_k33_of_nine_altPaths K₀ cs Ps hdisj) hpf

end ContraOneCut
end MathLean.Erdos151.D5.BicBoth

-- === Merged from hbicBoth_caseA4.lean ===
/-!
# Phase D5: Case A of hbicBoth_strong (Part 4: hcontra_bothCut_m3 + Unconditional hbicBoth_caseA)
-/

namespace MathLean.Erdos151.D5.BicBoth

open MathLean.Erdos151.C4
open MathLean.Erdos151.D1
open MathLean.Erdos151.D2
open MathLean.Erdos151.D3
open MathLean.Erdos151.D4
open MathLean.Erdos151.D5
open MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.BicW

set_option maxHeartbeats 800000

section ContraBothCutM3

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- **K_{3,3} killer lemma for `hcontra_bothCut_m3`:**
Given a trisector `T` of `H = bicBothGraph G ...` with `T.u₁ = x`, `T.w₁ = y`,
and `w_t, w_o` being `{w₁.1, w₂.1}` in either order:
- Side 1 has a neighbor of `w_o` in `T.U₁`,
- Side 2 has a `FinChain` from a `u₁`-neighbor to a `w_t`-neighbor (under `M₂`),
- Side 3 has a `FinChain` from a `u₂`-neighbor to a `w_t`-neighbor (under `M₃`),
then `G` has a `K_{3,3}` matching minor, contradicting `hpf`. -/
lemma k33_of_two_links {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂}
    {w₁ w₂ : {w : W // w ≠ w₀}}
    (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (T : Trisector (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hm1 : HasMatchingMinor T.piece1 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hTu1 : T.u₁ = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩)
    (hTw1 : T.w₁ = ⟨w₁, hdegU.1⟩)
    {w_t w_o : W} (hwt_wo : (w_t = w₂.1 ∧ w_o = w₁.1) ∨ (w_t = w₁.1 ∧ w_o = w₂.1))
    (h1_wo : ∃ u ∈ T.U₁, G.adj u.1.1 w_o)
    (M₂ : {u : U // u ∈ T.U₂.image fun u ↦ u.1.1} ≃ {w : W // w ∈ T.W₂.image fun w ↦ w.1.1})
    (hM₂ : ∀ u, G.adj u.val (M₂ u).val)
    (f₂ : U → W) (hf₂ : ∀ u (hu : u ∈ T.U₂.image fun u ↦ u.1.1), f₂ u = (M₂ ⟨u, hu⟩).val)
    {s₂ : U} (hs₂ : s₂ ∈ T.U₂.image fun u ↦ u.1.1) (hu1_s2 : G.adj u₁ (f₂ s₂))
    {L₂ : List U} (hL₂ : FinChain G f₂ (T.U₂.image fun u ↦ u.1.1) s₂ L₂)
    (hL₂_end : G.adj (L₂[L₂.length - 1]'(Nat.sub_lt hL₂.hne zero_lt_one)) w_t)
    (M₃ : {u : U // u ∈ T.U₃.image fun u ↦ u.1.1} ≃ {w : W // w ∈ T.W₃.image fun w ↦ w.1.1})
    (hM₃ : ∀ u, G.adj u.val (M₃ u).val)
    (f₃ : U → W) (hf₃ : ∀ u (hu : u ∈ T.U₃.image fun u ↦ u.1.1), f₃ u = (M₃ ⟨u, hu⟩).val)
    {s₃ : U} (hs₃ : s₃ ∈ T.U₃.image fun u ↦ u.1.1) (hu2_s3 : G.adj u₂ (f₃ s₃))
    {L₃ : List U} (hL₃ : FinChain G f₃ (T.U₃.image fun u ↦ u.1.1) s₃ L₃)
    (hL₃_end : G.adj (L₃[L₃.length - 1]'(Nat.sub_lt hL₃.hne zero_lt_one)) w_t) : False := by
  classical
  let valU : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} → U := fun u ↦ u.1.1
  let valW : {w : {w : W // w ≠ w₀} // w ≠ w₂} → W := fun w ↦ w.1.1
  have hvalU_inj : Function.Injective valU := fun a b h ↦ Subtype.ext (Subtype.ext h)
  have hvalW_inj : Function.Injective valW := fun a b h ↦ Subtype.ext (Subtype.ext h)
  have hwo_eq : w_o = w₁.1 ∨ w_o = w₂.1 := hwt_wo.elim (fun h ↦ Or.inl h.2) (fun h ↦ Or.inr h.2)
  have hwt_eq : w_t = w₁.1 ∨ w_t = w₂.1 := hwt_wo.elim (fun h ↦ Or.inr h.1) (fun h ↦ Or.inl h.1)
  have hwt_ne_wo : w_t ≠ w_o := by
    rcases hwt_wo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun h ↦ hdegU.1 (Subtype.ext h.symm)
    · exact fun h ↦ hdegU.1 (Subtype.ext h)
  -- Side 1: u₀ → T.w₂.1.1 with matching M₁ : insert T.u₂.1.1 SU1 ≃ insert w_o SW1
  obtain ⟨M₁, hM₁, f₁, hf₁, L₁, hL1_sub, hch_u0_Tw2⟩ :=
    side1_path_u0_to_w2 hadj hdegW hdegU hHbr T hm1 hGbr hpf hTu1 hTw1 hwo_eq h1_wo
  -- Side 2: branch z₂ ∈ SU2 with M₂' : insert u₁ (SU2.erase z₂) ≃ SW2
  obtain ⟨z₂, hz2_mem, M₂', hM₂', f₂', hf₂', L2_0, L2_t, L2_2,
    hL2_0_sub, hL2_t_sub, hL2_2_sub, hch2_0, hch2_t, hch2_2, hd2_0t, hd2_02, hd2_t2⟩ :=
    side_branch_of_finChain hadj hdegW hHbr T.rot hdegU hTu1 hTw1 M₂ hM₂ f₂ hf₂ (Or.inl rfl) hs₂ hu1_s2 hL₂ hL₂_end
  -- Side 3: branch z₃ ∈ SU3 with M₃' : insert u₂ (SU3.erase z₃) ≃ SW3
  obtain ⟨z₃, hz3_mem, M₃', hM₃', f₃', hf₃', L3_0, L3_t, L3_2,
    hL3_0_sub, hL3_t_sub, hL3_2_sub, hch3_0, hch3_t, hch3_2, hd3_0t, hd3_02, hd3_t2⟩ :=
    side_branch_of_finChain hadj hdegW hHbr T.rot.rot hdegU hTu1 hTw1 M₃ hM₃ f₃ hf₃ (Or.inr rfl) hs₃ hu2_s3 hL₃ hL₃_end
  -- Branch sets ιU = {u₀, z₂, z₃}, ιW = {w₀, w_t, T.w₂.1.1}
  let ιU : Fin 3 → U := ![u₀, z₂, z₃]
  let ιW : Fin 3 → W := ![w₀, w_t, T.w₂.1.1]
  have hu0_ne_z2 : u₀ ≠ z₂ := fun h ↦ by
    obtain ⟨uH, _, hv⟩ := Finset.mem_image.mp hz2_mem
    exact uH.2 (Subtype.ext (hv.trans h.symm))
  have hu0_ne_z3 : u₀ ≠ z₃ := fun h ↦ by
    obtain ⟨uH, _, hv⟩ := Finset.mem_image.mp hz3_mem
    exact uH.2 (Subtype.ext (hv.trans h.symm))
  have hz2_ne_z3 : z₂ ≠ z₃ := fun h ↦ by
    obtain ⟨uH2, huH2, hv2⟩ := Finset.mem_image.mp hz2_mem
    obtain ⟨uH3, huH3, hv3⟩ := Finset.mem_image.mp hz3_mem
    change uH2 ∈ T.U₂ at huH2; change uH3 ∈ T.U₃ at huH3
    exact Finset.disjoint_left.mp T.hU_disj23 huH2 (hvalU_inj (hv2.trans (h.trans hv3.symm)) ▸ huH3)
  have hιU_inj : Function.Injective ιU := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [ιU] at hab ⊢
    · exact absurd hab hu0_ne_z2
    · exact absurd hab hu0_ne_z3
    · exact absurd hab.symm hu0_ne_z2
    · exact absurd hab hz2_ne_z3
    · exact absurd hab.symm hu0_ne_z3
    · exact absurd hab.symm hz2_ne_z3
  have hw0_ne_wt : w₀ ≠ w_t := by
    rcases hwt_eq with rfl | rfl
    · exact w₁.2.symm
    · exact w₂.2.symm
  have hwt_ne_Tw2 : w_t ≠ T.w₂.1.1 := by
    rcases hwt_eq with rfl | rfl
    · exact fun h ↦ T.hw (hTw1.trans (Subtype.ext (Subtype.ext h)))
    · exact fun h ↦ T.w₂.2 (Subtype.ext h.symm)
  have hιW_inj : Function.Injective ιW := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [ιW] at hab ⊢
    · exact absurd hab hw0_ne_wt
    · exact absurd hab.symm T.w₂.1.2
    · exact absurd hab.symm hw0_ne_wt
    · exact absurd hab hwt_ne_Tw2
    · exact absurd hab T.w₂.1.2
    · exact absurd hab.symm hwt_ne_Tw2
  let SU1 := insert T.u₂.1.1 (T.U₁.image valU)
  let SU2' := insert u₁ ((T.U₂.image valU).erase z₂)
  let SU3' := insert u₂ ((T.U₃.image valU).erase z₃)
  let SW1 := insert w_o (T.W₁.image valW)
  let SW2 := T.W₂.image valW
  let SW3 := T.W₃.image valW
  have hdisjU_12 : Disjoint SU1 SU2' := by
    rw [Finset.disjoint_left]; intro u h1 h2
    rcases Finset.mem_insert.mp h1 with heq1 | h1'
    · rcases Finset.mem_insert.mp h2 with heq2 | h2'
      · exact T.hu (hTu1.trans (Subtype.ext (Subtype.ext (heq2.symm.trans heq1))))
      · obtain ⟨uH2, huH2, hv2⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h2')
        exact Finset.disjoint_left.mp T.hU_disjS (show uH2 ∈ _ by simp [huH2]) (by have : uH2 = T.u₂ := hvalU_inj (hv2.trans heq1); simp [this])
    · rcases Finset.mem_insert.mp h2 with heq2 | h2'
      · obtain ⟨uH1, huH1, hv1⟩ := Finset.mem_image.mp h1'
        exact Finset.disjoint_left.mp T.hU_disjS (show uH1 ∈ _ by simp [huH1]) (by have : uH1 = T.u₁ := hTu1.symm ▸ Subtype.ext (Subtype.ext (hv1.trans heq2)); simp [this])
      · obtain ⟨uH1, huH1, hv1⟩ := Finset.mem_image.mp h1'
        obtain ⟨uH2, huH2, hv2⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h2')
        exact Finset.disjoint_left.mp T.hU_disj12 huH1 (hvalU_inj (hv1.trans hv2.symm) ▸ huH2)
  have hdisjU_13 : Disjoint SU1 SU3' := by
    rw [Finset.disjoint_left]; intro u h1 h3
    rcases Finset.mem_insert.mp h1 with heq1 | h1'
    · rcases Finset.mem_insert.mp h3 with heq3 | h3'
      · exact T.u₂.1.2 (heq1.symm.trans heq3)
      · obtain ⟨uH3, huH3, hv3⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h3')
        exact Finset.disjoint_left.mp T.hU_disjS (show uH3 ∈ _ by simp [huH3]) (by have : uH3 = T.u₂ := hvalU_inj (hv3.trans heq1); simp [this])
    · rcases Finset.mem_insert.mp h3 with heq3 | h3'
      · obtain ⟨uH1, _, hv1⟩ := Finset.mem_image.mp h1'
        exact uH1.1.2 (hv1.trans heq3)
      · obtain ⟨uH1, huH1, hv1⟩ := Finset.mem_image.mp h1'
        obtain ⟨uH3, huH3, hv3⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h3')
        exact Finset.disjoint_left.mp T.hU_disj13 huH1 (hvalU_inj (hv1.trans hv3.symm) ▸ huH3)
  have hdisjU_23 : Disjoint SU2' SU3' := by
    rw [Finset.disjoint_left]; intro u h2 h3
    rcases Finset.mem_insert.mp h2 with heq2 | h2'
    · rcases Finset.mem_insert.mp h3 with heq3 | h3'
      · exact hdegW.1 (heq2.symm.trans heq3)
      · obtain ⟨uH3, huH3, hv3⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h3')
        exact Finset.disjoint_left.mp T.hU_disjS (show uH3 ∈ _ by simp [huH3]) (by have : uH3 = T.u₁ := hTu1.symm ▸ Subtype.ext (Subtype.ext (hv3.trans heq2)); simp [this])
    · rcases Finset.mem_insert.mp h3 with heq3 | h3'
      · obtain ⟨uH2, _, hv2⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h2')
        exact uH2.1.2 (hv2.trans heq3)
      · obtain ⟨uH2, huH2, hv2⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h2')
        obtain ⟨uH3, huH3, hv3⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h3')
        exact Finset.disjoint_left.mp T.hU_disj23 huH2 (hvalU_inj (hv2.trans hv3.symm) ▸ huH3)
  have hdisjW_12 : Disjoint SW1 SW2 := by
    rw [Finset.disjoint_left]; intro w h1 h2
    obtain ⟨wH2, hwH2, hv2⟩ := Finset.mem_image.mp h2
    rcases Finset.mem_insert.mp h1 with heq1 | h1'
    · rcases hwo_eq with hwo1 | hwo2
      · exact Finset.disjoint_left.mp T.hW_disjS (show wH2 ∈ _ by simp [hwH2]) (by have : wH2 = T.w₁ := hTw1.symm ▸ Subtype.ext (Subtype.ext (hv2.trans (heq1.trans hwo1))); simp [this])
      · exact wH2.2 (Subtype.ext (hv2.trans (heq1.trans hwo2)))
    · obtain ⟨wH1, hwH1, hv1⟩ := Finset.mem_image.mp h1'
      exact Finset.disjoint_left.mp T.hW_disj12 hwH1 (hvalW_inj (hv1.trans hv2.symm) ▸ hwH2)
  have hdisjW_13 : Disjoint SW1 SW3 := by
    rw [Finset.disjoint_left]; intro w h1 h3
    obtain ⟨wH3, hwH3, hv3⟩ := Finset.mem_image.mp h3
    rcases Finset.mem_insert.mp h1 with heq1 | h1'
    · rcases hwo_eq with hwo1 | hwo2
      · exact Finset.disjoint_left.mp T.hW_disjS (show wH3 ∈ _ by simp [hwH3]) (by have : wH3 = T.w₁ := hTw1.symm ▸ Subtype.ext (Subtype.ext (hv3.trans (heq1.trans hwo1))); simp [this])
      · exact wH3.2 (Subtype.ext (hv3.trans (heq1.trans hwo2)))
    · obtain ⟨wH1, hwH1, hv1⟩ := Finset.mem_image.mp h1'
      exact Finset.disjoint_left.mp T.hW_disj13 hwH1 (hvalW_inj (hv1.trans hv3.symm) ▸ hwH3)
  have hdisjW_23 : Disjoint SW2 SW3 := by
    rw [Finset.disjoint_left]; intro w h2 h3
    obtain ⟨wH2, hwH2, hv2⟩ := Finset.mem_image.mp h2
    obtain ⟨wH3, hwH3, hv3⟩ := Finset.mem_image.mp h3
    exact Finset.disjoint_left.mp T.hW_disj23 hwH2 (hvalW_inj (hv2.trans hv3.symm) ▸ hwH3)
  have hU_rest : ∀ u : U, u ∉ Set.range ιU ↔ u ∈ SU1 ∨ u ∈ SU2' ∨ u ∈ SU3' := by
    intro u
    have hiff : u ∉ Set.range ιU ↔ u₀ ≠ u ∧ z₂ ≠ u ∧ z₃ ≠ u := by
      simp only [Set.mem_range, not_exists]
      exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨a, b, c⟩ i ↦ by fin_cases i <;> assumption⟩
    rw [hiff]
    constructor
    · rintro ⟨hu0, hz2, hz3⟩
      by_cases hu2 : u = u₂
      · exact Or.inr (Or.inr (by rw [hu2]; exact Finset.mem_insert_self _ _))
      · let uH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u, hu2⟩, fun h ↦ hu0 (congrArg Subtype.val h).symm⟩
        have hcov : uH ∈ T.U₁ ∪ T.U₂ ∪ T.U₃ ∪ {T.u₁, T.u₂} := by rw [T.hU_cover]; exact Finset.mem_univ _
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hcov
        rcases hcov with ((h1 | h2) | h3) | (hS1 | hS2)
        · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨uH, h1, rfl⟩))
        · exact Or.inr (Or.inl (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hz2.symm, Finset.mem_image.mpr ⟨uH, h2, rfl⟩⟩)))
        · exact Or.inr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hz3.symm, Finset.mem_image.mpr ⟨uH, h3, rfl⟩⟩)))
        · exact Or.inr (Or.inl (by have : u = u₁ := congrArg valU (hS1.trans hTu1); rw [this]; exact Finset.mem_insert_self _ _))
        · exact Or.inl (by have : u = T.u₂.1.1 := congrArg valU hS2; rw [this]; exact Finset.mem_insert_self _ _)
    · rintro (h1 | h2 | h3)
      · refine ⟨?_, ?_, ?_⟩
        · rcases Finset.mem_insert.mp h1 with heq | h1'
          · exact fun h ↦ T.u₂.2 (Subtype.ext (heq.symm.trans h.symm))
          · obtain ⟨uH, _, hv⟩ := Finset.mem_image.mp h1'; exact fun h ↦ uH.2 (Subtype.ext (hv.trans h.symm))
        · intro h; obtain ⟨uH2, huH2, hv2⟩ := Finset.mem_image.mp hz2_mem; change uH2 ∈ T.U₂ at huH2
          rcases Finset.mem_insert.mp h1 with heq | h1'
          · exact Finset.disjoint_left.mp T.hU_disjS (show uH2 ∈ _ by simp [huH2]) (by have : uH2 = T.u₂ := hvalU_inj (hv2.trans (h.trans heq)); simp [this])
          · obtain ⟨uH1, huH1, hv1⟩ := Finset.mem_image.mp h1'
            exact Finset.disjoint_left.mp T.hU_disj12 huH1 (hvalU_inj (hv1.trans (h.symm.trans hv2.symm)) ▸ huH2)
        · intro h; obtain ⟨uH3, huH3, hv3⟩ := Finset.mem_image.mp hz3_mem; change uH3 ∈ T.U₃ at huH3
          rcases Finset.mem_insert.mp h1 with heq | h1'
          · exact Finset.disjoint_left.mp T.hU_disjS (show uH3 ∈ _ by simp [huH3]) (by have : uH3 = T.u₂ := hvalU_inj (hv3.trans (h.trans heq)); simp [this])
          · obtain ⟨uH1, huH1, hv1⟩ := Finset.mem_image.mp h1'
            exact Finset.disjoint_left.mp T.hU_disj13 huH1 (hvalU_inj (hv1.trans (h.symm.trans hv3.symm)) ▸ huH3)
      · refine ⟨?_, ?_, ?_⟩
        · rcases Finset.mem_insert.mp h2 with heq | h2'
          · exact fun h ↦ u0_ne_u1_of_degW hdegW (h.trans heq)
          · obtain ⟨uH, _, hv⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h2'); exact fun h ↦ uH.2 (Subtype.ext (hv.trans h.symm))
        · rcases Finset.mem_insert.mp h2 with heq | h2'
          · intro h; obtain ⟨uH2, huH2, hv2⟩ := Finset.mem_image.mp hz2_mem; change uH2 ∈ T.U₂ at huH2
            exact Finset.disjoint_left.mp T.hU_disjS (show uH2 ∈ _ by simp [huH2]) (by have : uH2 = T.u₁ := hTu1.symm ▸ Subtype.ext (Subtype.ext (hv2.trans (h.trans heq))); simp [this])
          · exact (Finset.mem_erase.mp h2').1.symm
        · intro h; obtain ⟨uH3, huH3, hv3⟩ := Finset.mem_image.mp hz3_mem; change uH3 ∈ T.U₃ at huH3
          rcases Finset.mem_insert.mp h2 with heq | h2'
          · exact Finset.disjoint_left.mp T.hU_disjS (show uH3 ∈ _ by simp [huH3]) (by have : uH3 = T.u₁ := hTu1.symm ▸ Subtype.ext (Subtype.ext (hv3.trans (h.trans heq))); simp [this])
          · obtain ⟨uH2, huH2, hv2⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h2')
            exact Finset.disjoint_left.mp T.hU_disj23 huH2 (hvalU_inj (hv2.trans (h.symm.trans hv3.symm)) ▸ huH3)
      · refine ⟨?_, ?_, ?_⟩
        · rcases Finset.mem_insert.mp h3 with heq | h3'
          · exact fun h ↦ hu₀ (h.trans heq)
          · obtain ⟨uH, _, hv⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h3'); exact fun h ↦ uH.2 (Subtype.ext (hv.trans h.symm))
        · intro h; obtain ⟨uH2, huH2, hv2⟩ := Finset.mem_image.mp hz2_mem; change uH2 ∈ T.U₂ at huH2
          rcases Finset.mem_insert.mp h3 with heq | h3'
          · exact uH2.1.2 (hv2.trans (h.trans heq))
          · obtain ⟨uH3, huH3, hv3⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h3')
            exact Finset.disjoint_left.mp T.hU_disj23 huH2 (hvalU_inj (hv2.trans (h.trans hv3.symm)) ▸ huH3)
        · rcases Finset.mem_insert.mp h3 with heq | h3'
          · intro h; obtain ⟨uH3, _, hv3⟩ := Finset.mem_image.mp hz3_mem
            exact uH3.1.2 (hv3.trans (h.trans heq))
          · exact (Finset.mem_erase.mp h3').1.symm
  have hW_rest : ∀ w : W, w ∉ Set.range ιW ↔ w ∈ SW1 ∨ w ∈ SW2 ∨ w ∈ SW3 := by
    intro w
    have hiff : w ∉ Set.range ιW ↔ w₀ ≠ w ∧ w_t ≠ w ∧ T.w₂.1.1 ≠ w := by
      simp only [Set.mem_range, not_exists]
      exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨a, b, c⟩ i ↦ by fin_cases i <;> assumption⟩
    rw [hiff]
    constructor
    · rintro ⟨hw0, hwt, hTw2⟩
      by_cases hw2 : w = w₂.1
      · rcases hwt_wo with ⟨hwt2, hwo1⟩ | ⟨hwt1, hwo2⟩
        · exact absurd (hwt2.trans hw2.symm) hwt
        · exact Or.inl (by rw [hw2, ← hwo2]; exact Finset.mem_insert_self _ _)
      · let wH : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨⟨w, hw0.symm⟩, fun h ↦ hw2 (congrArg Subtype.val h)⟩
        have hcov : wH ∈ T.W₁ ∪ T.W₂ ∪ T.W₃ ∪ {T.w₁, T.w₂} := by rw [T.hW_cover]; exact Finset.mem_univ _
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hcov
        rcases hcov with ((h1 | h2) | h3) | (hS1 | hS2)
        · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨wH, h1, rfl⟩))
        · exact Or.inr (Or.inl (Finset.mem_image.mpr ⟨wH, h2, rfl⟩))
        · exact Or.inr (Or.inr (Finset.mem_image.mpr ⟨wH, h3, rfl⟩))
        · have hw1_eq : w = w₁.1 := congrArg valW (hS1.trans hTw1)
          rcases hwt_wo with ⟨hwt2, hwo1⟩ | ⟨hwt1, hwo2⟩
          · exact Or.inl (by rw [hw1_eq, ← hwo1]; exact Finset.mem_insert_self _ _)
          · exact absurd (hwt1.trans hw1_eq.symm) hwt
        · exact absurd (congrArg valW hS2).symm hTw2
    · rintro (h1 | h2 | h3)
      · rcases Finset.mem_insert.mp h1 with heq | h1'
        · refine ⟨?_, fun h ↦ hwt_ne_wo (h.trans heq), ?_⟩
          · rcases hwo_eq with hwo1 | hwo2
            · exact fun h ↦ w₁.2 (hwo1.symm.trans (heq.symm.trans h.symm))
            · exact fun h ↦ w₂.2 (hwo2.symm.trans (heq.symm.trans h.symm))
          · rcases hwo_eq with hwo1 | hwo2
            · exact fun h ↦ T.hw (hTw1.trans (Subtype.ext (Subtype.ext (hwo1.symm.trans (heq.symm.trans h.symm)))))
            · exact fun h ↦ T.w₂.2 (Subtype.ext (h.trans (heq.trans hwo2)))
        · obtain ⟨wH, hwH, rfl⟩ := Finset.mem_image.mp h1'
          refine ⟨wH.1.2.symm, ?_, fun h ↦ Finset.disjoint_left.mp T.hW_disjS (show wH ∈ _ by simp [hwH]) (by have : wH = T.w₂ := hvalW_inj h.symm; simp [this])⟩
          rcases hwt_eq with hwt1 | hwt2
          · exact fun h ↦ Finset.disjoint_left.mp T.hW_disjS (show wH ∈ _ by simp [hwH]) (by have : wH = T.w₁ := hTw1.symm ▸ Subtype.ext (Subtype.ext (h.symm.trans hwt1)); simp [this])
          · exact fun h ↦ wH.2 (Subtype.ext (h.symm.trans hwt2))
      · obtain ⟨wH, hwH, rfl⟩ := Finset.mem_image.mp h2
        refine ⟨wH.1.2.symm, ?_, fun h ↦ Finset.disjoint_left.mp T.hW_disjS (show wH ∈ _ by simp [hwH]) (by have : wH = T.w₂ := hvalW_inj h.symm; simp [this])⟩
        rcases hwt_eq with hwt1 | hwt2
        · exact fun h ↦ Finset.disjoint_left.mp T.hW_disjS (show wH ∈ _ by simp [hwH]) (by have : wH = T.w₁ := hTw1.symm ▸ Subtype.ext (Subtype.ext (h.symm.trans hwt1)); simp [this])
        · exact fun h ↦ wH.2 (Subtype.ext (h.symm.trans hwt2))
      · obtain ⟨wH, hwH, rfl⟩ := Finset.mem_image.mp h3
        refine ⟨wH.1.2.symm, ?_, fun h ↦ Finset.disjoint_left.mp T.hW_disjS (show wH ∈ _ by simp [hwH]) (by have : wH = T.w₂ := hvalW_inj h.symm; simp [this])⟩
        rcases hwt_eq with hwt1 | hwt2
        · exact fun h ↦ Finset.disjoint_left.mp T.hW_disjS (show wH ∈ _ by simp [hwH]) (by have : wH = T.w₁ := hTw1.symm ▸ Subtype.ext (Subtype.ext (h.symm.trans hwt1)); simp [this])
        · exact fun h ↦ wH.2 (Subtype.ext (h.symm.trans hwt2))
  -- Glue M₁, M₂', M₃'
  let mRestFun : {u : U // u ∉ Set.range ιU} → {w : W // w ∉ Set.range ιW} := fun u ↦
    if h1 : u.val ∈ SU1 then ⟨(M₁ ⟨u.val, h1⟩).val, (hW_rest _).mpr (Or.inl (M₁ ⟨u.val, h1⟩).property)⟩
    else if h2 : u.val ∈ SU2' then ⟨(M₂' ⟨u.val, h2⟩).val, (hW_rest _).mpr (Or.inr (Or.inl (M₂' ⟨u.val, h2⟩).property))⟩
    else
      have h3 : u.val ∈ SU3' := ((hU_rest u.val).mp u.property).resolve_left h1 |>.resolve_left h2
      ⟨(M₃' ⟨u.val, h3⟩).val, (hW_rest _).mpr (Or.inr (Or.inr (M₃' ⟨u.val, h3⟩).property))⟩
  have hmRest_inj : Function.Injective mRestFun := by
    intro a b hab
    have hval := congrArg Subtype.val hab
    by_cases ha1 : a.val ∈ SU1 <;> by_cases hb1 : b.val ∈ SU1
    · simp only [mRestFun, ha1, hb1, ↓reduceDIte] at hval
      exact Subtype.ext (congrArg (fun x : {u : U // u ∈ SU1} ↦ x.val) (M₁.injective (Subtype.ext hval)))
    · by_cases hb2 : b.val ∈ SU2'
      · simp only [mRestFun, ha1, hb1, hb2, ↓reduceDIte] at hval
        exact absurd (hval ▸ (M₂' ⟨b.val, hb2⟩).property) (Finset.disjoint_left.mp hdisjW_12 (M₁ ⟨a.val, ha1⟩).property)
      · have hb3 : b.val ∈ SU3' := ((hU_rest b.val).mp b.property).resolve_left hb1 |>.resolve_left hb2
        simp only [mRestFun, ha1, hb1, hb2, ↓reduceDIte] at hval
        exact absurd (hval ▸ (M₃' ⟨b.val, hb3⟩).property) (Finset.disjoint_left.mp hdisjW_13 (M₁ ⟨a.val, ha1⟩).property)
    · by_cases ha2 : a.val ∈ SU2'
      · simp only [mRestFun, ha1, hb1, ha2, ↓reduceDIte] at hval
        exact absurd (hval.symm ▸ (M₂' ⟨a.val, ha2⟩).property) (Finset.disjoint_left.mp hdisjW_12 (M₁ ⟨b.val, hb1⟩).property)
      · have ha3 : a.val ∈ SU3' := ((hU_rest a.val).mp a.property).resolve_left ha1 |>.resolve_left ha2
        simp only [mRestFun, ha1, hb1, ha2, ↓reduceDIte] at hval
        exact absurd (hval.symm ▸ (M₃' ⟨a.val, ha3⟩).property) (Finset.disjoint_left.mp hdisjW_13 (M₁ ⟨b.val, hb1⟩).property)
    · by_cases ha2 : a.val ∈ SU2' <;> by_cases hb2 : b.val ∈ SU2'
      · simp only [mRestFun, ha1, hb1, ha2, hb2, ↓reduceDIte] at hval
        exact Subtype.ext (congrArg (fun x : {u : U // u ∈ SU2'} ↦ x.val) (M₂'.injective (Subtype.ext hval)))
      · have hb3 : b.val ∈ SU3' := ((hU_rest b.val).mp b.property).resolve_left hb1 |>.resolve_left hb2
        simp only [mRestFun, ha1, hb1, ha2, hb2, ↓reduceDIte] at hval
        exact absurd (hval ▸ (M₃' ⟨b.val, hb3⟩).property) (Finset.disjoint_left.mp hdisjW_23 (M₂' ⟨a.val, ha2⟩).property)
      · have ha3 : a.val ∈ SU3' := ((hU_rest a.val).mp a.property).resolve_left ha1 |>.resolve_left ha2
        simp only [mRestFun, ha1, hb1, ha2, hb2, ↓reduceDIte] at hval
        exact absurd (hval.symm ▸ (M₃' ⟨a.val, ha3⟩).property) (Finset.disjoint_left.mp hdisjW_23 (M₂' ⟨b.val, hb2⟩).property)
      · have ha3 : a.val ∈ SU3' := ((hU_rest a.val).mp a.property).resolve_left ha1 |>.resolve_left ha2
        have hb3 : b.val ∈ SU3' := ((hU_rest b.val).mp b.property).resolve_left hb1 |>.resolve_left hb2
        simp only [mRestFun, ha1, hb1, ha2, hb2, ↓reduceDIte] at hval
        exact Subtype.ext (congrArg (fun x : {u : U // u ∈ SU3'} ↦ x.val) (M₃'.injective (Subtype.ext hval)))
  have hcard_rest : Fintype.card {u : U // u ∉ Set.range ιU} = Fintype.card {w : W // w ∉ Set.range ιW} := by
    have h1 := Fintype.card_subtype_compl (fun u : U ↦ u ∈ Set.range ιU)
    have h2 := Fintype.card_subtype_compl (fun w : W ↦ w ∈ Set.range ιW)
    have h3 : Fintype.card {u : U // u ∈ Set.range ιU} = 3 := by
      rw [Fintype.card_congr (Equiv.ofInjective ιU hιU_inj).symm]; simp
    have h4 : Fintype.card {w : W // w ∈ Set.range ιW} = 3 := by
      rw [Fintype.card_congr (Equiv.ofInjective ιW hιW_inj).symm]; simp
    rw [h1, h2, h3, h4, hGbr.1]
  let M_rest := Equiv.ofBijective mRestFun ((Fintype.bijective_iff_injective_and_card mRestFun).mpr ⟨hmRest_inj, hcard_rest⟩)
  let K₀ : BipGraph (Fin 3) (Fin 3) := { adj := fun _ _ ↦ False, decAdj := inferInstance }
  let cs : ConformalSubgraph K₀ G :=
    { ιU := ⟨ιU, hιU_inj⟩, ιW := ⟨ιW, hιW_inj⟩,
      map_adj := fun _ _ h ↦ False.elim h, M_rest := M_rest,
      M_rest_adj := fun u ↦ by
        change G.adj u.val (mRestFun u).val
        by_cases h1 : u.val ∈ SU1
        · simp only [mRestFun, h1, ↓reduceDIte]; exact hM₁ ⟨u.val, h1⟩
        · by_cases h2 : u.val ∈ SU2'
          · simp only [mRestFun, h1, h2, ↓reduceDIte]; exact hM₂' ⟨u.val, h2⟩
          · simp only [mRestFun, h1, h2, ↓reduceDIte]; exact hM₃' ⟨u.val, ((hU_rest u.val).mp u.property).resolve_left h1 |>.resolve_left h2⟩ }
  have hcs_m1 : ∀ u (hu : u ∈ SU1), (cs.M_rest ⟨u, (hU_rest u).mpr (Or.inl hu)⟩).val = f₁ u := fun u hu ↦ by
    change (mRestFun ⟨u, _⟩).val = f₁ u
    simp only [mRestFun, hu, ↓reduceDIte]; exact (hf₁ u hu).symm
  have hcs_m2 : ∀ u (hu : u ∈ SU2'), (cs.M_rest ⟨u, (hU_rest u).mpr (Or.inr (Or.inl hu))⟩).val = f₂' u := fun u hu ↦ by
    have h1 : u ∉ SU1 := Finset.disjoint_right.mp hdisjU_12 hu
    change (mRestFun ⟨u, _⟩).val = f₂' u
    simp only [mRestFun, h1, hu, ↓reduceDIte]; exact (hf₂' u hu).symm
  have hcs_m3 : ∀ u (hu : u ∈ SU3'), (cs.M_rest ⟨u, (hU_rest u).mpr (Or.inr (Or.inr hu))⟩).val = f₃' u := fun u hu ↦ by
    have h1 : u ∉ SU1 := Finset.disjoint_right.mp hdisjU_13 hu
    have h2 : u ∉ SU2' := Finset.disjoint_right.mp hdisjU_23 hu
    change (mRestFun ⟨u, _⟩).val = f₃' u
    simp only [mRestFun, h1, h2, ↓reduceDIte]; exact (hf₃' u hu).symm
  have hu0_wt : G.adj u₀ w_t := by
    rw [bicBoth_u0_adj_iff hadj hdegW hdegU]; exact Or.inr hwt_eq
  let dirEdge : ∀ (i j : Fin 3), G.adj (cs.ιU i) (cs.ιW j) → AltPath cs i j := fun i j h ↦
    mkAltPathFromList cs i j [] List.nodup_nil (fun _ hm ↦ by simp at hm) (fun _ ↦ h)
      (fun hp ↦ by simp at hp) (fun _ hk ↦ by simp at hk) (fun hp ↦ by simp at hp)
  let mkP1 : ∀ (j : Fin 3) (L : List U), (∀ v ∈ L, v ∈ SU1) → AltChain G f₁ u₀ (ιW j) L → AltPath cs 0 j :=
    fun j L hsub hch ↦ AltChain.toAltPath cs 0 j f₁ L hch
      (fun v hv ↦ (hU_rest v).mpr (Or.inl (hsub v hv)))
      (fun v hv ↦ hcs_m1 v (hsub v hv))
  let mkP2 : ∀ (j : Fin 3) (L : List U), (∀ v ∈ L, v ∈ SU2') → AltChain G f₂' z₂ (ιW j) L → AltPath cs 1 j :=
    fun j L hsub hch ↦ AltChain.toAltPath cs 1 j f₂' L hch
      (fun v hv ↦ (hU_rest v).mpr (Or.inr (Or.inl (hsub v hv))))
      (fun v hv ↦ hcs_m2 v (hsub v hv))
  let mkP3 : ∀ (j : Fin 3) (L : List U), (∀ v ∈ L, v ∈ SU3') → AltChain G f₃' z₃ (ιW j) L → AltPath cs 2 j :=
    fun j L hsub hch ↦ AltChain.toAltPath cs 2 j f₃' L hch
      (fun v hv ↦ (hU_rest v).mpr (Or.inr (Or.inr (hsub v hv))))
      (fun v hv ↦ hcs_m3 v (hsub v hv))
  let Ps : ∀ (i j : Fin 3), AltPath cs i j := fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => dirEdge 0 0 hadj
    | ⟨0, _⟩, ⟨1, _⟩ => dirEdge 0 1 hu0_wt
    | ⟨0, _⟩, ⟨2, _⟩ => mkP1 2 L₁ hL1_sub hch_u0_Tw2
    | ⟨1, _⟩, ⟨0, _⟩ => mkP2 0 L2_0 hL2_0_sub hch2_0
    | ⟨1, _⟩, ⟨1, _⟩ => mkP2 1 L2_t (fun v hv ↦ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(hL2_t_sub v hv).2, (hL2_t_sub v hv).1⟩)) hch2_t
    | ⟨1, _⟩, ⟨2, _⟩ => mkP2 2 L2_2 (fun v hv ↦ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(hL2_2_sub v hv).2, (hL2_2_sub v hv).1⟩)) hch2_2
    | ⟨2, _⟩, ⟨0, _⟩ => mkP3 0 L3_0 hL3_0_sub hch3_0
    | ⟨2, _⟩, ⟨1, _⟩ => mkP3 1 L3_t (fun v hv ↦ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(hL3_t_sub v hv).2, (hL3_t_sub v hv).1⟩)) hch3_t
    | ⟨2, _⟩, ⟨2, _⟩ => mkP3 2 L3_2 (fun v hv ↦ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(hL3_2_sub v hv).2, (hL3_2_sub v hv).1⟩)) hch3_2
  have hdisj : ∀ (i₁ j₁ i₂ j₂ : Fin 3), (i₁, j₁) ≠ (i₂, j₂) →
      ∀ (a : Fin (Ps i₁ j₁).len) (b : Fin (Ps i₂ j₂).len), (Ps i₁ j₁).us a ≠ (Ps i₂ j₂).us b := by
    intro i₁ j₁ i₂ j₂ hne a b hab
    have hv : ((Ps i₁ j₁).us a).val = ((Ps i₂ j₂).us b).val := congrArg Subtype.val hab
    have hmem_row : ∀ (i j : Fin 3) (k : Fin (Ps i j).len),
        (i = 0 ∧ ((Ps i j).us k).val ∈ SU1) ∨
        (i = 1 ∧ ((Ps i j).us k).val ∈ SU2') ∨
        (i = 2 ∧ ((Ps i j).us k).val ∈ SU3') := by
      intro i j k; fin_cases i <;> fin_cases j
      · exact Fin.elim0 k
      · exact Fin.elim0 k
      · exact Or.inl ⟨rfl, hL1_sub _ (List.getElem_mem k.isLt)⟩
      · exact Or.inr (Or.inl ⟨rfl, hL2_0_sub _ (List.getElem_mem k.isLt)⟩)
      · exact Or.inr (Or.inl ⟨rfl, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(hL2_t_sub _ (List.getElem_mem k.isLt)).2, (hL2_t_sub _ (List.getElem_mem k.isLt)).1⟩)⟩)
      · exact Or.inr (Or.inl ⟨rfl, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(hL2_2_sub _ (List.getElem_mem k.isLt)).2, (hL2_2_sub _ (List.getElem_mem k.isLt)).1⟩)⟩)
      · exact Or.inr (Or.inr ⟨rfl, hL3_0_sub _ (List.getElem_mem k.isLt)⟩)
      · exact Or.inr (Or.inr ⟨rfl, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(hL3_t_sub _ (List.getElem_mem k.isLt)).2, (hL3_t_sub _ (List.getElem_mem k.isLt)).1⟩)⟩)
      · exact Or.inr (Or.inr ⟨rfl, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(hL3_2_sub _ (List.getElem_mem k.isLt)).2, (hL3_2_sub _ (List.getElem_mem k.isLt)).1⟩)⟩)
    by_cases hi : i₁ = i₂
    · subst hi
      have hj : j₁ ≠ j₂ := fun h ↦ hne (by rw [h])
      fin_cases i₁ <;> fin_cases j₁ <;> fin_cases j₂
      all_goals try exact absurd rfl hj
      all_goals try exact Fin.elim0 a
      all_goals try exact Fin.elim0 b
      all_goals dsimp only [Ps, mkP2, mkP3, AltChain.toAltPath, mkAltPathFromList] at hv
      · exact hd2_0t _ (List.getElem_mem a.isLt) (hv ▸ List.getElem_mem b.isLt)
      · exact hd2_02 _ (List.getElem_mem a.isLt) (hv ▸ List.getElem_mem b.isLt)
      · exact hd2_0t _ (List.getElem_mem b.isLt) (hv.symm ▸ List.getElem_mem a.isLt)
      · exact hd2_t2 _ (List.getElem_mem a.isLt) (hv ▸ List.getElem_mem b.isLt)
      · exact hd2_02 _ (List.getElem_mem b.isLt) (hv.symm ▸ List.getElem_mem a.isLt)
      · exact hd2_t2 _ (List.getElem_mem b.isLt) (hv.symm ▸ List.getElem_mem a.isLt)
      · exact hd3_0t _ (List.getElem_mem a.isLt) (hv ▸ List.getElem_mem b.isLt)
      · exact hd3_02 _ (List.getElem_mem a.isLt) (hv ▸ List.getElem_mem b.isLt)
      · exact hd3_0t _ (List.getElem_mem b.isLt) (hv.symm ▸ List.getElem_mem a.isLt)
      · exact hd3_t2 _ (List.getElem_mem a.isLt) (hv ▸ List.getElem_mem b.isLt)
      · exact hd3_02 _ (List.getElem_mem b.isLt) (hv.symm ▸ List.getElem_mem a.isLt)
      · exact hd3_t2 _ (List.getElem_mem b.isLt) (hv.symm ▸ List.getElem_mem a.isLt)
    · rcases hmem_row i₁ j₁ a with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
      rcases hmem_row i₂ j₂ b with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
      · exact hi rfl
      · exact Finset.disjoint_left.mp hdisjU_12 h1 (hv ▸ h2)
      · exact Finset.disjoint_left.mp hdisjU_13 h1 (hv ▸ h2)
      · exact Finset.disjoint_left.mp hdisjU_12 h2 (hv.symm ▸ h1)
      · exact hi rfl
      · exact Finset.disjoint_left.mp hdisjU_23 h1 (hv ▸ h2)
      · exact Finset.disjoint_left.mp hdisjU_13 h2 (hv.symm ▸ h1)
      · exact Finset.disjoint_left.mp hdisjU_23 h2 (hv.symm ▸ h1)
      · exact hi rfl
  exact not_pfaffian_of_k33_minor (hasMatchingMinor_k33_of_nine_altPaths K₀ cs Ps hdisj) hpf

/-- Predicate: Side 1 of `T` (under matching `M₁` / `f₁`) has a `FinChain` from a `u_src`-neighbor
to a `w_tgt`-neighbor. -/
def SideHasLink (G : BipGraph U W) (f : U → W) (S : Finset U) (u_src : U) (w_tgt : W) : Prop :=
  ∃ s ∈ S, G.adj u_src (f s) ∧ ∃ L : List U, ∃ hL : FinChain G f S s L,
    G.adj (L[L.length - 1]'(Nat.sub_lt hL.hne zero_lt_one)) w_tgt

/-- **Directed Miracle Lemma on Side 1:**
Given `T.u₁ = x`, `T.w₁ = y`, matching `M₁ : SU1 ≃ SW1`, and `u_a ∈ {u₁, u₂}` having a neighbor in `SW1`:
1. Either `SideHasLink G f₁ SU1 u_a w₁.1` or `SideHasLink G f₁ SU1 u_a w₂.1`.
2. If `¬ SideHasLink G f₁ SU1 u_a w_b` and `∃ u ∈ T.U₁, G.adj u.1.1 w_b`, then `u_other` has a neighbor in `T.W₁`. -/
lemma side_link_or_other {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂}
    {w₁ w₂ : {w : W // w ≠ w₀}}
    (hGbr : G.IsBrace) (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (T : Trisector (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hTu1 : T.u₁ = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩)
    (hTw1 : T.w₁ = ⟨w₁, hdegU.1⟩)
    (M₁ : {u : U // u ∈ T.U₁.image fun u ↦ u.1.1} ≃ {w : W // w ∈ T.W₁.image fun w ↦ w.1.1})
    (hM₁ : ∀ u, G.adj u.val (M₁ u).val)
    (f₁ : U → W) (hf₁ : ∀ u (hu : u ∈ T.U₁.image fun u ↦ u.1.1), f₁ u = (M₁ ⟨u, hu⟩).val)
    {u_a u_o : U} (hua : (u_a = u₁ ∧ u_o = u₂) ∨ (u_a = u₂ ∧ u_o = u₁))
    (hw_ex : ∃ w ∈ T.W₁, G.adj u_a w.1.1) :
    (SideHasLink G f₁ (T.U₁.image fun u ↦ u.1.1) u_a w₁.1 ∨
     SideHasLink G f₁ (T.U₁.image fun u ↦ u.1.1) u_a w₂.1) ∧
    (∀ w_b ∈ ({w₁.1, w₂.1} : Finset W),
      ¬ SideHasLink G f₁ (T.U₁.image fun u ↦ u.1.1) u_a w_b →
      (∃ u ∈ T.U₁, G.adj u.1.1 w_b) →
      ∃ w ∈ T.W₁, G.adj u_o w.1.1) := by
  classical
  let valU : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} → U := fun u ↦ u.1.1
  let valW : {w : {w : W // w ≠ w₀} // w ≠ w₂} → W := fun w ↦ w.1.1
  let SU1 := T.U₁.image valU
  let SW1 := T.W₁.image valW
  let R : Finset U := SU1.filter fun v ↦
    ∃ s ∈ SU1, G.adj u_a (f₁ s) ∧ ∃ L : List U, ∃ hL : FinChain G f₁ SU1 s L,
      L[L.length - 1]'(Nat.sub_lt hL.hne zero_lt_one) = v
  have hR_ne : R.Nonempty := by
    obtain ⟨w, hw, hadjw⟩ := hw_ex
    let s := M₁.symm ⟨valW w, Finset.mem_image.mpr ⟨w, hw, rfl⟩⟩
    have hfs : f₁ s.val = valW w := by rw [hf₁ _ s.property]; exact congrArg Subtype.val (M₁.apply_symm_apply _)
    exact ⟨s.val, Finset.mem_filter.mpr ⟨s.property, s.val, s.property, hfs ▸ hadjw, [s.val],
      ⟨by simp, by simp, by simp, fun z hz ↦ by rw [List.mem_singleton.mp hz]; exact s.property, fun i hi ↦ by simp at hi⟩, by simp⟩⟩
  have hR_cl : ∀ u ∈ R, ∀ v ∈ SU1, G.adj u (f₁ v) → v ∈ R := by
    intro u hu v hv hadjuv
    obtain ⟨_, s, hs, hadjs, L, hL, hlast⟩ := Finset.mem_filter.mp hu
    by_cases hvL : v ∈ L
    · have hi : L.idxOf v < L.length := List.idxOf_lt_length_iff.mpr hvL
      let L' := L.take (L.idxOf v + 1)
      have hL'len : L'.length = L.idxOf v + 1 := by simp [L', List.length_take]; omega
      refine Finset.mem_filter.mpr ⟨hv, s, hs, hadjs, L', ?_, ?_⟩
      · refine ⟨hL.nodup.take, by omega, ?_, fun z hz ↦ hL.mem_S z (List.mem_of_mem_take hz), ?_⟩
        · simp [L', List.getElem_take]; exact hL.head_eq
        · intro k hk; have hk' : k + 1 < L.length := by omega
          simpa [L', List.getElem_take] using hL.step k hk'
      · have : L'[L'.length - 1]'(by omega) = L[L.idxOf v]'hi := by simp [L', hL'len, List.getElem_take]
        rw [this]; exact List.getElem_idxOf hi
    · let L' := L ++ [v]
      have hL'len : L'.length = L.length + 1 := by simp [L']
      refine Finset.mem_filter.mpr ⟨hv, s, hs, hadjs, L', ?_, ?_⟩
      · refine ⟨List.nodup_append.mpr ⟨hL.nodup, List.nodup_singleton v, fun a ha b hb ↦ by
            rw [List.mem_singleton.mp hb]; exact fun h ↦ hvL (h ▸ ha)⟩, by omega, ?_, ?_, ?_⟩
        · rw [List.getElem_append_left hL.hne]; exact hL.head_eq
        · intro z hz
          rcases List.mem_append.mp hz with h | h
          · exact hL.mem_S z h
          · rw [List.mem_singleton.mp h]; exact hv
        · intro k hk
          by_cases hkl : k + 1 < L.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hkl]
            exact hL.step k hkl
          · have hk_eq : k = L.length - 1 := by omega
            have h1 : L'[k]'(by omega) = L[L.length - 1]'(Nat.sub_lt hL.hne zero_lt_one) := by
              rw [List.getElem_append_left (by omega)]; congr 1
            have h2 : L'[k + 1]'hk = v := by
              have : k + 1 = L.length := by omega
              simp [L', this]
            rw [h1, h2, hlast]; exact hadjuv
      · simp [L']
  have hR_le : R.card + 2 ≤ Fintype.card U := by
    have hdisj : Disjoint R ({u₀, u₂} : Finset U) := by
      rw [Finset.disjoint_left]; intro u hu hm
      obtain ⟨uH, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h
      · exact uH.2 (Subtype.ext h)
      · exact uH.1.2 h
    have hle := Finset.card_le_univ (R ∪ {u₀, u₂})
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hu₀] at hle
    exact hle
  have hNR_card : R.card + 2 ≤ (Finset.univ.filter (fun w ↦ ∃ u ∈ R, G.adj u w)).card :=
    hGbr.2 R hR_ne hR_le
  have hNR_sub : Finset.univ.filter (fun w ↦ ∃ u ∈ R, G.adj u w) ⊆ R.image f₁ ∪ {w₁.1, w₂.1, T.w₂.1.1} := by
    intro w hw
    obtain ⟨u, huR, hadjuw⟩ := (Finset.mem_filter.mp hw).2
    obtain ⟨uH, huH, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp huR).1
    by_cases hw0 : w = w₀
    · rw [hw0, bicBoth_w0_adj_iff hadj hdegW] at hadjuw
      rcases hadjuw with h | h | h
      · exact absurd (Subtype.ext h) uH.2
      · exact absurd (by have : uH = T.u₁ := hTu1.symm ▸ Subtype.ext (Subtype.ext h); simp [this])
          (Finset.disjoint_left.mp T.hU_disjS (show uH ∈ _ by simp [huH]))
      · exact absurd h uH.1.2
    · by_cases hw2 : w = w₂.1
      · exact Finset.mem_union_right _ (by simp [hw2])
      · let wH : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨⟨w, hw0⟩, fun h ↦ hw2 (congrArg Subtype.val h)⟩
        have hcov : wH ∈ T.W₁ ∪ T.W₂ ∪ T.W₃ ∪ {T.w₁, T.w₂} := by rw [T.hW_cover]; exact Finset.mem_univ _
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hcov
        have hu1_ne : uH.1.1 ≠ u₁ := fun h ↦ Finset.disjoint_left.mp T.hU_disjS (show uH ∈ _ by simp [huH])
          (by have : uH = T.u₁ := hTu1.symm ▸ Subtype.ext (Subtype.ext h); simp [this])
        have hadjH : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj uH wH := by
          rw [bicBoth_adj_iff hdegW]
          change G.adj uH.1.1 w at hadjuw
          by_cases hbw : wH.1 = w₁
          · have hw1 : w = w₁.1 := congrArg Subtype.val hbw
            rw [hw1] at hadjuw; simp only [hu1_ne, hbw, ↓reduceIte]; exact Or.inl hadjuw
          · simp only [hu1_ne, hbw, ↓reduceIte]; exact hadjuw
        rcases hcov with ((h1 | h2) | h3) | (hS1 | hS2)
        · apply Finset.mem_union_left
          let v := M₁.symm ⟨w, Finset.mem_image.mpr ⟨wH, h1, rfl⟩⟩
          have hfv : f₁ v.val = w := by rw [hf₁ _ v.property]; exact congrArg Subtype.val (M₁.apply_symm_apply _)
          exact Finset.mem_image.mpr ⟨v.val, hR_cl _ huR _ v.property (hfv.symm ▸ hadjuw), hfv⟩
        · exact absurd hadjH (T.hno12 uH huH wH h2)
        · exact absurd hadjH (T.hno13 uH huH wH h3)
        · exact Finset.mem_union_right _ (by have : w = w₁.1 := congrArg valW (hS1.trans hTw1); simp [this])
        · exact Finset.mem_union_right _ (by have : w = T.w₂.1.1 := congrArg valW hS2; simp [this])
  constructor
  · by_contra hnot
    push Not at hnot
    have hsub' : Finset.univ.filter (fun w ↦ ∃ u ∈ R, G.adj u w) ⊆ R.image f₁ ∪ {T.w₂.1.1} := by
      intro w hw
      rcases Finset.mem_union.mp (hNR_sub hw) with h | h
      · exact Finset.mem_union_left _ h
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h
        obtain ⟨u, huR, hadjuw⟩ := (Finset.mem_filter.mp hw).2
        obtain ⟨_, s, hs, hadjs, L, hL, hlast⟩ := Finset.mem_filter.mp huR
        rcases h with rfl | rfl | rfl
        · exact absurd ⟨s, hs, hadjs, L, hL, hlast.symm ▸ hadjuw⟩ hnot.1
        · exact absurd ⟨s, hs, hadjs, L, hL, hlast.symm ▸ hadjuw⟩ hnot.2
        · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    have hle := (Finset.card_le_card hsub').trans (Finset.card_union_le _ _)
    have him := Finset.card_image_le (f := f₁) (s := R)
    simp only [Finset.card_singleton] at hle
    omega
  · intro w_b _ hno_link ⟨u_b, hu_b, hadj_b⟩
    have hub_not_R : valU u_b ∉ R := by
      intro hm
      obtain ⟨_, s, hs, hadjs, L, hL, hlast⟩ := Finset.mem_filter.mp hm
      exact hno_link ⟨s, hs, hadjs, L, hL, hlast.symm ▸ hadj_b⟩
    let R' : Finset U := SU1 \ R
    have hR'_ne : R'.Nonempty := ⟨valU u_b, Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨u_b, hu_b, rfl⟩, hub_not_R⟩⟩
    let MR' : Finset W := R'.image f₁
    have hMR'_card : MR'.card = R'.card := by
      refine Finset.card_image_of_injOn fun a ha b hb hab ↦ ?_
      have haS := (Finset.mem_sdiff.mp ha).1; have hbS := (Finset.mem_sdiff.mp hb).1
      rw [hf₁ a haS, hf₁ b hbS] at hab
      exact congrArg Subtype.val (M₁.injective (Subtype.ext hab))
    have hMR'_ne : MR'.Nonempty := hR'_ne.image f₁
    have hMR'_le : MR'.card + 2 ≤ Fintype.card W := by
      have hdisj : Disjoint MR' ({w₀, w₂.1} : Finset W) := by
        rw [Finset.disjoint_left]; intro w hw hm
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
        have huS := (Finset.mem_sdiff.mp hu).1
        rw [hf₁ u huS] at hm
        obtain ⟨wH, _, hval⟩ := Finset.mem_image.mp (M₁ ⟨u, huS⟩).property
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h
        · exact wH.1.2 (hval.trans h)
        · exact wH.2 (Subtype.ext (hval.trans h))
      have hle := Finset.card_le_univ (MR' ∪ {w₀, w₂.1})
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair w₂.2.symm] at hle
      exact hle
    have hGbrD : G.dual.IsBrace := isBrace_dual hGbr
    have hNMR'_card : MR'.card + 2 ≤ (Finset.univ.filter (fun u ↦ ∃ w ∈ MR', G.dual.adj w u)).card :=
      hGbrD.2 MR' hMR'_ne hMR'_le
    by_contra hno_uo
    push Not at hno_uo
    have hsub' : Finset.univ.filter (fun u ↦ ∃ w ∈ MR', G.dual.adj w u) ⊆ R' ∪ {T.u₂.1.1} := by
      intro u hu
      obtain ⟨w, hwMR', hadjuw⟩ := (Finset.mem_filter.mp hu).2
      change G.adj u w at hadjuw
      obtain ⟨v, hvR', rfl⟩ := Finset.mem_image.mp hwMR'
      have hvS : v ∈ SU1 := (Finset.mem_sdiff.mp hvR').1
      have hv_notR : v ∉ R := (Finset.mem_sdiff.mp hvR').2
      have hfv_SW1 : f₁ v ∈ SW1 := by rw [hf₁ v hvS]; exact (M₁ ⟨v, hvS⟩).property
      obtain ⟨wH, hwH, hwH_val⟩ := Finset.mem_image.mp hfv_SW1
      by_cases hu0 : u = u₀
      · rw [hu0, bicBoth_u0_adj_iff hadj hdegW hdegU] at hadjuw
        rcases hadjuw with h | h | h
        · exact absurd (hwH_val.trans h) wH.1.2
        · exact absurd (by have : wH = T.w₁ := hTw1.symm ▸ Subtype.ext (Subtype.ext (hwH_val.trans h)); simp [this])
            (Finset.disjoint_left.mp T.hW_disjS (show wH ∈ _ by simp [hwH]))
        · exact absurd (Subtype.ext (hwH_val.trans h)) wH.2
      · by_cases hua_eq : u = u_a
        · exfalso
          apply hv_notR
          refine Finset.mem_filter.mpr ⟨hvS, v, hvS, hua_eq ▸ hadjuw, [v],
            ⟨by simp, by simp, by simp, fun z hz ↦ by rw [List.mem_singleton.mp hz]; exact hvS, fun i hi ↦ by simp at hi⟩, by simp⟩
        · by_cases huo_eq : u = u_o
          · exact absurd (by change G.adj u_o (valW wH); rw [hwH_val, ← huo_eq]; exact hadjuw) (hno_uo wH hwH)
          · have hu1_ne : u ≠ u₁ := by rcases hua with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
            have hu2_ne : u ≠ u₂ := by rcases hua with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
            let uH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u, hu2_ne⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩
            have hcov : uH ∈ T.U₁ ∪ T.U₂ ∪ T.U₃ ∪ {T.u₁, T.u₂} := by rw [T.hU_cover]; exact Finset.mem_univ _
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hcov
            have hw1_ne : wH.1 ≠ w₁ := fun h ↦ Finset.disjoint_left.mp T.hW_disjS (show wH ∈ _ by simp [hwH])
              (by have : wH = T.w₁ := hTw1.symm ▸ Subtype.ext h; simp [this])
            have hadjH : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj uH wH := by
              rw [bicBoth_adj_iff hdegW]; simp only [uH, hu1_ne, hw1_ne, ↓reduceIte]; change G.adj u (valW wH); rw [hwH_val]; exact hadjuw
            rcases hcov with ((h1 | h2) | h3) | (hS1 | hS2)
            · apply Finset.mem_union_left
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨uH, h1, rfl⟩, fun huR ↦ hv_notR (hR_cl u huR v hvS hadjuw)⟩
            · exact absurd hadjH (T.hno21 uH h2 wH hwH)
            · exact absurd hadjH (T.hno31 uH h3 wH hwH)
            · exact absurd (congrArg valU (hS1.trans hTu1)) hu1_ne
            · exact Finset.mem_union_right _ (by have : u = T.u₂.1.1 := congrArg valU hS2; simp [this])
    have hle := (Finset.card_le_card hsub').trans (Finset.card_union_le _ _)
    simp only [Finset.card_singleton] at hle
    omega


/-- A pure-(u_a, w_b) component `(A, B)` inside Side 1 of `T` (with `B = A.image f₁`). -/
structure PureComp {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂}
    {w₁ w₂ : {w : W // w ≠ w₀}}
    (T : Trisector (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (u_o : U) (w_o : W) where
  A : Finset U
  B : Finset W
  hA_sub : A ⊆ T.U₁.image fun u ↦ u.1.1
  hB_sub : B ⊆ T.W₁.image fun w ↦ w.1.1
  hA_ne : A.Nonempty
  hM : {u : U // u ∈ (T.U₁.image fun u ↦ u.1.1) \ A} ≃ {w : W // w ∈ (T.W₁.image fun w ↦ w.1.1) \ B}
  hM_adj : ∀ u, G.adj u.val (hM u).val
  hno_AB' : ∀ u ∈ A, ∀ w ∈ (T.W₁.image fun w ↦ w.1.1) \ B, ¬ G.adj u w
  hno_A'B : ∀ u ∈ (T.U₁.image fun u ↦ u.1.1) \ A, ∀ w ∈ B, ¬ G.adj u w
  hno_wo : ∀ u ∈ A, ¬ G.adj u w_o
  hno_uo : ∀ w ∈ B, ¬ G.adj u_o w

/-- **Pure-split lemma:** On Side 1 of `T`, if `¬ SideHasLink ... u_a w_o` and `¬ SideHasLink ... u_o w_b`,
and `u_a` has a neighbor in `T.W₁`, then forward reachability `R(u_a)` gives a `PureComp T u_o w_o`. -/
lemma pure_split_of_no_cross {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂}
    {w₁ w₂ : {w : W // w ≠ w₀}}
    (hGbr : G.IsBrace) (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (T : Trisector (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hTu1 : T.u₁ = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩)
    (hTw1 : T.w₁ = ⟨w₁, hdegU.1⟩)
    (M₁ : {u : U // u ∈ T.U₁.image fun u ↦ u.1.1} ≃ {w : W // w ∈ T.W₁.image fun w ↦ w.1.1})
    (hM₁ : ∀ u, G.adj u.val (M₁ u).val)
    (f₁ : U → W) (hf₁ : ∀ u (hu : u ∈ T.U₁.image fun u ↦ u.1.1), f₁ u = (M₁ ⟨u, hu⟩).val)
    {u_a u_o : U} (hua : (u_a = u₁ ∧ u_o = u₂) ∨ (u_a = u₂ ∧ u_o = u₁))
    {w_b w_o : W} (hwb : (w_b = w₁.1 ∧ w_o = w₂.1) ∨ (w_b = w₂.1 ∧ w_o = w₁.1))
    (hw_ex : ∃ w ∈ T.W₁, G.adj u_a w.1.1)
    (hno1 : ¬ SideHasLink G f₁ (T.U₁.image fun u ↦ u.1.1) u_a w_o)
    (hno2 : ¬ SideHasLink G f₁ (T.U₁.image fun u ↦ u.1.1) u_o w_b) :
    Nonempty (PureComp T u_o w_o) := by
  classical
  let valU : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} → U := fun u ↦ u.1.1
  let valW : {w : {w : W // w ≠ w₀} // w ≠ w₂} → W := fun w ↦ w.1.1
  let SU1 := T.U₁.image valU
  let SW1 := T.W₁.image valW
  let mkR : U → Finset U := fun u_src ↦
    SU1.filter fun v ↦
      ∃ s ∈ SU1, G.adj u_src (f₁ s) ∧ ∃ L : List U, ∃ hL : FinChain G f₁ SU1 s L,
        L[L.length - 1]'(Nat.sub_lt hL.hne zero_lt_one) = v
  let R₁ := mkR u_a
  let R₂ := mkR u_o
  have hcl : ∀ u_src, ∀ u ∈ mkR u_src, ∀ v ∈ SU1, G.adj u (f₁ v) → v ∈ mkR u_src := by
    intro u_src u hu v hv hadjuv
    obtain ⟨_, s, hs, hadjs, L, hL, hlast⟩ := Finset.mem_filter.mp hu
    by_cases hvL : v ∈ L
    · have hi : L.idxOf v < L.length := List.idxOf_lt_length_iff.mpr hvL
      let L' := L.take (L.idxOf v + 1)
      have hL'len : L'.length = L.idxOf v + 1 := by simp [L', List.length_take]; omega
      refine Finset.mem_filter.mpr ⟨hv, s, hs, hadjs, L', ?_, ?_⟩
      · refine ⟨hL.nodup.take, by omega, ?_, fun z hz ↦ hL.mem_S z (List.mem_of_mem_take hz), ?_⟩
        · simp [L', List.getElem_take]; exact hL.head_eq
        · intro k hk; have hk' : k + 1 < L.length := by omega
          simpa [L', List.getElem_take] using hL.step k hk'
      · have : L'[L'.length - 1]'(by omega) = L[L.idxOf v]'hi := by simp [L', hL'len, List.getElem_take]
        rw [this]; exact List.getElem_idxOf hi
    · let L' := L ++ [v]
      have hL'len : L'.length = L.length + 1 := by simp [L']
      refine Finset.mem_filter.mpr ⟨hv, s, hs, hadjs, L', ?_, ?_⟩
      · refine ⟨List.nodup_append.mpr ⟨hL.nodup, List.nodup_singleton v, fun a ha b hb ↦ by
            rw [List.mem_singleton.mp hb]; exact fun h ↦ hvL (h ▸ ha)⟩, by omega, ?_, ?_, ?_⟩
        · rw [List.getElem_append_left hL.hne]; exact hL.head_eq
        · intro z hz
          rcases List.mem_append.mp hz with h | h
          · exact hL.mem_S z h
          · rw [List.mem_singleton.mp h]; exact hv
        · intro k hk
          by_cases hkl : k + 1 < L.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hkl]
            exact hL.step k hkl
          · have hk_eq : k = L.length - 1 := by omega
            have h1 : L'[k]'(by omega) = L[L.length - 1]'(Nat.sub_lt hL.hne zero_lt_one) := by
              rw [List.getElem_append_left (by omega)]; congr 1
            have h2 : L'[k + 1]'hk = v := by
              have : k + 1 = L.length := by omega
              simp [L', this]
            rw [h1, h2, hlast]; exact hadjuv
      · simp [L']
  -- 1. R₁ is nonempty
  have hR1_ne : R₁.Nonempty := by
    obtain ⟨w, hw, hadjw⟩ := hw_ex
    let s := M₁.symm ⟨valW w, Finset.mem_image.mpr ⟨w, hw, rfl⟩⟩
    have hfs : f₁ s.val = valW w := by rw [hf₁ _ s.property]; exact congrArg Subtype.val (M₁.apply_symm_apply _)
    exact ⟨s.val, Finset.mem_filter.mpr ⟨s.property, s.val, s.property, hfs ▸ hadjw, [s.val],
      ⟨by simp, by simp, by simp, fun z hz ↦ by rw [List.mem_singleton.mp hz]; exact s.property, fun i hi ↦ by simp at hi⟩, by simp⟩⟩
  -- 2. R₁ and R₂ are disjoint!
  have hR12_disj : Disjoint R₁ R₂ := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    let Rv : Finset U := R₁ ∩ R₂
    have hRv_ne : Rv.Nonempty := ⟨v, Finset.mem_inter.mpr ⟨hv1, hv2⟩⟩
    have hRv_sub : Rv ⊆ SU1 := fun u hu ↦ (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).1
    have hRv_cl : ∀ u ∈ Rv, ∀ z ∈ SU1, G.adj u (f₁ z) → z ∈ Rv := fun u hu z hz hadjuz ↦
      Finset.mem_inter.mpr ⟨hcl u_a u (Finset.mem_inter.mp hu).1 z hz hadjuz,
                            hcl u_o u (Finset.mem_inter.mp hu).2 z hz hadjuz⟩
    have hRv_le : Rv.card + 2 ≤ Fintype.card U := by
      have hdisj : Disjoint Rv ({u₀, u₂} : Finset U) := by
        rw [Finset.disjoint_left]; intro u hu hm
        obtain ⟨uH, _, rfl⟩ := Finset.mem_image.mp (hRv_sub hu)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h
        · exact uH.2 (Subtype.ext h)
        · exact uH.1.2 h
      have hle := Finset.card_le_univ (Rv ∪ {u₀, u₂})
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hu₀] at hle
      exact hle
    have hNRv_card : Rv.card + 2 ≤ (Finset.univ.filter (fun w ↦ ∃ u ∈ Rv, G.adj u w)).card :=
      hGbr.2 Rv hRv_ne hRv_le
    have hNRv_sub : Finset.univ.filter (fun w ↦ ∃ u ∈ Rv, G.adj u w) ⊆ Rv.image f₁ ∪ {T.w₂.1.1} := by
      intro w hw
      obtain ⟨u, huRv, hadjuw⟩ := (Finset.mem_filter.mp hw).2
      obtain ⟨uH, huH, rfl⟩ := Finset.mem_image.mp (hRv_sub huRv)
      by_cases hw0 : w = w₀
      · rw [hw0, bicBoth_w0_adj_iff hadj hdegW] at hadjuw
        rcases hadjuw with h | h | h
        · exact absurd (Subtype.ext h) uH.2
        · exact absurd (by have : uH = T.u₁ := hTu1.symm ▸ Subtype.ext (Subtype.ext h); simp [this])
            (Finset.disjoint_left.mp T.hU_disjS (show uH ∈ _ by simp [huH]))
        · exact absurd h uH.1.2
      · by_cases hwb_eq : w = w_b
        · obtain ⟨_, s, hs, hadjs, L, hL, hlast⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp huRv).2
          exact absurd ⟨s, hs, hadjs, L, hL, hlast.symm ▸ hwb_eq ▸ hadjuw⟩ hno2
        · by_cases hwo_eq : w = w_o
          · obtain ⟨_, s, hs, hadjs, L, hL, hlast⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp huRv).1
            exact absurd ⟨s, hs, hadjs, L, hL, hlast.symm ▸ hwo_eq ▸ hadjuw⟩ hno1
          · have hw1_ne : w ≠ w₁.1 := by rcases hwb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
            have hw2_ne : w ≠ w₂.1 := by rcases hwb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
            let wH : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨⟨w, hw0⟩, fun h ↦ hw2_ne (congrArg Subtype.val h)⟩
            have hcov : wH ∈ T.W₁ ∪ T.W₂ ∪ T.W₃ ∪ {T.w₁, T.w₂} := by rw [T.hW_cover]; exact Finset.mem_univ _
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hcov
            have hu1_ne : uH.1.1 ≠ u₁ := fun h ↦ Finset.disjoint_left.mp T.hU_disjS (show uH ∈ _ by simp [huH])
              (by have : uH = T.u₁ := hTu1.symm ▸ Subtype.ext (Subtype.ext h); simp [this])
            have hbw : wH.1 ≠ w₁ := fun h ↦ hw1_ne (congrArg Subtype.val h)
            have hadjH : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj uH wH := by
              rw [bicBoth_adj_iff hdegW]; simpa [wH, hu1_ne, hbw] using hadjuw
            rcases hcov with ((h1 | h2) | h3) | (hS1 | hS2)
            · apply Finset.mem_union_left
              let z := M₁.symm ⟨w, Finset.mem_image.mpr ⟨wH, h1, rfl⟩⟩
              have hfz : f₁ z.val = w := by rw [hf₁ _ z.property]; exact congrArg Subtype.val (M₁.apply_symm_apply _)
              exact Finset.mem_image.mpr ⟨z.val, hRv_cl _ huRv _ z.property (hfz.symm ▸ hadjuw), hfz⟩
            · exact absurd hadjH (T.hno12 uH huH wH h2)
            · exact absurd hadjH (T.hno13 uH huH wH h3)
            · exact absurd (congrArg valW (hS1.trans hTw1)) hw1_ne
            · exact Finset.mem_union_right _ (by have : w = T.w₂.1.1 := congrArg valW hS2; simp [this])
    have hle := (Finset.card_le_card hNRv_sub).trans (Finset.card_union_le _ _)
    have him := Finset.card_image_le (f := f₁) (s := Rv)
    simp only [Finset.card_singleton] at hle
    omega
  -- 3. R₁ ∪ R₂ = SU1!
  have hR12_cov : SU1 \ (R₁ ∪ R₂) = ∅ := by
    by_contra hne
    let X := SU1 \ (R₁ ∪ R₂)
    have hX_ne : X.Nonempty := Finset.ne_empty_iff_nonempty.mp hne
    let MX := X.image f₁
    have hMX_card : MX.card = X.card := by
      refine Finset.card_image_of_injOn fun a ha b hb hab ↦ ?_
      have haS := (Finset.mem_sdiff.mp ha).1; have hbS := (Finset.mem_sdiff.mp hb).1
      rw [hf₁ a haS, hf₁ b hbS] at hab
      exact congrArg Subtype.val (M₁.injective (Subtype.ext hab))
    have hMX_ne : MX.Nonempty := hX_ne.image f₁
    have hMX_le : MX.card + 2 ≤ Fintype.card W := by
      have hdisj : Disjoint MX ({w₀, w₂.1} : Finset W) := by
        rw [Finset.disjoint_left]; intro w hw hm
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
        have huS := (Finset.mem_sdiff.mp hu).1
        rw [hf₁ u huS] at hm
        obtain ⟨wH, _, hval⟩ := Finset.mem_image.mp (M₁ ⟨u, huS⟩).property
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h
        · exact wH.1.2 (hval.trans h)
        · exact wH.2 (Subtype.ext (hval.trans h))
      have hle := Finset.card_le_univ (MX ∪ {w₀, w₂.1})
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair w₂.2.symm] at hle
      exact hle
    have hGbrD : G.dual.IsBrace := isBrace_dual hGbr
    have hNMX_card : MX.card + 2 ≤ (Finset.univ.filter (fun u ↦ ∃ w ∈ MX, G.dual.adj w u)).card :=
      hGbrD.2 MX hMX_ne hMX_le
    have hsub' : Finset.univ.filter (fun u ↦ ∃ w ∈ MX, G.dual.adj w u) ⊆ X ∪ {T.u₂.1.1} := by
      intro u hu
      obtain ⟨w, hwMX, hadjuw⟩ := (Finset.mem_filter.mp hu).2
      change G.adj u w at hadjuw
      obtain ⟨v, hvX, rfl⟩ := Finset.mem_image.mp hwMX
      have hvS : v ∈ SU1 := (Finset.mem_sdiff.mp hvX).1
      have hv_not12 : v ∉ R₁ ∪ R₂ := (Finset.mem_sdiff.mp hvX).2
      have hfv_SW1 : f₁ v ∈ SW1 := by rw [hf₁ v hvS]; exact (M₁ ⟨v, hvS⟩).property
      obtain ⟨wH, hwH, hwH_val⟩ := Finset.mem_image.mp hfv_SW1
      by_cases hu0 : u = u₀
      · rw [hu0, bicBoth_u0_adj_iff hadj hdegW hdegU] at hadjuw
        rcases hadjuw with h | h | h
        · exact absurd (hwH_val.trans h) wH.1.2
        · exact absurd (by have : wH = T.w₁ := hTw1.symm ▸ Subtype.ext (Subtype.ext (hwH_val.trans h)); simp [this])
            (Finset.disjoint_left.mp T.hW_disjS (show wH ∈ _ by simp [hwH]))
        · exact absurd (Subtype.ext (hwH_val.trans h)) wH.2
      · by_cases hua_eq : u = u_a
        · exfalso; apply hv_not12; apply Finset.mem_union_left
          exact Finset.mem_filter.mpr ⟨hvS, v, hvS, hua_eq ▸ hadjuw, [v],
            ⟨by simp, by simp, by simp, fun z hz ↦ by rw [List.mem_singleton.mp hz]; exact hvS, fun i hi ↦ by simp at hi⟩, by simp⟩
        · by_cases huo_eq : u = u_o
          · exfalso; apply hv_not12; apply Finset.mem_union_right
            exact Finset.mem_filter.mpr ⟨hvS, v, hvS, huo_eq ▸ hadjuw, [v],
              ⟨by simp, by simp, by simp, fun z hz ↦ by rw [List.mem_singleton.mp hz]; exact hvS, fun i hi ↦ by simp at hi⟩, by simp⟩
          · have hu1_ne : u ≠ u₁ := by rcases hua with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
            have hu2_ne : u ≠ u₂ := by rcases hua with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
            let uH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u, hu2_ne⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩
            have hcov : uH ∈ T.U₁ ∪ T.U₂ ∪ T.U₃ ∪ {T.u₁, T.u₂} := by rw [T.hU_cover]; exact Finset.mem_univ _
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hcov
            have hw1_ne : wH.1 ≠ w₁ := fun h ↦ Finset.disjoint_left.mp T.hW_disjS (show wH ∈ _ by simp [hwH])
              (by have : wH = T.w₁ := hTw1.symm ▸ Subtype.ext h; simp [this])
            have hadjH : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj uH wH := by
              rw [bicBoth_adj_iff hdegW]; simp only [uH, hu1_ne, hw1_ne, ↓reduceIte]; change G.adj u (valW wH); rw [hwH_val]; exact hadjuw
            rcases hcov with ((h1 | h2) | h3) | (hS1 | hS2)
            · apply Finset.mem_union_left
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨uH, h1, rfl⟩, fun hu12 ↦ hv_not12 ?_⟩
              rcases Finset.mem_union.mp hu12 with h | h
              · exact Finset.mem_union_left _ (hcl u_a u h v hvS hadjuw)
              · exact Finset.mem_union_right _ (hcl u_o u h v hvS hadjuw)
            · exact absurd hadjH (T.hno21 uH h2 wH hwH)
            · exact absurd hadjH (T.hno31 uH h3 wH hwH)
            · exact absurd (congrArg valU (hS1.trans hTu1)) hu1_ne
            · exact Finset.mem_union_right _ (by have : u = T.u₂.1.1 := congrArg valU hS2; simp [this])
    have hle := (Finset.card_le_card hsub').trans (Finset.card_union_le _ _)
    simp only [Finset.card_singleton] at hle
    omega
  -- 4. Assemble PureComp T u_o w_o with A = R₁, B = R₁.image f₁!
  let B := R₁.image f₁
  have hR1_sub : R₁ ⊆ SU1 := Finset.filter_subset _ _
  have hB_sub : B ⊆ SW1 := by
    intro w hw; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    rw [hf₁ u (hR1_sub hu)]; exact (M₁ ⟨u, hR1_sub hu⟩).property
  have hSdiff_eq : SU1 \ R₁ = R₂ := by
    ext u; simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨huS, hu1⟩
      by_contra hu2
      have : u ∈ SU1 \ (R₁ ∪ R₂) := Finset.mem_sdiff.mpr ⟨huS, by simp [hu1, hu2]⟩
      rw [hR12_cov] at this; exact Finset.notMem_empty _ this
    · intro hu2
      exact ⟨(Finset.mem_filter.mp hu2).1, Finset.disjoint_right.mp hR12_disj hu2⟩
  have hM_rest_fun : ∀ u : {u : U // u ∈ SU1 \ R₁}, (M₁ ⟨u.val, (Finset.mem_sdiff.mp u.property).1⟩).val ∈ SW1 \ B := by
    intro u
    have huS := (Finset.mem_sdiff.mp u.property).1
    have hu1 := (Finset.mem_sdiff.mp u.property).2
    refine Finset.mem_sdiff.mpr ⟨(M₁ ⟨u.val, huS⟩).property, fun hm ↦ hu1 ?_⟩
    obtain ⟨v, hv1, hfv⟩ := Finset.mem_image.mp hm
    rw [hf₁ v (hR1_sub hv1)] at hfv
    have heq : v = u.val := congrArg Subtype.val (M₁.injective (Subtype.ext hfv))
    exact heq ▸ hv1
  let eRest : {u : U // u ∈ SU1 \ R₁} ≃ {w : W // w ∈ SW1 \ B} :=
    { toFun := fun u ↦ ⟨(M₁ ⟨u.val, (Finset.mem_sdiff.mp u.property).1⟩).val, hM_rest_fun u⟩
      invFun := fun w ↦ ⟨(M₁.symm ⟨w.val, (Finset.mem_sdiff.mp w.property).1⟩).val, by
        refine Finset.mem_sdiff.mpr ⟨(M₁.symm ⟨w.val, (Finset.mem_sdiff.mp w.property).1⟩).property, fun hm ↦ ?_⟩
        apply (Finset.mem_sdiff.mp w.property).2
        refine Finset.mem_image.mpr ⟨_, hm, ?_⟩
        rw [hf₁ _ (M₁.symm ⟨w.val, (Finset.mem_sdiff.mp w.property).1⟩).property]
        exact congrArg Subtype.val (M₁.apply_symm_apply _)⟩
      left_inv := fun u ↦ Subtype.ext (by dsimp only; exact congrArg Subtype.val (M₁.symm_apply_apply ⟨u.val, (Finset.mem_sdiff.mp u.property).1⟩))
      right_inv := fun w ↦ Subtype.ext (by dsimp only; exact congrArg Subtype.val (M₁.apply_symm_apply ⟨w.val, (Finset.mem_sdiff.mp w.property).1⟩)) }
  refine ⟨⟨R₁, B, hR1_sub, hB_sub, hR1_ne, eRest, fun u ↦ hM₁ ⟨u.val, (Finset.mem_sdiff.mp u.property).1⟩, ?_, ?_, ?_, ?_⟩⟩
  · intro u hu w hw hadjuw
    have hwS := (Finset.mem_sdiff.mp hw).1
    have hwB := (Finset.mem_sdiff.mp hw).2
    let v := M₁.symm ⟨w, hwS⟩
    have hfv : f₁ v.val = w := by rw [hf₁ _ v.property]; exact congrArg Subtype.val (M₁.apply_symm_apply _)
    have hv1 : v.val ∈ R₁ := hcl u_a u hu v.val v.property (hfv.symm ▸ hadjuw)
    exact hwB (Finset.mem_image.mpr ⟨v.val, hv1, hfv⟩)
  · intro u hu w hw hadjuw
    have hu2 : u ∈ R₂ := hSdiff_eq ▸ hu
    obtain ⟨v, hv1, rfl⟩ := Finset.mem_image.mp hw
    have hv2 : v ∈ R₂ := hcl u_o u hu2 v (hR1_sub hv1) hadjuw
    exact Finset.disjoint_left.mp hR12_disj hv1 hv2
  · intro u hu hadju
    obtain ⟨_, s, hs, hadjs, L, hL, hlast⟩ := Finset.mem_filter.mp hu
    exact hno1 ⟨s, hs, hadjs, L, hL, hlast.symm ▸ hadju⟩
  · intro w hw hadjuo
    obtain ⟨v, hv1, rfl⟩ := Finset.mem_image.mp hw
    have hv2 : v ∈ R₂ := Finset.mem_filter.mpr ⟨hR1_sub hv1, v, hR1_sub hv1, hadjuo, [v],
      ⟨by simp, by simp, by simp, fun z hz ↦ by rw [List.mem_singleton.mp hz]; exact hR1_sub hv1, fun i hi ↦ by simp at hi⟩, by simp⟩
    exact Finset.disjoint_left.mp hR12_disj hv1 hv2


/-- Given a `PureComp T u_o w_o` on Side 1 of `T`, the piece `T'.piece1` at cut `{u_a, T.u₂.1.1, w_b, T.w₂.1.1}`
with side `(c.A, c.B)` is a conformal subgraph (hence matching minor) of `T.piece1`, so it is Pfaffian. -/
lemma pureComp_piece_pfaffian {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂}
    {w₁ w₂ : {w : W // w ≠ w₀}}
    (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (T : Trisector (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hm1 : HasMatchingMinor T.piece1 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hTu1 : T.u₁ = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩)
    (hTw1 : T.w₁ = ⟨w₁, hdegU.1⟩)
    {u_a u_o : U} (hua : (u_a = u₁ ∧ u_o = u₂) ∨ (u_a = u₂ ∧ u_o = u₁))
    {w_b w_o : W} (hwb : (w_b = w₁.1 ∧ w_o = w₂.1) ∨ (w_b = w₂.1 ∧ w_o = w₁.1))
    (c : PureComp T u_o w_o)
    (T' : Trisector G)
    (hT'_u1 : T'.u₁ = u_a) (hT'_u2 : T'.u₂ = T.u₂.1.1)
    (hT'_w1 : T'.w₁ = w_b) (hT'_w2 : T'.w₂ = T.w₂.1.1)
    (hT'_U1 : T'.U₁ = c.A) (hT'_W1 : T'.W₁ = c.B) :
    HasBipartitePfaffianSigning T'.piece1 := by
  classical
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let valU : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} → U := fun u ↦ u.1.1
  let valW : {w : {w : W // w ≠ w₀} // w ≠ w₂} → W := fun w ↦ w.1.1
  have hvalU_inj : Function.Injective valU := fun a b h ↦ Subtype.ext (Subtype.ext h)
  have hvalW_inj : Function.Injective valW := fun a b h ↦ Subtype.ext (Subtype.ext h)
  have hpfH : HasBipartitePfaffianSigning H :=
    hasBipartitePfaffianSigning_of_matchingMinor (hasMatchingMinor_bicBoth hGbr hadj hdegW hdegU) hpf
  have hpf1 : HasBipartitePfaffianSigning T.piece1 :=
    hasBipartitePfaffianSigning_of_matchingMinor hm1 hpfH
  -- Embed T'.piece1 into T.piece1 as a ConformalSubgraph!
  have h_to_U1 : ∀ u ∈ T'.U₁, ∃ uH ∈ T.U₁, valU uH = u := fun u hu ↦
    Finset.mem_image.mp (c.hA_sub (hT'_U1 ▸ hu))
  have h_to_W1 : ∀ w ∈ T'.W₁, ∃ wH ∈ T.W₁, valW wH = w := fun w hw ↦
    Finset.mem_image.mp (c.hB_sub (hT'_W1 ▸ hw))
  let ιU_fn : T'.cut1.Piece1U → T.cut1.Piece1U := fun u ↦
    if hu : u.val ∈ T'.U₁ then
      ⟨(h_to_U1 u.val hu).choose, Finset.mem_union_left _ (h_to_U1 u.val hu).choose_spec.1⟩
    else if h1 : u.val = T'.u₁ then
      ⟨T.u₁, Finset.mem_union_right _ (by simp [FourCut.S_U, Trisector.cut1])⟩
    else
      ⟨T.u₂, Finset.mem_union_right _ (by simp [FourCut.S_U, Trisector.cut1])⟩
  let ιW_fn : T'.cut1.Piece1W → T.cut1.Piece1W := fun w ↦
    if hw : w.val ∈ T'.W₁ then
      ⟨(h_to_W1 w.val hw).choose, Finset.mem_union_left _ (h_to_W1 w.val hw).choose_spec.1⟩
    else if h1 : w.val = T'.w₁ then
      ⟨T.w₁, Finset.mem_union_right _ (by simp [FourCut.S_W, Trisector.cut1])⟩
    else
      ⟨T.w₂, Finset.mem_union_right _ (by simp [FourCut.S_W, Trisector.cut1])⟩
  have hιU_inj : Function.Injective ιU_fn := by
    intro a b hab
    have hval := congrArg Subtype.val hab
    by_cases ha : a.val ∈ T'.U₁ <;> by_cases hb : b.val ∈ T'.U₁
    · simp only [ιU_fn, ha, hb, ↓reduceDIte] at hval
      have h1 := (h_to_U1 a.val ha).choose_spec.2
      have h2 := (h_to_U1 b.val hb).choose_spec.2
      exact Subtype.ext (h1.symm.trans ((congrArg valU hval).trans h2))
    · simp only [ιU_fn, ha, hb, ↓reduceDIte] at hval
      have ha_U1 := (h_to_U1 a.val ha).choose_spec.1
      split_ifs at hval
      · exact absurd (by rw [hval]; exact Finset.mem_insert_self _ _) (Finset.disjoint_left.mp T.hU_disjS (Finset.mem_union_left _ (Finset.mem_union_left _ ha_U1)))
      · exact absurd (by rw [hval]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Finset.disjoint_left.mp T.hU_disjS (Finset.mem_union_left _ (Finset.mem_union_left _ ha_U1)))
    · simp only [ιU_fn, ha, hb, ↓reduceDIte] at hval
      have hb_U1 := (h_to_U1 b.val hb).choose_spec.1
      split_ifs at hval
      · exact absurd (by rw [← hval]; exact Finset.mem_insert_self _ _) (Finset.disjoint_left.mp T.hU_disjS (Finset.mem_union_left _ (Finset.mem_union_left _ hb_U1)))
      · exact absurd (by rw [← hval]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Finset.disjoint_left.mp T.hU_disjS (Finset.mem_union_left _ (Finset.mem_union_left _ hb_U1)))
    · simp only [ιU_fn, ha, hb, ↓reduceDIte] at hval
      have haS : a.val = T'.u₁ ∨ a.val = T'.u₂ := by
        rcases Finset.mem_union.mp a.property with h | h
        · exact absurd h ha
        · simpa [FourCut.S_U, Trisector.cut1] using h
      have hbS : b.val = T'.u₁ ∨ b.val = T'.u₂ := by
        rcases Finset.mem_union.mp b.property with h | h
        · exact absurd h hb
        · simpa [FourCut.S_U, Trisector.cut1] using h
      rcases haS with ha1 | ha2 <;> rcases hbS with hb1 | hb2
      · exact Subtype.ext (ha1.trans hb1.symm)
      · simp only [ha1, hb2, ↓reduceIte, T'.hu.symm] at hval; exact absurd hval T.hu
      · simp only [ha2, hb1, ↓reduceIte, T'.hu.symm] at hval; exact absurd hval.symm T.hu
      · exact Subtype.ext (ha2.trans hb2.symm)
  have hιW_inj : Function.Injective ιW_fn := by
    intro a b hab
    have hval := congrArg Subtype.val hab
    by_cases ha : a.val ∈ T'.W₁ <;> by_cases hb : b.val ∈ T'.W₁
    · simp only [ιW_fn, ha, hb, ↓reduceDIte] at hval
      have h1 := (h_to_W1 a.val ha).choose_spec.2
      have h2 := (h_to_W1 b.val hb).choose_spec.2
      exact Subtype.ext (h1.symm.trans ((congrArg valW hval).trans h2))
    · simp only [ιW_fn, ha, hb, ↓reduceDIte] at hval
      have ha_W1 := (h_to_W1 a.val ha).choose_spec.1
      split_ifs at hval
      · exact absurd (by rw [hval]; exact Finset.mem_insert_self _ _) (Finset.disjoint_left.mp T.hW_disjS (Finset.mem_union_left _ (Finset.mem_union_left _ ha_W1)))
      · exact absurd (by rw [hval]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Finset.disjoint_left.mp T.hW_disjS (Finset.mem_union_left _ (Finset.mem_union_left _ ha_W1)))
    · simp only [ιW_fn, ha, hb, ↓reduceDIte] at hval
      have hb_W1 := (h_to_W1 b.val hb).choose_spec.1
      split_ifs at hval
      · exact absurd (by rw [← hval]; exact Finset.mem_insert_self _ _) (Finset.disjoint_left.mp T.hW_disjS (Finset.mem_union_left _ (Finset.mem_union_left _ hb_W1)))
      · exact absurd (by rw [← hval]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Finset.disjoint_left.mp T.hW_disjS (Finset.mem_union_left _ (Finset.mem_union_left _ hb_W1)))
    · simp only [ιW_fn, ha, hb, ↓reduceDIte] at hval
      have haS : a.val = T'.w₁ ∨ a.val = T'.w₂ := by
        rcases Finset.mem_union.mp a.property with h | h
        · exact absurd h ha
        · simpa [FourCut.S_W, Trisector.cut1] using h
      have hbS : b.val = T'.w₁ ∨ b.val = T'.w₂ := by
        rcases Finset.mem_union.mp b.property with h | h
        · exact absurd h hb
        · simpa [FourCut.S_W, Trisector.cut1] using h
      rcases haS with ha1 | ha2 <;> rcases hbS with hb1 | hb2
      · exact Subtype.ext (ha1.trans hb1.symm)
      · simp only [ha1, hb2, ↓reduceIte, T'.hw.symm] at hval; exact absurd hval T.hw
      · simp only [ha2, hb1, ↓reduceIte, T'.hw.symm] at hval; exact absurd hval.symm T.hw
      · exact Subtype.ext (ha2.trans hb2.symm)
  have hmap_adj : ∀ u w, T'.piece1.adj u w → T.piece1.adj (ιU_fn u) (ιW_fn w) := by
    intro u w hadj'
    by_cases hu : u.val ∈ T'.U₁ <;> by_cases hw : w.val ∈ T'.W₁
    · simp only [ιU_fn, ιW_fn, hu, hw, ↓reduceDIte]
      have hadjG : G.adj u.val w.val := by
        rcases hadj' with h | ⟨hS, _⟩
        · exact h
        · exact absurd hS (Finset.disjoint_left.mp T'.hU_disjS (show u.val ∈ _ by simp [hu]))
      apply Or.inl
      rw [bicBoth_adj_iff hdegW]
      have huH_U1 := (h_to_U1 u.val hu).choose_spec.1
      have huH_val := (h_to_U1 u.val hu).choose_spec.2
      have hwH_W1 := (h_to_W1 w.val hw).choose_spec.1
      have hwH_val := (h_to_W1 w.val hw).choose_spec.2
      have hu1_ne : (h_to_U1 u.val hu).choose.1.1 ≠ u₁ := fun h ↦
        Finset.disjoint_left.mp T.hU_disjS (Finset.mem_union_left _ (Finset.mem_union_left _ huH_U1))
          (by have : (h_to_U1 u.val hu).choose = T.u₁ := hTu1.symm ▸ Subtype.ext (Subtype.ext h); simp [this])
      have hw1_ne : (h_to_W1 w.val hw).choose.1 ≠ w₁ := fun h ↦
        Finset.disjoint_left.mp T.hW_disjS (Finset.mem_union_left _ (Finset.mem_union_left _ hwH_W1))
          (by have : (h_to_W1 w.val hw).choose = T.w₁ := hTw1.symm ▸ Subtype.ext h; simp [this])
      simp only [hu1_ne, hw1_ne, ↓reduceIte]
      change G.adj (valU _) (valW _); rw [huH_val, hwH_val]; exact hadjG
    · simp only [ιU_fn, ιW_fn, hu, hw, ↓reduceDIte]
      have hadjG : G.adj u.val w.val := by
        rcases hadj' with h | ⟨hS, _⟩
        · exact h
        · exact absurd hS (Finset.disjoint_left.mp T'.hU_disjS (show u.val ∈ _ by simp [hu]))
      have hwS : w.val = T'.w₁ ∨ w.val = T'.w₂ := by
        rcases Finset.mem_union.mp w.property with h | h
        · exact absurd h hw
        · simpa [FourCut.S_W, Trisector.cut1] using h
      apply Or.inl
      have huH_U1 := (h_to_U1 u.val hu).choose_spec.1
      have huH_val := (h_to_U1 u.val hu).choose_spec.2
      have hu1_ne : (h_to_U1 u.val hu).choose.1.1 ≠ u₁ := fun h ↦
        Finset.disjoint_left.mp T.hU_disjS (Finset.mem_union_left _ (Finset.mem_union_left _ huH_U1))
          (by have : (h_to_U1 u.val hu).choose = T.u₁ := hTu1.symm ▸ Subtype.ext (Subtype.ext h); simp [this])
      rcases hwS with hw1 | hw2
      · simp only [hw1, ↓reduceDIte]
        rw [bicBoth_adj_iff hdegW]
        have hTw1_val : T.w₁.1 = w₁ := congrArg Subtype.val hTw1
        simp only [hu1_ne, hTw1_val, ↓reduceIte]
        change G.adj (valU _) w₁.1 ∨ G.adj (valU _) w₂.1; rw [huH_val]
        rw [hw1, hT'_w1] at hadjG
        rcases hwb with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl hadjG
        · exact Or.inr hadjG
      · simp only [hw2, T'.hw.symm, ↓reduceDIte]
        rw [bicBoth_adj_iff hdegW]
        have hTw2_ne : T.w₂.1 ≠ w₁ := fun h ↦ T.hw (hTw1.trans (Subtype.ext h.symm))
        simp only [hu1_ne, hTw2_ne, ↓reduceIte]
        change G.adj (valU _) T.w₂.1.1; rw [huH_val, ← hT'_w2, ← hw2]; exact hadjG
    · simp only [ιU_fn, ιW_fn, hu, hw, ↓reduceDIte]
      have hadjG : G.adj u.val w.val := by
        rcases hadj' with h | ⟨_, hS⟩
        · exact h
        · exact absurd hS (Finset.disjoint_left.mp T'.hW_disjS (show w.val ∈ _ by simp [hw]))
      have huS : u.val = T'.u₁ ∨ u.val = T'.u₂ := by
        rcases Finset.mem_union.mp u.property with h | h
        · exact absurd h hu
        · simpa [FourCut.S_U, Trisector.cut1] using h
      apply Or.inl
      have hwH_W1 := (h_to_W1 w.val hw).choose_spec.1
      have hwH_val := (h_to_W1 w.val hw).choose_spec.2
      have hw1_ne : (h_to_W1 w.val hw).choose.1 ≠ w₁ := fun h ↦
        Finset.disjoint_left.mp T.hW_disjS (Finset.mem_union_left _ (Finset.mem_union_left _ hwH_W1))
          (by have : (h_to_W1 w.val hw).choose = T.w₁ := hTw1.symm ▸ Subtype.ext h; simp [this])
      rcases huS with hu1 | hu2
      · simp only [hu1, ↓reduceDIte]
        rw [bicBoth_adj_iff hdegW]
        have hTu1_val : T.u₁.1.1 = u₁ := congrArg valU hTu1
        simp only [hTu1_val, hw1_ne, ↓reduceIte]
        change G.adj u₁ (valW _) ∨ G.adj u₂ (valW _); rw [hwH_val]
        rw [hu1, hT'_u1] at hadjG
        rcases hua with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl hadjG
        · exact Or.inr hadjG
      · simp only [hu2, T'.hu.symm, ↓reduceDIte]
        rw [bicBoth_adj_iff hdegW]
        have hTu2_ne : T.u₂.1.1 ≠ u₁ := fun h ↦ T.hu (hTu1.trans (Subtype.ext (Subtype.ext h.symm)))
        simp only [hTu2_ne, hw1_ne, ↓reduceIte]
        change G.adj T.u₂.1.1 (valW _); rw [hwH_val, ← hT'_u2, ← hu2]; exact hadjG
    · simp only [ιU_fn, ιW_fn, hu, hw, ↓reduceDIte]
      apply Or.inr
      constructor <;> split_ifs <;> simp [FourCut.S_U, FourCut.S_W, Trisector.cut1]
  -- Complement of range ιU_fn in T.cut1.Piece1U corresponds to (T.U₁.image valU) \ c.A!
  have hcompU : ∀ x : T.cut1.Piece1U, x ∉ Set.range ιU_fn ↔ x.val ∈ T.U₁ ∧ valU x.val ∉ c.A := by
    intro x
    constructor
    · intro hnot
      rcases Finset.mem_union.mp x.property with hx1 | hxS
      · refine ⟨hx1, fun hA ↦ hnot ?_⟩
        refine ⟨⟨valU x.val, Finset.mem_union_left _ (by change valU x.val ∈ T'.U₁; rw [hT'_U1]; exact hA)⟩, Subtype.ext ?_⟩
        have hm : valU x.val ∈ T'.U₁ := hT'_U1.symm ▸ hA
        simp only [ιU_fn, hm, ↓reduceDIte]
        exact hvalU_inj (h_to_U1 (valU x.val) hm).choose_spec.2
      · exfalso; apply hnot
        simp only [FourCut.S_U, Trisector.cut1, Finset.mem_insert, Finset.mem_singleton] at hxS
        rcases hxS with h1 | h2
        · refine ⟨⟨T'.u₁, Finset.mem_union_right _ (by simp [FourCut.S_U, Trisector.cut1])⟩, Subtype.ext ?_⟩
          have hnot1 : T'.u₁ ∉ T'.U₁ := fun h ↦ Finset.disjoint_left.mp T'.hU_disjS (show _ ∈ _ by simp [h]) (Finset.mem_insert_self _ _)
          simp only [ιU_fn, hnot1, ↓reduceDIte, ↓reduceIte, h1]
        · refine ⟨⟨T'.u₂, Finset.mem_union_right _ (by simp [FourCut.S_U, Trisector.cut1])⟩, Subtype.ext ?_⟩
          have hnot2 : T'.u₂ ∉ T'.U₁ := fun h ↦ Finset.disjoint_left.mp T'.hU_disjS (show _ ∈ _ by simp [h]) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          simp only [ιU_fn, hnot2, T'.hu.symm, ↓reduceDIte, ↓reduceIte, h2]
    · rintro ⟨hx1, hnotA⟩ ⟨a, ha⟩
      by_cases ha1 : a.val ∈ T'.U₁
      · have hval := congrArg Subtype.val ha
        simp only [ιU_fn, ha1, ↓reduceDIte] at hval
        have heq : valU x.val = a.val := by rw [← hval]; exact (h_to_U1 a.val ha1).choose_spec.2
        have haA : a.val ∈ c.A := hT'_U1 ▸ ha1; exact hnotA (heq.symm ▸ haA)
      · have hval := congrArg Subtype.val ha
        simp only [ιU_fn, ha1, ↓reduceDIte] at hval
        split_ifs at hval
        · exact Finset.disjoint_left.mp T.hU_disjS (show x.val ∈ _ by simp [hx1]) (by rw [← hval]; exact Finset.mem_insert_self _ _)
        · exact Finset.disjoint_left.mp T.hU_disjS (show x.val ∈ _ by simp [hx1]) (by rw [← hval]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hcompW : ∀ y : T.cut1.Piece1W, y ∉ Set.range ιW_fn ↔ y.val ∈ T.W₁ ∧ valW y.val ∉ c.B := by
    intro y
    constructor
    · intro hnot
      rcases Finset.mem_union.mp y.property with hy1 | hyS
      · refine ⟨hy1, fun hB ↦ hnot ?_⟩
        refine ⟨⟨valW y.val, Finset.mem_union_left _ (by change valW y.val ∈ T'.W₁; rw [hT'_W1]; exact hB)⟩, Subtype.ext ?_⟩
        have hm : valW y.val ∈ T'.W₁ := hT'_W1.symm ▸ hB
        simp only [ιW_fn, hm, ↓reduceDIte]
        exact hvalW_inj (h_to_W1 (valW y.val) hm).choose_spec.2
      · exfalso; apply hnot
        simp only [FourCut.S_W, Trisector.cut1, Finset.mem_insert, Finset.mem_singleton] at hyS
        rcases hyS with h1 | h2
        · refine ⟨⟨T'.w₁, Finset.mem_union_right _ (by simp [FourCut.S_W, Trisector.cut1])⟩, Subtype.ext ?_⟩
          have hnot1 : T'.w₁ ∉ T'.W₁ := fun h ↦ Finset.disjoint_left.mp T'.hW_disjS (show _ ∈ _ by simp [h]) (Finset.mem_insert_self _ _)
          simp only [ιW_fn, hnot1, ↓reduceDIte, ↓reduceIte, h1]
        · refine ⟨⟨T'.w₂, Finset.mem_union_right _ (by simp [FourCut.S_W, Trisector.cut1])⟩, Subtype.ext ?_⟩
          have hnot2 : T'.w₂ ∉ T'.W₁ := fun h ↦ Finset.disjoint_left.mp T'.hW_disjS (show _ ∈ _ by simp [h]) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          simp only [ιW_fn, hnot2, T'.hw.symm, ↓reduceDIte, ↓reduceIte, h2]
    · rintro ⟨hy1, hnotB⟩ ⟨b, hb⟩
      by_cases hb1 : b.val ∈ T'.W₁
      · have hval := congrArg Subtype.val hb
        simp only [ιW_fn, hb1, ↓reduceDIte] at hval
        have heq : valW y.val = b.val := by rw [← hval]; exact (h_to_W1 b.val hb1).choose_spec.2
        have hbB : b.val ∈ c.B := hT'_W1 ▸ hb1; exact hnotB (heq.symm ▸ hbB)
      · have hval := congrArg Subtype.val hb
        simp only [ιW_fn, hb1, ↓reduceDIte] at hval
        split_ifs at hval
        · exact Finset.disjoint_left.mp T.hW_disjS (show y.val ∈ _ by simp [hy1]) (by rw [← hval]; exact Finset.mem_insert_self _ _)
        · exact Finset.disjoint_left.mp T.hW_disjS (show y.val ∈ _ by simp [hy1]) (by rw [← hval]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  let eU_rest : {x : T.cut1.Piece1U // x ∉ Set.range ιU_fn} ≃ {u : U // u ∈ (T.U₁.image valU) \ c.A} :=
    { toFun := fun x ↦ ⟨valU x.val.val, Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨x.val.val, ((hcompU x.val).mp x.property).1, rfl⟩, ((hcompU x.val).mp x.property).2⟩⟩
      invFun := fun u ↦
        let hu1 := Finset.mem_image.mp (Finset.mem_sdiff.mp u.property).1
        ⟨⟨hu1.choose, Finset.mem_union_left _ hu1.choose_spec.1⟩,
         (hcompU _).mpr ⟨hu1.choose_spec.1, hu1.choose_spec.2.symm ▸ (Finset.mem_sdiff.mp u.property).2⟩⟩
      left_inv := fun x ↦ by
        apply Subtype.ext; apply Subtype.ext; apply hvalU_inj
        exact (Finset.mem_image.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨x.val.val, ((hcompU x.val).mp x.property).1, rfl⟩, ((hcompU x.val).mp x.property).2⟩)).1).choose_spec.2
      right_inv := fun u ↦ Subtype.ext (Finset.mem_image.mp (Finset.mem_sdiff.mp u.property).1).choose_spec.2 }
  let eW_rest : {w : W // w ∈ (T.W₁.image valW) \ c.B} ≃ {y : T.cut1.Piece1W // y ∉ Set.range ιW_fn} :=
    { toFun := fun w ↦
        let hw1 := Finset.mem_image.mp (Finset.mem_sdiff.mp w.property).1
        ⟨⟨hw1.choose, Finset.mem_union_left _ hw1.choose_spec.1⟩,
         (hcompW _).mpr ⟨hw1.choose_spec.1, hw1.choose_spec.2.symm ▸ (Finset.mem_sdiff.mp w.property).2⟩⟩
      invFun := fun y ↦ ⟨valW y.val.val, Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨y.val.val, ((hcompW y.val).mp y.property).1, rfl⟩, ((hcompW y.val).mp y.property).2⟩⟩
      left_inv := fun w ↦ Subtype.ext (Finset.mem_image.mp (Finset.mem_sdiff.mp w.property).1).choose_spec.2
      right_inv := fun y ↦ by
        apply Subtype.ext; apply Subtype.ext; apply hvalW_inj
        exact (Finset.mem_image.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨y.val.val, ((hcompW y.val).mp y.property).1, rfl⟩, ((hcompW y.val).mp y.property).2⟩)).1).choose_spec.2 }
  let cs : ConformalSubgraph T'.piece1 T.piece1 :=
    { ιU := ⟨ιU_fn, hιU_inj⟩, ιW := ⟨ιW_fn, hιW_inj⟩,
      map_adj := hmap_adj,
      M_rest := (eU_rest.trans c.hM).trans eW_rest,
      M_rest_adj := fun x ↦ by
        apply Or.inl
        have hadjG := c.hM_adj (eU_rest x)
        have hvalW_eq : valW (((eU_rest.trans c.hM).trans eW_rest) x).val.val = (c.hM (eU_rest x)).val :=
          (Finset.mem_image.mp (Finset.mem_sdiff.mp (c.hM (eU_rest x)).property).1).choose_spec.2
        have hxU1 : x.val.val ∈ T.U₁ := ((hcompU x.val).mp x.property).1
        have hyW1 : (((eU_rest.trans c.hM).trans eW_rest) x).val.val ∈ T.W₁ :=
          ((hcompW _).mp (((eU_rest.trans c.hM).trans eW_rest) x).property).1
        have hu1_ne : x.val.val.1.1 ≠ u₁ := fun h ↦ Finset.disjoint_left.mp T.hU_disjS (Finset.mem_union_left _ (Finset.mem_union_left _ hxU1))
          (by have : x.val.val = T.u₁ := hTu1.symm ▸ Subtype.ext (Subtype.ext h); simp [this])
        have hw1_ne : (((eU_rest.trans c.hM).trans eW_rest) x).val.val.1 ≠ w₁ := fun h ↦
          Finset.disjoint_left.mp T.hW_disjS (Finset.mem_union_left _ (Finset.mem_union_left _ hyW1))
            (by have : (((eU_rest.trans c.hM).trans eW_rest) x).val.val = T.w₁ := hTw1.symm ▸ Subtype.ext h; exact Finset.mem_insert.mpr (Or.inl this))
        rw [bicBoth_adj_iff hdegW]; simp only [hu1_ne, hw1_ne, ↓reduceIte]
        change G.adj (valU x.val.val) (valW _); rw [hvalW_eq]; exact hadjG }
  exact hasBipartitePfaffianSigning_of_matchingMinor (HasMatchingMinor.conformal cs) hpf1

/-- **Two pure components → Trisector of `G` with all 3 pieces as matching minors!** -/
lemma trisector_of_two_pure {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂}
    {w₁ w₂ : {w : W // w ≠ w₀}}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (T : Trisector (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hm1 : HasMatchingMinor T.piece1 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hm2 : HasMatchingMinor T.piece2 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hTu1 : T.u₁ = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩)
    (hTw1 : T.w₁ = ⟨w₁, hdegU.1⟩)
    {u_a u_o : U} (hua : (u_a = u₁ ∧ u_o = u₂) ∨ (u_a = u₂ ∧ u_o = u₁))
    {w_b w_o : W} (hwb : (w_b = w₁.1 ∧ w_o = w₂.1) ∨ (w_b = w₂.1 ∧ w_o = w₁.1))
    (c1 : PureComp T u_o w_o) (c2 : PureComp T.rot u_o w_o) :
    ∃ T' : Trisector G, HasMatchingMinor T'.piece1 G ∧ HasMatchingMinor T'.piece2 G ∧ HasMatchingMinor T'.piece3 G := by
  classical
  let valU : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} → U := fun u ↦ u.1.1
  let valW : {w : {w : W // w ≠ w₀} // w ≠ w₂} → W := fun w ↦ w.1.1
  have hvalU_inj : Function.Injective valU := fun a b h ↦ Subtype.ext (Subtype.ext h)
  have hvalW_inj : Function.Injective valW := fun a b h ↦ Subtype.ext (Subtype.ext h)
  have hua_ne_Tu2 : u_a ≠ T.u₂.1.1 := by
    rcases hua with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact fun h ↦ T.hu (hTu1.trans (Subtype.ext (Subtype.ext h)))
    · exact T.u₂.1.2.symm
  have hwb_ne_Tw2 : w_b ≠ T.w₂.1.1 := by
    rcases hwb with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact fun h ↦ T.hw (hTw1.trans (Subtype.ext (Subtype.ext h)))
    · exact fun h ↦ T.w₂.2 (Subtype.ext h.symm)
  have hdisjA : Disjoint c1.A c2.A := by
    rw [Finset.disjoint_left]; intro u h1 h2
    obtain ⟨uH1, huH1, hv1⟩ := Finset.mem_image.mp (c1.hA_sub h1)
    obtain ⟨uH2, huH2, hv2⟩ := Finset.mem_image.mp (c2.hA_sub h2)
    change uH2 ∈ T.U₂ at huH2
    exact Finset.disjoint_left.mp T.hU_disj12 huH1 (hvalU_inj (hv1.trans hv2.symm) ▸ huH2)
  have hdisjB : Disjoint c1.B c2.B := by
    rw [Finset.disjoint_left]; intro w h1 h2
    obtain ⟨wH1, hwH1, hv1⟩ := Finset.mem_image.mp (c1.hB_sub h1)
    obtain ⟨wH2, hwH2, hv2⟩ := Finset.mem_image.mp (c2.hB_sub h2)
    change wH2 ∈ T.W₂ at hwH2
    exact Finset.disjoint_left.mp T.hW_disj12 hwH1 (hvalW_inj (hv1.trans hv2.symm) ▸ hwH2)
  have hA1_disjS : Disjoint c1.A ({u_a, T.u₂.1.1} : Finset U) := by
    rw [Finset.disjoint_left]; intro u hu hm
    obtain ⟨uH, huH, rfl⟩ := Finset.mem_image.mp (c1.hA_sub hu)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · rcases hua with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Finset.disjoint_left.mp T.hU_disjS (show uH ∈ _ by simp [huH]) (by have : uH = T.u₁ := hTu1.symm ▸ Subtype.ext (Subtype.ext h); simp [this])
      · exact uH.1.2 h
    · exact Finset.disjoint_left.mp T.hU_disjS (show uH ∈ _ by simp [huH]) (by have : uH = T.u₂ := hvalU_inj h; simp [this])
  have hA2_disjS : Disjoint c2.A ({u_a, T.u₂.1.1} : Finset U) := by
    rw [Finset.disjoint_left]; intro u hu hm
    obtain ⟨uH, huH, rfl⟩ := Finset.mem_image.mp (c2.hA_sub hu)
    change uH ∈ T.U₂ at huH
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · rcases hua with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Finset.disjoint_left.mp T.hU_disjS (show uH ∈ _ by simp [huH]) (by have : uH = T.u₁ := hTu1.symm ▸ Subtype.ext (Subtype.ext h); simp [this])
      · exact uH.1.2 h
    · exact Finset.disjoint_left.mp T.hU_disjS (show uH ∈ _ by simp [huH]) (by have : uH = T.u₂ := hvalU_inj h; simp [this])
  have hB1_disjS : Disjoint c1.B ({w_b, T.w₂.1.1} : Finset W) := by
    rw [Finset.disjoint_left]; intro w hw hm
    obtain ⟨wH, hwH, rfl⟩ := Finset.mem_image.mp (c1.hB_sub hw)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · rcases hwb with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Finset.disjoint_left.mp T.hW_disjS (show wH ∈ _ by simp [hwH]) (by have : wH = T.w₁ := hTw1.symm ▸ Subtype.ext (Subtype.ext h); simp [this])
      · exact wH.2 (Subtype.ext h)
    · exact Finset.disjoint_left.mp T.hW_disjS (show wH ∈ _ by simp [hwH]) (by have : wH = T.w₂ := hvalW_inj h; simp [this])
  have hB2_disjS : Disjoint c2.B ({w_b, T.w₂.1.1} : Finset W) := by
    rw [Finset.disjoint_left]; intro w hw hm
    obtain ⟨wH, hwH, rfl⟩ := Finset.mem_image.mp (c2.hB_sub hw)
    change wH ∈ T.W₂ at hwH
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · rcases hwb with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Finset.disjoint_left.mp T.hW_disjS (show wH ∈ _ by simp [hwH]) (by have : wH = T.w₁ := hTw1.symm ▸ Subtype.ext (Subtype.ext h); simp [this])
      · exact wH.2 (Subtype.ext h)
    · exact Finset.disjoint_left.mp T.hW_disjS (show wH ∈ _ by simp [hwH]) (by have : wH = T.w₂ := hvalW_inj h; simp [this])
  let U3' : Finset U := Finset.univ \ (c1.A ∪ c2.A ∪ {u_a, T.u₂.1.1})
  let W3' : Finset W := Finset.univ \ (c1.B ∪ c2.B ∪ {w_b, T.w₂.1.1})
  have hu0_U3' : u₀ ∈ U3' := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm ↦ ?_⟩
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with (h1 | h2) | (h3 | h4)
    · obtain ⟨uH, _, hv⟩ := Finset.mem_image.mp (c1.hA_sub h1); exact uH.2 (Subtype.ext hv)
    · obtain ⟨uH, _, hv⟩ := Finset.mem_image.mp (c2.hA_sub h2); exact uH.2 (Subtype.ext hv)
    · rcases hua with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact u0_ne_u1_of_degW hdegW h3
      · exact hu₀ h3
    · exact T.u₂.2 (Subtype.ext h4.symm)
  -- Helper: no edges between pure component on Side 1 and complement
  have hno_pure : ∀ (T₀ : Trisector (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂)),
      T₀.u₁ = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ →
      T₀.w₁ = ⟨w₁, hdegU.1⟩ →
      ∀ (c : PureComp T₀ u_o w_o),
      (∀ u ∈ c.A, ∀ w, w ∉ c.B → w ≠ w_b → w ≠ T₀.w₂.1.1 → ¬ G.adj u w) ∧
      (∀ u, u ∉ c.A → u ≠ u_a → u ≠ T₀.u₂.1.1 → ∀ w ∈ c.B, ¬ G.adj u w) := by
    intro T₀ hTu1₀ hTw1₀ c
    constructor
    · intro u hu w hwB hwb' hTw2' hadjuw
      obtain ⟨uH, huH, rfl⟩ := Finset.mem_image.mp (c.hA_sub hu)
      by_cases hw0 : w = w₀
      · rw [hw0, bicBoth_w0_adj_iff hadj hdegW] at hadjuw
        rcases hadjuw with h | h | h
        · exact uH.2 (Subtype.ext h)
        · exact Finset.disjoint_left.mp T₀.hU_disjS (show uH ∈ _ by simp [huH]) (by have : uH = T₀.u₁ := hTu1₀.symm ▸ Subtype.ext (Subtype.ext h); simp [this])
        · exact uH.1.2 h
      · by_cases hwo_eq : w = w_o
        · exact c.hno_wo _ hu (hwo_eq ▸ hadjuw)
        · have hw1_ne : w ≠ w₁.1 := by rcases hwb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have hw2_ne : w ≠ w₂.1 := by rcases hwb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          let wH : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨⟨w, hw0⟩, fun h ↦ hw2_ne (congrArg Subtype.val h)⟩
          have hcov : wH ∈ T₀.W₁ ∪ T₀.W₂ ∪ T₀.W₃ ∪ {T₀.w₁, T₀.w₂} := by rw [T₀.hW_cover]; exact Finset.mem_univ _
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hcov
          have hu1_ne : uH.1.1 ≠ u₁ := fun h ↦ Finset.disjoint_left.mp T₀.hU_disjS (show uH ∈ _ by simp [huH])
            (by have : uH = T₀.u₁ := hTu1₀.symm ▸ Subtype.ext (Subtype.ext h); simp [this])
          have hbw : wH.1 ≠ w₁ := fun h ↦ hw1_ne (congrArg Subtype.val h)
          have hadjH : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj uH wH := by
            rw [bicBoth_adj_iff hdegW]; simpa [wH, hu1_ne, hbw] using hadjuw
          rcases hcov with ((h1 | h2) | h3) | (hS1 | hS2)
          · exact c.hno_AB' _ hu w (Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨wH, h1, rfl⟩, hwB⟩) hadjuw
          · exact T₀.hno12 uH huH wH h2 hadjH
          · exact T₀.hno13 uH huH wH h3 hadjH
          · exact hw1_ne (congrArg valW (hS1.trans hTw1₀))
          · exact hTw2' (congrArg valW hS2)
    · intro u huA hua' hTu2' w hw hadjuw
      obtain ⟨wH, hwH, rfl⟩ := Finset.mem_image.mp (c.hB_sub hw)
      by_cases hu0 : u = u₀
      · rw [hu0, bicBoth_u0_adj_iff hadj hdegW hdegU] at hadjuw
        rcases hadjuw with h | h | h
        · exact wH.1.2 h
        · exact Finset.disjoint_left.mp T₀.hW_disjS (show wH ∈ _ by simp [hwH]) (by have : wH = T₀.w₁ := hTw1₀.symm ▸ Subtype.ext (Subtype.ext h); simp [this])
        · exact wH.2 (Subtype.ext h)
      · by_cases huo_eq : u = u_o
        · exact c.hno_uo _ hw (huo_eq ▸ hadjuw)
        · have hu1_ne : u ≠ u₁ := by rcases hua with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have hu2_ne : u ≠ u₂ := by rcases hua with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          let uH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u, hu2_ne⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩
          have hcov : uH ∈ T₀.U₁ ∪ T₀.U₂ ∪ T₀.U₃ ∪ {T₀.u₁, T₀.u₂} := by rw [T₀.hU_cover]; exact Finset.mem_univ _
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hcov
          have hw1_ne : wH.1 ≠ w₁ := fun h ↦ Finset.disjoint_left.mp T₀.hW_disjS (show wH ∈ _ by simp [hwH])
            (by have : wH = T₀.w₁ := hTw1₀.symm ▸ Subtype.ext h; simp [this])
          have hadjH : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj uH wH := by
            rw [bicBoth_adj_iff hdegW]; simpa [uH, hu1_ne, hw1_ne] using hadjuw
          rcases hcov with ((h1 | h2) | h3) | (hS1 | hS2)
          · exact c.hno_A'B u (Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨uH, h1, rfl⟩, huA⟩) _ hw hadjuw
          · exact T₀.hno21 uH h2 wH hwH hadjH
          · exact T₀.hno31 uH h3 wH hwH hadjH
          · exact hu1_ne (congrArg valU (hS1.trans hTu1₀))
          · exact hTu2' (congrArg valU hS2)
  have hno1 := hno_pure T hTu1 hTw1 c1
  have hno2 := hno_pure T.rot hTu1 hTw1 c2
  let T' : Trisector G :=
    { u₁ := u_a, u₂ := T.u₂.1.1, w₁ := w_b, w₂ := T.w₂.1.1,
      hu := hua_ne_Tu2, hw := hwb_ne_Tw2,
      U₁ := c1.A, U₂ := c2.A, U₃ := U3',
      W₁ := c1.B, W₂ := c2.B, W₃ := W3',
      hU_disj12 := hdisjA,
      hU_disj13 := Finset.disjoint_right.mpr fun u hu h1 ↦ (Finset.mem_sdiff.mp hu).2 (by simp [h1]),
      hU_disj23 := Finset.disjoint_right.mpr fun u hu h2 ↦ (Finset.mem_sdiff.mp hu).2 (by simp [h2]),
      hU_disjS := by
        rw [Finset.disjoint_left]; intro u hu hm
        simp only [Finset.mem_union] at hu
        rcases hu with (h1 | h2) | h3
        · exact Finset.disjoint_left.mp hA1_disjS h1 hm
        · exact Finset.disjoint_left.mp hA2_disjS h2 hm
        · exact (Finset.mem_sdiff.mp h3).2 (Finset.mem_union_right _ hm)
      hU_cover := by ext u; simp only [U3', Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]; tauto
      hW_disj12 := hdisjB,
      hW_disj13 := Finset.disjoint_right.mpr fun w hw h1 ↦ (Finset.mem_sdiff.mp hw).2 (by simp [h1]),
      hW_disj23 := Finset.disjoint_right.mpr fun w hw h2 ↦ (Finset.mem_sdiff.mp hw).2 (by simp [h2]),
      hW_disjS := by
        rw [Finset.disjoint_left]; intro w hw hm
        simp only [Finset.mem_union] at hw
        rcases hw with (h1 | h2) | h3
        · exact Finset.disjoint_left.mp hB1_disjS h1 hm
        · exact Finset.disjoint_left.mp hB2_disjS h2 hm
        · exact (Finset.mem_sdiff.mp h3).2 (Finset.mem_union_right _ hm)
      hW_cover := by ext w; simp only [W3', Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]; tauto
      hne1 := Or.inl c1.hA_ne,
      hne2 := Or.inl c2.hA_ne,
      hne3 := Or.inl ⟨u₀, hu0_U3'⟩,
      hno12 := fun u hu w hw ↦ hno1.1 u hu w (Finset.disjoint_right.mp hdisjB hw)
        (fun h ↦ Finset.disjoint_left.mp hB2_disjS hw (h ▸ Finset.mem_insert_self _ _))
        (fun h ↦ Finset.disjoint_left.mp hB2_disjS hw (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))),
      hno13 := fun u hu w hw ↦ hno1.1 u hu w
        (fun h ↦ (Finset.mem_sdiff.mp hw).2 (by simp [h]))
        (fun h ↦ (Finset.mem_sdiff.mp hw).2 (by simp [h]))
        (fun h ↦ (Finset.mem_sdiff.mp hw).2 (by simp [h])),
      hno21 := fun u hu w hw ↦ hno1.2 u (Finset.disjoint_right.mp hdisjA hu)
        (fun h ↦ Finset.disjoint_left.mp hA2_disjS hu (h ▸ Finset.mem_insert_self _ _))
        (fun h ↦ Finset.disjoint_left.mp hA2_disjS hu (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) w hw,
      hno23 := fun u hu w hw ↦ hno2.1 u hu w
        (fun h ↦ (Finset.mem_sdiff.mp hw).2 (by simp [h]))
        (fun h ↦ (Finset.mem_sdiff.mp hw).2 (by simp [h]))
        (fun h ↦ (Finset.mem_sdiff.mp hw).2 (by simp [h, Trisector.rot])),
      hno31 := fun u hu w hw ↦ hno1.2 u
        (fun h ↦ (Finset.mem_sdiff.mp hu).2 (by simp [h]))
        (fun h ↦ (Finset.mem_sdiff.mp hu).2 (by simp [h]))
        (fun h ↦ (Finset.mem_sdiff.mp hu).2 (by simp [h])) w hw,
      hno32 := fun u hu w hw ↦ hno2.2 u
        (fun h ↦ (Finset.mem_sdiff.mp hu).2 (by simp [h]))
        (fun h ↦ (Finset.mem_sdiff.mp hu).2 (by simp [h]))
        (fun h ↦ (Finset.mem_sdiff.mp hu).2 (by simp [h, Trisector.rot])) w hw }
  -- Bootstrap HasMatchingMinor on all 3 pieces!
  have hG4 : 4 ≤ Fintype.card U := by omega
  have hbr1 : T'.piece1.IsBrace := T'.cut1.piece1_isBrace hGbr hG4
  have hbr2 : T'.piece2.IsBrace := T'.cut2.piece1_isBrace hGbr hG4
  have hbr3 : T'.piece3.IsBrace := T'.cut3.piece1_isBrace hGbr hG4
  have hpf1 : HasBipartitePfaffianSigning T'.piece1 :=
    pureComp_piece_pfaffian hGbr hpf hadj hdegW hdegU T hm1 hTu1 hTw1 hua hwb c1 T' rfl rfl rfl rfl rfl rfl
  have hpf2 : HasBipartitePfaffianSigning T'.piece2 :=
    pureComp_piece_pfaffian hGbr hpf hadj hdegW hdegU T.rot hm2 hTu1 hTw1 hua hwb c2 T'.rot rfl rfl rfl rfl rfl rfl
  have h4_1 : 4 ≤ Fintype.card {u : U // u ∈ T'.cut1.U₁ ∪ T'.cut1.S_U} :=
    four_le_card_of_isBrace_of_pfaffian (T'.cut1.piece1_card hGbr hG4).1 hbr1 hpf1
  have h4_2 : 4 ≤ Fintype.card {u : U // u ∈ T'.cut2.U₁ ∪ T'.cut2.S_U} :=
    four_le_card_of_isBrace_of_pfaffian (T'.cut2.piece1_card hGbr hG4).1 hbr2 hpf2
  have hmm3 : HasMatchingMinor T'.piece3 G :=
    trisector_piece1_hasMatchingMinor_of_pfaffian T'.rot.rot hbr1 hpf1 h4_1 hbr2 hpf2 h4_2
  have hpf3 : HasBipartitePfaffianSigning T'.piece3 :=
    hasBipartitePfaffianSigning_of_matchingMinor hmm3 hpf
  have h4_3 : 4 ≤ Fintype.card {u : U // u ∈ T'.cut3.U₁ ∪ T'.cut3.S_U} :=
    four_le_card_of_isBrace_of_pfaffian (T'.cut3.piece1_card hGbr hG4).1 hbr3 hpf3
  have hmm1 : HasMatchingMinor T'.piece1 G :=
    trisector_piece1_hasMatchingMinor_of_pfaffian T' hbr2 hpf2 h4_2 hbr3 hpf3 h4_3
  have hmm2 : HasMatchingMinor T'.piece2 G :=
    trisector_piece1_hasMatchingMinor_of_pfaffian T'.rot hbr3 hpf3 h4_3 hbr1 hpf1 h4_1
  exact ⟨T', hmm1, hmm2, hmm3⟩


/-- **Contradiction 3 (Both cut vertices, all 3 sides active):**
Either `G` has a `K_{3,3}` matching minor (contradicting `hpf`), or two sides split off
disjoint pure components of the same type, giving a trisector `T'` of `G` with all three
pieces as matching minors of `G`. -/
theorem hcontra_bothCut_m3 {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂}
    {w₁ w₂ : {w : W // w ≠ w₀}}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (T : Trisector (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hm1 : HasMatchingMinor T.piece1 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hm2 : HasMatchingMinor T.piece2 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hm3 : HasMatchingMinor T.piece3 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hTu1 : T.u₁ = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩)
    (hTw1 : T.w₁ = ⟨w₁, hdegU.1⟩)
    (h1_u1 : ∃ w ∈ T.W₁, G.adj u₁ w.1.1) (h1_w1 : ∃ u ∈ T.U₁, G.adj u.1.1 w₁.1)
    (h2_u2 : ∃ w ∈ T.W₂, G.adj u₂ w.1.1) (h2_w2 : ∃ u ∈ T.U₂, G.adj u.1.1 w₂.1)
    (h3_u1 : ∃ w ∈ T.W₃, G.adj u₁ w.1.1) (h3_w2 : ∃ u ∈ T.U₃, G.adj u.1.1 w₂.1) :
    ∃ T' : Trisector G, HasMatchingMinor T'.piece1 G ∧ HasMatchingMinor T'.piece2 G ∧ HasMatchingMinor T'.piece3 G := by
  classical
  let valU : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} → U := fun u ↦ u.1.1
  -- Lift matchings M₁, M₂, M₃ on all 3 sides
  obtain ⟨M₁, hM₁, _⟩ := lift_side_pm hadj hdegW hdegU hGbr hpf hHbr T hm1 hTu1 hTw1
  obtain ⟨M₂, hM₂, _⟩ := lift_side_pm hadj hdegW hdegU hGbr hpf hHbr T.rot hm2 hTu1 hTw1
  obtain ⟨M₃, hM₃, _⟩ := lift_side_pm hadj hdegW hdegU hGbr hpf hHbr T.rot.rot hm3 hTu1 hTw1
  let SU1 := T.U₁.image valU
  let SU2 := T.U₂.image valU
  let SU3 := T.U₃.image valU
  let f₁ : U → W := fun u ↦ if hu : u ∈ SU1 then (M₁ ⟨u, hu⟩).val else w₀
  let f₂ : U → W := fun u ↦ if hu : u ∈ SU2 then (M₂ ⟨u, hu⟩).val else w₀
  let f₃ : U → W := fun u ↦ if hu : u ∈ SU3 then (M₃ ⟨u, hu⟩).val else w₀
  have hf₁ : ∀ u (hu : u ∈ SU1), f₁ u = (M₁ ⟨u, hu⟩).val := fun u hu ↦ dite_eq_left hu
  have hf₂ : ∀ u (hu : u ∈ SU2), f₂ u = (M₂ ⟨u, hu⟩).val := fun u hu ↦ dite_eq_left hu
  have hf₃ : ∀ u (hu : u ∈ SU3), f₃ u = (M₃ ⟨u, hu⟩).val := fun u hu ↦ dite_eq_left hu
  -- Helper: a SideHasLink gives a witness of w_tgt touching T.U_k
  have link_gives_w : ∀ {S : Finset {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}} {f : U → W} {u_src w_tgt},
      SideHasLink G f (S.image valU) u_src w_tgt → ∃ u ∈ S, G.adj u.1.1 w_tgt := by
    rintro S f u_src w_tgt ⟨s, _, _, L, hL, hlast⟩
    obtain ⟨uH, huH, hval⟩ := Finset.mem_image.mp (hL.mem_S _ (List.getElem_mem (Nat.sub_lt hL.hne zero_lt_one)))
    exact ⟨uH, huH, by change G.adj (valU uH) w_tgt; rw [hval]; exact hlast⟩
  -- Helper: K_{3,3} killer for all 6 permutations of {1, 2, 3}
  have kill_1_23 : ∀ {w_t w_o : W}, ((w_t = w₂.1 ∧ w_o = w₁.1) ∨ (w_t = w₁.1 ∧ w_o = w₂.1)) →
      (∃ u ∈ T.U₁, G.adj u.1.1 w_o) →
      SideHasLink G f₂ SU2 u₁ w_t → SideHasLink G f₃ SU3 u₂ w_t → False := by
    rintro w_t w_o hwt h1 ⟨s2, hs2, ha2, L2, hL2, he2⟩ ⟨s3, hs3, ha3, L3, hL3, he3⟩
    exact k33_of_two_links hGbr hpf hadj hdegW hdegU hHbr T hm1 hTu1 hTw1 hwt h1 M₂ hM₂ f₂ hf₂ hs2 ha2 hL2 he2 M₃ hM₃ f₃ hf₃ hs3 ha3 hL3 he3
  have kill_1_32 : ∀ {w_t w_o : W}, ((w_t = w₂.1 ∧ w_o = w₁.1) ∨ (w_t = w₁.1 ∧ w_o = w₂.1)) →
      (∃ u ∈ T.U₁, G.adj u.1.1 w_o) →
      SideHasLink G f₃ SU3 u₁ w_t → SideHasLink G f₂ SU2 u₂ w_t → False := by
    rintro w_t w_o hwt h1 ⟨s3, hs3, ha3, L3, hL3, he3⟩ ⟨s2, hs2, ha2, L2, hL2, he2⟩
    have hms := trisector_pieces_of_swap23 hm1 hm2 hm3
    exact k33_of_two_links hGbr hpf hadj hdegW hdegU hHbr (trisectorSwap23 T) hms.1 hTu1 hTw1 hwt h1 M₃ hM₃ f₃ hf₃ hs3 ha3 hL3 he3 M₂ hM₂ f₂ hf₂ hs2 ha2 hL2 he2
  have kill_2_31 : ∀ {w_t w_o : W}, ((w_t = w₂.1 ∧ w_o = w₁.1) ∨ (w_t = w₁.1 ∧ w_o = w₂.1)) →
      (∃ u ∈ T.U₂, G.adj u.1.1 w_o) →
      SideHasLink G f₃ SU3 u₁ w_t → SideHasLink G f₁ SU1 u₂ w_t → False := by
    rintro w_t w_o hwt h2 ⟨s3, hs3, ha3, L3, hL3, he3⟩ ⟨s1, hs1, ha1, L1, hL1, he1⟩
    exact k33_of_two_links hGbr hpf hadj hdegW hdegU hHbr T.rot hm2 hTu1 hTw1 hwt h2 M₃ hM₃ f₃ hf₃ hs3 ha3 hL3 he3 M₁ hM₁ f₁ hf₁ hs1 ha1 hL1 he1
  have kill_2_13 : ∀ {w_t w_o : W}, ((w_t = w₂.1 ∧ w_o = w₁.1) ∨ (w_t = w₁.1 ∧ w_o = w₂.1)) →
      (∃ u ∈ T.U₂, G.adj u.1.1 w_o) →
      SideHasLink G f₁ SU1 u₁ w_t → SideHasLink G f₃ SU3 u₂ w_t → False := by
    rintro w_t w_o hwt h2 ⟨s1, hs1, ha1, L1, hL1, he1⟩ ⟨s3, hs3, ha3, L3, hL3, he3⟩
    have hms := trisector_pieces_of_swap23 hm2 hm3 hm1
    exact k33_of_two_links hGbr hpf hadj hdegW hdegU hHbr (trisectorSwap23 T.rot) hms.1 hTu1 hTw1 hwt h2 M₁ hM₁ f₁ hf₁ hs1 ha1 hL1 he1 M₃ hM₃ f₃ hf₃ hs3 ha3 hL3 he3
  have kill_3_12 : ∀ {w_t w_o : W}, ((w_t = w₂.1 ∧ w_o = w₁.1) ∨ (w_t = w₁.1 ∧ w_o = w₂.1)) →
      (∃ u ∈ T.U₃, G.adj u.1.1 w_o) →
      SideHasLink G f₁ SU1 u₁ w_t → SideHasLink G f₂ SU2 u₂ w_t → False := by
    rintro w_t w_o hwt h3 ⟨s1, hs1, ha1, L1, hL1, he1⟩ ⟨s2, hs2, ha2, L2, hL2, he2⟩
    exact k33_of_two_links hGbr hpf hadj hdegW hdegU hHbr T.rot.rot hm3 hTu1 hTw1 hwt h3 M₁ hM₁ f₁ hf₁ hs1 ha1 hL1 he1 M₂ hM₂ f₂ hf₂ hs2 ha2 hL2 he2
  have kill_3_21 : ∀ {w_t w_o : W}, ((w_t = w₂.1 ∧ w_o = w₁.1) ∨ (w_t = w₁.1 ∧ w_o = w₂.1)) →
      (∃ u ∈ T.U₃, G.adj u.1.1 w_o) →
      SideHasLink G f₂ SU2 u₁ w_t → SideHasLink G f₁ SU1 u₂ w_t → False := by
    rintro w_t w_o hwt h3 ⟨s2, hs2, ha2, L2, hL2, he2⟩ ⟨s1, hs1, ha1, L1, hL1, he1⟩
    have hms := trisector_pieces_of_swap23 hm3 hm1 hm2
    exact k33_of_two_links hGbr hpf hadj hdegW hdegU hHbr (trisectorSwap23 T.rot.rot) hms.1 hTu1 hTw1 hwt h3 M₂ hM₂ f₂ hf₂ hs2 ha2 hL2 he2 M₁ hM₁ f₁ hf₁ hs1 ha1 hL1 he1
  -- Case split on SideHasLink G f₃ SU3 u₁ w₂.1!
  by_cases h3_12 : SideHasLink G f₃ SU3 u₁ w₂.1
  · -- Case I: (1, 2) ∈ D₃
    have h2_no_22 : ¬ SideHasLink G f₂ SU2 u₂ w₂.1 := fun h ↦ kill_1_32 (Or.inl ⟨rfl, rfl⟩) h1_w1 h3_12 h
    have h2_mir := side_link_or_other hGbr hadj hdegW hdegU T.rot hTu1 hTw1 M₂ hM₂ f₂ hf₂ (Or.inr ⟨rfl, rfl⟩) h2_u2
    have h2_21 : SideHasLink G f₂ SU2 u₂ w₁.1 := h2_mir.1.resolve_right h2_no_22
    have h2_u1 : ∃ w ∈ T.W₂, G.adj u₁ w.1.1 := h2_mir.2 w₂.1 (by simp) h2_no_22 h2_w2
    have h2_w1 : ∃ u ∈ T.U₂, G.adj u.1.1 w₁.1 := link_gives_w h2_21
    have h1_no_11 : ¬ SideHasLink G f₁ SU1 u₁ w₁.1 := fun h ↦ kill_3_12 (Or.inr ⟨rfl, rfl⟩) h3_w2 h h2_21
    have h1_mir := side_link_or_other hGbr hadj hdegW hdegU T hTu1 hTw1 M₁ hM₁ f₁ hf₁ (Or.inl ⟨rfl, rfl⟩) h1_u1
    have h1_12 : SideHasLink G f₁ SU1 u₁ w₂.1 := h1_mir.1.resolve_left h1_no_11
    have h1_u2 : ∃ w ∈ T.W₁, G.adj u₂ w.1.1 := h1_mir.2 w₁.1 (by simp) h1_no_11 h1_w1
    have h1_no_22 : ¬ SideHasLink G f₁ SU1 u₂ w₂.1 := fun h ↦ kill_2_31 (Or.inl ⟨rfl, rfl⟩) h2_w1 h3_12 h
    have h1_mir2 := side_link_or_other hGbr hadj hdegW hdegU T hTu1 hTw1 M₁ hM₁ f₁ hf₁ (Or.inr ⟨rfl, rfl⟩) h1_u2
    have h1_21 : SideHasLink G f₁ SU1 u₂ w₁.1 := h1_mir2.1.resolve_right h1_no_22
    have h2_no_11 : ¬ SideHasLink G f₂ SU2 u₁ w₁.1 := fun h ↦ kill_3_21 (Or.inr ⟨rfl, rfl⟩) h3_w2 h h1_21
    -- Both Side 1 and Side 2 have PureComp (u₁, w₂.1) [avoiding u₂, w₁.1]!
    obtain ⟨c1⟩ := pure_split_of_no_cross hGbr hadj hdegW hdegU T hTu1 hTw1 M₁ hM₁ f₁ hf₁
      (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) h1_u1 h1_no_11 h1_no_22
    obtain ⟨c2⟩ := pure_split_of_no_cross hGbr hadj hdegW hdegU T.rot hTu1 hTw1 M₂ hM₂ f₂ hf₂
      (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) h2_u1 h2_no_11 h2_no_22
    exact trisector_of_two_pure h5 hGbr hpf hadj hdegW hdegU T hm1 hm2 hTu1 hTw1
      (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) c1 c2
  · -- Case II: (1, 2) ∉ D₃
    have h3_mir := side_link_or_other hGbr hadj hdegW hdegU T.rot.rot hTu1 hTw1 M₃ hM₃ f₃ hf₃ (Or.inl ⟨rfl, rfl⟩) h3_u1
    have h3_11 : SideHasLink G f₃ SU3 u₁ w₁.1 := h3_mir.1.resolve_right h3_12
    have h3_u2 : ∃ w ∈ T.W₃, G.adj u₂ w.1.1 := h3_mir.2 w₂.1 (by simp) h3_12 h3_w2
    have h3_w1 : ∃ u ∈ T.U₃, G.adj u.1.1 w₁.1 := link_gives_w h3_11
    -- Check if (1, 2) ∈ D₁ or (2, 1) ∈ D₁ or (2, 1) ∈ D₃
    by_cases h1_12 : SideHasLink G f₁ SU1 u₁ w₂.1
    · -- (1, 2) ∈ D₁, so w₂ touches SU1!
      have h1_w2 : ∃ u ∈ T.U₁, G.adj u.1.1 w₂.1 := link_gives_w h1_12
      have h2_no_22 : ¬ SideHasLink G f₂ SU2 u₂ w₂.1 := fun h ↦ kill_3_12 (Or.inl ⟨rfl, rfl⟩) h3_w1 h1_12 h
      have h2_mir := side_link_or_other hGbr hadj hdegW hdegU T.rot hTu1 hTw1 M₂ hM₂ f₂ hf₂ (Or.inr ⟨rfl, rfl⟩) h2_u2
      have h2_21 : SideHasLink G f₂ SU2 u₂ w₁.1 := h2_mir.1.resolve_right h2_no_22
      exact False.elim (kill_1_32 (Or.inr ⟨rfl, rfl⟩) h1_w2 h3_11 h2_21)
    · -- (1, 2) ∉ D₁!
      have h1_mir := side_link_or_other hGbr hadj hdegW hdegU T hTu1 hTw1 M₁ hM₁ f₁ hf₁ (Or.inl ⟨rfl, rfl⟩) h1_u1
      have h1_11 : SideHasLink G f₁ SU1 u₁ w₁.1 := h1_mir.1.resolve_right h1_12
      have h1_no_21 : ¬ SideHasLink G f₁ SU1 u₂ w₁.1 := fun h ↦ kill_2_31 (Or.inr ⟨rfl, rfl⟩) h2_w2 h3_11 h
      have h3_no_21 : ¬ SideHasLink G f₃ SU3 u₂ w₁.1 := fun h ↦ kill_2_13 (Or.inr ⟨rfl, rfl⟩) h2_w2 h1_11 h
      -- Both Side 1 and Side 3 have PureComp (u₁, w₁.1) [avoiding u₂, w₂.1]!
      obtain ⟨c1⟩ := pure_split_of_no_cross hGbr hadj hdegW hdegU T hTu1 hTw1 M₁ hM₁ f₁ hf₁
        (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) h1_u1 h1_12 h1_no_21
      obtain ⟨c3⟩ := pure_split_of_no_cross hGbr hadj hdegW hdegU T.rot.rot hTu1 hTw1 M₃ hM₃ f₃ hf₃
        (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) h3_u1 h3_12 h3_no_21
      have hms := trisector_pieces_of_swap23 hm1 hm2 hm3
      let c1' : PureComp (trisectorSwap23 T) u₂ w₂.1 :=
        ⟨c1.A, c1.B, c1.hA_sub, c1.hB_sub, c1.hA_ne, c1.hM, c1.hM_adj, c1.hno_AB', c1.hno_A'B, c1.hno_wo, c1.hno_uo⟩
      let c3' : PureComp (trisectorSwap23 T).rot u₂ w₂.1 :=
        ⟨c3.A, c3.B, c3.hA_sub, c3.hB_sub, c3.hA_ne, c3.hM, c3.hM_adj, c3.hno_AB', c3.hno_A'B, c3.hno_wo, c3.hno_uo⟩
      exact trisector_of_two_pure h5 hGbr hpf hadj hdegW hdegU (trisectorSwap23 T) hms.1 hms.2.1 hTu1 hTw1
        (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) c1' c3'

end ContraBothCutM3

/-- **Unconditional Case A of `hbicBoth_strong`:**
If `H = bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂` is a brace admitting a trisector `T` whose
three pieces are matching minors of `H`, then `G` itself admits a trisector `T'` whose
three pieces are matching minors of `G`. -/
theorem hbicBoth_caseA {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (T : Trisector (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hm1 : HasMatchingMinor T.piece1 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hm2 : HasMatchingMinor T.piece2 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hm3 : HasMatchingMinor T.piece3 (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂)) :
    ∃ T' : Trisector G,
      HasMatchingMinor T'.piece1 G ∧
      HasMatchingMinor T'.piece2 G ∧
      HasMatchingMinor T'.piece3 G :=
  hbicBoth_caseA_of_contras
    (fun h5 hGbr hpf hadj hdegW hdegU hHbr T hm1 hm2 hm3 hx hy ↦
      hcontra_diff h5 hGbr hpf hadj hdegW hdegU hHbr T hm1 hm2 hm3 hx hy)
    (fun h5 hGbr hpf hadj hdegW hdegU hHbr T hm1 hm2 hm3 hTu1 hy3 h11 h22 ↦
      hcontra_oneCut h5 hGbr hpf hadj hdegW hdegU hHbr T hm1 hm2 hm3 hTu1 hy3 h11 h22)
    (fun h5 hGbr hpf hadj hdegW hdegU hHbr T hm1 hm2 hm3 hTu1 hTw1 h1u h1w h2u h2w h3u h3w ↦
      hcontra_bothCut_m3 h5 hGbr hpf hadj hdegW hdegU hHbr T hm1 hm2 hm3 hTu1 hTw1 h1u h1w h2u h2w h3u h3w)
    (fun h5 hGbr hpf hadj hdegW hdegU hHbr T hm1 hm2 hm3 hTu1 hTw1 hno1 hno2 hno3 hu1w2 hu1w12 hu1' hu2' ↦
      hcontra_bothCut_case9 h5 hGbr hpf hadj hdegW hdegU hHbr T hm1 hm2 hm3 hTu1 hTw1 hno1 hno2 hno3 hu1w2 hu1w12 hu1' hu2')
    h5 hGbr hpf hadj hdegW hdegU hHbr T hm1 hm2 hm3

end MathLean.Erdos151.D5.BicBoth
