module

public import MathLean.Erdos151.C4d_HeawoodBrace

/-!
# Fase C, Bloque C4e-1: Little's K₃,₃ obstruction and edge-disjoint C₄ exclusion

Proves:
- K33 is a cubic brace (K33_isCubicBrace).
- Little's obstruction (not_hasPfaffianSigning_K33): for every perfect matching M of K₃,₃,
  the contracted digraph K33.digraph M admits NO Pfaffian signing (5-cycle parity proof mod 2).
- Isomorphism invariance of HasPfaffianSigning (hasPfaffianSigning_of_iso).
- In any CubicBip U W, two edge-disjoint 4-cycles are automatically vertex-disjoint
  (c4_vertex_disjoint_of_edge_disjoint), hence any CubicBip containing two edge-disjoint
  4-cycles fails IsC4FreeMinusOneVertex (not_isC4FreeMinusOneVertex_of_two_edge_disjoint_c4).
-/

@[expose] public section

namespace MathLean.Erdos151.C4

open Finset MathLean.Erdos151 MathLean.Erdos151.C1 MathLean.Erdos151.C3

/-! ### K₃,₃ as a cubic brace and Little's obstruction -/

/-- The complete bipartite graph K₃,₃ as a CubicBip on Fin 3 × Fin 3. -/
def K33 : CubicBip (Fin 3) (Fin 3) where
  adj _ _ := True
  decAdj _ _ := inferInstance
  degU _ := by simp
  degW _ := by simp

/-- K₃,₃ is a cubic brace (no nontrivial left or right tight 3-cut). -/
theorem K33_isCubicBrace : IsCubicBrace K33 := by
  refine ⟨fun A X hcut ↦ ?_, fun A X hcut ↦ ?_⟩
  · rcases hcut.2.1 with ⟨w, hw⟩
    rcases hcut.2.2.1 with ⟨u, hu⟩
    exact hcut.2.2.2 u (Finset.mem_sdiff.mp hu).2 w hw trivial
  · rcases hcut.2.1 with ⟨u, hu⟩
    rcases hcut.2.2.1 with ⟨w, hw⟩
    exact hcut.2.2.2 w (Finset.mem_sdiff.mp hw).2 u hu trivial

/-- **Little's obstruction for K₃,₃:** for every perfect matching M of K₃,₃, the contracted
digraph K33.digraph M admits NO Pfaffian signing. -/
theorem not_hasPfaffianSigning_K33 (M : Fin 3 ≃ Fin 3) :
    ¬ HasPfaffianSigning (K33.digraph M) := by
  rintro ⟨s, hs⟩
  have hadj : ∀ u v : Fin 3, u ≠ v → K33.digraph M u v := fun _ _ hne ↦ ⟨hne, trivial⟩
  have h2 : ∀ a b : Fin 3, a ≠ b →
      ((if s a b then 1 else 0) + (if s b a then 1 else 0)) % 2 = 1 := by
    intro a b hab
    let f : Fin 2 ↪ Fin 3 :=
      ⟨fun i ↦ if i.val = 0 then a else b, by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all⟩
    have hf : ∀ i : Fin 2,
        K33.digraph M (f i) (f ⟨(i.val + 1) % 2, Nat.mod_lt _ (by omega)⟩) := by
      intro i; fin_cases i
      · exact hadj a b hab
      · exact hadj b a hab.symm
    have hcyc := hs 2 (by omega) f hf
    simp only [cycleSignSum, Fin.sum_univ_two, f] at hcyc; exact hcyc
  have h3 : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      ((if s a b then 1 else 0) + (if s b c then 1 else 0) + (if s c a then 1 else 0)) % 2 = 0 := by
    intro a b c hab hac hbc
    let f : Fin 3 ↪ Fin 3 :=
      ⟨fun i ↦ if i.val = 0 then a else if i.val = 1 then b else c, by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all⟩
    have hf : ∀ i : Fin 3,
        K33.digraph M (f i) (f ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) := by
      intro i; fin_cases i
      · exact hadj a b hab
      · exact hadj b c hbc
      · exact hadj c a hac.symm
    have hcyc := hs 3 (by omega) f hf
    simp only [cycleSignSum, Fin.sum_univ_three, f] at hcyc; norm_num at hcyc; omega
  have e01 := h2 0 1 (by decide)
  have e12 := h2 1 2 (by decide)
  have e20 := h2 2 0 (by decide)
  have c012 := h3 0 1 2 (by decide) (by decide) (by decide)
  have c021 := h3 0 2 1 (by decide) (by decide) (by decide)
  omega

/-! ### Isomorphism invariance of Pfaffian signings -/

/-- Pfaffian signings are invariant under digraph isomorphism. -/
theorem hasPfaffianSigning_of_equiv {β γ : Type*} {D₁ : β → β → Prop} {D₂ : γ → γ → Prop}
    (e : β ≃ γ) (he : ∀ u v, D₁ u v ↔ D₂ (e u) (e v))
    (h : HasPfaffianSigning D₁) : HasPfaffianSigning D₂ := by
  rcases h with ⟨s, hs⟩
  refine ⟨fun x y ↦ s (e.symm x) (e.symm y), fun k hk f hf ↦ ?_⟩
  let f' : Fin k ↪ β := f.trans e.symm.toEmbedding
  have hf' : ∀ i : Fin k, D₁ (f' i) (f' ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    have hi := hf i
    exact (he _ _).mpr (by simpa [f'] using hi)
  simpa [cycleSignSum, f'] using hs k hk f' hf'

/-- If B₁ ≅ B₂ and B₁ has a matching M whose contracted digraph is Pfaffian, so does B₂. -/
theorem hasPfaffianSigning_of_iso {U₁ W₁ U₂ W₂ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {B₁ : CubicBip U₁ W₁} {B₂ : CubicBip U₂ W₂}
    (iso : CubicBip.Iso B₁ B₂) (M : U₁ ≃ W₁)
    (hpf : HasPfaffianSigning (B₁.digraph M)) :
    HasPfaffianSigning (B₂.digraph (iso.eU.symm.trans (M.trans iso.eW))) := by
  refine hasPfaffianSigning_of_equiv iso.eU (fun u v ↦ ?_) hpf
  constructor
  · rintro ⟨hne, hadj⟩
    refine ⟨fun h ↦ hne (iso.eU.injective h), ?_⟩
    simpa [Equiv.trans_apply] using (iso.map_adj v (M u)).mpr hadj
  · rintro ⟨hne, hadj⟩
    refine ⟨fun h ↦ hne (congrArg iso.eU h), ?_⟩
    exact (iso.map_adj v (M u)).mp (by simpa [Equiv.trans_apply] using hadj)

/-! ### Edge-disjoint 4-cycles in a cubic bipartite graph -/

/-- A 4-cycle in a CubicBip B specified by two distinct U-vertices and two distinct W-vertices. -/
structure BipartiteC4 {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (B : CubicBip U W) where
  u₁ : U
  u₂ : U
  w₁ : W
  w₂ : W
  hu : u₁ ≠ u₂
  hw : w₁ ≠ w₂
  adj11 : B.adj u₁ w₁
  adj12 : B.adj u₁ w₂
  adj21 : B.adj u₂ w₁
  adj22 : B.adj u₂ w₂

/-- The 4 edges of a BipartiteC4 as a Finset of U × W pairs. -/
def BipartiteC4.edges {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {B : CubicBip U W} (C : BipartiteC4 B) : Finset (U × W) :=
  {(C.u₁, C.w₁), (C.u₁, C.w₂), (C.u₂, C.w₁), (C.u₂, C.w₂)}

/-- In a cubic bipartite graph, two edge-disjoint 4-cycles are automatically vertex-disjoint
(since any shared vertex would have degree ≥ 2 + 2 = 4 > 3). -/
theorem c4_vertex_disjoint_of_edge_disjoint {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {B : CubicBip U W} (C₁ C₂ : BipartiteC4 B)
    (hdisj : Disjoint C₁.edges C₂.edges) :
    (C₁.u₁ ≠ C₂.u₁ ∧ C₁.u₁ ≠ C₂.u₂ ∧ C₁.u₂ ≠ C₂.u₁ ∧ C₁.u₂ ≠ C₂.u₂) ∧
    (C₁.w₁ ≠ C₂.w₁ ∧ C₁.w₁ ≠ C₂.w₂ ∧ C₁.w₂ ≠ C₂.w₁ ∧ C₁.w₂ ≠ C₂.w₂) := by
  have hnoU : ∀ u : U, (u = C₁.u₁ ∨ u = C₁.u₂) → (u = C₂.u₁ ∨ u = C₂.u₂) → False := by
    intro u h1 h2
    have h1w₁ : (u, C₁.w₁) ∈ C₁.edges := by
      rcases h1 with rfl | rfl <;> simp [BipartiteC4.edges]
    have h1w₂ : (u, C₁.w₂) ∈ C₁.edges := by
      rcases h1 with rfl | rfl <;> simp [BipartiteC4.edges]
    have h2w₁ : (u, C₂.w₁) ∈ C₂.edges := by
      rcases h2 with rfl | rfl <;> simp [BipartiteC4.edges]
    have h2w₂ : (u, C₂.w₂) ∈ C₂.edges := by
      rcases h2 with rfl | rfl <;> simp [BipartiteC4.edges]
    have ha11 : B.adj u C₁.w₁ := h1.elim (fun h ↦ h ▸ C₁.adj11) (fun h ↦ h ▸ C₁.adj21)
    have ha12 : B.adj u C₁.w₂ := h1.elim (fun h ↦ h ▸ C₁.adj12) (fun h ↦ h ▸ C₁.adj22)
    have ha21 : B.adj u C₂.w₁ := h2.elim (fun h ↦ h ▸ C₂.adj11) (fun h ↦ h ▸ C₂.adj21)
    have ha22 : B.adj u C₂.w₂ := h2.elim (fun h ↦ h ▸ C₂.adj12) (fun h ↦ h ▸ C₂.adj22)
    have hd11 : C₁.w₁ ≠ C₂.w₁ := fun h ↦
      Finset.disjoint_left.mp hdisj h1w₁ (h ▸ h2w₁)
    have hd12 : C₁.w₁ ≠ C₂.w₂ := fun h ↦
      Finset.disjoint_left.mp hdisj h1w₁ (h ▸ h2w₂)
    have hd21 : C₁.w₂ ≠ C₂.w₁ := fun h ↦
      Finset.disjoint_left.mp hdisj h1w₂ (h ▸ h2w₁)
    have hd22 : C₁.w₂ ≠ C₂.w₂ := fun h ↦
      Finset.disjoint_left.mp hdisj h1w₂ (h ▸ h2w₂)
    let S : Finset W := {C₁.w₁, C₁.w₂, C₂.w₁, C₂.w₂}
    have hS4 : S.card = 4 := by
      simp [S, C₁.hw, C₂.hw, hd11, hd12, hd21, hd22]
    have hsub : S ⊆ Finset.univ.filter (fun w ↦ B.adj u w) := by
      intro w hw
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;>
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
    have hle := Finset.card_le_card hsub
    rw [hS4, B.degU u] at hle
    omega
  have hnoW : ∀ w : W, (w = C₁.w₁ ∨ w = C₁.w₂) → (w = C₂.w₁ ∨ w = C₂.w₂) → False := by
    intro w h1 h2
    have h1u₁ : (C₁.u₁, w) ∈ C₁.edges := by
      rcases h1 with rfl | rfl <;> simp [BipartiteC4.edges]
    have h1u₂ : (C₁.u₂, w) ∈ C₁.edges := by
      rcases h1 with rfl | rfl <;> simp [BipartiteC4.edges]
    have h2u₁ : (C₂.u₁, w) ∈ C₂.edges := by
      rcases h2 with rfl | rfl <;> simp [BipartiteC4.edges]
    have h2u₂ : (C₂.u₂, w) ∈ C₂.edges := by
      rcases h2 with rfl | rfl <;> simp [BipartiteC4.edges]
    have ha11 : B.adj C₁.u₁ w := h1.elim (fun h ↦ h ▸ C₁.adj11) (fun h ↦ h ▸ C₁.adj12)
    have ha12 : B.adj C₁.u₂ w := h1.elim (fun h ↦ h ▸ C₁.adj21) (fun h ↦ h ▸ C₁.adj22)
    have ha21 : B.adj C₂.u₁ w := h2.elim (fun h ↦ h ▸ C₂.adj11) (fun h ↦ h ▸ C₂.adj12)
    have ha22 : B.adj C₂.u₂ w := h2.elim (fun h ↦ h ▸ C₂.adj21) (fun h ↦ h ▸ C₂.adj22)
    have hd11 : C₁.u₁ ≠ C₂.u₁ := fun h ↦
      Finset.disjoint_left.mp hdisj h1u₁ (h ▸ h2u₁)
    have hd12 : C₁.u₁ ≠ C₂.u₂ := fun h ↦
      Finset.disjoint_left.mp hdisj h1u₁ (h ▸ h2u₂)
    have hd21 : C₁.u₂ ≠ C₂.u₁ := fun h ↦
      Finset.disjoint_left.mp hdisj h1u₂ (h ▸ h2u₁)
    have hd22 : C₁.u₂ ≠ C₂.u₂ := fun h ↦
      Finset.disjoint_left.mp hdisj h1u₂ (h ▸ h2u₂)
    let S : Finset U := {C₁.u₁, C₁.u₂, C₂.u₁, C₂.u₂}
    have hS4 : S.card = 4 := by
      simp [S, C₁.hu, C₂.hu, hd11, hd12, hd21, hd22]
    have hsub : S ⊆ Finset.univ.filter (fun u ↦ B.adj u w) := by
      intro u hu
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;>
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
    have hle := Finset.card_le_card hsub
    rw [hS4, B.degW w] at hle
    omega
  refine ⟨⟨fun h ↦ hnoU _ (Or.inl rfl) (Or.inl h),
           fun h ↦ hnoU _ (Or.inl rfl) (Or.inr h),
           fun h ↦ hnoU _ (Or.inr rfl) (Or.inl h),
           fun h ↦ hnoU _ (Or.inr rfl) (Or.inr h)⟩,
          ⟨fun h ↦ hnoW _ (Or.inl rfl) (Or.inl h),
           fun h ↦ hnoW _ (Or.inl rfl) (Or.inr h),
           fun h ↦ hnoW _ (Or.inr rfl) (Or.inl h),
           fun h ↦ hnoW _ (Or.inr rfl) (Or.inr h)⟩⟩

/-- **Two edge-disjoint 4-cycles exclude IsC4FreeMinusOneVertex:**
any cubic bipartite graph containing two edge-disjoint 4-cycles cannot become C₄-free after
deleting a single vertex. -/
theorem not_isC4FreeMinusOneVertex_of_two_edge_disjoint_c4 {U W : Type*}
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {B : CubicBip U W} (C₁ C₂ : BipartiteC4 B)
    (hdisj : Disjoint C₁.edges C₂.edges) :
    ¬ B.IsC4FreeMinusOneVertex := by
  have ⟨⟨hu11, hu12, hu21, hu22⟩, ⟨hw11, hw12, hw21, hw22⟩⟩ :=
    c4_vertex_disjoint_of_edge_disjoint C₁ C₂ hdisj
  have hnotW : ∀ (C : BipartiteC4 B) (w₀ : W), w₀ ≠ C.w₁ → w₀ ≠ C.w₂ →
      ¬ (∀ w₁ w₂ : W, w₁ ≠ w₀ → w₂ ≠ w₀ → w₁ ≠ w₂ →
        (Finset.univ.filter (fun u ↦ B.adj u w₁ ∧ B.adj u w₂)).card ≤ 1) := by
    intro C w₀ h1 h2 hfree
    have hle := hfree C.w₁ C.w₂ h1.symm h2.symm C.hw
    have hsub : ({C.u₁, C.u₂} : Finset U) ⊆
        Finset.univ.filter (fun u ↦ B.adj u C.w₁ ∧ B.adj u C.w₂) := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.adj11, C.adj12⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.adj21, C.adj22⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair C.hu] at hc
    omega
  have hnotU : ∀ (C : BipartiteC4 B) (u₀ : U), u₀ ≠ C.u₁ → u₀ ≠ C.u₂ →
      ¬ (∀ u₁ u₂ : U, u₁ ≠ u₀ → u₂ ≠ u₀ → u₁ ≠ u₂ →
        (Finset.univ.filter (fun w ↦ B.adj u₁ w ∧ B.adj u₂ w)).card ≤ 1) := by
    intro C u₀ h1 h2 hfree
    have hle := hfree C.u₁ C.u₂ h1.symm h2.symm C.hu
    have hsub : ({C.w₁, C.w₂} : Finset W) ⊆
        Finset.univ.filter (fun w ↦ B.adj C.u₁ w ∧ B.adj C.u₂ w) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.adj11, C.adj21⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.adj12, C.adj22⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair C.hw] at hc
    omega
  rintro (⟨w₀, hw₀⟩ | ⟨u₀, hu₀⟩)
  · by_cases h1 : w₀ = C₁.w₁ ∨ w₀ = C₁.w₂
    · rcases h1 with rfl | rfl
      · exact hnotW C₂ C₁.w₁ hw11 hw12 hw₀
      · exact hnotW C₂ C₁.w₂ hw21 hw22 hw₀
    · push_neg at h1
      exact hnotW C₁ w₀ h1.1 h1.2 hw₀
  · by_cases h1 : u₀ = C₁.u₁ ∨ u₀ = C₁.u₂
    · rcases h1 with rfl | rfl
      · exact hnotU C₂ C₁.u₁ hu11 hu12 hu₀
      · exact hnotU C₂ C₁.u₂ hu21 hu22 hu₀
    · push_neg at h1
      exact hnotU C₁ u₀ h1.1 h1.2 hu₀

end MathLean.Erdos151.C4
