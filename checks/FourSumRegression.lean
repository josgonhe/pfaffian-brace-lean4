import MathLean.Erdos151.D2_FourSums

open MathLean.Erdos151
open MathLean.Erdos151.D1
open MathLean.Erdos151.D2

namespace FourSumRegression

/-- Complete bipartite graph K_{n,n}. -/
def completeBip (n : ℕ) : BipGraph (Fin n) (Fin n) where
  adj _ _ := True
  decAdj _ _ := isTrue trivial

private lemma card_edgeFinset_completeBip (n : ℕ) :
    (edgeFinset (completeBip n)).card = n * n := by
  have h : edgeFinset (completeBip n) = Finset.univ := by
    ext ⟨u, w⟩
    simp [mem_edgeFinset, completeBip]
  rw [h, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

/-- No K_{n,n} with n ≥ 3 admits a PlanarBipMap (Euler's formula). -/
theorem no_planarBipMap_completeBip (n : ℕ) (hn : 3 ≤ n) :
    IsEmpty (PlanarBipMap (completeBip n)) := by
  constructor
  intro M
  have hsum : 4 * Fintype.card M.F ≤ 2 * (edgeFinset (completeBip n)).card := by
    rw [← sum_faceEdges_card_general M]
    have h1 : ∑ _f : M.F, 4 ≤ ∑ f : M.F, (M.faceEdges f).card :=
      Finset.sum_le_sum (fun f _ ↦ (M.face_even_ge_four f).1)
    simpa [Finset.sum_const, smul_eq_mul, mul_comm] using h1
  have heuler := M.euler
  rw [Fintype.card_fin] at heuler
  rw [card_edgeFinset_completeBip] at heuler hsum
  nlinarith

/-- Helper: if u is outside P.gluingC4 in Gᵢ, then P.ιU u is outside the gluing U-vertices. -/
private lemma ne_gluing_of_ne {U W Uᵢ Wᵢ : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] [Fintype Uᵢ] [Fintype Wᵢ] [DecidableEq Uᵢ] [DecidableEq Wᵢ]
    {G : BipGraph U W} {Gᵢ : BipGraph Uᵢ Wᵢ} (P : FourSumPiece G Gᵢ)
    {u : Uᵢ} (hu1 : u ≠ P.gluingC4.u₁) (hu2 : u ≠ P.gluingC4.u₂) :
    P.ιU u ≠ P.ιU P.gluingC4.u₁ ∧ P.ιU u ≠ P.ιU P.gluingC4.u₂ :=
  ⟨fun h ↦ hu1 (P.ιU.injective h), fun h ↦ hu2 (P.ιU.injective h)⟩

private lemma not_mem_gluingEdges_of_u {U W Uᵢ Wᵢ : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] [Fintype Uᵢ] [Fintype Wᵢ] [DecidableEq Uᵢ] [DecidableEq Wᵢ]
    {G : BipGraph U W} {Gᵢ : BipGraph Uᵢ Wᵢ} (P : FourSumPiece G Gᵢ)
    {u : U} {w : W} (h1 : u ≠ P.ιU P.gluingC4.u₁) (h2 : u ≠ P.ιU P.gluingC4.u₂) :
    (u, w) ∉ P.gluingEdges := by
  intro hm
  rcases Finset.mem_image.mp hm with ⟨⟨a, b⟩, hab, heq⟩
  have hu : P.ιU a = u := (Prod.mk.inj heq).1
  simp only [BipC4.edges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hab
  rcases hab with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact h1 hu.symm
  · exact h1 hu.symm
  · exact h2 hu.symm
  · exact h2 hu.symm

private lemma not_mem_extEdges_of_not_rangeU {U W Uᵢ Wᵢ : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] [Fintype Uᵢ] [Fintype Wᵢ] [DecidableEq Uᵢ] [DecidableEq Wᵢ]
    {G : BipGraph U W} {Gᵢ : BipGraph Uᵢ Wᵢ} (P : FourSumPiece G Gᵢ)
    {u : U} {w : W} (h : ∀ a, P.ιU a ≠ u) :
    (u, w) ∉ P.extEdges := by
  intro hm
  rcases Finset.mem_image.mp hm with ⟨⟨a, _⟩, _, heq⟩
  exact h a (Prod.mk.inj heq).1

private lemma not_mem_extEdges_of_not_rangeW {U W Uᵢ Wᵢ : Type*} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] [Fintype Uᵢ] [Fintype Wᵢ] [DecidableEq Uᵢ] [DecidableEq Wᵢ]
    {G : BipGraph U W} {Gᵢ : BipGraph Uᵢ Wᵢ} (P : FourSumPiece G Gᵢ)
    {u : U} {w : W} (h : ∀ b, P.ιW b ≠ w) :
    (u, w) ∉ P.extEdges := by
  intro hm
  rcases Finset.mem_image.mp hm with ⟨⟨_, b⟩, _, heq⟩
  exact h b (Prod.mk.inj heq).2

/-- No K_{n,n} (n ≥ 3) admits an IsTwoFourSum of any two graphs G₁, G₂. -/
theorem no_isTwoFourSum_completeBip {U₁ W₁ U₂ W₂ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    (n : ℕ) (hn : 3 ≤ n) (G₁ : BipGraph U₁ W₁) (G₂ : BipGraph U₂ W₂) :
    IsEmpty (IsTwoFourSum (completeBip n) G₁ G₂) := by
  constructor
  intro S
  -- Any pair (u, w) where u is strictly in piece 1 and w is strictly in piece 2 gives contradiction
  have hcross12 : ∀ (u₁ : U₁) (w₂ : W₂),
      u₁ ≠ S.P₁.gluingC4.u₁ → u₁ ≠ S.P₁.gluingC4.u₂ →
      w₂ ≠ S.P₂.gluingC4.w₁ → w₂ ≠ S.P₂.gluingC4.w₂ → False := by
    intro u₁ w₂ hu1 hu2 hw1 hw2
    have hcov := S.cover_edges (S.P₁.ιU u₁) (S.P₂.ιW w₂) trivial
    simp only [Finset.mem_union] at hcov
    rcases hcov with (h1 | h2) | hg
    · refine not_mem_extEdges_of_not_rangeW S.P₁ (fun b hb ↦ ?_) h1
      rcases S.interW b w₂ hb with rfl | rfl
      · exact hw1 (S.P₂.ιW.injective (S.align_w₁.symm.trans hb).symm)
      · exact hw2 (S.P₂.ιW.injective (S.align_w₂.symm.trans hb).symm)
    · refine not_mem_extEdges_of_not_rangeU S.P₂ (fun a ha ↦ ?_) h2
      rcases S.interU u₁ a ha.symm with h | h
      · exact hu1 h
      · exact hu2 h
    · exact not_mem_gluingEdges_of_u S.P₁
        (fun h ↦ hu1 (S.P₁.ιU.injective h)) (fun h ↦ hu2 (S.P₁.ιU.injective h)) hg
  have hcross21 : ∀ (u₂ : U₂) (w₁ : W₁),
      u₂ ≠ S.P₂.gluingC4.u₁ → u₂ ≠ S.P₂.gluingC4.u₂ →
      w₁ ≠ S.P₁.gluingC4.w₁ → w₁ ≠ S.P₁.gluingC4.w₂ → False := by
    intro u₂ w₁ hu1 hu2 hw1 hw2
    have hcov := S.cover_edges (S.P₂.ιU u₂) (S.P₁.ιW w₁) trivial
    simp only [Finset.mem_union] at hcov
    rcases hcov with (h1 | h2) | hg
    · refine not_mem_extEdges_of_not_rangeU S.P₁ (fun a ha ↦ ?_) h1
      rcases S.interU a u₂ ha with rfl | rfl
      · exact hu1 (S.P₂.ιU.injective (S.align_u₁.symm.trans ha).symm)
      · exact hu2 (S.P₂.ιU.injective (S.align_u₂.symm.trans ha).symm)
    · refine not_mem_extEdges_of_not_rangeW S.P₂ (fun b hb ↦ ?_) h2
      rcases S.interW w₁ b hb.symm with h | h
      · exact hw1 h
      · exact hw2 h
    · refine not_mem_gluingEdges_of_u S.P₁ ?_ ?_ hg
      · intro h; exact hu1 (S.P₂.ιU.injective (h.trans S.align_u₁))
      · intro h; exact hu2 (S.P₂.ιU.injective (h.trans S.align_u₂))
  -- Since n ≥ 3, there exists some w₀ : Fin n outside {P₁.ιW w₁, P₁.ιW w₂}
  have hexW : ∃ w₀ : Fin n, w₀ ≠ S.P₁.ιW S.P₁.gluingC4.w₁ ∧ w₀ ≠ S.P₁.ιW S.P₁.gluingC4.w₂ := by
    have hcard : ({S.P₁.ιW S.P₁.gluingC4.w₁, S.P₁.ιW S.P₁.gluingC4.w₂} : Finset (Fin n)).card ≤ 2 :=
      Finset.card_le_two
    have hpos : 0 < (Finset.univ \ {S.P₁.ιW S.P₁.gluingC4.w₁, S.P₁.ιW S.P₁.gluingC4.w₂}).card := by
      have := Finset.le_card_sdiff {S.P₁.ιW S.P₁.gluingC4.w₁, S.P₁.ιW S.P₁.gluingC4.w₂} (Finset.univ : Finset (Fin n))
      simp only [Finset.card_univ, Fintype.card_fin] at this
      omega
    rcases Finset.card_pos.mp hpos with ⟨w₀, hw₀⟩
    have hnot := (Finset.mem_sdiff.mp hw₀).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact ⟨w₀, hnot⟩
  rcases S.nontriv₁ with ⟨u₁, hu1, hu2⟩ | ⟨w₁, hw1, hw2⟩
  · rcases S.nontriv₂ with ⟨u₂, hu2a, hu2b⟩ | ⟨w₂, hw2a, hw2b⟩
    · rcases hexW with ⟨w₀, hwa, hwb⟩
      rcases S.coverW w₀ with ⟨w₁, rfl⟩ | ⟨w₂, rfl⟩
      · exact hcross21 u₂ w₁ hu2a hu2b (fun h ↦ hwa (congrArg S.P₁.ιW h)) (fun h ↦ hwb (congrArg S.P₁.ιW h))
      · exact hcross12 u₁ w₂ hu1 hu2
          (fun h ↦ hwa (S.align_w₁.trans (congrArg S.P₂.ιW h.symm)).symm)
          (fun h ↦ hwb (S.align_w₂.trans (congrArg S.P₂.ιW h.symm)).symm)
    · exact hcross12 u₁ w₂ hu1 hu2 hw2a hw2b
  · rcases S.nontriv₂ with ⟨u₂, hu2a, hu2b⟩ | ⟨w₂, hw2a, hw2b⟩
    · exact hcross21 u₂ w₁ hu2a hu2b hw1 hw2
    · -- Both nontriv give W-vertices; pick any u₀ outside gluing U-vertices
      have hexU : ∃ u₀ : Fin n, u₀ ≠ S.P₁.ιU S.P₁.gluingC4.u₁ ∧ u₀ ≠ S.P₁.ιU S.P₁.gluingC4.u₂ := by
        have hcard : ({S.P₁.ιU S.P₁.gluingC4.u₁, S.P₁.ιU S.P₁.gluingC4.u₂} : Finset (Fin n)).card ≤ 2 :=
          Finset.card_le_two
        have hpos : 0 < (Finset.univ \ {S.P₁.ιU S.P₁.gluingC4.u₁, S.P₁.ιU S.P₁.gluingC4.u₂}).card := by
          have := Finset.le_card_sdiff {S.P₁.ιU S.P₁.gluingC4.u₁, S.P₁.ιU S.P₁.gluingC4.u₂} (Finset.univ : Finset (Fin n))
          simp only [Finset.card_univ, Fintype.card_fin] at this
          omega
        rcases Finset.card_pos.mp hpos with ⟨u₀, hu₀⟩
        have hnot := (Finset.mem_sdiff.mp hu₀).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact ⟨u₀, hnot⟩
      rcases hexU with ⟨u₀, hua, hub⟩
      rcases S.coverU u₀ with ⟨u₁, rfl⟩ | ⟨u₂, rfl⟩
      · exact hcross12 u₁ w₂ (fun h ↦ hua (congrArg S.P₁.ιU h)) (fun h ↦ hub (congrArg S.P₁.ιU h)) hw2a hw2b
      · exact hcross21 u₂ w₁
          (fun h ↦ hua (S.align_u₁.trans (congrArg S.P₂.ιU h.symm)).symm)
          (fun h ↦ hub (S.align_u₂.trans (congrArg S.P₂.ιU h.symm)).symm) hw1 hw2

/-- No K_{n,n} (n ≥ 3) admits an IsThreeFourSum of any three graphs G₁, G₂, G₃. -/
theorem no_isThreeFourSum_completeBip {U₁ W₁ U₂ W₂ U₃ W₃ : Type*}
    [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    [Fintype U₃] [Fintype W₃] [DecidableEq U₃] [DecidableEq W₃]
    (n : ℕ) (hn : 3 ≤ n) (G₁ : BipGraph U₁ W₁) (G₂ : BipGraph U₂ W₂) (G₃ : BipGraph U₃ W₃) :
    IsEmpty (IsThreeFourSum (completeBip n) G₁ G₂ G₃) := by
  constructor
  intro S
  -- Any crossing edge between strict piece i and strict piece j (i ≠ j) is impossible
  have hcross12 : ∀ (u₁ : U₁) (w₂ : W₂),
      u₁ ≠ S.P₁.gluingC4.u₁ → u₁ ≠ S.P₁.gluingC4.u₂ →
      w₂ ≠ S.P₂.gluingC4.w₁ → w₂ ≠ S.P₂.gluingC4.w₂ → False := by
    intro u₁ w₂ hu1 hu2 hw1 hw2
    have hcov := S.cover_edges (S.P₁.ιU u₁) (S.P₂.ιW w₂) trivial
    simp only [Finset.mem_union] at hcov
    rcases hcov with ((h1 | h2) | h3) | hg
    · refine not_mem_extEdges_of_not_rangeW S.P₁ (fun b hb ↦ ?_) h1
      rcases S.interW12 b w₂ hb with rfl | rfl
      · exact hw1 (S.P₂.ιW.injective (S.align12_w₁.symm.trans hb).symm)
      · exact hw2 (S.P₂.ιW.injective (S.align12_w₂.symm.trans hb).symm)
    · refine not_mem_extEdges_of_not_rangeU S.P₂ (fun a ha ↦ ?_) h2
      rcases S.interU12 u₁ a ha.symm with h | h <;> [exact hu1 h; exact hu2 h]
    · refine not_mem_extEdges_of_not_rangeU S.P₃ (fun a ha ↦ ?_) h3
      rcases S.interU13 u₁ a ha.symm with h | h <;> [exact hu1 h; exact hu2 h]
    · exact not_mem_gluingEdges_of_u S.P₁
        (fun h ↦ hu1 (S.P₁.ιU.injective h)) (fun h ↦ hu2 (S.P₁.ιU.injective h)) hg
  have hcross13 : ∀ (u₁ : U₁) (w₃ : W₃),
      u₁ ≠ S.P₁.gluingC4.u₁ → u₁ ≠ S.P₁.gluingC4.u₂ →
      w₃ ≠ S.P₃.gluingC4.w₁ → w₃ ≠ S.P₃.gluingC4.w₂ → False := by
    intro u₁ w₃ hu1 hu2 hw1 hw2
    have hcov := S.cover_edges (S.P₁.ιU u₁) (S.P₃.ιW w₃) trivial
    simp only [Finset.mem_union] at hcov
    rcases hcov with ((h1 | h2) | h3) | hg
    · refine not_mem_extEdges_of_not_rangeW S.P₁ (fun b hb ↦ ?_) h1
      rcases S.interW13 b w₃ hb with rfl | rfl
      · exact hw1 (S.P₃.ιW.injective (S.align13_w₁.symm.trans hb).symm)
      · exact hw2 (S.P₃.ιW.injective (S.align13_w₂.symm.trans hb).symm)
    · refine not_mem_extEdges_of_not_rangeU S.P₂ (fun a ha ↦ ?_) h2
      rcases S.interU12 u₁ a ha.symm with h | h <;> [exact hu1 h; exact hu2 h]
    · refine not_mem_extEdges_of_not_rangeU S.P₃ (fun a ha ↦ ?_) h3
      rcases S.interU13 u₁ a ha.symm with h | h <;> [exact hu1 h; exact hu2 h]
    · exact not_mem_gluingEdges_of_u S.P₁
        (fun h ↦ hu1 (S.P₁.ιU.injective h)) (fun h ↦ hu2 (S.P₁.ιU.injective h)) hg
  have hcross21 : ∀ (u₂ : U₂) (w₁ : W₁),
      u₂ ≠ S.P₂.gluingC4.u₁ → u₂ ≠ S.P₂.gluingC4.u₂ →
      w₁ ≠ S.P₁.gluingC4.w₁ → w₁ ≠ S.P₁.gluingC4.w₂ → False := by
    intro u₂ w₁ hu1 hu2 hw1 hw2
    have hcov := S.cover_edges (S.P₂.ιU u₂) (S.P₁.ιW w₁) trivial
    simp only [Finset.mem_union] at hcov
    rcases hcov with ((h1 | h2) | h3) | hg
    · refine not_mem_extEdges_of_not_rangeU S.P₁ (fun a ha ↦ ?_) h1
      rcases S.interU12 a u₂ ha with rfl | rfl
      · exact hu1 (S.P₂.ιU.injective (S.align12_u₁.symm.trans ha).symm)
      · exact hu2 (S.P₂.ιU.injective (S.align12_u₂.symm.trans ha).symm)
    · refine not_mem_extEdges_of_not_rangeW S.P₂ (fun b hb ↦ ?_) h2
      rcases S.interW12 w₁ b hb.symm with h | h <;> [exact hw1 h; exact hw2 h]
    · refine not_mem_extEdges_of_not_rangeU S.P₃ (fun a ha ↦ ?_) h3
      rcases S.interU23 u₂ a ha.symm with h | h <;> [exact hu1 h; exact hu2 h]
    · refine not_mem_gluingEdges_of_u S.P₁ ?_ ?_ hg
      · intro h; exact hu1 (S.P₂.ιU.injective (h.trans S.align12_u₁))
      · intro h; exact hu2 (S.P₂.ιU.injective (h.trans S.align12_u₂))
  have hcross31 : ∀ (u₃ : U₃) (w₁ : W₁),
      u₃ ≠ S.P₃.gluingC4.u₁ → u₃ ≠ S.P₃.gluingC4.u₂ →
      w₁ ≠ S.P₁.gluingC4.w₁ → w₁ ≠ S.P₁.gluingC4.w₂ → False := by
    intro u₃ w₁ hu1 hu2 hw1 hw2
    have hcov := S.cover_edges (S.P₃.ιU u₃) (S.P₁.ιW w₁) trivial
    simp only [Finset.mem_union] at hcov
    rcases hcov with ((h1 | h2) | h3) | hg
    · refine not_mem_extEdges_of_not_rangeU S.P₁ (fun a ha ↦ ?_) h1
      rcases S.interU13 a u₃ ha with rfl | rfl
      · exact hu1 (S.P₃.ιU.injective (S.align13_u₁.symm.trans ha).symm)
      · exact hu2 (S.P₃.ιU.injective (S.align13_u₂.symm.trans ha).symm)
    · refine not_mem_extEdges_of_not_rangeU S.P₂ (fun a ha ↦ ?_) h2
      rcases S.interU23 a u₃ ha with rfl | rfl
      · exact hu1 (S.P₃.ιU.injective ((S.align13_u₁.symm.trans S.align12_u₁).trans ha).symm)
      · exact hu2 (S.P₃.ιU.injective ((S.align13_u₂.symm.trans S.align12_u₂).trans ha).symm)
    · refine not_mem_extEdges_of_not_rangeW S.P₃ (fun b hb ↦ ?_) h3
      rcases S.interW13 w₁ b hb.symm with h | h <;> [exact hw1 h; exact hw2 h]
    · refine not_mem_gluingEdges_of_u S.P₁ ?_ ?_ hg
      · intro h; exact hu1 (S.P₃.ιU.injective (h.trans S.align13_u₁))
      · intro h; exact hu2 (S.P₃.ιU.injective (h.trans S.align13_u₂))
  have hexW : ∃ w₀ : Fin n, w₀ ≠ S.P₁.ιW S.P₁.gluingC4.w₁ ∧ w₀ ≠ S.P₁.ιW S.P₁.gluingC4.w₂ := by
    have hcard : ({S.P₁.ιW S.P₁.gluingC4.w₁, S.P₁.ιW S.P₁.gluingC4.w₂} : Finset (Fin n)).card ≤ 2 :=
      Finset.card_le_two
    have hpos : 0 < (Finset.univ \ {S.P₁.ιW S.P₁.gluingC4.w₁, S.P₁.ιW S.P₁.gluingC4.w₂}).card := by
      have := Finset.le_card_sdiff {S.P₁.ιW S.P₁.gluingC4.w₁, S.P₁.ιW S.P₁.gluingC4.w₂} (Finset.univ : Finset (Fin n))
      simp only [Finset.card_univ, Fintype.card_fin] at this
      omega
    rcases Finset.card_pos.mp hpos with ⟨w₀, hw₀⟩
    have hnot := (Finset.mem_sdiff.mp hw₀).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact ⟨w₀, hnot⟩
  have hexU : ∃ u₀ : Fin n, u₀ ≠ S.P₁.ιU S.P₁.gluingC4.u₁ ∧ u₀ ≠ S.P₁.ιU S.P₁.gluingC4.u₂ := by
    have hcard : ({S.P₁.ιU S.P₁.gluingC4.u₁, S.P₁.ιU S.P₁.gluingC4.u₂} : Finset (Fin n)).card ≤ 2 :=
      Finset.card_le_two
    have hpos : 0 < (Finset.univ \ {S.P₁.ιU S.P₁.gluingC4.u₁, S.P₁.ιU S.P₁.gluingC4.u₂}).card := by
      have := Finset.le_card_sdiff {S.P₁.ιU S.P₁.gluingC4.u₁, S.P₁.ιU S.P₁.gluingC4.u₂} (Finset.univ : Finset (Fin n))
      simp only [Finset.card_univ, Fintype.card_fin] at this
      omega
    rcases Finset.card_pos.mp hpos with ⟨u₀, hu₀⟩
    have hnot := (Finset.mem_sdiff.mp hu₀).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact ⟨u₀, hnot⟩
  rcases S.nontriv₁ with ⟨u₁, hu1, hu2⟩ | ⟨w₁, hw1, hw2⟩
  · rcases S.nontriv₂ with ⟨u₂, hu2a, hu2b⟩ | ⟨w₂, hw2a, hw2b⟩
    · rcases hexW with ⟨w₀, hwa, hwb⟩
      rcases S.coverW w₀ with ⟨w₁, rfl⟩ | ⟨w₂, rfl⟩ | ⟨w₃, rfl⟩
      · exact hcross21 u₂ w₁ hu2a hu2b (fun h ↦ hwa (congrArg S.P₁.ιW h)) (fun h ↦ hwb (congrArg S.P₁.ιW h))
      · exact hcross12 u₁ w₂ hu1 hu2
          (fun h ↦ hwa (S.align12_w₁.trans (congrArg S.P₂.ιW h.symm)).symm)
          (fun h ↦ hwb (S.align12_w₂.trans (congrArg S.P₂.ιW h.symm)).symm)
      · exact hcross13 u₁ w₃ hu1 hu2
          (fun h ↦ hwa (S.align13_w₁.trans (congrArg S.P₃.ιW h.symm)).symm)
          (fun h ↦ hwb (S.align13_w₂.trans (congrArg S.P₃.ιW h.symm)).symm)
    · exact hcross12 u₁ w₂ hu1 hu2 hw2a hw2b
  · rcases S.nontriv₂ with ⟨u₂, hu2a, hu2b⟩ | ⟨w₂, hw2a, hw2b⟩
    · exact hcross21 u₂ w₁ hu2a hu2b hw1 hw2
    · rcases hexU with ⟨u₀, hua, hub⟩
      rcases S.coverU u₀ with ⟨u₁, rfl⟩ | ⟨u₂, rfl⟩ | ⟨u₃, rfl⟩
      · exact hcross12 u₁ w₂ (fun h ↦ hua (congrArg S.P₁.ιU h)) (fun h ↦ hub (congrArg S.P₁.ιU h)) hw2a hw2b
      · exact hcross21 u₂ w₁
          (fun h ↦ hua (S.align12_u₁.trans (congrArg S.P₂.ιU h.symm)).symm)
          (fun h ↦ hub (S.align12_u₂.trans (congrArg S.P₂.ιU h.symm)).symm) hw1 hw2
      · exact hcross31 u₃ w₁
          (fun h ↦ hua (S.align13_u₁.trans (congrArg S.P₃.ιU h.symm)).symm)
          (fun h ↦ hub (S.align13_u₂.trans (congrArg S.P₃.ιU h.symm)).symm) hw1 hw2

/-- Regression theorem: under the fixed definitions, K_{n,n} admits NO FourSumDecomp for any n ≥ 3
(in particular K_{6,6} is now rejected). -/
theorem no_fourSumDecomp_completeBip (n : ℕ) (hn : 3 ≤ n) :
    IsEmpty (FourSumDecomp (completeBip n)) := by
  constructor
  intro T
  cases T with
  | planar M _ => exact (no_planarBipMap_completeBip n hn).false M
  | sum2 S _ _ => exact (no_isTwoFourSum_completeBip n hn _ _).false S
  | sum3 S _ _ _ => exact (no_isThreeFourSum_completeBip n hn _ _ _).false S

#print axioms no_planarBipMap_completeBip
#print axioms no_isTwoFourSum_completeBip
#print axioms no_isThreeFourSum_completeBip
#print axioms no_fourSumDecomp_completeBip

end FourSumRegression
