module

public import MathLean.Erdos151.D5.BicBoth_Case6_Part2

@[expose] public section
-- === Merged from hbicBoth_caseB_case7.lean ===
set_option linter.unusedVariables false

/-!
# D5 Case B — Case 7 (`H.adj x y`, Type 4 augmentation of McCuaig 2004)

This module proves the Case 7 (`H.adj x y`) building blocks:
1. `not_pfaffian_bicBoth_three_cross_edges`: at most 2 of the 4 cross-edges between
   `{u₁, u₂}` and `{w₁, w₂}` can exist in a Pfaffian brace `G`.
2. `exists_sphereBipMap_expandU_del_adj`: `exists_sphereBipMap_expandU_del` generalized
   to preserve the `σ`-orbit at a vertex `w_t` even when `H.adj v₁ w_t` holds, provided
   `w_t ≠ w_k` and `¬ (deleteEdge G u₀ w₀).adj u₂ w_t`, and also tracking `f_emb`.
3. `expandBoth_adj_planar`: Figure 38d double-expansion across the shared edge `xy`,
   including the 1-extra-cross-edge wrapper via `addEdge_cofacing` + `sphereBipMap_of_deleteEdge_sphereBipMap`.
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
open MathLean.Erdos151.D5.BicWCaseB

section Case7Foundations

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- **At most 2 cross-edges between `{u₁, u₂}` and `{w₁, w₂}`:**
If `G` is a Pfaffian brace with `HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂` and
`HasDegTwoU (deleteEdge G u₀ w₀) u₀ w₁ w₂`, then `G` cannot contain 3 cross-edges
`u₁w₁, u₁w₂, u₂w₁` (any 3 of the 4 cross-edges reduces to this by swapping `u₁/u₂` or `w₁/w₂`). -/
theorem not_pfaffian_bicBoth_three_cross_edges
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {w₁ w₂ : {w : W // w ≠ w₀}}
    (h5 : 5 ≤ Fintype.card U)
    (hGbr : G.IsBrace)
    (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (deleteEdge G u₀ w₀) u₀ w₁.1 w₂.1)
    (hu1w1 : G.adj u₁ w₁.1) (hu1w2 : G.adj u₁ w₂.1) (hu2w1 : G.adj u₂ w₁.1) :
    False := by
  classical
  have hu0_ne_u1 : u₀ ≠ u₁ := fun h ↦ by
    have := (hdegW.2 u₁).mpr (Or.inl rfl); rw [← h] at this; exact this.2 ⟨rfl, rfl⟩
  have hu0_ne_u2 : u₀ ≠ u₂ := fun h ↦ by
    have := (hdegW.2 u₂).mpr (Or.inr rfl); rw [← h] at this; exact this.2 ⟨rfl, rfl⟩
  have hu1_ne_u2 : u₁ ≠ u₂ := hdegW.1
  have hw0_ne_w1 : w₀ ≠ w₁.1 := w₁.2.symm
  have hw0_ne_w2 : w₀ ≠ w₂.1 := w₂.2.symm
  have hw1_ne_w2 : w₁.1 ≠ w₂.1 := hdegU.1
  have hu1w0 : G.adj u₁ w₀ := ((hdegW.2 u₁).mpr (Or.inl rfl)).1
  have hu2w0 : G.adj u₂ w₀ := ((hdegW.2 u₂).mpr (Or.inr rfl)).1
  have hu0w1 : G.adj u₀ w₁.1 := ((hdegU.2 w₁.1).mpr (Or.inl rfl)).1
  have hu0w2 : G.adj u₀ w₂.1 := ((hdegU.2 w₂.1).mpr (Or.inr rfl)).1
  obtain ⟨pmG, hpmG, hpm0, hpm1⟩ := exists_pm_fixing_c4 hGbr (by omega) u₀ u₁ w₀ w₁.1 hu0_ne_u1 hw0_ne_w1 hadj hu1w1
  have hcardW : Fintype.card W = Fintype.card U := hGbr.1.symm
  let fU : Fin 3 → U := ![u₀, u₁, u₂]
  let fW : Fin 3 → W := ![w₀, w₁.1, w₂.1]
  have hfU_inj : Function.Injective fU := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [fU] at hab ⊢
    · exact absurd hab hu0_ne_u1
    · exact absurd hab hu0_ne_u2
    · exact absurd hab.symm hu0_ne_u1
    · exact absurd hab hu1_ne_u2
    · exact absurd hab.symm hu0_ne_u2
    · exact absurd hab.symm hu1_ne_u2
  have hfW_inj : Function.Injective fW := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [fW] at hab ⊢
    · exact absurd hab hw0_ne_w1
    · exact absurd hab hw0_ne_w2
    · exact absurd hab.symm hw0_ne_w1
    · exact absurd hab hw1_ne_w2
    · exact absurd hab.symm hw0_ne_w2
    · exact absurd hab.symm hw1_ne_w2
  -- Find a MatchedChain G pmG u₂ w₂.1 M2 avoiding {u₀, u₁, u₂}.
  have hM2_exists : ∃ M2 : List U, MatchedChain G pmG u₂ w₂.1 M2 ∧
      ∀ u ∈ M2, u ≠ u₀ ∧ u ≠ u₁ ∧ u ≠ u₂ := by
    by_cases hpm2 : pmG u₂ = w₂.1
    · exact ⟨[], ⟨List.nodup_nil, fun _ ↦ hpm2, fun h ↦ by simp at h,
        fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩, fun _ h ↦ by simp at h⟩
    · -- Reachable set S of u ∉ {u₀, u₁, u₂} with a MatchedChain from u₂ to pmG u avoiding {u₀, u₁, u₂}.
      let Reach (u : U) : Prop :=
        (u ≠ u₀ ∧ u ≠ u₁ ∧ u ≠ u₂) ∧
        ∃ L : List U, MatchedChain G pmG u₂ (pmG u) L ∧ ∀ v ∈ L, v ≠ u₀ ∧ v ≠ u₁ ∧ v ≠ u₂
      let S : Finset U := Finset.univ.filter (fun u ↦ Reach u)
      let uStar : U := pmG.symm w₂.1
      have huStar_pm : pmG uStar = w₂.1 := pmG.apply_symm_apply w₂.1
      have huStar_ne : uStar ≠ u₀ ∧ uStar ≠ u₁ ∧ uStar ≠ u₂ := by
        refine ⟨?_, ?_, ?_⟩
        · intro h; exact hw0_ne_w2 (hpm0.symm.trans ((congrArg pmG h.symm).trans huStar_pm))
        · intro h; apply hw1_ne_w2; rw [← hpm1, ← h, huStar_pm]
        · intro h; apply hpm2; rw [← h, huStar_pm]
      by_cases hmem : uStar ∈ S
      · rcases (Finset.mem_filter.mp hmem).2 with ⟨_, L, hL, hLav⟩
        rw [huStar_pm] at hL
        exact ⟨L, hL, hLav⟩
      · exfalso
        -- T_W = (S.image pmG) ∪ {pmG u₂} violates strict Hall in G.dual!
        let T_W : Finset W := insert (pmG u₂) (S.image pmG)
        have hpm2_not_mem : pmG u₂ ∉ S.image pmG := by
          intro h
          rcases Finset.mem_image.mp h with ⟨u, huS, hpmu⟩
          have hu_eq : u = u₂ := pmG.injective hpmu
          exact (Finset.mem_filter.mp huS).2.1.2.2 hu_eq
        have hTW_card : T_W.card = S.card + 1 := by
          rw [Finset.card_insert_of_notMem hpm2_not_mem, Finset.card_image_of_injective _ pmG.injective]
        have hTW_av : w₀ ∉ T_W ∧ w₁.1 ∉ T_W ∧ w₂.1 ∉ T_W := by
          have hpm2_ne0 : pmG u₂ ≠ w₀ := fun h ↦ hu0_ne_u2 (pmG.injective (hpm0.trans h.symm))
          have hpm2_ne1 : pmG u₂ ≠ w₁.1 := fun h ↦ hu1_ne_u2 (pmG.injective (hpm1.trans h.symm))
          refine ⟨?_, ?_, ?_⟩
          · intro h
            rcases Finset.mem_insert.mp h with heq | himg
            · exact hpm2_ne0 heq.symm
            · rcases Finset.mem_image.mp himg with ⟨u, huS, hpmu⟩
              exact (Finset.mem_filter.mp huS).2.1.1 (pmG.injective (hpmu.trans hpm0.symm))
          · intro h
            rcases Finset.mem_insert.mp h with heq | himg
            · exact hpm2_ne1 heq.symm
            · rcases Finset.mem_image.mp himg with ⟨u, huS, hpmu⟩
              exact (Finset.mem_filter.mp huS).2.1.2.1 (pmG.injective (hpmu.trans hpm1.symm))
          · intro h
            rcases Finset.mem_insert.mp h with heq | himg
            · exact hpm2 heq.symm
            · rcases Finset.mem_image.mp himg with ⟨u, huS, hpmu⟩
              have hu_eq : u = uStar := pmG.injective (hpmu.trans huStar_pm.symm)
              exact hmem (hu_eq ▸ huS)
        have hTW_le : T_W.card ≤ Fintype.card W - 2 := by
          have hdisj : ({w₀, w₁.1, w₂.1} : Finset W) ∩ T_W = ∅ := by
            ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            rintro (rfl | rfl | rfl)
            · exact hTW_av.1
            · exact hTW_av.2.1
            · exact hTW_av.2.2
          have hcard3 : ({w₀, w₁.1, w₂.1} : Finset W).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hw0_ne_w1, hw0_ne_w2]),
                Finset.card_insert_of_notMem (by simp [hw1_ne_w2]), Finset.card_singleton]
          have hsum : ({w₀, w₁.1, w₂.1} : Finset W).card + T_W.card ≤ Fintype.card W := by
            rw [← Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hdisj)]
            exact Finset.card_le_univ _
          omega
        have hTW_nonempty : T_W.Nonempty := ⟨pmG u₂, Finset.mem_insert_self _ _⟩
        -- Every neighbor u of T_W in G lies in S ∪ {u₁, u₂}!
        have hN_sub : (Finset.univ.filter (fun u : U ↦ ∃ w ∈ T_W, G.dual.adj w u)) ⊆ insert u₁ (insert u₂ S) := by
          intro u hu
          rcases (Finset.mem_filter.mp hu).2 with ⟨w, hwT, hadj_wu⟩
          change G.adj u w at hadj_wu
          by_cases hu1 : u = u₁
          · rw [hu1]; exact Finset.mem_insert_self _ _
          by_cases hu2 : u = u₂
          · rw [hu2]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          have hu0 : u ≠ u₀ := by
            intro h; subst u
            by_cases hw0 : w = w₀
            · exact hTW_av.1 (hw0 ▸ hwT)
            · have hdel : (deleteEdge G u₀ w₀).adj u₀ w := ⟨hadj_wu, fun ⟨_, hw'⟩ ↦ hw0 hw'⟩
              rcases (hdegU.2 w).mp hdel with rfl | rfl
              · exact hTW_av.2.1 hwT
              · exact hTW_av.2.2 hwT
          apply Finset.mem_insert_of_mem; apply Finset.mem_insert_of_mem
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ u, ⟨hu0, hu1, hu2⟩, ?_⟩
          rcases Finset.mem_insert.mp hwT with rfl | himg
          · -- w = pmG u₂: single-step chain [u]!
            refine ⟨[u], ⟨List.nodup_singleton u, fun h ↦ by simp at h,
              fun _ ↦ hadj_wu, fun _ hk ↦ by simp at hk, fun _ ↦ rfl⟩, ?_⟩
            intro v hv; simp at hv; subst hv; exact ⟨hu0, hu1, hu2⟩
          · rcases Finset.mem_image.mp himg with ⟨u', hu'S, rfl⟩
            rcases (Finset.mem_filter.mp hu'S).2 with ⟨_, L', hL', hL'av⟩
            by_cases hu_in : u ∈ L'
            · -- u is already in L': take prefix up to u!
              obtain ⟨k, hk, hLk⟩ := List.getElem_of_mem hu_in
              let L_pre : List U := L'.take (k + 1)
              have hLpre_len : L_pre.length = k + 1 := List.length_take_of_le (by omega)
              refine ⟨L_pre, ⟨hL'.nodup.sublist (List.take_sublist _ _), fun h ↦ by omega, ?_, ?_, ?_⟩, ?_⟩
              · intro h0
                have : L_pre[0]'h0 = L'[0]'(by omega) := List.getElem_take
                rw [this]; exact hL'.head_adj (by omega)
              · intro j hj
                have hj1 : L_pre[j + 1]'hj = L'[j + 1]'(by omega) := List.getElem_take
                have hj0 : L_pre[j]'(by omega) = L'[j]'(by omega) := List.getElem_take
                rw [hj1, hj0]; exact hL'.mid_adj j (by omega)
              · intro h0
                have hlast : L_pre[L_pre.length - 1]'(by omega) = L'[k]'hk := by simp [L_pre, hLpre_len]
                rw [hlast, hLk]
              · intro v hv; exact hL'av v (List.mem_of_mem_take hv)
            · -- u ∉ L': append u to L'!
              refine ⟨L' ++ [u], ⟨List.nodup_append.mpr ⟨hL'.nodup, List.nodup_singleton u,
                fun a ha b hb ↦ by simp at hb; subst hb; exact fun heq ↦ hu_in (heq ▸ ha)⟩,
                fun h ↦ by simp at h, ?_, ?_, ?_⟩, ?_⟩
              · intro h0
                by_cases hL'0 : L'.length = 0
                · have hL'nil : L' = [] := List.eq_nil_of_length_eq_zero hL'0
                  have hpm_eq : pmG u₂ = pmG u' := hL'.empty_eq hL'0
                  simp only [hL'nil, List.nil_append, List.getElem_singleton]
                  exact hpm_eq ▸ hadj_wu
                · have hpos : 0 < L'.length := Nat.pos_of_ne_zero hL'0
                  have hget : (L' ++ [u])[0]'h0 = L'[0]'hpos := List.getElem_append_left hpos
                  rw [hget]; exact hL'.head_adj hpos
              · intro j hj
                simp only [List.length_append, List.length_singleton] at hj
                by_cases hj' : j + 1 < L'.length
                · have h1 : (L' ++ [u])[j + 1]'(by simp; omega) = L'[j + 1]'hj' :=
                    List.getElem_append_left hj'
                  have h0 : (L' ++ [u])[j]'(by simp; omega) = L'[j]'(by omega) :=
                    List.getElem_append_left (by omega)
                  rw [h1, h0]; exact hL'.mid_adj j hj'
                · have hj_eq : j + 1 = L'.length := by omega
                  have hpos : 0 < L'.length := by omega
                  have h1 : (L' ++ [u])[j + 1]'(by simp; omega) = u := by
                    rw [List.getElem_append_right (by omega)]; simp [hj_eq]
                  have h0 : (L' ++ [u])[j]'(by simp; omega) = L'[L'.length - 1]'(by omega) := by
                    rw [List.getElem_append_left (by omega)]
                    congr 1; omega
                  rw [h1, h0, hL'.last_eq hpos]; exact hadj_wu
              · intro h0
                have hlast : (L' ++ [u])[(L' ++ [u]).length - 1]'(by omega) = u := by
                  rw [List.getElem_append_right (by simp)]
                  simp
                rw [hlast]
              · intro v hv
                rcases List.mem_append.mp hv with hv' | hv'
                · exact hL'av v hv'
                · simp at hv'; subst hv'; exact ⟨hu0, hu1, hu2⟩
        have hhall := (isBrace_dual hGbr).2 T_W hTW_nonempty (by omega)
        have hcard_le : (Finset.univ.filter (fun u : U ↦ ∃ w ∈ T_W, G.dual.adj w u)).card ≤ (insert u₁ (insert u₂ S)).card :=
          Finset.card_le_card hN_sub
        have hu1_not_S : u₁ ∉ S := fun h ↦ (Finset.mem_filter.mp h).2.1.2.1 rfl
        have hu2_not_S : u₂ ∉ S := fun h ↦ (Finset.mem_filter.mp h).2.1.2.2 rfl
        have hcard_rhs : (insert u₁ (insert u₂ S)).card = S.card + 2 := by
          rw [Finset.card_insert_of_notMem (by simp [hu1_ne_u2, hu1_not_S]),
              Finset.card_insert_of_notMem hu2_not_S]
        omega
  rcases hM2_exists with ⟨M2, hM2, hM2_av⟩
  let M_int : Fin 3 → List U := fun i ↦ if i = 2 then M2 else []
  let Ls : Fin 3 → Fin 3 → List U := fun _ _ ↦ []
  exact not_pfaffian_of_k33_bisubdivision
    ((M_int 0).length + (M_int 1).length + (M_int 2).length)
    hpf pmG hpmG fU fW hfU_inj hfW_inj M_int
    (fun i ↦ by
      fin_cases i
      · change MatchedChain G pmG u₀ w₀ []
        exact ⟨List.nodup_nil, fun _ ↦ hpm0, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · change MatchedChain G pmG u₁ w₁.1 []
        exact ⟨List.nodup_nil, fun _ ↦ hpm1, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · exact hM2)
    Ls
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
      · change AltChain G pmG u₀ w₁.1 []; exact ⟨List.nodup_nil, fun _ ↦ hu0w1, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · change AltChain G pmG u₀ w₂.1 []; exact ⟨List.nodup_nil, fun _ ↦ hu0w2, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · change AltChain G pmG u₁ w₀ []; exact ⟨List.nodup_nil, fun _ ↦ hu1w0, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · change AltChain G pmG u₁ w₂.1 []; exact ⟨List.nodup_nil, fun _ ↦ hu1w2, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · change AltChain G pmG u₂ w₀ []; exact ⟨List.nodup_nil, fun _ ↦ hu2w0, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · change AltChain G pmG u₂ w₁.1 []; exact ⟨List.nodup_nil, fun _ ↦ hu2w1, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩)
    (fun i u hu ↦ by
      fin_cases i <;> simp [M_int] at hu
      rcases hM2_av u hu with ⟨h0, h1, h2⟩
      rintro ⟨a, ha⟩; fin_cases a <;> simp [fU] at ha
      · exact h0 ha.symm
      · exact h1 ha.symm
      · exact h2 ha.symm)
    (fun _ _ _ _ hu ↦ by simp [Ls] at hu)
    (fun i₁ i₂ hne u hu ↦ by
      fin_cases i₁ <;> fin_cases i₂ <;> simp [M_int] at hu ⊢
      exact absurd rfl hne)
    (fun _ _ _ _ _ _ hu ↦ by simp [Ls] at hu)
    (fun _ _ _ _ _ _ _ _ hu ↦ by simp [Ls] at hu)
    rfl


/-- Generalized `exists_sphereBipMap_expandU_del` that also preserves the `σ`-orbit at a vertex
`w_t` when `H.adj v₁ w_t` holds, provided `w_t.1 ≠ (M'.σ.symm d₂).1.1.2.1` and
`¬ (deleteEdge G u₀ w₀).adj u₂ w_t.1`, and also records the face equivalence and both faces at `w₀`
when `¬ (deleteEdge G u₀ w₀).adj u₁ (M'.σ.symm d₂).1.1.2.1` and `deleteEdge G u₀ w₀` is 2-connected. -/
theorem exists_sphereBipMap_expandU_del_adj
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (M' : SphereBipMap (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂))
    (d₁ d₂ : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂))
    (hd1_tail : d₁.tail = Sum.inl ⟨u₁, hdeg.1⟩)
    (hd2_tail : d₂.tail = Sum.inl ⟨u₁, hdeg.1⟩)
    (hd12_ne : d₁ ≠ d₂)
    (hwk_u2 : (deleteEdge G u₀ w₀).adj u₂ (M'.σ.symm d₂).1.1.2.1)
    (hsplit_u2 : ∀ w (hw : w ≠ w₀), (deleteEdge G u₀ w₀).adj u₂ w →
      ∃ (ha : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj ⟨u₁, hdeg.1⟩ ⟨w, hw⟩),
        inCyclicArc M'.σ d₁ d₂ ⟨((⟨u₁, hdeg.1⟩, ⟨w, hw⟩), false), ha⟩)
    (hsplit_u1 : ∀ w (hw : w ≠ w₀), (deleteEdge G u₀ w₀).adj u₁ w → w ≠ (M'.σ.symm d₂).1.1.2.1 →
      ∃ (ha : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj ⟨u₁, hdeg.1⟩ ⟨w, hw⟩),
        inCyclicArc M'.σ d₂ d₁ ⟨((⟨u₁, hdeg.1⟩, ⟨w, hw⟩), false), ha⟩) :
    ∃ (M_del : SphereBipMap (deleteEdge G u₀ w₀)),
      (∀ (w_t : {w : W // w ≠ w₀}),
        w_t.1 ≠ (M'.σ.symm d₂).1.1.2.1 →
        ¬ (deleteEdge G u₀ w₀).adj u₂ w_t.1 →
        (∀ d₁' d₂' : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂),
          M'.faceOf d₁' = M'.faceOf d₂' → d₁'.tail = Sum.inr w_t → d₂'.tail = Sum.inr w_t → d₁' = d₂') →
        ∀ (d : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂))
          (_hd : d.tail = Sum.inr w_t),
          ∃ (h1 : (deleteEdge G u₀ w₀).adj d.1.1.1.1 w_t.1)
            (h2 : (deleteEdge G u₀ w₀).adj (M'.σ d).1.1.1.1 w_t.1),
            M_del.σ ⟨((d.1.1.1.1, w_t.1), true), h1⟩ = ⟨(((M'.σ d).1.1.1.1, w_t.1), true), h2⟩) ∧
      (¬ (deleteEdge G u₀ w₀).adj u₁ (M'.σ.symm d₂).1.1.2.1 →
        ∃ (f_emb : M'.F ≃ M_del.F),
          (∀ (d : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂)),
            ∃ d' : Dart (deleteEdge G u₀ w₀),
              d'.1.1.2 = d.1.1.2.1 ∧ d'.1.2 = d.1.2 ∧
              (d.1.1.1 ≠ ⟨u₁, hdeg.1⟩ → d'.1.1.1 = d.1.1.1.1) ∧
              M_del.faceOf d' = f_emb (M'.faceOf d)) ∧
          (∃ e1p : Dart (deleteEdge G u₀ w₀),
            e1p.head = Sum.inr w₀ ∧ M_del.faceOf e1p = f_emb (M'.faceOf d₁)) ∧
          (IsBip2Connected (deleteEdge G u₀ w₀) →
            ∃ e2m : Dart (deleteEdge G u₀ w₀),
              e2m.head = Sum.inr w₀ ∧ M_del.faceOf e2m = f_emb (M'.faceOf d₂))) := by
  classical
  let H := bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂
  let v₁ : {u : U // u ≠ u₂} := ⟨u₁, hdeg.1⟩
  have hu1_ne_u2 : u₁ ≠ u₂ := hdeg.1
  let w_k : W := (M'.σ.symm d₂).1.1.2.1
  have hwk_ne_w0 : w_k ≠ w₀ := (M'.σ.symm d₂).1.1.2.2
  have hd12_orb : ∃ k : ℕ, (M'.σ^[k]) d₁ = d₂ := M'.σ_trans d₁ d₂ (hd1_tail.trans hd2_tail.symm)
  rcases exists_sphereBipMap_expandU hdeg M' d₁ d₂ hd1_tail hd2_tail hd12_ne with
    ⟨M_exp, f_emb, hlift, ⟨e1p, he1p_head, he1p_face⟩, ⟨e1m, he1m_head, he1m_face⟩,
      ⟨dk, hdk_head, hdk_face⟩, hw0_faces⟩
  let G_exp := expandU_graph hdeg M' d₁ d₂
  have hwk_in_arc : ∀ ha : H.adj v₁ ⟨w_k, hwk_ne_w0⟩,
      inCyclicArc M'.σ d₁ d₂ ⟨((v₁, ⟨w_k, hwk_ne_w0⟩), false), ha⟩ := by
    intro ha
    have hdk_tail : (M'.σ.symm d₂).tail = Sum.inl v₁ := by
      rw [← M'.tail_σ (M'.σ.symm d₂), Equiv.apply_symm_apply]; exact hd2_tail
    have hdk_eq : M'.σ.symm d₂ = ⟨((v₁, ⟨w_k, hwk_ne_w0⟩), false), ha⟩ := by
      rcases h : M'.σ.symm d₂ with ⟨⟨⟨u, w⟩, b⟩, hadj'⟩
      rw [h] at hdk_tail
      cases b
      · simp only [Dart.tail, Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq] at hdk_tail
        subst hdk_tail
        apply Subtype.ext; apply Prod.ext
        · apply Prod.ext; rfl; exact Subtype.ext (by simp [w_k, h])
        · rfl
      · simp [Dart.tail] at hdk_tail
    rw [← hdk_eq]
    exact inCyclicArc_symm_right M'.σ hd12_ne hd12_orb
  have hG_exp_iff : ∀ u w, (u ≠ u₁ ∨ w ≠ w_k) → (G_exp.adj u w ↔ (deleteEdge G u₀ w₀).adj u w) := by
    intro u w hne
    by_cases hw : w = w₀
    · subst hw
      simp only [G_exp, expandU_graph, ↓reduceDIte]
      exact (hdeg.2 u).symm
    · by_cases hu2 : u = u₂
      · rw [hu2]
        simp only [G_exp, expandU_graph, hw, ↓reduceDIte]
        constructor
        · rintro ⟨ha, harc⟩
          by_contra hnot
          have ha' : (deleteEdge G u₀ w₀).adj u₁ w ∨ (deleteEdge G u₀ w₀).adj u₂ w := by
            simpa [H, bicontractW, v₁] using ha
          have hu1w : (deleteEdge G u₀ w₀).adj u₁ w := ha'.resolve_right hnot
          have hw_ne_wk : w ≠ w_k := by intro h; subst h; exact hnot hwk_u2
          rcases hsplit_u1 w hw hu1w hw_ne_wk with ⟨ha1, harc1⟩
          exact (cyclicArc_partition M'.σ hd12_ne hd12_orb ⟨((v₁, ⟨w, hw⟩), false), ha⟩ (M'.σ_trans d₁ _ hd1_tail)).2 ⟨harc, harc1⟩
        · intro hu2w; exact hsplit_u2 w hw hu2w
      · by_cases hu1 : u = u₁
        · have hw_ne_wk : w ≠ w_k := hne.resolve_left (not_not.mpr hu1)
          rw [hu1]
          simp only [G_exp, expandU_graph, hw, hu1_ne_u2, ↓reduceDIte, ↓reduceIte]
          constructor
          · rintro ⟨ha, hnotarc⟩
            have ha' : (deleteEdge G u₀ w₀).adj u₁ w ∨ (deleteEdge G u₀ w₀).adj u₂ w := by
              simpa [H, bicontractW, v₁] using ha
            rcases ha' with h1 | h2
            · exact h1
            · exact False.elim (hnotarc (hsplit_u2 w hw h2))
          · intro hu1w
            rcases hsplit_u1 w hw hu1w hw_ne_wk with ⟨ha1, harc1⟩
            exact ⟨ha1, fun ⟨_, harc2⟩ ↦
              (cyclicArc_partition M'.σ hd12_ne hd12_orb ⟨((v₁, ⟨w, hw⟩), false), ha1⟩ (M'.σ_trans d₁ _ hd1_tail)).2 ⟨harc2, harc1⟩⟩
        · simp only [G_exp, expandU_graph, hw, hu2, hu1, ↓reduceDIte, ↓reduceIte, bicontractW]
  have hnotadj_exp_wk : ¬ G_exp.adj u₁ w_k := by
    simp only [G_exp, expandU_graph, hwk_ne_w0, hu1_ne_u2, ↓reduceDIte, ↓reduceIte, not_and, not_not]
    intro ha; exact ⟨ha, hwk_in_arc ha⟩
  -- σ-preservation at w_t when w_t.1 ≠ w_k and ¬ (deleteEdge G u₀ w₀).adj u₂ w_t.1!
  have hMexp_σ_pres : ∀ (w_t : {w : W // w ≠ w₀}),
      w_t.1 ≠ w_k →
      ¬ (deleteEdge G u₀ w₀).adj u₂ w_t.1 →
      (∀ d₁' d₂' : Dart H, M'.faceOf d₁' = M'.faceOf d₂' →
        d₁'.tail = Sum.inr w_t → d₂'.tail = Sum.inr w_t → d₁' = d₂') →
      ∀ (d : Dart H) (_hd : d.tail = Sum.inr w_t),
        ∃ (h1 : G_exp.adj d.1.1.1.1 w_t.1) (h2 : G_exp.adj (M'.σ d).1.1.1.1 w_t.1),
          M_exp.σ ⟨((d.1.1.1.1, w_t.1), true), h1⟩ = ⟨(((M'.σ d).1.1.1.1, w_t.1), true), h2⟩ := by
    intro w_t hwt_ne_wk hnotadj_u2 hsimple_wt d hd
    have hnotadj_exp_u2 : ¬ G_exp.adj u₂ w_t.1 := fun h ↦
      hnotadj_u2 ((hG_exp_iff u₂ w_t.1 (Or.inr hwt_ne_wk)).mp h)
    have hGexp_of_H : ∀ (u : {u : U // u ≠ u₂}), H.adj u w_t → G_exp.adj u.1 w_t.1 := by
      intro u hu
      have hdel_u : (deleteEdge G u₀ w₀).adj u.1 w_t.1 := by
        by_cases hu1 : u.1 = u₁
        · have hdisj : (deleteEdge G u₀ w₀).adj u₁ w_t.1 ∨ (deleteEdge G u₀ w₀).adj u₂ w_t.1 := by
            simpa [H, bicontractW, hu1] using hu
          rw [hu1]; exact hdisj.resolve_right hnotadj_u2
        · simpa [H, bicontractW, hu1] using hu
      exact (hG_exp_iff u.1 w_t.1 (Or.inr hwt_ne_wk)).mpr hdel_u
    have hd_dir : d.1.2 = true := by
      rcases d with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simp [Dart.tail] at hd ⊢
    have hd_w : d.1.1.2 = w_t := by
      rcases d with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b
      · simp [Dart.tail] at hd
      · simpa [Dart.tail] using hd
    have hσd_tail : (M'.σ d).tail = Sum.inr w_t := by rw [M'.tail_σ, hd]
    have hσd_dir : (M'.σ d).1.2 = true := by
      rcases h : M'.σ d with ⟨⟨⟨u, w⟩, b⟩, _⟩; rw [h] at hσd_tail; cases b <;> simp [Dart.tail] at hσd_tail ⊢
    have hσd_w : (M'.σ d).1.1.2 = w_t := by
      rcases h : M'.σ d with ⟨⟨⟨u, w⟩, b⟩, _⟩; rw [h] at hσd_tail; cases b
      · simp [Dart.tail] at hσd_tail
      · simpa [Dart.tail] using hσd_tail
    have h1_exp : G_exp.adj d.1.1.1.1 w_t.1 := hGexp_of_H d.1.1.1 (hd_w ▸ d.2)
    have h2_exp : G_exp.adj (M'.σ d).1.1.1.1 w_t.1 := hGexp_of_H (M'.σ d).1.1.1 (hσd_w ▸ (M'.σ d).2)
    refine ⟨h1_exp, h2_exp, ?_⟩
    have hface_rev_at : ∀ (z : Dart H) (hz : z.tail = Sum.inr w_t) (hz_exp : G_exp.adj z.1.1.1.1 w_t.1),
        M_exp.faceOf ⟨((z.1.1.1.1, w_t.1), false), hz_exp⟩ = f_emb (M'.faceOf z.rev) := by
      intro z hz hz_exp
      have hz_dir : z.1.2 = true := by rcases z with ⟨⟨⟨_, _⟩, b⟩, _⟩; cases b <;> simp [Dart.tail] at hz ⊢
      have hz_w : z.1.1.2 = w_t := by
        rcases z with ⟨⟨⟨_, _⟩, b⟩, _⟩; cases b
        · simp [Dart.tail] at hz
        · simpa [Dart.tail] using hz
      rcases hlift z.rev with ⟨dr', hdr'_w, hdr'_dir, hdr'_u, hdr'_face⟩
      have hdr'_w' : dr'.1.1.2 = w_t.1 := hdr'_w.trans (congrArg Subtype.val hz_w)
      have hdr'_dir' : dr'.1.2 = false := hdr'_dir.trans (by simp [Dart.rev, hz_dir])
      have hdr'_u_eq : dr'.1.1.1 = z.1.1.1.1 := by
        by_cases hzv : z.1.1.1 = v₁
        · by_contra hne_u1
          have hne_u2 : dr'.1.1.1 ≠ u₂ := fun h ↦ hnotadj_exp_u2 (h ▸ hdr'_w' ▸ dr'.2)
          have hne_u1' : dr'.1.1.1 ≠ u₁ := by rw [hzv] at hne_u1; exact hne_u1
          have hdel_dr : (deleteEdge G u₀ w₀).adj dr'.1.1.1 w_t.1 :=
            (hG_exp_iff _ _ (Or.inr hwt_ne_wk)).mp (hdr'_w' ▸ dr'.2)
          have hH_dr : H.adj ⟨dr'.1.1.1, hne_u2⟩ w_t := by
            simp only [H, bicontractW, hne_u1', ↓reduceIte]; exact hdel_dr
          let c_H : Dart H := ⟨((⟨dr'.1.1.1, hne_u2⟩, w_t), true), hH_dr⟩
          rcases hlift c_H.rev with ⟨cr', hcr'_w, hcr'_dir, hcr'_u, hcr'_face⟩
          have hcr_eq : cr' = dr' := by
            apply Subtype.ext; apply Prod.ext
            · apply Prod.ext
              · exact hcr'_u (fun h ↦ hne_u1' (congrArg Subtype.val h))
              · exact hcr'_w.trans hdr'_w'.symm
            · exact hcr'_dir.trans hdr'_dir'.symm
          have hfeq : M'.faceOf c_H.rev = M'.faceOf z.rev :=
            f_emb.injective (hcr'_face.symm.trans ((congrArg M_exp.faceOf hcr_eq).trans hdr'_face))
          have hσeq : M'.faceOf (M'.σ c_H) = M'.faceOf (M'.σ z) := by
            have h1 : M'.faceOf (M'.σ c_H) = M'.faceOf c_H.rev := by
              simpa [SphereBipMap.φ, Dart.rev_rev] using M'.faceOf_φ c_H.rev
            have h2 : M'.faceOf (M'.σ z) = M'.faceOf z.rev := by
              simpa [SphereBipMap.φ, Dart.rev_rev] using M'.faceOf_φ z.rev
            rw [h1, hfeq, ← h2]
          have hc_eq : M'.σ c_H = M'.σ z :=
            hsimple_wt (M'.σ c_H) (M'.σ z) hσeq (by rw [M'.tail_σ]; rfl) (by rw [M'.tail_σ, hz])
          have hcz : c_H = z := M'.σ.injective hc_eq
          exact hne_u1' ((congrArg (fun q : Dart H ↦ q.1.1.1.1) hcz).trans (congrArg Subtype.val hzv))
        · exact hdr'_u hzv
      have hEq : dr' = ⟨((z.1.1.1.1, w_t.1), false), hz_exp⟩ := by
        apply Subtype.ext; apply Prod.ext
        · exact Prod.ext hdr'_u_eq hdr'_w'
        · exact hdr'_dir'
      exact hEq ▸ hdr'_face
    let a_exp : Dart G_exp := ⟨((d.1.1.1.1, w_t.1), true), h1_exp⟩
    have hface_a_rev : M_exp.faceOf a_exp.rev = f_emb (M'.faceOf d.rev) := hface_rev_at d hd h1_exp
    have hσa_tail : (M_exp.σ a_exp).tail = Sum.inr w_t.1 := by rw [M_exp.tail_σ]; rfl
    have hσa_dir : (M_exp.σ a_exp).1.2 = true := by
      rcases h : M_exp.σ a_exp with ⟨⟨⟨u, w⟩, b⟩, _⟩; rw [h] at hσa_tail; cases b <;> simp [Dart.tail] at hσa_tail ⊢
    have hσa_w : (M_exp.σ a_exp).1.1.2 = w_t.1 := by
      rcases h : M_exp.σ a_exp with ⟨⟨⟨u, w⟩, b⟩, _⟩; rw [h] at hσa_tail; cases b
      · simp [Dart.tail] at hσa_tail
      · simpa [Dart.tail] using hσa_tail
    have hσa_u_ne_u2 : (M_exp.σ a_exp).1.1.1 ≠ u₂ := fun hu2 ↦
      hnotadj_exp_u2 (hu2 ▸ hσa_w ▸ (M_exp.σ a_exp).2)
    have hσa_H_adj : H.adj ⟨(M_exp.σ a_exp).1.1.1, hσa_u_ne_u2⟩ w_t := by
      have h1' : (deleteEdge G u₀ w₀).adj (M_exp.σ a_exp).1.1.1 w_t.1 :=
        (hG_exp_iff _ _ (Or.inr hwt_ne_wk)).mp (hσa_w ▸ (M_exp.σ a_exp).2)
      by_cases hu1 : (M_exp.σ a_exp).1.1.1 = u₁
      · simp only [H, bicontractW, hu1, ↓reduceIte]; exact Or.inl (hu1 ▸ h1')
      · simp only [H, bicontractW, hu1, ↓reduceIte]; exact h1'
    let c_H : Dart H := ⟨((⟨(M_exp.σ a_exp).1.1.1, hσa_u_ne_u2⟩, w_t), true), hσa_H_adj⟩
    have hface_c : M_exp.faceOf (M_exp.σ a_exp) = f_emb (M'.faceOf c_H) := by
      rcases hlift c_H with ⟨dc', hdc'_w, hdc'_dir, hdc'_u, hdc'_face⟩
      have hdc'_w' : dc'.1.1.2 = w_t.1 := hdc'_w
      have hdc'_dir' : dc'.1.2 = true := hdc'_dir
      have hdc'_u_eq : dc'.1.1.1 = (M_exp.σ a_exp).1.1.1 := by
        by_cases hcv : c_H.1.1.1 = v₁
        · by_contra hne_u1
          have hne_u2' : dc'.1.1.1 ≠ u₂ := fun h ↦ hnotadj_exp_u2 (h ▸ hdc'_w' ▸ dc'.2)
          have hne_u1' : dc'.1.1.1 ≠ u₁ := by
            have : (M_exp.σ a_exp).1.1.1 = u₁ := congrArg Subtype.val hcv
            rw [this] at hne_u1; exact hne_u1
          have hdel_dc : (deleteEdge G u₀ w₀).adj dc'.1.1.1 w_t.1 :=
            (hG_exp_iff _ _ (Or.inr hwt_ne_wk)).mp (hdc'_w' ▸ dc'.2)
          have hH_dc : H.adj ⟨dc'.1.1.1, hne_u2'⟩ w_t := by
            simp only [H, bicontractW, hne_u1', ↓reduceIte]; exact hdel_dc
          let q_H : Dart H := ⟨((⟨dc'.1.1.1, hne_u2'⟩, w_t), true), hH_dc⟩
          rcases hlift q_H with ⟨qc', hqc'_w, hqc'_dir, hqc'_u, hqc'_face⟩
          have hqc_eq : qc' = dc' := by
            apply Subtype.ext; apply Prod.ext
            · apply Prod.ext
              · exact hqc'_u (fun h ↦ hne_u1' (congrArg Subtype.val h))
              · exact hqc'_w.trans hdc'_w'.symm
            · exact hqc'_dir.trans hdc'_dir'.symm
          have hfeq : M'.faceOf q_H = M'.faceOf c_H :=
            f_emb.injective (hqc'_face.symm.trans ((congrArg M_exp.faceOf hqc_eq).trans hdc'_face))
          have hqc_H : q_H = c_H := hsimple_wt q_H c_H hfeq rfl rfl
          exact hne_u1' ((congrArg (fun q : Dart H ↦ q.1.1.1.1) hqc_H).trans (congrArg Subtype.val hcv))
        · exact hdc'_u hcv
      have hEq : dc' = M_exp.σ a_exp := by
        apply Subtype.ext; apply Prod.ext
        · exact Prod.ext hdc'_u_eq (hdc'_w'.trans hσa_w.symm)
        · exact hdc'_dir'.trans hσa_dir.symm
      exact hEq ▸ hdc'_face
    have hface_eq_H : M'.faceOf c_H = M'.faceOf (M'.σ d) := by
      apply f_emb.injective
      have h1' : M_exp.faceOf (M_exp.σ a_exp) = M_exp.faceOf a_exp.rev := by
        have := M_exp.faceOf_φ a_exp.rev
        simpa [SphereBipMap.φ, Dart.rev_rev] using this
      have h2' : M'.faceOf (M'.σ d) = M'.faceOf d.rev := by
        have := M'.faceOf_φ d.rev
        simpa [SphereBipMap.φ, Dart.rev_rev] using this
      rw [← hface_c, h1', hface_a_rev, h2']
    have hc_eq : c_H = M'.σ d := hsimple_wt c_H (M'.σ d) hface_eq_H rfl hσd_tail
    apply Subtype.ext; apply Prod.ext
    · apply Prod.ext
      · exact congrArg (fun x : Dart H ↦ x.1.1.1.1) hc_eq
      · exact hσa_w
    · exact hσa_dir
  by_cases hu1_wk : (deleteEdge G u₀ w₀).adj u₁ w_k
  · let M1 := M_exp.addEdge_cofacing hnotadj_exp_wk e1m dk (he1m_face.trans hdk_face.symm) he1m_head hdk_head
    have hiff1 : ∀ u w, (addEdge G_exp u₁ w_k).adj u w ↔ (deleteEdge G u₀ w₀).adj u w := by
      intro u w
      by_cases hp : u = u₁ ∧ w = w_k
      · rcases hp with ⟨rfl, rfl⟩; simp [addEdge, hu1_wk]
      · have hne : u ≠ u₁ ∨ w ≠ w_k := by tauto
        simp only [addEdge, hp, or_false]; exact hG_exp_iff u w hne
    let M_del := sphereBipMap_of_adj_iff M1 hiff1
    refine ⟨M_del, ?_, fun hnot ↦ absurd hu1_wk hnot⟩
    intro w_t hwt_ne_wk hnotadj_u2 hsimple_wt d hd
    rcases hMexp_σ_pres w_t hwt_ne_wk hnotadj_u2 hsimple_wt d hd with ⟨h1_exp, h2_exp, hσ_exp⟩
    refine ⟨(hiff1 _ _).mp (Or.inl h1_exp), (hiff1 _ _).mp (Or.inl h2_exp), ?_⟩
    have hM1_σ := addEdge_cofacing_sigma_of_tail_ne M_exp hnotadj_exp_wk e1m dk
      (he1m_face.trans hdk_face.symm) he1m_head hdk_head
      ⟨((d.1.1.1.1, w_t.1), true), h1_exp⟩ (by simp [Dart.tail]) (by simp [Dart.tail]; exact hwt_ne_wk)
    apply Subtype.ext
    change (M1.σ ⟨((d.1.1.1.1, w_t.1), true), Or.inl h1_exp⟩).1 = _
    rw [hM1_σ]
    exact congrArg Subtype.val hσ_exp
  · have hiff0 : ∀ u w, G_exp.adj u w ↔ (deleteEdge G u₀ w₀).adj u w := by
      intro u w
      by_cases hp : u = u₁ ∧ w = w_k
      · rcases hp with ⟨rfl, rfl⟩; simp [hnotadj_exp_wk, hu1_wk]
      · exact hG_exp_iff u w (by tauto)
    let M_del := sphereBipMap_of_adj_iff M_exp hiff0
    refine ⟨M_del, ?_, fun _ ↦ ?_⟩
    · intro w_t hwt_ne_wk hnotadj_u2 hsimple_wt d hd
      rcases hMexp_σ_pres w_t hwt_ne_wk hnotadj_u2 hsimple_wt d hd with ⟨h1_exp, h2_exp, hσ_exp⟩
      refine ⟨(hiff0 _ _).mp h1_exp, (hiff0 _ _).mp h2_exp, ?_⟩
      apply Subtype.ext
      change (M_exp.σ ⟨((d.1.1.1.1, w_t.1), true), h1_exp⟩).1 = _
      exact congrArg Subtype.val hσ_exp
    · refine ⟨f_emb, ?_, ?_, ?_⟩
      · intro d
        rcases hlift d with ⟨d', hd'_w, hd'_dir, hd'_u, hd'_face⟩
        exact ⟨⟨d'.1, (hiff0 _ _).mp d'.2⟩, hd'_w, hd'_dir, hd'_u, hd'_face⟩
      · exact ⟨⟨e1p.1, (hiff0 _ _).mp e1p.2⟩, he1p_head, he1p_face⟩
      · intro h2conn
        have h10 : (deleteEdge G u₀ w₀).adj u₁ w₀ := (hdeg.2 u₁).mpr (Or.inl rfl)
        have h20 : (deleteEdge G u₀ w₀).adj u₂ w₀ := (hdeg.2 u₂).mpr (Or.inr rfl)
        let d10 : Dart (deleteEdge G u₀ w₀) := ⟨((u₁, w₀), false), h10⟩
        let d20 : Dart (deleteEdge G u₀ w₀) := ⟨((u₂, w₀), false), h20⟩
        by_cases h1 : M_del.faceOf d10 = f_emb (M'.faceOf d₂)
        · exact ⟨d10, rfl, h1⟩
        · by_cases h2 : M_del.faceOf d20 = f_emb (M'.faceOf d₂)
          · exact ⟨d20, rfl, h2⟩
          · exfalso
            have h1f : M_del.faceOf d10 = f_emb (M'.faceOf d₁) :=
              (hw0_faces ⟨d10.1, (hiff0 _ _).mpr d10.2⟩ rfl).resolve_right h1
            have h2f : M_del.faceOf d20 = f_emb (M'.faceOf d₁) :=
              (hw0_faces ⟨d20.1, (hiff0 _ _).mpr d20.2⟩ rfl).resolve_right h2
            have hσ1_tail : (M_del.σ d10.rev).tail = Sum.inr w₀ := by rw [M_del.tail_σ]; rfl
            have hσ2_tail : (M_del.σ d20.rev).tail = Sum.inr w₀ := by rw [M_del.tail_σ]; rfl
            have hface_eq_rev : M_del.faceOf (M_del.σ d10.rev) = M_del.faceOf (M_del.σ d20.rev) := by
              have ha := M_del.faceOf_φ d10
              have hb := M_del.faceOf_φ d20
              change M_del.faceOf (M_del.σ d10.rev) = M_del.faceOf d10 at ha
              change M_del.faceOf (M_del.σ d20.rev) = M_del.faceOf d20 at hb
              rw [ha, hb, h1f, h2f]
            have : Nonempty (U ⊕ W) := ⟨Sum.inl u₀⟩
            have hσeq : M_del.σ d10.rev = M_del.σ d20.rev :=
              CaseB2.SphereBipMap.face_simple_tail M_del h2conn _ _ hface_eq_rev (hσ1_tail.trans hσ2_tail.symm)
            have hrev_eq : d10.rev = d20.rev := M_del.σ.injective hσeq
            exact hu1_ne_u2 (congrArg (fun q : Dart (deleteEdge G u₀ w₀) ↦ q.1.1.1) hrev_eq)


/-- Deleting both `(u₀, w₀)` and a cross-edge `(u_e, w_e)` with `u_e ∈ {u₁, u₂}` and `w_e ≠ w₀`
from a brace `G` (`|U| ≥ 5`) with `HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂` preserves `StrictHall`. -/
private lemma strictHall_nbrU_deleteEdge_u0w0_cross
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (h5 : 5 ≤ Fintype.card U)
    (hGbr : G.IsBrace)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (u_e : U) (w_e : W) (hue : u_e = u₁ ∨ u_e = u₂) (hwe : w_e ≠ w₀) :
    ∀ S : Finset U, S.Nonempty → S.card < Fintype.card U →
      S.card + 1 ≤ (nbrU (deleteEdge (deleteEdge G u₀ w₀) u_e w_e) S).card := by
  classical
  let G_del := deleteEdge (deleteEdge G u₀ w₀) u_e w_e
  have hu0_ne_u1 : u₀ ≠ u₁ := fun h ↦ by
    have := (hdegW.2 u₁).mpr (Or.inl rfl); rw [← h] at this; exact this.2 ⟨rfl, rfl⟩
  have hu0_ne_u2 : u₀ ≠ u₂ := fun h ↦ by
    have := (hdegW.2 u₂).mpr (Or.inr rfl); rw [← h] at this; exact this.2 ⟨rfl, rfl⟩
  have hue_ne_u0 : u_e ≠ u₀ := by rcases hue with rfl | rfl; exact hu0_ne_u1.symm; exact hu0_ne_u2.symm
  have hue_w0 : G_del.adj u_e w₀ := by
    refine ⟨(hdegW.2 u_e).mpr hue, fun ⟨_, hw⟩ ↦ hwe hw.symm⟩
  intro S hSne hSlt
  by_cases hS2 : S.card + 2 ≤ Fintype.card U
  · -- |S| ≤ |U| - 2: |N_G(S)| ≥ |S| + 2, and deleting (u₀, w₀) + (u_e, w_e) drops at most 1!
    have hG_nbr := hGbr.2 S hSne hS2
    have hdrop : (Finset.univ.filter (fun w : W ↦ ∃ u ∈ S, G.adj u w)).card ≤
        (Finset.univ.filter (fun w : W ↦ ∃ u ∈ S, G_del.adj u w)).card + 1 := by
      by_cases hu_e_mem : u_e ∈ S
      · -- u_e ∈ S ⇒ w₀ ∈ N_{G_del}(S) (via u_e!), so at most w_e can be lost!
        have hsub : Finset.univ.filter (fun w : W ↦ ∃ u ∈ S, G.adj u w) ⊆
            insert w_e (Finset.univ.filter (fun w : W ↦ ∃ u ∈ S, G_del.adj u w)) := by
          intro w hw
          rcases (Finset.mem_filter.mp hw).2 with ⟨u, huS, hadj⟩
          by_cases hww : w = w_e
          · rw [hww]; exact Finset.mem_insert_self _ _
          apply Finset.mem_insert_of_mem
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ w, ?_⟩
          by_cases h0 : u = u₀ ∧ w = w₀
          · exact ⟨u_e, hu_e_mem, h0.2 ▸ hue_w0⟩
          · exact ⟨u, huS, ⟨hadj, h0⟩, fun ⟨_, hweq⟩ ↦ hww hweq⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      · -- u_e ∉ S ⇒ deleting (u_e, w_e) loses nothing, so at most w₀ can be lost!
        have hsub : Finset.univ.filter (fun w : W ↦ ∃ u ∈ S, G.adj u w) ⊆
            insert w₀ (Finset.univ.filter (fun w : W ↦ ∃ u ∈ S, G_del.adj u w)) := by
          intro w hw
          rcases (Finset.mem_filter.mp hw).2 with ⟨u, huS, hadj⟩
          by_cases hww : w = w₀
          · rw [hww]; exact Finset.mem_insert_self _ _
          apply Finset.mem_insert_of_mem
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ w, u, huS, ⟨hadj, fun ⟨_, h⟩ ↦ hww h⟩,
            fun ⟨hu, _⟩ ↦ hu_e_mem (hu ▸ huS)⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    change S.card + 1 ≤ (Finset.univ.filter (fun w : W ↦ ∃ u ∈ S, G_del.adj u w)).card
    omega
  · -- |S| = |U| - 1: every w ∈ W has deg_G(w) ≥ 3, loses at most 1 edge, so deg_{G_del}(w) ≥ 2,
    -- hence every w ∈ W has a neighbor in S!
    have hScard : S.card = Fintype.card U - 1 := by omega
    have hall : Finset.univ.filter (fun w : W ↦ ∃ u ∈ S, G_del.adj u w) = Finset.univ := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      -- In G.dual, {w} has ≥ 3 neighbors in U!
      have hw3 : 3 ≤ (Finset.univ.filter (fun u : U ↦ G.adj u w)).card := by
        have hbr := (isBrace_dual hGbr).2 {w} (Finset.singleton_nonempty w) (by rw [← hGbr.1]; simp; omega)
        simpa [BipGraph.dual] using hbr
      -- At most 1 edge incident to w was deleted (since w_e ≠ w₀)!
      have hdel_le : (Finset.univ.filter (fun u : U ↦ G.adj u w)).card ≤
          (Finset.univ.filter (fun u : U ↦ G_del.adj u w)).card + 1 := by
        by_cases hww0 : w = w₀
        · subst w
          have hsub : Finset.univ.filter (fun u : U ↦ G.adj u w₀) ⊆
              insert u₀ (Finset.univ.filter (fun u : U ↦ G_del.adj u w₀)) := by
            intro u hu
            have hadj := (Finset.mem_filter.mp hu).2
            by_cases hu0 : u = u₀
            · rw [hu0]; exact Finset.mem_insert_self _ _
            apply Finset.mem_insert_of_mem; rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ u, ⟨hadj, fun ⟨h, _⟩ ↦ hu0 h⟩, fun ⟨_, h⟩ ↦ hwe h.symm⟩
          exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        · have hsub : Finset.univ.filter (fun u : U ↦ G.adj u w) ⊆
              insert u_e (Finset.univ.filter (fun u : U ↦ G_del.adj u w)) := by
            intro u hu
            have hadj := (Finset.mem_filter.mp hu).2
            by_cases hue' : u = u_e
            · rw [hue']; exact Finset.mem_insert_self _ _
            apply Finset.mem_insert_of_mem; rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ u, ⟨hadj, fun ⟨_, h⟩ ↦ hww0 h⟩, fun ⟨h, _⟩ ↦ hue' h⟩
          exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hw2 : 2 ≤ (Finset.univ.filter (fun u : U ↦ G_del.adj u w)).card := by omega
      -- Since |U  S| = 1, N_{G_del}(w) cannot be disjoint from S!
      by_contra hnone
      push Not at hnone
      have hsub : Finset.univ.filter (fun u : U ↦ G_del.adj u w) ⊆ Finset.univ \ S := by
        intro u hu
        rw [Finset.mem_sdiff]
        exact ⟨Finset.mem_univ u, fun huS ↦ hnone u huS (Finset.mem_filter.mp hu).2⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ] at hle
      omega
    change S.card + 1 ≤ (Finset.univ.filter (fun w : W ↦ ∃ u ∈ S, G_del.adj u w)).card
    rw [hall, Finset.card_univ, ← hGbr.1]; omega

lemma strictHall_deleteEdge_u0w0_cross
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {w₁ w₂ : {w : W // w ≠ w₀}}
    (h5 : 5 ≤ Fintype.card U)
    (hGbr : G.IsBrace)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (deleteEdge G u₀ w₀) u₀ w₁.1 w₂.1)
    (u_e : U) (w_e : W) (hue : u_e = u₁ ∨ u_e = u₂) (hwe : w_e = w₁.1 ∨ w_e = w₂.1) :
    StrictHall (deleteEdge (deleteEdge G u₀ w₀) u_e w_e) := by
  have hwe_ne : w_e ≠ w₀ := by rcases hwe with rfl | rfl; exact w₁.2; exact w₂.2
  have hu0_ne_u1 : u₀ ≠ u₁ := fun h ↦ by
    have := (hdegW.2 u₁).mpr (Or.inl rfl); rw [← h] at this; exact this.2 ⟨rfl, rfl⟩
  have hu0_ne_u2 : u₀ ≠ u₂ := fun h ↦ by
    have := (hdegW.2 u₂).mpr (Or.inr rfl); rw [← h] at this; exact this.2 ⟨rfl, rfl⟩
  have hue_ne : u_e ≠ u₀ := by rcases hue with rfl | rfl; exact hu0_ne_u1.symm; exact hu0_ne_u2.symm
  refine ⟨hGbr.1, strictHall_nbrU_deleteEdge_u0w0_cross h5 hGbr hdegW u_e w_e hue hwe_ne, ?_⟩
  have hdual_degW : HasDegTwoW (deleteEdge G.dual w₀ u₀) u₀ w₁.1 w₂.1 :=
    ⟨hdegU.1, fun w ↦ by simpa [BipGraph.dual, deleteEdge, and_comm] using hdegU.2 w⟩
  have hdual_nbrU := strictHall_nbrU_deleteEdge_u0w0_cross (by rw [← hGbr.1]; exact h5)
    (isBrace_dual hGbr) hdual_degW w_e u_e hwe hue_ne
  intro T hTne hTlt
  have h := hdual_nbrU T hTne hTlt
  have heq : nbrW (deleteEdge (deleteEdge G u₀ w₀) u_e w_e) T =
      nbrU (deleteEdge (deleteEdge G.dual w₀ u₀) w_e u_e) T := by
    ext x
    dsimp only [nbrU, nbrW]
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, BipGraph.dual, deleteEdge]
    constructor
    · rintro ⟨w, hwT, ⟨h1, h2⟩, h3⟩; exact ⟨w, hwT, ⟨h1, fun ⟨a, b⟩ ↦ h2 ⟨b, a⟩⟩, fun ⟨a, b⟩ ↦ h3 ⟨b, a⟩⟩
    · rintro ⟨w, hwT, ⟨h1, h2⟩, h3⟩; exact ⟨w, hwT, ⟨h1, fun ⟨a, b⟩ ↦ h2 ⟨b, a⟩⟩, fun ⟨a, b⟩ ↦ h3 ⟨b, a⟩⟩
  rw [heq]; exact h

/-- **Double planar expansion when `H.adj x y` (Figure 38d) — core `deleteEdge G u₀ w₀` version:**
Given `G` with `G.adj u₁ w₁.1` and NO other cross-edges between `{u₁, u₂}` and `{w₁, w₂}`,
a planar map `M : SphereBipMap H`, and contiguous splits at `y` (`w₂` in `[d₁y, d₂y)`, `w₁`
including `x` in `[d₂y, d₁y)`) and `x` (`u₂` in `[d₁x, d₂x)`, `u₁` including `y` in `[d₂x, d₁x)`),
constructs `M_del : SphereBipMap (deleteEdge G u₀ w₀)`.
Moreover, if `M.faceOf d₁y = M.faceOf d₂x`, `d₂x = (x → y)`, neither `σ⁻¹ d₂y` nor `σ⁻¹ d₂x`
is a shared edge, and `deleteEdge G u₀ w₀` is 2-connected, then `u₀` and `w₀` are cofacial in `M_del`,
yielding `Nonempty (SphereBipMap G)` directly (without requiring `G.IsBrace`). -/
theorem expandBoth_adj_planar_core
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (h6 : 6 ≤ Fintype.card U)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (M : SphereBipMap (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hu1w1 : G.adj u₁ w₁.1)
    (hnot_u1w2 : ¬ G.adj u₁ w₂.1) (hnot_u2w1 : ¬ G.adj u₂ w₁.1) (hnot_u2w2 : ¬ G.adj u₂ w₂.1)
    (d₁y d₂y : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hd1y_tail : d₁y.tail = Sum.inr ⟨w₁, hdegU.1⟩)
    (hd2y_tail : d₂y.tail = Sum.inr ⟨w₁, hdegU.1⟩)
    (hd12y_ne : d₁y ≠ d₂y)
    (hwk_w2 : G.adj (M.σ.symm d₂y).1.1.1.1.1 w₂.1)
    (hsplit_w2 : ∀ u (hu2 : u ≠ u₂) (hu0 : u ≠ u₀), G.adj u w₂.1 →
      ∃ (ha : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj ⟨⟨u, hu2⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩ ⟨w₁, hdegU.1⟩),
        inCyclicArc M.σ d₁y d₂y ⟨((⟨⟨u, hu2⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩, ⟨w₁, hdegU.1⟩), true), ha⟩)
    (hsplit_w1 : ∀ u (hu2 : u ≠ u₂) (hu0 : u ≠ u₀), G.adj u w₁.1 →
      u ≠ (M.σ.symm d₂y).1.1.1.1.1 →
      ∃ (ha : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj ⟨⟨u, hu2⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩ ⟨w₁, hdegU.1⟩),
        inCyclicArc M.σ d₂y d₁y ⟨((⟨⟨u, hu2⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩, ⟨w₁, hdegU.1⟩), true), ha⟩)
    (d₁x d₂x : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hd1x_tail : d₁x.tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩)
    (hd2x_tail : d₂x.tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩)
    (hd12x_ne : d₁x ≠ d₂x)
    (hwk_u2 : G.adj u₂ (M.σ.symm d₂x).1.1.2.1.1)
    (hsplit_u2 : ∀ w (hw0 : w ≠ w₀) (hw2 : (⟨w, hw0⟩ : {w : W // w ≠ w₀}) ≠ w₂), G.adj u₂ w →
      ∃ (ha : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj
          ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨⟨w, hw0⟩, hw2⟩),
        inCyclicArc M.σ d₁x d₂x ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨⟨w, hw0⟩, hw2⟩), false), ha⟩)
    (hsplit_u1 : ∀ w (hw0 : w ≠ w₀) (hw2 : (⟨w, hw0⟩ : {w : W // w ≠ w₀}) ≠ w₂), G.adj u₁ w →
      w ≠ (M.σ.symm d₂x).1.1.2.1.1 →
      ∃ (ha : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj
          ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨⟨w, hw0⟩, hw2⟩),
        inCyclicArc M.σ d₂x d₁x ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨⟨w, hw0⟩, hw2⟩), false), ha⟩) :
    ∃ (M_del : SphereBipMap (deleteEdge G u₀ w₀)),
      (M.faceOf d₁y = M.faceOf d₂x →
        d₂x.1.1.2 = ⟨w₁, hdegU.1⟩ →
        ¬ G.adj (M.σ.symm d₂y).1.1.1.1.1 w₁.1 →
        ¬ G.adj u₁ (M.σ.symm d₂x).1.1.2.1.1 →
        IsBip2Connected (deleteEdge G u₀ w₀) →
        Nonempty (SphereBipMap G)) := by
  classical
  let G_del := deleteEdge G u₀ w₀
  let G₁ := bicontractW G_del w₀ u₁ u₂
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  have hu0_ne_u1 : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
  have hcardH : 4 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := by
    have h1 : Fintype.card {u : U // u ≠ u₂} = Fintype.card U - 1 := Fintype.card_subtype_compl _
    have h2 : Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} = Fintype.card {u : U // u ≠ u₂} - 1 :=
      Fintype.card_subtype_compl _
    omega
  -- Dummy vertex w_a ≠ w₁, w₂ in {w : W // w ≠ w₀} to form G₁_aug = addEdge G₁.dual w_a ⟨u₀, hu₀⟩
  have hcardW1 : 3 ≤ Fintype.card {w : W // w ≠ w₀} := by
    have h1 : Fintype.card {w : W // w ≠ w₀} = Fintype.card W - 1 := Fintype.card_subtype_compl _
    have hW : Fintype.card W ≥ 5 := by
      have := hHbr.1
      have ha : Fintype.card {u : U // u ≠ u₂} = Fintype.card U - 1 := Fintype.card_subtype_compl _
      have hb : Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} = Fintype.card {u : U // u ≠ u₂} - 1 :=
        Fintype.card_subtype_compl _
      have hc : Fintype.card {w : W // w ≠ w₀} = Fintype.card W - 1 := Fintype.card_subtype_compl _
      have hd : Fintype.card {w : {w : W // w ≠ w₀} // w ≠ w₂} = Fintype.card {w : W // w ≠ w₀} - 1 :=
        Fintype.card_subtype_compl _
      omega
    omega
  obtain ⟨w_a, hwa_ne1, hwa_ne2⟩ : ∃ w_a : {w : W // w ≠ w₀}, w_a ≠ w₁ ∧ w_a ≠ w₂ := by
    have hne : ({w₁, w₂} : Finset {w : W // w ≠ w₀}).card < (Finset.univ : Finset {w : W // w ≠ w₀}).card := by
      rw [Finset.card_univ]; exact (Finset.card_le_two).trans_lt (by omega)
    obtain ⟨w_a, _, hwa⟩ := Finset.exists_mem_notMem_of_card_lt_card hne
    exact ⟨w_a, fun h ↦ hwa (by simp [h]), fun h ↦ hwa (by simp [h])⟩
  let G₁_aug : BipGraph {w : W // w ≠ w₀} {u : U // u ≠ u₂} := addEdge G₁.dual w_a ⟨u₀, hu₀⟩
  have hwa_not_adj : ¬ G₁.dual.adj w_a ⟨u₀, hu₀⟩ := by
    intro h
    rcases (hdegU.2 w_a).mp h with rfl | rfl
    · exact hwa_ne1 rfl
    · exact hwa_ne2 rfl
  have hdel_G1_iff : ∀ w u, (deleteEdge G₁_aug w_a ⟨u₀, hu₀⟩).adj w u ↔ G₁.dual.adj w u := by
    intro w u
    simp only [deleteEdge, G₁_aug, addEdge]
    constructor
    · rintro ⟨h | ⟨rfl, rfl⟩, hne⟩
      · exact h
      · exact False.elim (hne ⟨rfl, rfl⟩)
    · intro h
      refine ⟨Or.inl h, fun ⟨hw, hu⟩ ↦ hwa_not_adj (hw ▸ hu ▸ h)⟩
  have hdegW_G1 : HasDegTwoW (deleteEdge G₁_aug w_a ⟨u₀, hu₀⟩) ⟨u₀, hu₀⟩ w₁ w₂ := by
    refine ⟨hdegU.1, fun w ↦ (hdel_G1_iff w ⟨u₀, hu₀⟩).trans (hdegU.2 w)⟩
  have hHdual_iff : ∀ w u, H.dual.adj w u ↔ (bicontractW (deleteEdge G₁_aug w_a ⟨u₀, hu₀⟩) ⟨u₀, hu₀⟩ w₁ w₂).adj w u := by
    intro w u
    change (bicontractW G₁.dual ⟨u₀, hu₀⟩ w₁ w₂).adj w u ↔ _
    by_cases hw : w.1 = w₁
    · simp only [bicontractW, hw, ↓reduceIte, hdel_G1_iff]
    · simp only [bicontractW, hw, ↓reduceIte, hdel_G1_iff]
  let M_Hd : SphereBipMap (bicontractW (deleteEdge G₁_aug w_a ⟨u₀, hu₀⟩) ⟨u₀, hu₀⟩ w₁ w₂) :=
    sphereBipMap_of_adj_iff M.dual hHdual_iff
  let toHd : Dart H → Dart (bicontractW (deleteEdge G₁_aug w_a ⟨u₀, hu₀⟩) ⟨u₀, hu₀⟩ w₁ w₂) :=
    fun d ↦ ⟨((d.1.1.2, d.1.1.1), !d.1.2), (hHdual_iff d.1.1.2 d.1.1.1).mp d.2⟩
  have htoHd_inj : Function.Injective toHd := by
    intro a b hab
    have h1 : a.1.1.2 = b.1.1.2 := congrArg (fun z : Dart _ ↦ z.1.1.1) hab
    have h2 : a.1.1.1 = b.1.1.1 := congrArg (fun z : Dart _ ↦ z.1.1.2) hab
    have h3 : (!a.1.2) = (!b.1.2) := congrArg (fun z : Dart _ ↦ z.1.2) hab
    apply Subtype.ext; apply Prod.ext; exact Prod.ext h2 h1
    cases ha : a.1.2 <;> cases hb : b.1.2 <;> simp [ha, hb] at h3 ⊢
  have htoHd_σ : ∀ d : Dart H, toHd (M.σ d) = M_Hd.σ (toHd d) := fun d ↦ by
    apply Subtype.ext; simp [toHd, M_Hd, sphereBipMap_of_adj_iff, SphereBipMap.ofIso, SphereBipMap.dual]
  have htoHd_symm : ∀ d, toHd (M.σ.symm d) = M_Hd.σ.symm (toHd d) := fun d ↦ by
    apply M_Hd.σ.injective; rw [← htoHd_σ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hd1y_tail' : (toHd d₁y).tail = Sum.inl y := by
    rcases d₁y with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simp [Dart.tail, toHd] at hd1y_tail ⊢; exact hd1y_tail
  have hd2y_tail' : (toHd d₂y).tail = Sum.inl y := by
    rcases d₂y with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simp [Dart.tail, toHd] at hd2y_tail ⊢; exact hd2y_tail
  have hwk_w2' : (deleteEdge G₁_aug w_a ⟨u₀, hu₀⟩).adj w₂ (M_Hd.σ.symm (toHd d₂y)).1.1.2.1 := by
    rw [hdel_G1_iff, ← htoHd_symm]
    change G₁.adj (M.σ.symm d₂y).1.1.1.1 w₂
    by_cases hu1 : (M.σ.symm d₂y).1.1.1.1.1 = u₁
    · simp only [G₁, bicontractW, hu1, ↓reduceIte, G_del, deleteEdge]
      exact Or.inl ⟨hu1 ▸ hwk_w2, fun ⟨_, hw⟩ ↦ w₂.2 hw⟩
    · simp only [G₁, bicontractW, hu1, ↓reduceIte, G_del, deleteEdge]
      exact ⟨hwk_w2, fun ⟨_, hw⟩ ↦ w₂.2 hw⟩
  have hsplit_w2' : ∀ (u : {u : U // u ≠ u₂}) (hu : u ≠ ⟨u₀, hu₀⟩),
      (deleteEdge G₁_aug w_a ⟨u₀, hu₀⟩).adj w₂ u →
      ∃ (ha : (bicontractW (deleteEdge G₁_aug w_a ⟨u₀, hu₀⟩) ⟨u₀, hu₀⟩ w₁ w₂).adj y ⟨u, hu⟩),
        inCyclicArc M_Hd.σ (toHd d₁y) (toHd d₂y) ⟨((y, ⟨u, hu⟩), false), ha⟩ := by
    intro u hu hadj_w2
    rw [hdel_G1_iff] at hadj_w2
    have hu_ne_u0 : u.1 ≠ u₀ := fun h ↦ hu (Subtype.ext h)
    have hGu : G.adj u.1 w₂.1 := by
      change G₁.adj u w₂ at hadj_w2
      by_cases hu1 : u.1 = u₁
      · simp only [G₁, bicontractW, hu1, ↓reduceIte, G_del, deleteEdge] at hadj_w2
        exact hadj_w2.elim (fun h ↦ False.elim (hnot_u1w2 h.1)) (fun h ↦ False.elim (hnot_u2w2 h.1))
      · simp only [G₁, bicontractW, hu1, ↓reduceIte, G_del, deleteEdge] at hadj_w2
        exact hadj_w2.1
    rcases hsplit_w2 u.1 u.2 hu_ne_u0 hGu with ⟨haH, harc⟩
    refine ⟨(hHdual_iff _ _).mp haH, ?_⟩
    exact inCyclicArc_map toHd htoHd_inj htoHd_σ harc
  have hsplit_w1' : ∀ (u : {u : U // u ≠ u₂}) (hu : u ≠ ⟨u₀, hu₀⟩),
      (deleteEdge G₁_aug w_a ⟨u₀, hu₀⟩).adj w₁ u → u ≠ (M_Hd.σ.symm (toHd d₂y)).1.1.2.1 →
      ∃ (ha : (bicontractW (deleteEdge G₁_aug w_a ⟨u₀, hu₀⟩) ⟨u₀, hu₀⟩ w₁ w₂).adj y ⟨u, hu⟩),
        inCyclicArc M_Hd.σ (toHd d₂y) (toHd d₁y) ⟨((y, ⟨u, hu⟩), false), ha⟩ := by
    intro u hu hadj_w1 hu_ne
    rw [hdel_G1_iff] at hadj_w1
    have hu_ne_u0 : u.1 ≠ u₀ := fun h ↦ hu (Subtype.ext h)
    have hGu : G.adj u.1 w₁.1 := by
      change G₁.adj u w₁ at hadj_w1
      by_cases hu1 : u.1 = u₁
      · rw [hu1]; exact hu1w1
      · simp only [G₁, bicontractW, hu1, ↓reduceIte, G_del, deleteEdge] at hadj_w1
        exact hadj_w1.1
    have hu_ne' : u.1 ≠ (M.σ.symm d₂y).1.1.1.1.1 := by
      intro h; apply hu_ne; rw [← htoHd_symm]; exact Subtype.ext h
    rcases hsplit_w1 u.1 u.2 hu_ne_u0 hGu hu_ne' with ⟨haH, harc⟩
    refine ⟨(hHdual_iff _ _).mp haH, ?_⟩
    exact inCyclicArc_map toHd htoHd_inj htoHd_σ harc
  rcases exists_sphereBipMap_expandU_del_adj hdegW_G1 M_Hd (toHd d₁y) (toHd d₂y) hd1y_tail' hd2y_tail'
      (fun h ↦ hd12y_ne (htoHd_inj h)) hwk_w2' hsplit_w2' hsplit_w1' with
    ⟨M_G1_del, hσ_pres_G1, hf_emb_G1⟩
  let M₁ : SphereBipMap G₁ := (sphereBipMap_of_adj_iff M_G1_del hdel_G1_iff).dual
  -- Check the two conditions for σ-preservation at x in M_G1_del!
  have hx_ne_wk1 : x.1 ≠ (M_Hd.σ.symm (toHd d₂y)).1.1.2.1 := by
    intro h
    have h1 : u₁ = (M.σ.symm d₂y).1.1.1.1.1 := by
      have := congrArg Subtype.val h; rw [← htoHd_symm] at this; exact this
    exact hnot_u1w2 (h1 ▸ hwk_w2)
  have hx_not_adj_w2 : ¬ (deleteEdge G₁_aug w_a ⟨u₀, hu₀⟩).adj w₂ x.1 := by
    rw [hdel_G1_iff]
    change ¬ G₁.adj ⟨u₁, hdegW.1⟩ w₂
    simp only [G₁, bicontractW, ↓reduceIte, G_del, deleteEdge]
    rintro (h | h)
    · exact hnot_u1w2 h.1
    · exact hnot_u2w2 h.1
  have hsimple_x : ∀ d₁' d₂' : Dart (bicontractW (deleteEdge G₁_aug w_a ⟨u₀, hu₀⟩) ⟨u₀, hu₀⟩ w₁ w₂),
      M_Hd.faceOf d₁' = M_Hd.faceOf d₂' → d₁'.tail = Sum.inr x → d₂'.tail = Sum.inr x → d₁' = d₂' := by
    have hHbr' : (bicontractW (deleteEdge G₁_aug w_a ⟨u₀, hu₀⟩) ⟨u₀, hu₀⟩ w₁ w₂).IsBrace := by
      have hiso : H.dual.Iso (bicontractW (deleteEdge G₁_aug w_a ⟨u₀, hu₀⟩) ⟨u₀, hu₀⟩ w₁ w₂) :=
        ⟨Equiv.refl _, Equiv.refl _, fun w u ↦ (hHdual_iff w u).symm⟩
      exact isBrace_of_iso hiso (isBrace_dual hHbr)
    have hcardW_H : 4 ≤ Fintype.card {w : {w : W // w ≠ w₀} // w ≠ w₂} := by
      rw [hHbr'.1]; exact hcardH
    have hH2 : IsBip2Connected (bicontractW (deleteEdge G₁_aug w_a ⟨u₀, hu₀⟩) ⟨u₀, hu₀⟩ w₁ w₂) :=
      isBip2Connected_of_strictHall (strictHall_of_isBrace hHbr' (by omega)) (by omega)
    have : Nonempty ({ w : { w : W // w ≠ w₀ } // w ≠ w₂ } ⊕ { u : { u : U // u ≠ u₂ } // u ≠ ⟨u₀, hu₀⟩ }) := ⟨Sum.inl y⟩
    intro d₁' d₂' hf ht1 ht2
    exact CaseB2.SphereBipMap.face_simple_tail M_Hd hH2 d₁' d₂' hf (ht1.trans ht2.symm)
  let atX (d : Dart H) : Prop := d.tail = Sum.inl x
  have hatX_σ : ∀ d, atX d → atX (M.σ d) := fun d hd ↦ by dsimp only [atX]; rw [M.tail_σ]; exact hd
  have hatX_adj : ∀ d, atX d → G₁.adj ⟨u₁, hdegW.1⟩ d.1.1.2.1 := fun d hd ↦ by
    have hto_tail : (toHd d).tail = Sum.inr x := by
      rcases d with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b
      · simpa [atX, Dart.tail, toHd] using hd
      · simp [atX, Dart.tail] at hd
    rcases hσ_pres_G1 x hx_ne_wk1 hx_not_adj_w2 hsimple_x (toHd d) hto_tail with ⟨h1, _, _⟩
    exact (hdel_G1_iff _ _).mp h1
  let liftX : ∀ d : Dart H, atX d → Dart G₁ :=
    fun d hd ↦ ⟨((⟨u₁, hdegW.1⟩, d.1.1.2.1), false), hatX_adj d hd⟩
  have hliftX_inj : ∀ d₁ h₁ d₂ h₂, liftX d₁ h₁ = liftX d₂ h₂ → d₁ = d₂ := by
    intro d₁ h₁ d₂ h₂ heq
    have hw : d₁.1.1.2.1 = d₂.1.1.2.1 := congrArg (fun z : Dart G₁ ↦ z.1.1.2) heq
    have hd1_u : d₁.1.1.1 = x := by
      rcases d₁ with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b
      · simpa [atX, Dart.tail] using h₁
      · simp [atX, Dart.tail] at h₁
    have hd2_u : d₂.1.1.1 = x := by
      rcases d₂ with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b
      · simpa [atX, Dart.tail] using h₂
      · simp [atX, Dart.tail] at h₂
    have hd1_b : d₁.1.2 = false := by rcases d₁ with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simp [atX, Dart.tail] at h₁ ⊢
    have hd2_b : d₂.1.2 = false := by rcases d₂ with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simp [atX, Dart.tail] at h₂ ⊢
    apply Subtype.ext; apply Prod.ext
    · apply Prod.ext; exact hd1_u.trans hd2_u.symm; exact Subtype.ext hw
    · exact hd1_b.trans hd2_b.symm
  have hliftX_σ : ∀ d (hd : atX d), liftX (M.σ d) (hatX_σ d hd) = M₁.σ (liftX d hd) := by
    intro d hd
    have hto_tail : (toHd d).tail = Sum.inr x := by
      rcases d with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b
      · simpa [atX, Dart.tail, toHd] using hd
      · simp [atX, Dart.tail] at hd
    rcases hσ_pres_G1 x hx_ne_wk1 hx_not_adj_w2 hsimple_x (toHd d) hto_tail with ⟨h1, h2, hσeq⟩
    apply Subtype.ext
    change (((⟨u₁, hdegW.1⟩, (M.σ d).1.1.2.1), false)) = (M₁.σ (liftX d hd)).1
    have hM1_eq : (M₁.σ (liftX d hd)).1 = (((M_G1_del.σ ⟨((d.1.1.2.1, ⟨u₁, hdegW.1⟩), true), h1⟩).1.1.2,
        (M_G1_del.σ ⟨((d.1.1.2.1, ⟨u₁, hdegW.1⟩), true), h1⟩).1.1.1),
        !(M_G1_del.σ ⟨((d.1.1.2.1, ⟨u₁, hdegW.1⟩), true), h1⟩).1.2) := rfl
    rw [hM1_eq, hσeq]
    have h1' : (M_Hd.σ (toHd d)).1.1.1.1 = (M.σ d).1.1.2.1 := by rw [← htoHd_σ]
    simp [h1', x]
  have hliftX_symm : ∀ d (hd : atX d),
      liftX (M.σ.symm d) (by dsimp only [atX]; rw [← M.tail_σ (M.σ.symm d), Equiv.apply_symm_apply]; exact hd) =
        M₁.σ.symm (liftX d hd) := by
    intro d hd
    have hsymm_at : atX (M.σ.symm d) := by
      dsimp only [atX]; rw [← M.tail_σ (M.σ.symm d), Equiv.apply_symm_apply]; exact hd
    apply M₁.σ.injective
    change M₁.σ (liftX (M.σ.symm d) hsymm_at) = M₁.σ (M₁.σ.symm (liftX d hd))
    rw [Equiv.apply_symm_apply, ← hliftX_σ (M.σ.symm d) hsymm_at]
    have hEq : M.σ (M.σ.symm d) = d := Equiv.apply_symm_apply M.σ d
    apply Subtype.ext; apply Prod.ext
    · apply Prod.ext; rfl; exact congrArg (fun z : Dart H ↦ z.1.1.2.1) hEq
    · rfl
  have hwk_u2' : G_del.adj u₂ (M₁.σ.symm (liftX d₂x hd2x_tail)).1.1.2.1 := by
    rw [← hliftX_symm d₂x hd2x_tail]
    exact ⟨hwk_u2, fun ⟨he, _⟩ ↦ hu₀ he.symm⟩
  have hsplit_u2' : ∀ w (hw : w ≠ w₀), G_del.adj u₂ w →
      ∃ (ha : G₁.adj ⟨u₁, hdegW.1⟩ ⟨w, hw⟩),
        inCyclicArc M₁.σ (liftX d₁x hd1x_tail) (liftX d₂x hd2x_tail) ⟨((⟨u₁, hdegW.1⟩, ⟨w, hw⟩), false), ha⟩ := by
    intro w hw hGw
    have hw2 : (⟨w, hw⟩ : {w : W // w ≠ w₀}) ≠ w₂ := fun h ↦ hnot_u2w2 (by rw [← congrArg Subtype.val h]; exact hGw.1)
    rcases hsplit_u2 w hw hw2 hGw.1 with ⟨haH, harc⟩
    have hat : atX ⟨((x, ⟨⟨w, hw⟩, hw2⟩), false), haH⟩ := rfl
    refine ⟨hatX_adj _ hat, ?_⟩
    exact inCyclicArc_orbit_map liftX hatX_σ hliftX_inj hliftX_σ hd1x_tail hd2x_tail hat harc
  have hsplit_u1' : ∀ w (hw : w ≠ w₀), G_del.adj u₁ w →
      w ≠ (M₁.σ.symm (liftX d₂x hd2x_tail)).1.1.2.1 →
      ∃ (ha : G₁.adj ⟨u₁, hdegW.1⟩ ⟨w, hw⟩),
        inCyclicArc M₁.σ (liftX d₂x hd2x_tail) (liftX d₁x hd1x_tail) ⟨((⟨u₁, hdegW.1⟩, ⟨w, hw⟩), false), ha⟩ := by
    intro w hw hGw hw_ne
    have hw2 : (⟨w, hw⟩ : {w : W // w ≠ w₀}) ≠ w₂ := fun h ↦ hnot_u1w2 (by rw [← congrArg Subtype.val h]; exact hGw.1)
    have hw_ne' : w ≠ (M.σ.symm d₂x).1.1.2.1.1 := by
      intro h; apply hw_ne; rw [← hliftX_symm d₂x hd2x_tail]; exact h
    rcases hsplit_u1 w hw hw2 hGw.1 hw_ne' with ⟨haH, harc⟩
    have hat : atX ⟨((x, ⟨⟨w, hw⟩, hw2⟩), false), haH⟩ := rfl
    refine ⟨hatX_adj _ hat, ?_⟩
    exact inCyclicArc_orbit_map liftX hatX_σ hliftX_inj hliftX_σ hd2x_tail hd1x_tail hat harc
  rcases exists_sphereBipMap_expandU_del_adj hdegW M₁ (liftX d₁x hd1x_tail) (liftX d₂x hd2x_tail)
      rfl rfl (fun h ↦ hd12x_ne (hliftX_inj d₁x hd1x_tail d₂x hd2x_tail h)) hwk_u2' hsplit_u2' hsplit_u1' with
    ⟨M_del, _, hf_emb_del⟩
  refine ⟨M_del, ?_⟩
  intro hface_d1y_d2x hd2x_y hnot_sh_y hnot_sh_x h2conn_del
  -- Neither boundary edge is shared, so both expansions preserve faces via f_emb₁ and f_emb₂!
  have hnot_w1_wk1 : ¬ (deleteEdge G₁_aug w_a ⟨u₀, hu₀⟩).adj w₁ (M_Hd.σ.symm (toHd d₂y)).1.1.2.1 := by
    rw [hdel_G1_iff, ← htoHd_symm]
    change ¬ G₁.adj (M.σ.symm d₂y).1.1.1.1 w₁
    have hne_u1 : (M.σ.symm d₂y).1.1.1.1.1 ≠ u₁ := fun h ↦ hnot_u1w2 (h ▸ hwk_w2)
    simp only [G₁, bicontractW, hne_u1, ↓reduceIte, G_del, deleteEdge]
    intro h; exact hnot_sh_y h.1
  have hnot_u1_wk2 : ¬ G_del.adj u₁ (M₁.σ.symm (liftX d₂x hd2x_tail)).1.1.2.1 := by
    rw [← hliftX_symm d₂x hd2x_tail]
    intro h; exact hnot_sh_x h.1
  rcases hf_emb_G1 hnot_w1_wk1 with ⟨f_emb₁, hlift₁, ⟨e1p₁, he1p1_head, he1p1_face⟩, _⟩
  rcases hf_emb_del hnot_u1_wk2 with ⟨f_emb₂, hlift₂, _, he2m₂_fn⟩
  rcases he2m₂_fn h2conn_del with ⟨e2m₂, he2m2_head, he2m2_face⟩
  -- e1p₁ in M_G1_del corresponds to a dart e_u0 in M₁ with head = Sum.inl ⟨u₀, hu₀⟩!
  let e_u0 : Dart G₁ := ⟨((e1p₁.1.1.2, e1p₁.1.1.1), !e1p₁.1.2), (hdel_G1_iff _ _).mp e1p₁.2⟩
  have heu0_u : e_u0.1.1.1 = ⟨u₀, hu₀⟩ := by
    rcases e1p₁ with ⟨⟨⟨w, u⟩, b⟩, _⟩; cases b <;> simp [Dart.head] at he1p1_head
    exact he1p1_head
  have heu0_dir : e_u0.1.2 = true := by
    rcases e1p₁ with ⟨⟨⟨w, u⟩, b⟩, _⟩; cases b <;> simp [Dart.head] at he1p1_head
    rfl
  -- Lift e_u0 to M_del via hlift₂! Since e_u0.1.1.1 = ⟨u₀, hu₀⟩ ≠ ⟨u₁, hdegW.1⟩, it preserves u₀ and dir!
  rcases hlift₂ e_u0 with ⟨e_u0', heu0'_w, heu0'_dir, heu0'_u, heu0'_face⟩
  have heu0_ne_v1 : e_u0.1.1.1 ≠ ⟨u₁, hdegW.1⟩ := by
    rw [heu0_u]; intro h; exact hu0_ne_u1 (congrArg Subtype.val h)
  have heu0'_head : e_u0'.head = Sum.inl u₀ := by
    have hu_eq : e_u0'.1.1.1 = u₀ := (heu0'_u heu0_ne_v1).trans (congrArg Subtype.val heu0_u)
    have hb_eq : e_u0'.1.2 = true := heu0'_dir.trans heu0_dir
    rcases e_u0' with ⟨⟨⟨u, w⟩, b⟩, _⟩; dsimp at hu_eq hb_eq; subst hu_eq; subst hb_eq; rfl
  -- Show M₁.faceOf e_u0 = M₁.faceOf (liftX d₂x hd2x_tail)!
  -- First: M_G1_del.faceOf (to_G1_del (liftX d₂x)) = f_emb₁ (M_Hd.faceOf (toHd d₂x))!
  have hface_d2x_lift : M₁.faceOf (liftX d₂x hd2x_tail) = f_emb₁ (M_Hd.faceOf (toHd d₂x)) := by
    rcases hlift₁ (toHd d₂x) with ⟨d', hd'_u, hd'_dir, _, hd'_face⟩
    have hd2x_dir : d₂x.1.2 = false := by
      rcases d₂x with ⟨⟨⟨_, _⟩, b⟩, _⟩; cases b <;> simp [Dart.tail] at hd2x_tail ⊢
    have hd2x_u : d₂x.1.1.1 = x := by
      rcases d₂x with ⟨⟨⟨_, _⟩, b⟩, _⟩; cases b
      · simpa [Dart.tail] using hd2x_tail
      · simp [Dart.tail] at hd2x_tail
    have hd'_u' : d'.1.1.2 = ⟨u₁, hdegW.1⟩ := hd'_u.trans (by simp [toHd, hd2x_u, x])
    have hd'_dir' : d'.1.2 = true := hd'_dir.trans (by simp [toHd, hd2x_dir])
    -- d'.1.1.1 must be w₁ (since d'.1.1.2 = ⟨u₁, _⟩ and (deleteEdge G₁_aug ...) has w₂ NOT adj to u₁,
    -- wait: could d'.1.1.1 be some w ≠ w₁, w₂? No, we use hsimple_x or check d'.1.1.1 = w₁ directly!).
    have hd'_w' : d'.1.1.1 = w₁ := by
      -- Since M_G1_del.faceOf d' = f_emb₁ (M_Hd.faceOf (toHd d₂x)) and d'.tail = Sum.inr ⟨u₁, hdegW.1⟩:
      by_contra hne_w1
      have hd'_adj_u1 : (deleteEdge G₁_aug w_a ⟨u₀, hu₀⟩).adj d'.1.1.1 ⟨u₁, hdegW.1⟩ := hd'_u' ▸ d'.2
      have hne_w2 : d'.1.1.1 ≠ w₂ := fun h ↦ hx_not_adj_w2 (h ▸ hd'_adj_u1)
      have hH_adj' : (bicontractW (deleteEdge G₁_aug w_a ⟨u₀, hu₀⟩) ⟨u₀, hu₀⟩ w₁ w₂).adj ⟨d'.1.1.1, hne_w2⟩ x := by
        simp only [bicontractW, hne_w1, ↓reduceIte]; exact hd'_adj_u1
      let q_Hd : Dart (bicontractW (deleteEdge G₁_aug w_a ⟨u₀, hu₀⟩) ⟨u₀, hu₀⟩ w₁ w₂) :=
        ⟨((⟨d'.1.1.1, hne_w2⟩, x), true), hH_adj'⟩
      rcases hlift₁ q_Hd with ⟨q', hq'_u, hq'_dir, hq'_w, hq'_face⟩
      have hq'_eq : q' = d' := by
        apply Subtype.ext; apply Prod.ext
        · exact Prod.ext (hq'_w (fun h ↦ hne_w1 (congrArg Subtype.val h))) (hq'_u.trans hd'_u'.symm)
        · exact hq'_dir.trans hd'_dir'.symm
      have hfeq : M_Hd.faceOf q_Hd = M_Hd.faceOf (toHd d₂x) :=
        f_emb₁.injective (hq'_face.symm.trans ((congrArg M_G1_del.faceOf hq'_eq).trans hd'_face))
      have hq_eq : q_Hd = toHd d₂x :=
        hsimple_x q_Hd (toHd d₂x) hfeq rfl (by simp [Dart.tail, toHd, hd2x_dir, hd2x_u])
      have h1 : d'.1.1.1 = d₂x.1.1.2.1 := congrArg (fun z : Dart _ ↦ z.1.1.1.1) hq_eq
      exact hne_w1 (h1.trans (congrArg Subtype.val hd2x_y))
    have hd'_eq : d' = ⟨((d₂x.1.1.2.1, ⟨u₁, hdegW.1⟩), true), (hdel_G1_iff _ _).mpr (hatX_adj d₂x hd2x_tail)⟩ := by
      apply Subtype.ext; apply Prod.ext
      · exact Prod.ext (hd'_w'.trans (congrArg Subtype.val hd2x_y).symm) hd'_u'
      · exact hd'_dir'
    exact (congrArg M_G1_del.faceOf hd'_eq).symm.trans hd'_face
  have hface_M1_eq : M₁.faceOf e_u0 = M₁.faceOf (liftX d₂x hd2x_tail) := by
    have h1 : M₁.faceOf e_u0 = f_emb₁ (M_Hd.faceOf (toHd d₁y)) := by
      have h1' : M₁.faceOf e_u0 = M_G1_del.faceOf e1p₁ := by
        simp [M₁, sphereBipMap_of_adj_iff, SphereBipMap.ofIso, SphereBipMap.dual, e_u0]
      exact h1'.trans he1p1_face
    have h2 : M_Hd.faceOf (toHd d₁y) = M_Hd.faceOf (toHd d₂x) := by
      have h2a : M_Hd.faceOf (toHd d₁y) = M.faceOf d₁y := by
        simp [M_Hd, sphereBipMap_of_adj_iff, SphereBipMap.ofIso, SphereBipMap.dual, toHd]
      have h2b : M_Hd.faceOf (toHd d₂x) = M.faceOf d₂x := by
        simp [M_Hd, sphereBipMap_of_adj_iff, SphereBipMap.ofIso, SphereBipMap.dual, toHd]
      rw [h2a, h2b, hface_d1y_d2x]
    rw [h1, h2, ← hface_d2x_lift]
  have hface_u0_w0 : M_del.faceOf e_u0' = M_del.faceOf e2m₂ := by
    rw [heu0'_face, hface_M1_eq, ← he2m2_face]
  -- Add edge (u₀, w₀) to M_del via addEdge_cofacing!
  have hnotadj_del : ¬ G_del.adj u₀ w₀ := fun h ↦ h.2 ⟨rfl, rfl⟩
  let M_G := M_del.addEdge_cofacing hnotadj_del e_u0' e2m₂ hface_u0_w0 heu0'_head he2m2_head
  have hG_iff : ∀ u w, (addEdge G_del u₀ w₀).adj u w ↔ G.adj u w := by
    intro u w
    by_cases hp : u = u₀ ∧ w = w₀
    · rcases hp with ⟨rfl, rfl⟩; simp [addEdge, hadj]
    · simp [addEdge, G_del, deleteEdge, hp]
  exact ⟨sphereBipMap_of_adj_iff M_G hG_iff⟩

end Case7Foundations

end MathLean.Erdos151.D5.BicBoth

-- === Merged from hbicBoth_caseB_case7_part2.lean ===
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000

/-!
# D5 Case B — Case 7 Part 2: `expandBoth_adj_planar` & McCuaig Observations 1–3

This module proves:
1. `expandBoth_adj_planar`: Figure 38d double-expansion across the shared edge `xy`
   for any Pfaffian brace `G` with `G.adj u₁ w₁.1` (0 or 1 extra cross-edge).
2. `case7_obs1`: McCuaig Observation 1 (non-crossing of two internally disjoint `pm`-alternating
   `(x, y)`-paths in `M : SphereBipMap H`, `1 ≤ i < j < m_x → k < l`).
3. `case7_obs2_shift_i/j/k/l`: McCuaig Observation 2 (boundary shifts to `i = 1, j = m, k = 1, l = n`).
4. `not_pfaffian_bicBoth_H37c`: McCuaig Observation 3 (`H37c → H37d → K_{3,3} → False`).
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
open MathLean.Erdos151.D5.BicWCaseB

section Case7Part2

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-! ### Part 1: `expandBoth_adj_planar` (0 or 1 extra cross-edge wrapper) -/

/-- Helper: `HasDegTwoU (deleteEdge G u₀ w₀) u₀ w₁.1 w₂.1` from `HasDegTwoW` and `HasDegTwoU` on `bicontractW`. -/
lemma hasDegTwoU_del_of_bicW'
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂) :
    HasDegTwoU (deleteEdge G u₀ w₀) u₀ w₁.1 w₂.1 := by
  have hu01 : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
  refine ⟨fun h ↦ hdegU.1 (Subtype.ext h), fun w ↦ ?_⟩
  by_cases hw0 : w = w₀
  · subst hw0
    constructor
    · intro h; exact absurd ⟨rfl, rfl⟩ h.2
    · rintro (h | h); exact absurd h.symm w₁.2; exact absurd h.symm w₂.2
  · have h := hdegU.2 ⟨w, hw0⟩
    simp only [bicontractW, hu01, ↓reduceIte] at h
    simpa [Subtype.ext_iff] using h

/-- Helper: deleting an extra cross-edge `u_e w_e` while keeping `u₁w₁` preserves `bicBothGraph` adjacency. -/
lemma bicBothGraph_deleteEdge_extra_cross_adj_iff
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hu1w1 : G.adj u₁ w₁.1)
    (u_e : U) (w_e : W) (hue : u_e = u₁ ∨ u_e = u₂) (hwe : w_e = w₁.1 ∨ w_e = w₂.1)
    (hne : u_e ≠ u₁ ∨ w_e ≠ w₁.1) :
    ∀ u w, (bicBothGraph (deleteEdge G u_e w_e) u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj u w ↔
           (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj u w := by
  have hu01 : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
  intro u w
  simp only [bicBothGraph, bicontractU, bicontractW, deleteEdge, BipGraph.dual]
  split_ifs with h1 h2 h3
  · constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩))
      · exact Or.inl (Or.inl ⟨h.1, ‹_›⟩)
      · exact Or.inl (Or.inr ⟨h.1, ‹_›⟩)
      · exact Or.inr (Or.inl ⟨h.1, ‹_›⟩)
      · exact Or.inr (Or.inr ⟨h.1, ‹_›⟩)
    · intro _
      refine Or.inl (Or.inl ⟨⟨hu1w1, fun ⟨h1', h2'⟩ ↦ ?_⟩, fun ⟨h1', _⟩ ↦ hu01 h1'.symm⟩)
      exact hne.elim (fun h ↦ h h1'.symm) (fun h ↦ h h2'.symm)
  · have hu_ne1 : u.1.1 ≠ u₁ := h2
    have hu_ne2 : u.1.1 ≠ u₂ := u.1.2
    have hu_nee : u.1.1 ≠ u_e := by rcases hue with rfl | rfl; exact hu_ne1; exact hu_ne2
    simp [hu_nee]
  · have hw_ne1 : w.1.1 ≠ w₁.1 := fun h ↦ h1 (Subtype.ext h)
    have hw_ne2 : w.1.1 ≠ w₂.1 := fun h ↦ w.2 (Subtype.ext h)
    have hw_nee : w.1.1 ≠ w_e := by rcases hwe with rfl | rfl; exact hw_ne1; exact hw_ne2
    simp [hw_nee]
  · have hu_ne1 : u.1.1 ≠ u₁ := h3
    have hu_ne2 : u.1.1 ≠ u₂ := u.1.2
    have hu_nee : u.1.1 ≠ u_e := by rcases hue with rfl | rfl; exact hu_ne1; exact hu_ne2
    simp [hu_nee]

/-- **Full Figure 38d planar double-expansion across `xy` (0 or 1 extra cross-edge):**
Wraps `expandBoth_adj_planar_core` with `not_pfaffian_bicBoth_three_cross_edges`,
`strictHall_deleteEdge_u0w0_cross`, and `sphereBipMap_of_deleteEdge_sphereBipMap`. -/
theorem expandBoth_adj_planar
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (M : SphereBipMap (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hu1w1 : G.adj u₁ w₁.1)
    (d₁y d₂y : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hd1y_tail : d₁y.tail = Sum.inr ⟨w₁, hdegU.1⟩)
    (hd2y_tail : d₂y.tail = Sum.inr ⟨w₁, hdegU.1⟩)
    (hd12y_ne : d₁y ≠ d₂y)
    (hwk_w2 : G.adj (M.σ.symm d₂y).1.1.1.1.1 w₂.1)
    (hwk_not_w1 : ¬ G.adj (M.σ.symm d₂y).1.1.1.1.1 w₁.1)
    (hsplit_w2 : ∀ u (hu2 : u ≠ u₂) (hu0 : u ≠ u₀), u ≠ u₁ → G.adj u w₂.1 →
      ∃ (ha : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj ⟨⟨u, hu2⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩ ⟨w₁, hdegU.1⟩),
        inCyclicArc M.σ d₁y d₂y ⟨((⟨⟨u, hu2⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩, ⟨w₁, hdegU.1⟩), true), ha⟩)
    (hsplit_w1 : ∀ u (hu2 : u ≠ u₂) (hu0 : u ≠ u₀), G.adj u w₁.1 →
      u ≠ (M.σ.symm d₂y).1.1.1.1.1 →
      ∃ (ha : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj ⟨⟨u, hu2⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩ ⟨w₁, hdegU.1⟩),
        inCyclicArc M.σ d₂y d₁y ⟨((⟨⟨u, hu2⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩, ⟨w₁, hdegU.1⟩), true), ha⟩)
    (d₁x d₂x : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hd1x_tail : d₁x.tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩)
    (hd2x_tail : d₂x.tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩)
    (hd12x_ne : d₁x ≠ d₂x)
    (hwk_u2 : G.adj u₂ (M.σ.symm d₂x).1.1.2.1.1)
    (hwk_not_u1 : ¬ G.adj u₁ (M.σ.symm d₂x).1.1.2.1.1)
    (hsplit_u2 : ∀ w (hw0 : w ≠ w₀) (hw2 : (⟨w, hw0⟩ : {w : W // w ≠ w₀}) ≠ w₂), w ≠ w₁.1 → G.adj u₂ w →
      ∃ (ha : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj
          ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨⟨w, hw0⟩, hw2⟩),
        inCyclicArc M.σ d₁x d₂x ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨⟨w, hw0⟩, hw2⟩), false), ha⟩)
    (hsplit_u1 : ∀ w (hw0 : w ≠ w₀) (hw2 : (⟨w, hw0⟩ : {w : W // w ≠ w₀}) ≠ w₂), G.adj u₁ w →
      w ≠ (M.σ.symm d₂x).1.1.2.1.1 →
      ∃ (ha : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj
          ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨⟨w, hw0⟩, hw2⟩),
        inCyclicArc M.σ d₂x d₁x ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨⟨w, hw0⟩, hw2⟩), false), ha⟩)
    (hface : M.faceOf d₁y = M.faceOf d₂x)
    (hd2x_y : d₂x.1.1.2 = ⟨w₁, hdegU.1⟩) :
    Nonempty (SphereBipMap G) := by
  classical
  have hdegU_del := hasDegTwoU_del_of_bicW' hdegW hdegU
  have h4H : 4 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    bicBoth_card_U_ge_four h5 hGbr hpf hadj hdegW hdegU hHbr
  have h6 : 6 ≤ Fintype.card U := by
    have h1 : Fintype.card {u : U // u ≠ u₂} = Fintype.card U - 1 := Fintype.card_subtype_compl _
    have h2 : Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} = Fintype.card {u : U // u ≠ u₂} - 1 :=
      Fintype.card_subtype_compl _
    omega
  have hdel_one : ∀ (u_e : U) (w_e : W) (hue : u_e = u₁ ∨ u_e = u₂) (hwe : w_e = w₁.1 ∨ w_e = w₂.1)
      (hne : u_e ≠ u₁ ∨ w_e ≠ w₁.1) (hdel_adj : G.adj u_e w_e)
      (h12 : ¬ (deleteEdge G u_e w_e).adj u₁ w₂.1)
      (h21 : ¬ (deleteEdge G u_e w_e).adj u₂ w₁.1)
      (h22 : ¬ (deleteEdge G u_e w_e).adj u₂ w₂.1),
      Nonempty (SphereBipMap G) := by
    intro u_e w_e hue hwe hne hdel_adj h12 h21 h22
    let G' := deleteEdge G u_e w_e
    have hu01 : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
    have hu0e : u_e ≠ u₀ := by rcases hue with rfl | rfl; exact hu01.symm; exact hu₀.symm
    have hw0e : w_e ≠ w₀ := by rcases hwe with rfl | rfl; exact w₁.2; exact w₂.2
    have hadj' : G'.adj u₀ w₀ := ⟨hadj, fun ⟨h, _⟩ ↦ hu0e h.symm⟩
    have hdW' : HasDegTwoW (deleteEdge G' u₀ w₀) w₀ u₁ u₂ := by
      refine ⟨hdegW.1, fun u ↦ ?_⟩
      have h1 : (deleteEdge G' u₀ w₀).adj u w₀ ↔ (deleteEdge G u₀ w₀).adj u w₀ := by
        simp only [G', deleteEdge]
        exact ⟨fun ⟨⟨a, _⟩, b⟩ ↦ ⟨a, b⟩, fun ⟨a, b⟩ ↦ ⟨⟨a, fun ⟨_, hw⟩ ↦ hw0e hw.symm⟩, b⟩⟩
      exact h1.trans (hdegW.2 u)
    have hdU' : HasDegTwoU (bicontractW (deleteEdge G' u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂ := by
      refine ⟨hdegU.1, fun w ↦ ?_⟩
      have h1 : (bicontractW (deleteEdge G' u₀ w₀) w₀ u₁ u₂).adj ⟨u₀, hu₀⟩ w ↔
          (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj ⟨u₀, hu₀⟩ w := by
        simp only [G', bicontractW, deleteEdge, hu01, ↓reduceIte]
        exact ⟨fun ⟨⟨a, _⟩, b⟩ ↦ ⟨a, b⟩, fun ⟨a, b⟩ ↦ ⟨⟨a, fun ⟨hu, _⟩ ↦ hu0e hu.symm⟩, b⟩⟩
      exact h1.trans (hdegU.2 w)
    have hHiff := bicBothGraph_deleteEdge_extra_cross_adj_iff (hu₀ := hu₀) hdegW hu1w1 u_e w_e hue hwe hne
    have hHbr' : (bicBothGraph G' u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace := by
      refine ⟨hHbr.1, fun S hSne hSle ↦ ?_⟩
      convert hHbr.2 S hSne hSle using 2; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact exists_congr (fun u ↦ and_congr_right (fun _ ↦ hHiff u w))
    let M' : SphereBipMap (bicBothGraph G' u₀ u₁ u₂ w₀ hu₀ w₁ w₂) :=
      sphereBipMap_of_adj_iff M (fun u w ↦ (hHiff u w).symm)
    let toM' : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) →
        Dart (bicBothGraph G' u₀ u₁ u₂ w₀ hu₀ w₁ w₂) :=
      fun d ↦ ⟨d.1, (hHiff d.1.1.1 d.1.1.2).mpr d.2⟩
    have hto_inj : Function.Injective toM' := fun a b hab ↦
      Subtype.ext (congrArg (fun z : Dart (bicBothGraph G' u₀ u₁ u₂ w₀ hu₀ w₁ w₂) ↦ z.1) hab)
    have hto_σ : ∀ d, toM' (M.σ d) = M'.σ (toM' d) := fun d ↦ by
      apply Subtype.ext; rfl
    have hto_symm : ∀ d, toM' (M.σ.symm d) = M'.σ.symm (toM' d) := fun d ↦ by
      apply M'.σ.injective; rw [← hto_σ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hto_face : M'.faceOf (toM' d₁y) = M'.faceOf (toM' d₂x) := by
      simpa [M', sphereBipMap_of_adj_iff, SphereBipMap.ofIso, toM'] using hface
    have hu1w1' : G'.adj u₁ w₁.1 :=
      ⟨hu1w1, fun ⟨h1, h2⟩ ↦ hne.elim (fun h ↦ h h1.symm) (fun h ↦ h h2.symm)⟩
    have hwk_w2' : G'.adj (M'.σ.symm (toM' d₂y)).1.1.1.1.1 w₂.1 := by
      rw [← hto_symm]
      refine ⟨hwk_w2, fun ⟨h1, _⟩ ↦ ?_⟩
      rcases hue with rfl | rfl
      · exact hwk_not_w1 (by rw [h1]; exact hu1w1)
      · exact (M.σ.symm d₂y).1.1.1.1.2 h1
    have hwk_u2' : G'.adj u₂ (M'.σ.symm (toM' d₂x)).1.1.2.1.1 := by
      rw [← hto_symm]
      refine ⟨hwk_u2, fun ⟨_, h2⟩ ↦ ?_⟩
      rcases hwe with rfl | rfl
      · exact hwk_not_u1 (by rw [h2]; exact hu1w1)
      · exact (M.σ.symm d₂x).1.1.2.2 (Subtype.ext h2)
    have hsh_del : StrictHall (deleteEdge G' u₀ w₀) := by
      have h1 := strictHall_deleteEdge_u0w0_cross h5 hGbr hdegW hdegU_del u_e w_e hue hwe
      refine ⟨h1.1, fun S hSne hSle ↦ ?_, fun T hTne hTle ↦ ?_⟩
      · convert h1.2.1 S hSne hSle using 2; ext w; simp [nbrU, G', deleteEdge, and_assoc, and_comm, and_left_comm]
      · convert h1.2.2 T hTne hTle using 2; ext u; simp [nbrW, G', deleteEdge, and_assoc, and_comm, and_left_comm]
    have h2conn : IsBip2Connected (deleteEdge G' u₀ w₀) :=
      isBip2Connected_of_strictHall hsh_del (by omega)
    rcases expandBoth_adj_planar_core h6 hadj' hdW' hdU' hHbr' M' hu1w1' h12 h21 h22
      (toM' d₁y) (toM' d₂y) hd1y_tail hd2y_tail (fun h ↦ hd12y_ne (hto_inj h))
      hwk_w2'
      (fun u hu2 hu0 hGu ↦ by
        have hu1 : u ≠ u₁ := fun he ↦ h12 (he ▸ hGu)
        rcases hsplit_w2 u hu2 hu0 hu1 hGu.1 with ⟨ha, harc⟩
        refine ⟨(hHiff _ _).mpr ha, ?_⟩
        exact inCyclicArc_map toM' hto_inj hto_σ harc)
      (fun u hu2 hu0 hGu hune ↦ by
        have hune' : u ≠ (M.σ.symm d₂y).1.1.1.1.1 := by
          intro he; apply hune; rw [← hto_symm]; exact he
        rcases hsplit_w1 u hu2 hu0 hGu.1 hune' with ⟨ha, harc⟩
        refine ⟨(hHiff _ _).mpr ha, ?_⟩
        exact inCyclicArc_map toM' hto_inj hto_σ harc)
      (toM' d₁x) (toM' d₂x) hd1x_tail hd2x_tail (fun h ↦ hd12x_ne (hto_inj h))
      hwk_u2'
      (fun w hw0 hw2 hGw ↦ by
        have hw1 : w ≠ w₁.1 := fun he ↦ h21 (he ▸ hGw)
        rcases hsplit_u2 w hw0 hw2 hw1 hGw.1 with ⟨ha, harc⟩
        refine ⟨(hHiff _ _).mpr ha, ?_⟩
        exact inCyclicArc_map toM' hto_inj hto_σ harc)
      (fun w hw0 hw2 hGw hwne ↦ by
        have hwne' : w ≠ (M.σ.symm d₂x).1.1.2.1.1 := by
          intro he; apply hwne; rw [← hto_symm]; exact he
        rcases hsplit_u1 w hw0 hw2 hGw.1 hwne' with ⟨ha, harc⟩
        refine ⟨(hHiff _ _).mpr ha, ?_⟩
        exact inCyclicArc_map toM' hto_inj hto_σ harc) with ⟨_, hclose⟩
    rcases hclose hto_face hd2x_y (fun h ↦ hwk_not_w1 (by rw [← hto_symm] at h; exact h.1))
      (fun h ↦ hwk_not_u1 (by rw [← hto_symm] at h; exact h.1)) h2conn with ⟨MG'⟩
    exact sphereBipMap_of_deleteEdge_sphereBipMap (by omega) hpf hdel_adj hGbr MG'
  by_cases h12 : G.adj u₁ w₂.1 <;> by_cases h21 : G.adj u₂ w₁.1 <;> by_cases h22 : G.adj u₂ w₂.1
  · exact False.elim (not_pfaffian_bicBoth_three_cross_edges h5 hGbr hpf hadj hdegW hdegU_del hu1w1 h12 h21)
  · exact False.elim (not_pfaffian_bicBoth_three_cross_edges h5 hGbr hpf hadj hdegW hdegU_del hu1w1 h12 h21)
  · exact False.elim (not_pfaffian_bicBoth_three_cross_edges h5 hGbr hpf hadj hdegW
      ⟨hdegU_del.1.symm, fun w ↦ (hdegU_del.2 w).trans or_comm⟩ h12 hu1w1 h22)
  · exact hdel_one u₁ w₂.1 (Or.inl rfl) (Or.inr rfl) (Or.inr (fun h ↦ hdegU.1 (Subtype.ext h.symm)))
      h12 (by simp [deleteEdge]) (fun h ↦ h21 h.1) (fun h ↦ h22 h.1)
  · exact False.elim (not_pfaffian_bicBoth_three_cross_edges h5 hGbr hpf hadj
      ⟨hdegW.1.symm, fun u ↦ (hdegW.2 u).trans or_comm⟩ hdegU_del h21 h22 hu1w1)
  · exact hdel_one u₂ w₁.1 (Or.inr rfl) (Or.inl rfl) (Or.inl hdegW.1.symm)
      h21 (fun h ↦ h12 h.1) (by simp [deleteEdge]) (fun h ↦ h22 h.1)
  · exact hdel_one u₂ w₂.1 (Or.inr rfl) (Or.inr rfl) (Or.inl hdegW.1.symm)
      h22 (fun h ↦ h12 h.1) (fun h ↦ h21 h.1) (by simp [deleteEdge])
  · have hsh_del : StrictHall (deleteEdge G u₀ w₀) := by
      have h1 := strictHall_deleteEdge_u0w0_cross h5 hGbr hdegW hdegU_del u₂ w₂.1 (Or.inr rfl) (Or.inr rfl)
      refine ⟨h1.1, fun S hSne hSle ↦ ?_, fun T hTne hTle ↦ ?_⟩
      · refine le_trans (h1.2.1 S hSne hSle) (Finset.card_le_card (fun w hw ↦ ?_))
        rw [nbrU, Finset.mem_filter] at hw ⊢
        rcases hw with ⟨_, u, hu, h⟩; exact ⟨Finset.mem_univ _, u, hu, h.1⟩
      · refine le_trans (h1.2.2 T hTne hTle) (Finset.card_le_card (fun u hu ↦ ?_))
        rw [nbrW, Finset.mem_filter] at hu ⊢
        rcases hu with ⟨_, w, hw, h⟩; exact ⟨Finset.mem_univ _, w, hw, h.1⟩
    rcases expandBoth_adj_planar_core h6 hadj hdegW hdegU hHbr M hu1w1 h12 h21 h22
      d₁y d₂y hd1y_tail hd2y_tail hd12y_ne hwk_w2
      (fun u hu2 hu0 hGu ↦ hsplit_w2 u hu2 hu0 (fun he ↦ h12 (he ▸ hGu)) hGu)
      hsplit_w1
      d₁x d₂x hd1x_tail hd2x_tail hd12x_ne hwk_u2
      (fun w hw0 hw2 hGw ↦ hsplit_u2 w hw0 hw2 (fun he ↦ h21 (he ▸ hGw)) hGw)
      hsplit_u1 with ⟨_, hclose⟩
    exact hclose hface hd2x_y hwk_not_w1 hwk_not_u1 (isBip2Connected_of_strictHall hsh_del (by omega))

/-! ### Part 2: McCuaig Case 7 Observation 1 (Planar Non-Crossing of `H37a`) -/

/-- **McCuaig Case 7, Observation 1:**
In a plane graph `M : SphereBipMap H` with `H.adj x y`, `pm x = y`, if `P` and `Q` are
internally vertex-disjoint `pm`-alternating `(x, y)`-paths (not using `xy`) with
`P` starting at `(M.σ^[i]) d_xy` and ending at `(M.σ^[l]) d_yx`, and
`Q` starting at `(M.σ^[j]) d_xy` and ending at `(M.σ^[k]) d_yx`,
then `1 ≤ i < j < m_x` implies `k < l`. -/
theorem case7_obs1 {H : BipGraph U W} (M : SphereBipMap H)
    (hconn : IsBipConnected H) [Nonempty (U ⊕ W)] [Nonempty M.F]
    (x : U) (y : W) (hxy : H.adj x y)
    (m_x m_y : ℕ)
    (hσx_per : (M.σ^[m_x]) ⟨((x, y), false), hxy⟩ = ⟨((x, y), false), hxy⟩)
    (hσx_min : ∀ r, 0 < r → r < m_x → (M.σ^[r]) ⟨((x, y), false), hxy⟩ ≠ ⟨((x, y), false), hxy⟩)
    (hσy_per : (M.σ^[m_y]) ⟨((x, y), true), hxy⟩ = ⟨((x, y), true), hxy⟩)
    (hσy_min : ∀ r, 0 < r → r < m_y → (M.σ^[r]) ⟨((x, y), true), hxy⟩ ≠ ⟨((x, y), true), hxy⟩)
    (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u)) (hpm_xy : pm x = y)
    (P Q : DirPath H pm)
    (hP_nox : x ∉ P.verts) (hQ_nox : x ∉ Q.verts)
    (hPQ_disj : ∀ u ∈ P.verts, u ∉ Q.verts)
    (i j k l : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j < m_x)
    (hk : 1 ≤ k) (hkm : k < m_y) (hl : 1 ≤ l) (hlm : l < m_y)
    (hP_head : pm P.head = ((M.σ^[i]) ⟨((x, y), false), hxy⟩).1.1.2)
    (hP_last : P.last = ((M.σ^[l]) ⟨((x, y), true), hxy⟩).1.1.1)
    (hQ_head : pm Q.head = ((M.σ^[j]) ⟨((x, y), false), hxy⟩).1.1.2)
    (hQ_last : Q.last = ((M.σ^[k]) ⟨((x, y), true), hxy⟩).1.1.1) :
    k < l := by
  classical
  let d_xy : Dart H := ⟨((x, y), false), hxy⟩
  let d_yx : Dart H := ⟨((x, y), true), hxy⟩
  -- Helper: tail/dir of σ-iterates
  have hσx_iter : ∀ r, ((M.σ^[r]) d_xy).1.1.1 = x ∧ ((M.σ^[r]) d_xy).1.2 = false := fun r ↦ by
    have ht : ((M.σ^[r]) d_xy).tail = Sum.inl x := by
      induction r with
      | zero => rfl
      | succ r ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
    rcases hd : (M.σ^[r]) d_xy with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [hd] at ht; cases b <;> simp [Dart.tail] at ht; exact ⟨ht, rfl⟩
  have hσy_iter : ∀ r, ((M.σ^[r]) d_yx).1.1.2 = y ∧ ((M.σ^[r]) d_yx).1.2 = true := fun r ↦ by
    have ht : ((M.σ^[r]) d_yx).tail = Sum.inr y := by
      induction r with
      | zero => rfl
      | succ r ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
    rcases hd : (M.σ^[r]) d_yx with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [hd] at ht; cases b <;> simp [Dart.tail] at ht; exact ⟨ht, rfl⟩
  have hσx_inj : ∀ a b, a < m_x → b < m_x →
      ((M.σ^[a]) d_xy).1.1.2 = ((M.σ^[b]) d_xy).1.1.2 → a = b := by
    intro a b ha hb hw
    have hdeq : (M.σ^[a]) d_xy = (M.σ^[b]) d_xy := by
      apply Subtype.ext; apply Prod.ext
      · exact Prod.ext ((hσx_iter a).1.trans (hσx_iter b).1.symm) hw
      · exact (hσx_iter a).2.trans (hσx_iter b).2.symm
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (M.σ^[b - a]) d_xy = d_xy := by
        have h2 : (M.σ^[a]) ((M.σ^[b - a]) d_xy) = (M.σ^[a]) d_xy := by
          rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]; exact hdeq.symm
        exact (Equiv.Perm.iterate_eq_pow _ _ ▸ (M.σ ^ a).injective) h2
      exact hσx_min (b - a) (by omega) (by omega) h1
    · have h1 : (M.σ^[a - b]) d_xy = d_xy := by
        have h2 : (M.σ^[b]) ((M.σ^[a - b]) d_xy) = (M.σ^[b]) d_xy := by
          rw [← Function.iterate_add_apply, show b + (a - b) = a by omega]; exact hdeq
        exact (Equiv.Perm.iterate_eq_pow _ _ ▸ (M.σ ^ b).injective) h2
      exact hσx_min (a - b) (by omega) (by omega) h1
  have hσy_inj : ∀ a b, a < m_y → b < m_y →
      ((M.σ^[a]) d_yx).1.1.1 = ((M.σ^[b]) d_yx).1.1.1 → a = b := by
    intro a b ha hb hu
    have hdeq : (M.σ^[a]) d_yx = (M.σ^[b]) d_yx := by
      apply Subtype.ext; apply Prod.ext
      · exact Prod.ext hu ((hσy_iter a).1.trans (hσy_iter b).1.symm)
      · exact (hσy_iter a).2.trans (hσy_iter b).2.symm
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (M.σ^[b - a]) d_yx = d_yx := by
        have h2 : (M.σ^[a]) ((M.σ^[b - a]) d_yx) = (M.σ^[a]) d_yx := by
          rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]; exact hdeq.symm
        exact (Equiv.Perm.iterate_eq_pow _ _ ▸ (M.σ ^ a).injective) h2
      exact hσy_min (b - a) (by omega) (by omega) h1
    · have h1 : (M.σ^[a - b]) d_yx = d_yx := by
        have h2 : (M.σ^[b]) ((M.σ^[a - b]) d_yx) = (M.σ^[b]) d_yx := by
          rw [← Function.iterate_add_apply, show b + (a - b) = a by omega]; exact hdeq
        exact (Equiv.Perm.iterate_eq_pow _ _ ▸ (M.σ ^ b).injective) h2
      exact hσy_min (a - b) (by omega) (by omega) h1
  -- Build the alternating cycle C_Q = Q + xy!
  have hQlen : 1 ≤ Q.verts.length := List.length_pos_of_ne_nil Q.hne
  let nQ : ℕ := Q.verts.length + 1
  have hnQ : 2 ≤ nQ := by omega
  let uC : Fin nQ → U := fun r ↦
    if h0 : r.val = 0 then x else Q.verts[r.val - 1]'(by omega)
  let wC : Fin nQ → W := fun r ↦ pm (uC r)
  have huC_inj : Function.Injective uC := by
    intro a b hab
    dsimp [uC] at hab
    split_ifs at hab with ha hb hb
    · exact Fin.ext (ha.trans hb.symm)
    · exact absurd (hab ▸ List.getElem_mem (by omega)) hQ_nox
    · exact absurd (hab.symm ▸ List.getElem_mem (by omega)) hQ_nox
    · have hidx := (List.Nodup.getElem_inj_iff Q.hnodup).mp hab
      exact Fin.ext (by omega)
  have hwC_inj : Function.Injective wC := pm.injective.comp huC_inj
  have hadj_next : ∀ r : Fin nQ, H.adj (uC r) (wC ⟨(r.val + 1) % nQ, Nat.mod_lt _ (by omega)⟩) := by
    intro ⟨r, hr⟩
    by_cases h0 : r = 0
    · subst h0
      have hm1 : (0 + 1) % nQ = 1 := Nat.mod_eq_of_lt (by omega)
      simp only [uC, wC, hm1, ↓reduceDIte, show (1 : ℕ) ≠ 0 by omega, Nat.sub_self]
      have hhd : Q.verts[0]'(by omega) = Q.head := by
        exact (List.head_eq_getElem_zero Q.hne).symm
      rw [hhd, hQ_head]
      have h2 := ((M.σ^[j]) d_xy).2
      rwa [(hσx_iter j).1] at h2
    · by_cases hlast : r + 1 = nQ
      · have hm0 : (r + 1) % nQ = 0 := by rw [hlast, Nat.mod_self]
        simp only [uC, wC, h0, hm0, ↓reduceDIte, hpm_xy]
        have hlst : Q.verts[r - 1]'(by omega) = Q.last := by
          have : r - 1 = Q.verts.length - 1 := by omega
          simp only [this, DirPath.last, List.getLast_eq_getElem]
        rw [hlst, hQ_last]
        have h2 := ((M.σ^[k]) d_yx).2
        rwa [(hσy_iter k).1] at h2
      · have hlt : r + 1 < nQ := by omega
        have hm : (r + 1) % nQ = r + 1 := Nat.mod_eq_of_lt hlt
        simp only [uC, wC, h0, hm, ↓reduceDIte, show r + 1 ≠ 0 by omega, Nat.add_sub_cancel]
        have h := Q.hstep (r - 1) (by omega); exact (show pm (Q.verts[r - 1 + 1]'(by omega)) = pm (Q.verts[r]'(by omega)) from congrArg pm (by congr 1; omega)) ▸ h
  let xC := altCycleVec pm hpm nQ hnQ uC wC (fun _ ↦ rfl) hadj_next
  have hxC : xC ∈ CycleSpace H := altCycleVec_mem_cycleSpace pm hpm nQ hnQ uC wC (fun _ ↦ rfl) hadj_next
  have hxC_iff : ∀ d : Dart H, xC d.edge ≠ 0 ↔
      ∃ r : Fin nQ, d.1.1 = (uC r, wC r) ∨
        d.1.1 = (uC r, wC ⟨(r.val + 1) % nQ, Nat.mod_lt _ (by omega)⟩) :=
    fun d ↦ altCycleVec_ne_zero_iff pm hpm nQ hnQ uC wC huC_inj hwC_inj (fun _ ↦ rfl) hadj_next d
  obtain ⟨S, hS, hrev, _⟩ := sphereBipMap_cycle_separates M hconn xC hxC
  have hS_flip : ∀ d : Dart H, xC d.edge ≠ 0 → S (M.faceOf d.rev) = S (M.faceOf d) + 1 := by
    intro d hd
    have hd1 : xC d.edge = 1 := by
      have h2 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
      exact h2 _ hd
    have he := congrFun hS d.edge; rw [hd1] at he
    change S (M.faceOf ⟨(d.1.1, false), d.2⟩) + S (M.faceOf ⟨(d.1.1, true), d.2⟩) = 1 at he
    have h2 : ∀ a b : ZMod 2, a + b = 1 → b = a + 1 := by decide
    have h2' : ∀ a b : ZMod 2, a + b = 1 → a = b + 1 := by decide
    cases hb : d.1.2 with
    | false =>
      have h1 : (⟨(d.1.1, false), d.2⟩ : Dart H) = d := Subtype.ext (Prod.ext rfl hb.symm)
      have h1r : (⟨(d.1.1, true), d.2⟩ : Dart H) = d.rev := Subtype.ext (Prod.ext rfl (by simp [Dart.rev, hb]))
      rw [h1, h1r] at he; exact h2 _ _ he
    | true =>
      have h1 : (⟨(d.1.1, true), d.2⟩ : Dart H) = d := Subtype.ext (Prod.ext rfl hb.symm)
      have h1r : (⟨(d.1.1, false), d.2⟩ : Dart H) = d.rev := Subtype.ext (Prod.ext rfl (by simp [Dart.rev, hb]))
      rw [h1, h1r] at he; exact h2' _ _ he
  have hS_σ_eq : ∀ d : Dart H, xC d.edge = 0 → S (M.faceOf (M.σ d)) = S (M.faceOf d) := fun d hd ↦ by
    have h1 : M.φ d.rev = M.σ d := by simp [SphereBipMap.φ, Dart.rev_rev]
    rw [← h1, M.faceOf_φ]; exact (hrev d hd).symm
  have hS_σ_flip : ∀ d : Dart H, xC d.edge ≠ 0 → S (M.faceOf (M.σ d)) = S (M.faceOf d) + 1 := fun d hd ↦ by
    have h1 : M.φ d.rev = M.σ d := by simp [SphereBipMap.φ, Dart.rev_rev]
    rw [← h1, M.faceOf_φ]; exact hS_flip d hd
  -- Step 1: Walk around x from 0 to j
  have hxC_dxy : xC d_xy.edge ≠ 0 := (hxC_iff d_xy).mpr ⟨⟨0, by omega⟩, Or.inl (by simp [uC, wC, d_xy, hpm_xy])⟩
  have hS_x1 : S (M.faceOf ((M.σ^[1]) d_xy)) = S (M.faceOf d_xy) + 1 := hS_σ_flip d_xy hxC_dxy
  have hxC_x_zero : ∀ r, 1 ≤ r → r < j → xC ((M.σ^[r]) d_xy).edge = 0 := by
    intro r hr1 hrj
    by_contra hne
    rcases (hxC_iff _).mp hne with ⟨⟨a, ha⟩, h1 | h2⟩
    · have hu : x = uC ⟨a, ha⟩ := (hσx_iter r).1.symm.trans (congrArg Prod.fst h1)
      have ha0 : a = 0 := by
        by_contra h0; simp only [uC, h0, ↓reduceDIte] at hu
        exact hQ_nox (hu ▸ List.getElem_mem (by omega))
      subst ha0
      have hw : ((M.σ^[r]) d_xy).1.1.2 = ((M.σ^[0]) d_xy).1.1.2 := by
        simpa [uC, wC, hpm_xy, d_xy] using congrArg Prod.snd h1
      exact absurd (hσx_inj r 0 (by omega) (by omega) hw) (by omega)
    · have hu : x = uC ⟨a, ha⟩ := (hσx_iter r).1.symm.trans (congrArg Prod.fst h2)
      have ha0 : a = 0 := by
        by_contra h0; simp only [uC, h0, ↓reduceDIte] at hu
        exact hQ_nox (hu ▸ List.getElem_mem (by omega))
      subst ha0
      have hm1 : (0 + 1) % nQ = 1 := Nat.mod_eq_of_lt (by omega)
      have hw : ((M.σ^[r]) d_xy).1.1.2 = ((M.σ^[j]) d_xy).1.1.2 := by
        have hhd : Q.verts[0]'(by omega) = Q.head := by
          exact (List.head_eq_getElem_zero Q.hne).symm
        have hs := congrArg Prod.snd h2
        simp only [wC, uC, hm1, ↓reduceDIte, show (1 : ℕ) ≠ 0 by omega, Nat.sub_self, hhd, hQ_head] at hs
        exact hs
      exact absurd (hσx_inj r j (by omega) hj hw) (by omega)
  have hS_x_arc : ∀ r, 1 ≤ r → r ≤ j → S (M.faceOf ((M.σ^[r]) d_xy)) = S (M.faceOf d_xy) + 1 := by
    intro r hr1 hrj
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0; exact hS_x1
      · rw [Function.iterate_succ_apply', hS_σ_eq _ (hxC_x_zero r (by omega) (by omega))]
        exact ih (by omega) (by omega)
  have hS_di_rev : S (M.faceOf ((M.σ^[i]) d_xy).rev) = S (M.faceOf d_xy) + 1 := by
    rw [← hrev _ (hxC_x_zero i hi hij)]
    exact hS_x_arc i hi (le_of_lt hij)
  -- Step 2: Walk along P (completely disjoint from C_Q!)
  have hu_not_uC : ∀ u ∈ P.verts, ∀ r : Fin nQ, u ≠ uC r := by
    intro u hu ⟨r, hr⟩ heq
    dsimp [uC] at heq
    split_ifs at heq with h0
    · exact hP_nox (heq ▸ hu)
    · exact hPQ_disj u hu (heq ▸ List.getElem_mem (by omega))
  have hxC_P_U : ∀ u ∈ P.verts, ∀ d : Dart H, d.tail = Sum.inl u → xC d.edge = 0 := by
    intro u hu d hdt
    have hdu : d.1.1.1 = u := by
      rcases d with ⟨⟨⟨u', w'⟩, b⟩, _⟩; cases b <;> simp [Dart.tail] at hdt; exact hdt
    by_contra hne
    rcases (hxC_iff d).mp hne with ⟨r, h1 | h2⟩
    · exact hu_not_uC u hu r (hdu.symm.trans (congrArg Prod.fst h1))
    · exact hu_not_uC u hu r (hdu.symm.trans (congrArg Prod.fst h2))
  have hxC_P_W : ∀ u ∈ P.verts, ∀ d : Dart H, d.tail = Sum.inr (pm u) → xC d.edge = 0 := by
    intro u hu d hdt
    have hdw : d.1.1.2 = pm u := by
      rcases d with ⟨⟨⟨u', w'⟩, b⟩, _⟩; cases b <;> simp [Dart.tail] at hdt; exact hdt
    by_contra hne
    rcases (hxC_iff d).mp hne with ⟨r, h1 | h2⟩
    · exact hu_not_uC u hu r (pm.injective (hdw.symm.trans (congrArg Prod.snd h1)))
    · exact hu_not_uC u hu ⟨(r.val + 1) % nQ, Nat.mod_lt _ (by omega)⟩
        (pm.injective (hdw.symm.trans (congrArg Prod.snd h2)))
  have hS_const_tail : ∀ v : U ⊕ W, (∀ d : Dart H, d.tail = v → xC d.edge = 0) →
      ∀ d₁ d₂ : Dart H, d₁.tail = v → d₂.tail = v → S (M.faceOf d₁) = S (M.faceOf d₂) := by
    intro v hv d₁ d₂ h1 h2
    rcases M.σ_trans d₁ d₂ (h1.trans h2.symm) with ⟨s, hs⟩
    rw [← hs]
    have ht : ∀ t, ((M.σ^[t]) d₁).tail = v := fun t ↦ by
      induction t with | zero => exact h1 | succ t iht => rw [Function.iterate_succ_apply', M.tail_σ, iht]
    have hind : ∀ t, S (M.faceOf d₁) = S (M.faceOf ((M.σ^[t]) d₁)) := fun t ↦ by
      induction t with
      | zero => rfl
      | succ t ih => rw [Function.iterate_succ_apply', hS_σ_eq _ (hv _ (ht t)), ih]
    exact hind s
  have hS_P_step : ∀ (t : ℕ) (ht : t < P.verts.length),
      S (M.faceOf ⟨((P.verts[t]'ht, pm (P.verts[t]'ht)), false), hpm _⟩) = S (M.faceOf d_xy) + 1 := by
    intro t ht
    induction t with
    | zero =>
      have hhd : P.verts[0]'ht = P.head := by
        exact (List.head_eq_getElem_zero P.hne).symm
      have hmem : P.verts[0]'ht ∈ P.verts := List.getElem_mem ht
      let d_pm : Dart H := ⟨((P.verts[0]'ht, pm (P.verts[0]'ht)), false), hpm _⟩
      have h1 : S (M.faceOf d_pm) = S (M.faceOf d_pm.rev) := hrev d_pm (hxC_P_U _ hmem d_pm rfl)
      have h2 : S (M.faceOf d_pm.rev) = S (M.faceOf ((M.σ^[i]) d_xy).rev) := by
        refine hS_const_tail (Sum.inr (pm (P.verts[0]'ht))) (hxC_P_W _ hmem) d_pm.rev ((M.σ^[i]) d_xy).rev rfl ?_
        rcases hdi : (M.σ^[i]) d_xy with ⟨⟨⟨u', w'⟩, b⟩, _⟩
        have hb : b = false := by have h := (hσx_iter i).2; rw [hdi] at h; exact h
        have hw : w' = pm (P.verts[0]'ht) := by rw [hhd, hP_head, hdi]
        simp [Dart.rev, Dart.tail, hb, hw]
      exact h1.trans (h2.trans hS_di_rev)
    | succ t ih =>
      have hmem_t : P.verts[t]'(by omega) ∈ P.verts := List.getElem_mem (by omega)
      have hmem_s : P.verts[t + 1]'ht ∈ P.verts := List.getElem_mem ht
      let d_t : Dart H := ⟨((P.verts[t]'(by omega), pm (P.verts[t]'(by omega))), false), hpm _⟩
      let d_e : Dart H := ⟨((P.verts[t]'(by omega), pm (P.verts[t + 1]'ht)), false), P.hstep t ht⟩
      let d_s : Dart H := ⟨((P.verts[t + 1]'ht, pm (P.verts[t + 1]'ht)), false), hpm _⟩
      have h1 : S (M.faceOf d_s) = S (M.faceOf d_s.rev) := hrev d_s (hxC_P_U _ hmem_s d_s rfl)
      have h2 : S (M.faceOf d_s.rev) = S (M.faceOf d_e.rev) :=
        hS_const_tail (Sum.inr (pm (P.verts[t + 1]'ht))) (hxC_P_W _ hmem_s) d_s.rev d_e.rev rfl rfl
      have h3 : S (M.faceOf d_e.rev) = S (M.faceOf d_e) := (hrev d_e (hxC_P_U _ hmem_t d_e rfl)).symm
      have h4 : S (M.faceOf d_e) = S (M.faceOf d_t) :=
        hS_const_tail (Sum.inl (P.verts[t]'(by omega))) (hxC_P_U _ hmem_t) d_e d_t rfl rfl
      exact h1.trans (h2.trans (h3.trans (h4.trans (ih (by omega)))))
  have hPlen : 1 ≤ P.verts.length := List.length_pos_of_ne_nil P.hne
  have hS_dl : S (M.faceOf ((M.σ^[l]) d_yx)) = S (M.faceOf d_xy) + 1 := by
    have hlast_eq : P.verts[P.verts.length - 1]'(by omega) = P.last := by
      simp [DirPath.last, List.getLast_eq_getElem]
    have hmem_last : P.last ∈ P.verts := hlast_eq ▸ List.getElem_mem (by omega)
    let d_last : Dart H := ⟨((P.last, pm P.last), false), hpm _⟩
    have hdl_tail : ((M.σ^[l]) d_yx).rev.tail = Sum.inl P.last := by
      rcases hdl : (M.σ^[l]) d_yx with ⟨⟨⟨u', w'⟩, b⟩, _⟩
      have hb : b = true := by have h := (hσy_iter l).2; rw [hdl] at h; exact h
      have hu : u' = P.last := by rw [hP_last, hdl]
      simp [Dart.rev, Dart.tail, hb, hu]
    have hxC_dl : xC ((M.σ^[l]) d_yx).edge = 0 := by
      have := hxC_P_U P.last hmem_last ((M.σ^[l]) d_yx).rev hdl_tail
      exact this
    have h1 : S (M.faceOf ((M.σ^[l]) d_yx)) = S (M.faceOf ((M.σ^[l]) d_yx).rev) := hrev _ hxC_dl
    have h2 : S (M.faceOf ((M.σ^[l]) d_yx).rev) = S (M.faceOf d_last) :=
      hS_const_tail (Sum.inl P.last) (hxC_P_U P.last hmem_last) ((M.σ^[l]) d_yx).rev d_last hdl_tail rfl
    have h3 : S (M.faceOf d_last) = S (M.faceOf d_xy) + 1 := by
      have := hS_P_step (P.verts.length - 1) (by omega)
      simpa [d_last, hlast_eq] using this
    exact h1.trans (h2.trans h3)
  -- Step 3: Walk around y from 0 to k
  have hdyx_eq : d_yx = d_xy.rev := rfl
  have hS_dyx : S (M.faceOf d_yx) = S (M.faceOf d_xy) + 1 := hS_flip d_xy hxC_dxy
  have hxC_dyx : xC d_yx.edge ≠ 0 := by exact hxC_dxy
  have hS_y1 : S (M.faceOf ((M.σ^[1]) d_yx)) = S (M.faceOf d_xy) := by
    rw [show (M.σ^[1]) d_yx = M.σ d_yx from rfl, hS_σ_flip d_yx hxC_dyx, hS_dyx]
    have h2 : ∀ z : ZMod 2, z + 1 + 1 = z := by decide
    exact h2 _
  have hxC_y_zero : ∀ r, 1 ≤ r → r < k → xC ((M.σ^[r]) d_yx).edge = 0 := by
    intro r hr1 hrk
    by_contra hne
    rcases (hxC_iff _).mp hne with ⟨⟨a, ha⟩, h1 | h2⟩
    · have hw : y = wC ⟨a, ha⟩ := (hσy_iter r).1.symm.trans (congrArg Prod.snd h1)
      have ha0 : a = 0 := by
        have hux : x = uC ⟨a, ha⟩ := pm.injective (hpm_xy.trans hw)
        by_contra h0; simp only [uC, h0, ↓reduceDIte] at hux
        exact hQ_nox (hux ▸ List.getElem_mem (by omega))
      subst ha0
      have hu : ((M.σ^[r]) d_yx).1.1.1 = ((M.σ^[0]) d_yx).1.1.1 := by
        simpa [uC, d_yx] using congrArg Prod.fst h1
      exact absurd (hσy_inj r 0 (by omega) (by omega) hu) (by omega)
    · have hw : y = wC ⟨(a + 1) % nQ, Nat.mod_lt _ (by omega)⟩ :=
        (hσy_iter r).1.symm.trans (congrArg Prod.snd h2)
      have hm0 : (a + 1) % nQ = 0 := by
        have hux : x = uC ⟨(a + 1) % nQ, Nat.mod_lt _ (by omega)⟩ := pm.injective (hpm_xy.trans hw)
        by_contra h0; simp only [uC, h0, ↓reduceDIte] at hux
        have hm_lt : (a + 1) % nQ < nQ := Nat.mod_lt _ (by omega)
        have hm_sub : (a + 1) % nQ - 1 < Q.verts.length := Nat.sub_lt_left_of_lt_add (Nat.pos_of_ne_zero h0) (by simpa [nQ, Nat.add_comm] using hm_lt)
        exact hQ_nox (hux ▸ List.getElem_mem hm_sub)
      have ha_last : a = nQ - 1 := by
        by_contra hne'
        have hlt' : a + 1 < nQ := Nat.lt_of_le_of_ne (Nat.succ_le_of_lt ha) (fun h ↦ hne' (by omega)); have : (a + 1) % nQ = a + 1 := Nat.mod_eq_of_lt hlt'
        omega
      subst ha_last
      have hu : ((M.σ^[r]) d_yx).1.1.1 = ((M.σ^[k]) d_yx).1.1.1 := by
        have hlst : Q.verts[nQ - 1 - 1]'(by omega) = Q.last := by
          have : nQ - 1 - 1 = Q.verts.length - 1 := by omega
          simp only [this, DirPath.last, List.getLast_eq_getElem]
        have hf := congrArg Prod.fst h2
        simp only [uC, show nQ - 1 ≠ 0 by omega, ↓reduceDIte, hlst, hQ_last] at hf
        exact hf
      exact absurd (hσy_inj r k (by omega) hkm hu) (by omega)
  have hS_y_arc : ∀ r, 1 ≤ r → r ≤ k → S (M.faceOf ((M.σ^[r]) d_yx)) = S (M.faceOf d_xy) := by
    intro r hr1 hrk
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0; exact hS_y1
      · rw [Function.iterate_succ_apply', hS_σ_eq _ (hxC_y_zero r (by omega) (by omega))]
        exact ih (by omega) (by omega)
  by_contra hnotlt
  have hle : l ≤ k := Nat.le_of_not_lt hnotlt
  have hbad := (hS_y_arc l hl hle).symm.trans hS_dl
  have h2 : ∀ z : ZMod 2, z ≠ z + 1 := by decide
  exact h2 _ hbad

/-! ### Part 3: McCuaig Case 7 Observation 3 (`H37c → H37d → K_{3,3} → False`) -/

/-- **McCuaig Case 7, Observation 3 (`H37c → H37d → K_{3,3}`):**
If `G` is Pfaffian with `G.adj u₁ w₁.1`, `H = bicBothGraph G ...` is a brace with PM `pm`
satisfying `pm x = y`, and `P, Q : DirPath H pm` are disjoint `(x, y)`-paths (avoiding `x`)
with `P` having `(x1, y2)` endpoints and `Q` having `(x2, y1)` endpoints, then `False`. -/
theorem not_pfaffian_bicBoth_H37c
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (hu1w1 : G.adj u₁ w₁.1)
    (pm : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ≃ {w : {w : W // w ≠ w₀} // w ≠ w₂})
    (hpm : ∀ u, (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj u (pm u))
    (hpm_xy : pm ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ = ⟨w₁, hdegU.1⟩)
    (P Q : DirPath (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) pm)
    (hP_nox : ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∉ P.verts)
    (hQ_nox : ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∉ Q.verts)
    (hPQ_disj : ∀ u ∈ P.verts, u ∉ Q.verts)
    (hP_x1 : G.adj u₁ (pm P.head).1.1) (hP_y2 : G.adj P.last.1.1 w₂.1)
    (hQ_x2 : G.adj u₂ (pm Q.head).1.1) (hQ_y1 : G.adj Q.last.1.1 w₁.1) :
    False := by
  classical
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  change x ∉ P.verts at hP_nox; change x ∉ Q.verts at hQ_nox
  have hu01 : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
  have hdegU_del := hasDegTwoU_del_of_bicW' hdegW hdegU
  have hu1w0 : G.adj u₁ w₀ := ((hdegW.2 u₁).mpr (Or.inl rfl)).1
  have hu2w0 : G.adj u₂ w₀ := ((hdegW.2 u₂).mpr (Or.inr rfl)).1
  have hu0w1 : G.adj u₀ w₁.1 := ((hdegU_del.2 w₁.1).mpr (Or.inl rfl)).1
  have hu0w2 : G.adj u₀ w₂.1 := ((hdegU_del.2 w₂.1).mpr (Or.inr rfl)).1
  -- Step 1: Extract well-fitted ear path T from Q to P avoiding x via exists_dirPath_to_target_of_isBrace!
  have hQ_ne : Q.verts.toFinset.Nonempty := by
    rcases List.exists_mem_of_ne_nil Q.verts Q.hne with ⟨u, hu⟩
    exact ⟨u, List.mem_toFinset.mpr hu⟩
  have hP_ne : P.verts.toFinset.Nonempty := by
    rcases List.exists_mem_of_ne_nil P.verts P.hne with ⟨u, hu⟩
    exact ⟨u, List.mem_toFinset.mpr hu⟩
  have hdisj_QP : Disjoint Q.verts.toFinset P.verts.toFinset := by
    rw [Finset.disjoint_left]; intro u huQ huP
    exact hPQ_disj u (List.mem_toFinset.mp huP) (List.mem_toFinset.mp huQ)
  obtain ⟨T, hT_hd, hT_last, hT_len, hT_int⟩ := exists_dirPath_to_target_of_isBrace hHbr pm hpm
    Q.verts.toFinset P.verts.toFinset x hQ_ne hdisj_QP
    (by rw [List.mem_toFinset]; exact hQ_nox) (by rw [List.mem_toFinset]; exact hP_nox) hP_ne
  have hT_hd_Q : T.head ∈ Q.verts := List.mem_toFinset.mp hT_hd
  have hT_last_P : T.last ∈ P.verts := List.mem_toFinset.mp hT_last
  -- Step 2: Lift pm to pmG : U ≃ W with pmG u₀ = w₂.1, pmG u₁ = w₁.1, pmG u₂ = w₀!
  have hH_adj_G : ∀ (u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
      (w : {w : {w : W // w ≠ w₀} // w ≠ w₂}),
      u ≠ x → w ≠ y → H.adj u w → G.adj u.1.1 w.1.1 := by
    intro u w hux hwy hadjH
    have hu1 : u.1.1 ≠ u₁ := fun h ↦ hux (Subtype.ext (Subtype.ext h))
    have hw1 : w.1.1 ≠ w₁.1 := fun h ↦ hwy (Subtype.ext (Subtype.ext h))
    simp only [H, bicBothGraph, bicontractU, bicontractW, deleteEdge, BipGraph.dual] at hadjH
    have hne_w : w.1 ≠ w₁ := fun h ↦ hw1 (congrArg Subtype.val h)
    have hne_u : u.1.1 ≠ u₁ := hu1
    simp only [hne_w, hne_u, ↓reduceIte] at hadjH
    exact hadjH.1
  let pmG_fun : U → W := fun u ↦
    if h2 : u = u₂ then w₀
    else if h0 : u = u₀ then w₂.1
    else if h1 : u = u₁ then w₁.1
    else (pm ⟨⟨u, h2⟩, fun h ↦ h0 (congrArg Subtype.val h)⟩).1.1
  let pmG_inv : W → U := fun w ↦
    if h0 : w = w₀ then u₂
    else if h2 : w = w₂.1 then u₀
    else if h1 : w = w₁.1 then u₁
    else (pm.symm ⟨⟨w, h0⟩, fun h ↦ h2 (congrArg Subtype.val h)⟩).1.1
  have hpmG_left : Function.LeftInverse pmG_inv pmG_fun := by
    intro u
    dsimp [pmG_fun, pmG_inv]
    by_cases h2 : u = u₂
    · subst h2; simp
    · by_cases h0 : u = u₀
      · subst h0; simp [h2, w₂.2]
      · by_cases h1 : u = u₁
        · subst h1; simp [h2, h0, w₁.2, show w₁.1 ≠ w₂.1 from fun h ↦ hdegU.1 (Subtype.ext h)]
        · simp only [h2, h0, h1, ↓reduceDIte, ↓reduceIte]
          let uH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u, h2⟩, fun h ↦ h0 (congrArg Subtype.val h)⟩
          have huH_ne : uH ≠ x := fun h ↦ h1 (congrArg (fun z : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ z.1.1) h)
          have hpm_ne : pm uH ≠ y := fun h ↦ huH_ne (pm.injective (h.trans hpm_xy.symm))
          have hw0 : (pm uH).1.1 ≠ w₀ := (pm uH).1.2
          have hw2 : (pm uH).1.1 ≠ w₂.1 := fun h ↦ (pm uH).2 (Subtype.ext h)
          have hw1 : (pm uH).1.1 ≠ w₁.1 := fun h ↦ hpm_ne (Subtype.ext (Subtype.ext h))
          dsimp only [uH] at hw0 hw2 hw1; simp only [hw0, hw2, hw1, ↓reduceDIte, ↓reduceIte]
          have hsub : (⟨⟨(pm uH).1.1, hw0⟩, fun h ↦ hw2 (congrArg Subtype.val h)⟩ :
              {w : {w : W // w ≠ w₀} // w ≠ w₂}) = pm uH := rfl
          rw [hsub, Equiv.symm_apply_apply]
  have hpmG_right : Function.RightInverse pmG_inv pmG_fun := by
    intro w
    dsimp [pmG_fun, pmG_inv]
    by_cases h0 : w = w₀
    · subst h0; simp
    · by_cases h2 : w = w₂.1
      · subst h2; simp [h0, hu₀]
      · by_cases h1 : w = w₁.1
        · subst h1; simp [h0, h2, hdegW.1, hu01.symm]
        · simp only [h0, h2, h1, ↓reduceDIte, ↓reduceIte]
          let wH : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨⟨w, h0⟩, fun h ↦ h2 (congrArg Subtype.val h)⟩
          have hwH_ne : wH ≠ y := fun h ↦ h1 (congrArg (fun z : {w : {w : W // w ≠ w₀} // w ≠ w₂} ↦ z.1.1) h)
          have hs_ne : pm.symm wH ≠ x := fun h ↦ hwH_ne (by have h' := congrArg pm h; rw [Equiv.apply_symm_apply, hpm_xy] at h'; exact h')
          have hu2 : (pm.symm wH).1.1 ≠ u₂ := (pm.symm wH).1.2
          have hu0 : (pm.symm wH).1.1 ≠ u₀ := fun h ↦ (pm.symm wH).2 (Subtype.ext h)
          have hu1 : (pm.symm wH).1.1 ≠ u₁ := fun h ↦ hs_ne (Subtype.ext (Subtype.ext h))
          dsimp only [wH] at hu2 hu0 hu1; simp only [hu2, hu0, hu1, ↓reduceDIte, ↓reduceIte]
          have hsub : (⟨⟨(pm.symm wH).1.1, hu2⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩ :
              {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) = pm.symm wH := rfl
          rw [hsub, Equiv.apply_symm_apply]
  let pmG : U ≃ W := ⟨pmG_fun, pmG_inv, hpmG_left, hpmG_right⟩
  have hpmG_u0 : pmG u₀ = w₂.1 := by simp [pmG, pmG_fun, hu₀]
  have hpmG_u1 : pmG u₁ = w₁.1 := by simp [pmG, pmG_fun, hdegW.1, hu01.symm]
  have hpmG_u2 : pmG u₂ = w₀ := by simp [pmG, pmG_fun]
  have hpmG_H : ∀ (u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}), u ≠ x → pmG u.1.1 = (pm u).1.1 := by
    intro u hux
    have hu1 : u.1.1 ≠ u₁ := fun h ↦ hux (Subtype.ext (Subtype.ext h))
    have hu0 : u.1.1 ≠ u₀ := fun h ↦ u.2 (Subtype.ext h)
    simp [pmG, pmG_fun, u.1.2, hu0, hu1]
  have hpmG_adj : ∀ u, G.adj u (pmG u) := by
    intro u
    by_cases h2 : u = u₂
    · subst h2; rw [hpmG_u2]; exact hu2w0
    · by_cases h0 : u = u₀
      · subst h0; rw [hpmG_u0]; exact hu0w2
      · by_cases h1 : u = u₁
        · subst h1; rw [hpmG_u1]; exact hu1w1
        · let uH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u, h2⟩, fun h ↦ h0 (congrArg Subtype.val h)⟩
          have huH_ne : uH ≠ x := fun h ↦ h1 (congrArg (fun z : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ z.1.1) h)
          have hpm_ne : pm uH ≠ y := fun h ↦ huH_ne (pm.injective (h.trans hpm_xy.symm))
          rw [show pmG u = (pm uH).1.1 from hpmG_H uH huH_ne]
          exact hH_adj_G uH (pm uH) huH_ne hpm_ne (hpm uH)
  -- Step 3: Split P at T.last (idxP) and Q at T.head (idxQ)
  obtain ⟨idxP, hidxP_lt, hidxP_eq⟩ := List.getElem_of_mem hT_last_P
  obtain ⟨idxQ, hidxQ_lt, hidxQ_eq⟩ := List.getElem_of_mem hT_hd_Q
  let liftU : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} → U := fun u ↦ u.1.1
  have hliftU_inj : Function.Injective liftU := fun a b h ↦ Subtype.ext (Subtype.ext h)
  let fU : Fin 3 → U := ![u₀, u₁, T.head.1.1]
  let fW : Fin 3 → W := ![(pm T.last).1.1, w₁.1, w₀]
  have hThd_ne_x : T.head ≠ x := fun h ↦ hQ_nox (by rw [← h]; exact hT_hd_Q)
  have hTlast_ne_x : T.last ≠ x := fun h ↦ hP_nox (by rw [← h]; exact hT_last_P)
  have hfU_inj : Function.Injective fU := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [fU] at hab ⊢
    · exact absurd hab hu01
    · exact absurd hab.symm (fun h ↦ T.head.2 (Subtype.ext h))
    · exact absurd hab.symm hu01
    · exact absurd hab.symm (fun h ↦ hThd_ne_x (Subtype.ext (Subtype.ext h)))
    · exact absurd hab (fun h ↦ T.head.2 (Subtype.ext h))
    · exact absurd hab (fun h ↦ hThd_ne_x (Subtype.ext (Subtype.ext h)))
  have hfW_inj : Function.Injective fW := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [fW] at hab ⊢
    · exact absurd (Subtype.ext (Subtype.ext hab)) (fun h ↦ hTlast_ne_x (pm.injective (h.trans hpm_xy.symm)))
    · exact absurd hab (pm T.last).1.2
    · exact absurd (Subtype.ext (Subtype.ext hab.symm)) (fun h ↦ hTlast_ne_x (pm.injective (h.trans hpm_xy.symm)))
    · exact absurd hab w₁.2
    · exact absurd hab.symm (pm T.last).1.2
    · exact absurd hab.symm w₁.2
  -- Define the 3 MatchedChains and 6 AltChains!
  let M0 : List U := ((P.verts.drop idxP).reverse).map liftU
  let M2 : List U := ((Q.verts.take idxQ).reverse).map liftU ++ [u₂]
  let L10 : List U := (P.verts.take idxP).map liftU
  let L20 : List U := (T.verts.tail.dropLast).map liftU
  let L21 : List U := (Q.verts.drop (idxQ + 1)).map liftU
  let M_int : Fin 3 → List U := ![M0, [], M2]
  let Ls : Fin 3 → Fin 3 → List U := fun i j ↦
    if i = 1 ∧ j = 0 then L10
    else if i = 2 ∧ j = 0 then L20
    else if i = 2 ∧ j = 1 then L21
    else []
  -- Helper for H-edge to G-edge on DirPaths avoiding x
  have hdp_adj_G : ∀ (D : DirPath H pm) (hnox : x ∉ D.verts) (k : ℕ) (hk : k + 1 < D.verts.length),
      G.adj (D.verts[k]'(by omega)).1.1 (pmG (D.verts[k + 1]'hk).1.1) := by
    intro D hnox k hk
    have hne1 : D.verts[k]'(by omega) ≠ x := fun h ↦ hnox (h ▸ List.getElem_mem (by omega))
    have hne2 : D.verts[k + 1]'hk ≠ x := fun h ↦ hnox (h ▸ List.getElem_mem hk)
    rw [hpmG_H _ hne2]
    exact hH_adj_G _ _ hne1 (fun h ↦ hne2 (pm.injective (h.trans hpm_xy.symm))) (D.hstep k hk)
  -- Verify M_int 0 : MatchedChain G pmG u₀ (pm T.last).1.1 M0
  have hM0 : MatchedChain G pmG u₀ (pm T.last).1.1 M0 := by
    have hlen : M0.length = P.verts.length - idxP := by simp [M0]
    have hpos : 0 < M0.length := by omega
    refine ⟨(List.nodup_reverse.mpr (P.hnodup.sublist (List.drop_sublist idxP P.verts))).map hliftU_inj,
      fun h ↦ by omega, ?_, ?_, ?_⟩
    · intro h
      have hget : M0[0]'h = P.last.1.1 := by
        simp only [M0, liftU, List.getElem_map, List.getElem_reverse, List.getElem_drop, List.length_drop]
        have heq : idxP + (P.verts.length - idxP - 1 - 0) = P.verts.length - 1 := by omega
        simp only [heq, DirPath.last, List.getLast_eq_getElem]
      rw [hget, hpmG_u0]; exact hP_y2
    · intro k hk
      have hget1 : M0[k + 1]'hk = (P.verts[P.verts.length - 1 - (k + 1)]'(by omega)).1.1 := by
        simp only [M0, liftU, List.getElem_map, List.getElem_reverse, List.getElem_drop, List.length_drop]
        congr 1; congr 1; congr 1; omega
      have hget0 : M0[k]'(by omega) = (P.verts[P.verts.length - 1 - k]'(by omega)).1.1 := by
        simp only [M0, liftU, List.getElem_map, List.getElem_reverse, List.getElem_drop, List.length_drop]
        congr 1; congr 1; congr 1; omega
      rw [hget1, hget0]
      have h := hdp_adj_G P hP_nox (P.verts.length - 1 - (k + 1)) (by omega); exact (show pmG (P.verts[P.verts.length - 1 - (k + 1) + 1]'(by omega)).1.1 = pmG (P.verts[P.verts.length - 1 - k]'(by omega)).1.1 from congrArg (fun z : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ pmG z.1.1) (by congr 1; omega)) ▸ h
    · intro h
      have hget : M0[M0.length - 1]'(by omega) = T.last.1.1 := by
        simp only [M0, liftU, List.getElem_map, List.getElem_reverse, List.getElem_drop, List.length_drop]
        have heq : idxP + (P.verts.length - idxP - 1 - (M0.length - 1)) = idxP := by omega
        rw [show (P.verts[idxP + (P.verts.length - idxP - 1 - (M0.length - 1))]'(by omega)) = P.verts[idxP]'hidxP_lt from by congr 1, hidxP_eq]
      rw [hget, hpmG_H T.last hTlast_ne_x]
  -- Verify M_int 2 : MatchedChain G pmG T.head.1.1 w₀ M2
  have hM2 : MatchedChain G pmG T.head.1.1 w₀ M2 := by
    have hlen : M2.length = idxQ + 1 := by simp [M2, Nat.min_eq_left (le_of_lt hidxQ_lt)]
    have hnod : M2.Nodup := by
      rw [List.nodup_append]
      refine ⟨(List.nodup_reverse.mpr (Q.hnodup.sublist (List.take_sublist idxQ Q.verts))).map hliftU_inj,
        List.nodup_singleton _, fun a ha b hb heq ↦ ?_⟩
      simp only [List.mem_singleton] at hb; subst hb; subst heq
      rcases List.mem_map.mp ha with ⟨u, _, hu⟩
      exact u.1.2 hu
    refine ⟨hnod, fun h ↦ by omega, ?_, ?_, ?_⟩
    · intro h
      by_cases h0 : idxQ = 0
      · have hget : M2[0]'h = u₂ := by simp [M2, h0]
        rw [hget, hpmG_H T.head hThd_ne_x]
        have hhd : T.head = Q.head := by
          rw [← hidxQ_eq]; simp only [h0]
          exact (List.head_eq_getElem_zero Q.hne).symm
        rw [hhd]; exact hQ_x2
      · have hget : M2[0]'h = (Q.verts[idxQ - 1]'(by omega)).1.1 := by
          simp only [M2, List.getElem_append_left (by simp; omega : 0 < ((Q.verts.take idxQ).reverse.map liftU).length),
            List.getElem_map, List.getElem_reverse, List.getElem_take]
          congr 1; congr 1; simp [Nat.min_eq_left (le_of_lt hidxQ_lt)]
        rw [hget, ← hidxQ_eq]
        have h := hdp_adj_G Q hQ_nox (idxQ - 1) (by omega); exact (show pmG (Q.verts[idxQ - 1 + 1]'(by omega)).1.1 = pmG (Q.verts[idxQ]'hidxQ_lt).1.1 from congrArg (fun z : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ pmG z.1.1) (by congr 1; omega)) ▸ h
    · intro k hk
      by_cases hlast : k + 1 = idxQ
      · have hget1 : M2[k + 1]'hk = u₂ := by
          have hl : ((Q.verts.take idxQ).reverse.map liftU).length = idxQ := by
            simp [Nat.min_eq_left (le_of_lt hidxQ_lt)]
          rw [List.getElem_append_right (by omega)]
          simp [hl, hlast]
        have hget0 : M2[k]'(by omega) = Q.head.1.1 := by
          have hl : ((Q.verts.take idxQ).reverse.map liftU).length = idxQ := by
            simp [Nat.min_eq_left (le_of_lt hidxQ_lt)]
          rw [List.getElem_append_left (by omega)]
          simp only [List.getElem_map, List.getElem_reverse, List.getElem_take]
          have h0' : (Q.verts.take idxQ).length - 1 - k = 0 := by
            simp [Nat.min_eq_left (le_of_lt hidxQ_lt)]; omega
          simp only [h0', liftU]; exact congrArg liftU (List.head_eq_getElem_zero Q.hne).symm
        rw [hget1, hget0, hpmG_H Q.head (fun h ↦ hQ_nox (by rw [← h]; exact List.head_mem Q.hne))]
        exact hQ_x2
      · have hlt : k + 1 < idxQ := by omega
        have hl : ((Q.verts.take idxQ).reverse.map liftU).length = idxQ := by
          simp [Nat.min_eq_left (le_of_lt hidxQ_lt)]
        have hget1 : M2[k + 1]'hk = (Q.verts[idxQ - 1 - (k + 1)]'(by omega)).1.1 := by
          rw [List.getElem_append_left (by omega)]
          simp only [List.getElem_map, List.getElem_reverse, List.getElem_take]
          congr 1; congr 1; simp [Nat.min_eq_left (le_of_lt hidxQ_lt)]
        have hget0 : M2[k]'(by omega) = (Q.verts[idxQ - 1 - k]'(by omega)).1.1 := by
          rw [List.getElem_append_left (by omega)]
          simp only [List.getElem_map, List.getElem_reverse, List.getElem_take]
          congr 1; congr 1; simp [Nat.min_eq_left (le_of_lt hidxQ_lt)]
        rw [hget1, hget0]
        have h := hdp_adj_G Q hQ_nox (idxQ - 1 - (k + 1)) (by omega); exact (show pmG (Q.verts[idxQ - 1 - (k + 1) + 1]'(by omega)).1.1 = pmG (Q.verts[idxQ - 1 - k]'(by omega)).1.1 from congrArg (fun z : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ pmG z.1.1) (by congr 1; omega)) ▸ h
    · intro h
      have hl : ((Q.verts.take idxQ).reverse.map liftU).length = idxQ := by
        simp [Nat.min_eq_left (le_of_lt hidxQ_lt)]
      have hget : M2[M2.length - 1]'(by omega) = u₂ := by
        rw [List.getElem_append_right (by omega)]
        simp [hl, hlen]
      rw [hget, hpmG_u2]
  -- Verify L10 : AltChain G pmG u₁ (pm T.last).1.1 L10
  have hL10 : AltChain G pmG u₁ (pm T.last).1.1 L10 := by
    have hlen : L10.length = idxP := by simp [L10, Nat.min_eq_left (le_of_lt hidxP_lt)]
    refine ⟨(P.hnodup.sublist (List.take_sublist idxP P.verts)).map hliftU_inj, ?_, ?_, ?_, ?_⟩
    · intro h0
      have hidx0 : idxP = 0 := by omega
      have hhd : T.last = P.head := by
        rw [← hidxP_eq]; simp only [hidx0]
        exact (List.head_eq_getElem_zero P.hne).symm
      rw [hhd]; exact hP_x1
    · intro hpos
      have hget : L10[0]'hpos = P.head.1.1 := by
        simp only [L10, List.getElem_map, List.getElem_take, liftU]; exact congrArg liftU (List.head_eq_getElem_zero P.hne).symm
      rw [hget, hpmG_H P.head (fun h ↦ hP_nox (by rw [← h]; exact List.head_mem P.hne))]
      exact hP_x1
    · intro k hk
      simp only [L10, List.getElem_map, List.getElem_take]
      exact hdp_adj_G P hP_nox k (by omega)
    · intro hpos
      have hget : L10[L10.length - 1]'(by omega) = (P.verts[idxP - 1]'(by omega)).1.1 := by
        simp only [hlen, L10, liftU, List.getElem_map, List.getElem_take]
      rw [hget, ← hpmG_H T.last hTlast_ne_x, ← hidxP_eq]
      have h := hdp_adj_G P hP_nox (idxP - 1) (by omega); exact (show pmG (P.verts[idxP - 1 + 1]'(by omega)).1.1 = pmG (P.verts[idxP]'hidxP_lt).1.1 from congrArg (fun z : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ pmG z.1.1) (by congr 1; omega)) ▸ h
  -- Verify L20 : AltChain G pmG T.head.1.1 (pm T.last).1.1 L20
  have hT_nox : x ∉ T.verts := by
    intro hx
    rcases List.getElem_of_mem hx with ⟨k, hk, hkeq⟩
    by_cases h0 : k = 0
    · subst h0
      have : T.head = x := by
        rw [← hkeq]; exact List.head_eq_getElem_zero T.hne
      exact hThd_ne_x this
    · by_cases hlast : k = T.verts.length - 1
      · subst hlast
        have : T.last = x := by rw [← hkeq]; simp [DirPath.last, List.getLast_eq_getElem]
        exact hTlast_ne_x this
      · have hmem_int : x ∈ T.verts.tail.dropLast := by
          rw [List.mem_iff_getElem]
          refine ⟨k - 1, by simp; omega, ?_⟩
          simp [List.getElem_dropLast, List.getElem_tail, show k - 1 + 1 = k by omega, hkeq]
        exact (hT_int x hmem_int).2.2 rfl
  have hL20 : AltChain G pmG T.head.1.1 (pm T.last).1.1 L20 := by
    have hlen : L20.length = T.verts.length - 2 := by simp [L20]; omega
    refine ⟨((T.hnodup.sublist (List.tail_sublist T.verts)).sublist (List.dropLast_sublist _)).map hliftU_inj,
      ?_, ?_, ?_, ?_⟩
    · intro h0
      have hlen2 : T.verts.length = 2 := by omega
      have h := hdp_adj_G T hT_nox 0 (by omega)
      have hhd : T.verts[0]'(by omega) = T.head := by
        exact (List.head_eq_getElem_zero T.hne).symm
      have hlst : T.verts[1]'(by omega) = T.last := by
        simp [DirPath.last, List.getLast_eq_getElem, hlen2]
      rw [hhd, hlst, hpmG_H T.last hTlast_ne_x] at h; exact h
    · intro hpos
      have hget : L20[0]'hpos = (T.verts[1]'(by omega)).1.1 := by
        simp [L20, liftU, List.getElem_dropLast, List.getElem_tail]
      rw [hget]
      have h := hdp_adj_G T hT_nox 0 (by omega)
      have hhd : T.verts[0]'(by omega) = T.head := by
        exact (List.head_eq_getElem_zero T.hne).symm
      rwa [hhd] at h
    · intro k hk
      have hget0 : L20[k]'(by omega) = (T.verts[k + 1]'(by omega)).1.1 := by
        simp [L20, liftU, List.getElem_dropLast, List.getElem_tail]
      have hget1 : L20[k + 1]'hk = (T.verts[k + 2]'(by omega)).1.1 := by
        simp [L20, liftU, List.getElem_dropLast, List.getElem_tail]
      rw [hget0, hget1]
      exact hdp_adj_G T hT_nox (k + 1) (by omega)
    · intro hpos
      have hget : L20[L20.length - 1]'(by omega) = (T.verts[T.verts.length - 2]'(by omega)).1.1 := by
        simp only [hlen, L20, liftU, List.getElem_map, List.getElem_dropLast, List.getElem_tail]; congr 1; congr 1; congr 1; omega
      rw [hget, ← hpmG_H T.last hTlast_ne_x]
      have h := hdp_adj_G T hT_nox (T.verts.length - 2) (by omega)
      have hlst : T.verts[T.verts.length - 2 + 1]'(by omega) = T.last := by
        have : T.verts.length - 2 + 1 = T.verts.length - 1 := by omega
        simp [this, liftU, DirPath.last, List.getLast_eq_getElem]
      rwa [hlst] at h
  -- Verify L21 : AltChain G pmG T.head.1.1 w₁.1 L21
  have hL21 : AltChain G pmG T.head.1.1 w₁.1 L21 := by
    have hlen : L21.length = Q.verts.length - (idxQ + 1) := by simp [L21]
    refine ⟨(Q.hnodup.sublist (List.drop_sublist (idxQ + 1) Q.verts)).map hliftU_inj, ?_, ?_, ?_, ?_⟩
    · intro h0
      have hlast : idxQ = Q.verts.length - 1 := by omega
      have : T.head = Q.last := by rw [← hidxQ_eq]; simp [hlast, DirPath.last, List.getLast_eq_getElem]
      rw [this]; exact hQ_y1
    · intro hpos
      have hget : L21[0]'hpos = (Q.verts[idxQ + 1]'(by omega)).1.1 := by
        simp [L21, liftU, List.getElem_drop]
      rw [hget, ← hidxQ_eq]
      exact hdp_adj_G Q hQ_nox idxQ (by omega)
    · intro k hk
      simp only [L21, List.getElem_map, List.getElem_drop]
      exact hdp_adj_G Q hQ_nox (idxQ + 1 + k) (by omega)
    · intro hpos
      have hget : L21[L21.length - 1]'(by omega) = Q.last.1.1 := by
        simp only [hlen, L21, liftU, List.getElem_map, List.getElem_drop]
        have heq : idxQ + 1 + (Q.verts.length - (idxQ + 1) - 1) = Q.verts.length - 1 := by omega
        rw [show Q.verts[idxQ + 1 + (Q.verts.length - (idxQ + 1) - 1)]'(by omega) = Q.verts[Q.verts.length - 1]'(by omega) from by congr 1]
        simp [DirPath.last, List.getLast_eq_getElem]
      rw [hget]; exact hQ_y1
  -- Helper membership facts for disjointness
  have hmem_M0 : ∀ v ∈ M0, ∃ (r : ℕ) (hr : r < P.verts.length), idxP ≤ r ∧ v = (P.verts[r]'hr).1.1 := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
    rw [List.mem_reverse] at hu
    rcases List.getElem_of_mem hu with ⟨t, ht, hteq⟩
    rw [List.getElem_drop] at hteq
    exact ⟨idxP + t, by simp at ht; omega, by omega, congrArg liftU hteq.symm⟩
  have hmem_L10 : ∀ v ∈ L10, ∃ (r : ℕ) (hr : r < P.verts.length), r < idxP ∧ v = (P.verts[r]'hr).1.1 := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
    rcases List.getElem_of_mem hu with ⟨t, ht, hteq⟩
    rw [List.getElem_take] at hteq
    exact ⟨t, by simp at ht; omega, by simp at ht; omega, congrArg liftU hteq.symm⟩
  have hmem_M2 : ∀ v ∈ M2, v = u₂ ∨ ∃ (r : ℕ) (hr : r < Q.verts.length), r < idxQ ∧ v = (Q.verts[r]'hr).1.1 := by
    intro v hv
    rcases List.mem_append.mp hv with h1 | h2
    · right
      rcases List.mem_map.mp h1 with ⟨u, hu, rfl⟩
      rw [List.mem_reverse] at hu
      rcases List.getElem_of_mem hu with ⟨t, ht, hteq⟩
      rw [List.getElem_take] at hteq
      exact ⟨t, by simp at ht; omega, by simp at ht; omega, congrArg liftU hteq.symm⟩
    · exact Or.inl (List.mem_singleton.mp h2)
  have hmem_L21 : ∀ v ∈ L21, ∃ (r : ℕ) (hr : r < Q.verts.length), idxQ < r ∧ v = (Q.verts[r]'hr).1.1 := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
    rcases List.getElem_of_mem hu with ⟨t, ht, hteq⟩
    rw [List.getElem_drop] at hteq
    exact ⟨idxQ + 1 + t, by simp at ht; omega, by omega, congrArg liftU hteq.symm⟩
  have hmem_L20 : ∀ v ∈ L20, ∃ u ∈ T.verts.tail.dropLast, v = u.1.1 := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
    exact ⟨u, hu, rfl⟩
  have hP_ne_fU : ∀ r (hr : r < P.verts.length), (P.verts[r]'hr).1.1 ∉ Set.range fU := by
    intro r hr ⟨a, ha⟩
    fin_cases a <;> simp [fU] at ha
    · exact (P.verts[r]'hr).2 (Subtype.ext ha.symm)
    · exact hP_nox (by have h : P.verts[r]'hr = x := Subtype.ext (Subtype.ext ha.symm); rw [← h]; exact List.getElem_mem hr)
    · exact hPQ_disj (P.verts[r]'hr) (List.getElem_mem hr) (hliftU_inj ha.symm ▸ hT_hd_Q)
  have hQ_ne_fU : ∀ r (hr : r < Q.verts.length), r ≠ idxQ → (Q.verts[r]'hr).1.1 ∉ Set.range fU := by
    intro r hr hne ⟨a, ha⟩
    fin_cases a <;> simp [fU] at ha
    · exact (Q.verts[r]'hr).2 (Subtype.ext ha.symm)
    · exact hQ_nox (by have h : Q.verts[r]'hr = x := Subtype.ext (Subtype.ext ha.symm); rw [← h]; exact List.getElem_mem hr)
    · exact hne ((List.Nodup.getElem_inj_iff Q.hnodup).mp (hliftU_inj ha.symm |>.trans hidxQ_eq.symm))
  have hT_ne_fU : ∀ u ∈ T.verts.tail.dropLast, u.1.1 ∉ Set.range fU := by
    intro u hu ⟨a, ha⟩
    fin_cases a <;> simp [fU] at ha
    · exact u.2 (Subtype.ext ha.symm)
    · exact (hT_int u hu).2.2 (Subtype.ext (Subtype.ext ha.symm))
    · exact (hT_int u hu).1 (List.mem_toFinset.mpr (hliftU_inj ha.symm ▸ hT_hd_Q))
  have hu2_ne_fU : u₂ ∉ Set.range fU := by
    rintro ⟨a, ha⟩
    fin_cases a <;> simp [fU] at ha
    · exact hu₀ ha
    · exact hdegW.1 ha
    · exact T.head.1.2 ha
  -- Apply not_pfaffian_of_k33_bisubdivision!
  refine not_pfaffian_of_k33_bisubdivision
    ((M_int 0).length + (M_int 1).length + (M_int 2).length)
    hpf pmG hpmG_adj fU fW hfU_inj hfW_inj M_int ?_ Ls ?_ ?_ ?_ ?_ ?_ ?_ rfl
  · intro i; fin_cases i <;> dsimp [M_int, fU, fW]
    · exact hM0
    · exact ⟨List.nodup_nil, fun _ ↦ hpmG_u1, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
    · exact hM2
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp [Ls, fU, fW] at hij ⊢
    · exact ⟨List.nodup_nil, fun _ ↦ hu0w1, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
    · exact ⟨List.nodup_nil, fun _ ↦ hadj, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
    · exact hL10
    · exact ⟨List.nodup_nil, fun _ ↦ hu1w0, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
    · exact hL20
    · exact hL21
  · intro i v hv; fin_cases i <;> simp [M_int] at hv
    · rcases hmem_M0 v hv with ⟨r, hr, _, rfl⟩; exact hP_ne_fU r hr
    · rcases hmem_M2 v hv with rfl | ⟨r, hr, hlt, rfl⟩
      · exact hu2_ne_fU
      · exact hQ_ne_fU r hr (by omega)
  · intro i j hij v hv; fin_cases i <;> fin_cases j <;> simp [Ls] at hij hv
    · rcases hmem_L10 v hv with ⟨r, hr, _, rfl⟩; exact hP_ne_fU r hr
    · rcases hmem_L20 v hv with ⟨u, hu, rfl⟩; exact hT_ne_fU u hu
    · rcases hmem_L21 v hv with ⟨r, hr, hgt, rfl⟩; exact hQ_ne_fU r hr (by omega)
  · intro i j hij v h1 h2; fin_cases i <;> fin_cases j <;> simp [M_int] at hij h1 h2
    · rcases hmem_M0 v h1 with ⟨r1, hr1, _, rfl⟩
      rcases hmem_M2 _ h2 with hu2 | ⟨r2, hr2, _, heq⟩
      · exact (P.verts[r1]'hr1).1.2 hu2
      · exact hPQ_disj _ (List.getElem_mem hr1) (hliftU_inj heq ▸ List.getElem_mem hr2)
    · rcases hmem_M0 v h2 with ⟨r1, hr1, _, rfl⟩
      rcases hmem_M2 _ h1 with hu2 | ⟨r2, hr2, _, heq⟩
      · exact (P.verts[r1]'hr1).1.2 hu2
      · exact hPQ_disj _ (List.getElem_mem hr1) (hliftU_inj heq ▸ List.getElem_mem hr2)
  · intro i j k hjk v h1 h2
    have hL_cases : ∀ a b, v ∈ Ls a b → (a = 1 ∧ b = 0 ∧ v ∈ L10) ∨ (a = 2 ∧ b = 0 ∧ v ∈ L20) ∨ (a = 2 ∧ b = 1 ∧ v ∈ L21) := by
      intro a b hv; dsimp [Ls] at hv; split_ifs at hv with hA hB hC
      · exact Or.inl ⟨hA.1, hA.2, hv⟩
      · exact Or.inr (Or.inl ⟨hB.1, hB.2, hv⟩)
      · exact Or.inr (Or.inr ⟨hC.1, hC.2, hv⟩)
      · simp at hv
    rcases hL_cases j k h2 with ⟨rfl, rfl, h2⟩ | ⟨rfl, rfl, h2⟩ | ⟨rfl, rfl, h2⟩ <;>
    (fin_cases i <;> simp [M_int] at h1)
    · rcases hmem_M0 v h1 with ⟨r1, hr1, hge, rfl⟩
      rcases hmem_L10 _ h2 with ⟨r2, hr2, hlt, heq⟩
      have := (List.Nodup.getElem_inj_iff P.hnodup).mp (hliftU_inj heq); omega
    · rcases hmem_L10 v h2 with ⟨r1, hr1, _, rfl⟩
      rcases hmem_M2 _ h1 with hu2 | ⟨r2, hr2, _, heq⟩
      · exact (P.verts[r1]'hr1).1.2 hu2
      · exact hPQ_disj _ (List.getElem_mem hr1) (hliftU_inj heq ▸ List.getElem_mem hr2)
    · rcases hmem_M0 v h1 with ⟨r1, hr1, _, rfl⟩
      rcases hmem_L20 _ h2 with ⟨u, hu, heq⟩
      exact (hT_int u hu).2.1 (List.mem_toFinset.mpr (by rw [← hliftU_inj heq]; exact List.getElem_mem hr1))
    · rcases hmem_L20 v h2 with ⟨u, hu, rfl⟩
      rcases hmem_M2 _ h1 with hu2 | ⟨r2, hr2, _, heq⟩
      · exact u.1.2 hu2
      · exact (hT_int u hu).1 (List.mem_toFinset.mpr (by rw [hliftU_inj heq]; exact List.getElem_mem hr2))
    · rcases hmem_M0 v h1 with ⟨r1, hr1, _, rfl⟩
      rcases hmem_L21 _ h2 with ⟨r2, hr2, _, heq⟩
      exact hPQ_disj _ (List.getElem_mem hr1) (hliftU_inj heq ▸ List.getElem_mem hr2)
    · rcases hmem_L21 v h2 with ⟨r1, hr1, hgt, rfl⟩
      rcases hmem_M2 _ h1 with hu2 | ⟨r2, hr2, hlt, heq⟩
      · exact (Q.verts[r1]'hr1).1.2 hu2
      · have := (List.Nodup.getElem_inj_iff Q.hnodup).mp (hliftU_inj heq); omega
  · intro i₁ j₁ i₂ j₂ h1ne h2ne hpair v h1 h2
    have hL_cases : ∀ i j, v ∈ Ls i j → (i = 1 ∧ j = 0 ∧ v ∈ L10) ∨ (i = 2 ∧ j = 0 ∧ v ∈ L20) ∨ (i = 2 ∧ j = 1 ∧ v ∈ L21) := by
      intro i j hv; dsimp [Ls] at hv; split_ifs at hv with hA hB hC
      · exact Or.inl ⟨hA.1, hA.2, hv⟩
      · exact Or.inr (Or.inl ⟨hB.1, hB.2, hv⟩)
      · exact Or.inr (Or.inr ⟨hC.1, hC.2, hv⟩)
      · simp at hv
    rcases hL_cases i₁ j₁ h1 with ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ <;>
    rcases hL_cases i₂ j₂ h2 with ⟨rfl, rfl, h2⟩ | ⟨rfl, rfl, h2⟩ | ⟨rfl, rfl, h2⟩ <;>
    try exact absurd rfl hpair
    · rcases hmem_L10 v h1 with ⟨r1, hr1, _, rfl⟩
      rcases hmem_L20 _ h2 with ⟨u, hu, heq⟩
      exact (hT_int u hu).2.1 (List.mem_toFinset.mpr (hliftU_inj heq.symm ▸ List.getElem_mem hr1))
    · rcases hmem_L10 v h1 with ⟨r1, hr1, _, rfl⟩
      rcases hmem_L21 _ h2 with ⟨r2, hr2, _, heq⟩
      exact hPQ_disj _ (List.getElem_mem hr1) (hliftU_inj heq ▸ List.getElem_mem hr2)
    · rcases hmem_L20 v h1 with ⟨u, hu, rfl⟩
      rcases hmem_L10 _ h2 with ⟨r1, hr1, _, heq⟩
      exact (hT_int u hu).2.1 (List.mem_toFinset.mpr (hliftU_inj heq ▸ List.getElem_mem hr1))
    · rcases hmem_L20 v h1 with ⟨u, hu, rfl⟩
      rcases hmem_L21 _ h2 with ⟨r2, hr2, _, heq⟩
      exact (hT_int u hu).1 (List.mem_toFinset.mpr (by rw [hliftU_inj heq]; exact List.getElem_mem hr2))
    · rcases hmem_L21 v h1 with ⟨r1, hr1, _, rfl⟩
      rcases hmem_L10 _ h2 with ⟨r2, hr2, _, heq⟩
      exact hPQ_disj _ (List.getElem_mem hr2) (hliftU_inj heq.symm ▸ List.getElem_mem hr1)
    · rcases hmem_L21 v h1 with ⟨r1, hr1, _, rfl⟩
      rcases hmem_L20 _ h2 with ⟨u, hu, heq⟩
      exact (hT_int u hu).1 (List.mem_toFinset.mpr (by rw [← hliftU_inj heq]; exact List.getElem_mem hr1))

end Case7Part2

end MathLean.Erdos151.D5.BicBoth

-- === Merged from hbicBoth_caseB_case7_part3.lean ===
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000

/-!
# D5 Case B — Case 7 Part 3: Lemma 51, Observation 2, Crossing (H38f), & Same-Color (H39b)

This module proves:
1. `case7_lemma51`: McCuaig Lemma 51 (two disjoint `pm`-alternating `(x, y)`-paths from `z_i, z_j`).
2. `dirPath_splice_suffix` & `dirPath_splice_prefix`: clean `DirPath` splicing helpers.
3. `case7_obs2_shift_i`, `case7_obs2_shift_j`, `case7_obs2_shift_k`, `case7_obs2_shift_l`:
   McCuaig Observation 2 (boundary shifts to `1` and `m_x - 1` / `m_y - 1`).
4. `hbicBoth_case7_crossing`: Subcase 7.2b (`H38f → H37c → False`).
5. `hbicBoth_case7_same_two`: Subcase 7.3 (`H39b → H37c → False`).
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
open MathLean.Erdos151.D5.BicWCaseB

section Case7Part3

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-! ### Part 1: McCuaig Lemma 51 (via `exists_two_disjoint_dirPaths_in`) -/

/-- **McCuaig Lemma 51 for Case 7:**
In a brace `H` with PM `pm` satisfying `pm x = y`, for any two distinct `z_i, z_j ∈ W`
(both `≠ y`, both adjacent to `x`), there exist disjoint `P, Q : DirPath H pm` avoiding `x`
with `pm P.head = z_i`, `pm Q.head = z_j`, `H.adj P.last y`, and `H.adj Q.last y`. -/
lemma case7_lemma51 {H : BipGraph U W} (hHbr : H.IsBrace)
    (pm : U ≃ W) (x : U) (y : W) (hpm_xy : pm x = y)
    (z_i z_j : W) (hzi_ne : z_i ≠ y) (hzj_ne : z_j ≠ y) (hz_ne : z_i ≠ z_j)
    (hxi : H.adj x z_i) (hxj : H.adj x z_j) :
    ∃ (P Q : DirPath H pm),
      x ∉ P.verts ∧ x ∉ Q.verts ∧
      (∀ u ∈ P.verts, u ∉ Q.verts) ∧
      pm P.head = z_i ∧ H.adj P.last y ∧
      pm Q.head = z_j ∧ H.adj Q.last y := by
  classical
  let u_i : U := pm.symm z_i
  let u_j : U := pm.symm z_j
  have hui_x : u_i ≠ x := fun h ↦ hzi_ne (by rw [← hpm_xy, ← h]; exact (Equiv.apply_symm_apply pm z_i).symm)
  have huj_x : u_j ≠ x := fun h ↦ hzj_ne (by rw [← hpm_xy, ← h]; exact (Equiv.apply_symm_apply pm z_j).symm)
  have huij : u_i ≠ u_j := fun h ↦ hz_ne (pm.symm.injective h)
  obtain ⟨P₁, P₂, hP1h, hP1l, _, hP2h, hP2l, _, hdisj⟩ :=
    exists_two_disjoint_dirPaths_in hHbr pm u_i u_j x hui_x huj_x huij
  have dropLast_path : ∀ (D : DirPath H pm) (a : U), D.head = a → D.last = x → a ≠ x →
      ∃ D' : DirPath H pm,
        D'.verts = D.verts.dropLast ∧ D'.head = a ∧ H.adj D'.last y ∧ x ∉ D'.verts := by
    intro D a hDh hDl hax
    have hlen2 : 2 ≤ D.verts.length := by
      by_contra hlt
      have hlen1 : D.verts.length = 1 := by
        have := List.length_pos_of_ne_nil D.hne; omega
      have h1 : D.head = D.last := by
        rw [DirPath.head, DirPath.last, List.head_eq_getElem_zero D.hne, List.getLast_eq_getElem]
        congr 1; omega
      exact hax (hDh.symm.trans (h1.trans hDl))
    have hne' : D.verts.dropLast ≠ [] := by
      intro hemp; have := congrArg List.length hemp; simp at this; omega
    let D' : DirPath H pm :=
      { verts := D.verts.dropLast
        hne := hne'
        hnodup := D.hnodup.sublist (List.dropLast_sublist _)
        hstep := fun k hk ↦ by
          have hk' : k + 1 < D.verts.length := by simp at hk; omega
          simpa [List.getElem_dropLast] using D.hstep k hk' }
    refine ⟨D', rfl, ?_, ?_, ?_⟩
    · rw [DirPath.head, List.head_eq_getElem_zero hne']
      simp only [D', List.getElem_dropLast]
      rw [← List.head_eq_getElem_zero D.hne]; exact hDh
    · have hlst : D'.last = D.verts[D.verts.length - 2]'(by omega) := by
        rw [DirPath.last, List.getLast_eq_getElem]
        simp only [D', List.getElem_dropLast, List.length_dropLast]
        congr 1
      rw [hlst, ← hpm_xy, ← hDl, DirPath.last, List.getLast_eq_getElem]
      have h := D.hstep (D.verts.length - 2) (by omega)
      exact (show pm (D.verts[D.verts.length - 2 + 1]'(by omega)) = pm (D.verts[D.verts.length - 1]'(by omega)) from
        congrArg pm (by congr 1; omega)) ▸ h
    · intro hx
      rcases List.getElem_of_mem hx with ⟨k, hk, hkeq⟩
      simp only [D', List.length_dropLast, List.getElem_dropLast] at hk hkeq
      have hx_last : D.verts[D.verts.length - 1]'(by omega) = x := by
        rw [← hDl, DirPath.last, List.getLast_eq_getElem]
      have := (List.Nodup.getElem_inj_iff D.hnodup).mp (hkeq.trans hx_last.symm)
      omega
  obtain ⟨P, hPv, hPh, hPl, hPnox⟩ := dropLast_path P₁ u_i hP1h hP1l hui_x
  obtain ⟨Q, hQv, hQh, hQl, hQnox⟩ := dropLast_path P₂ u_j hP2h hP2l huj_x
  refine ⟨P, Q, hPnox, hQnox, ?_, ?_, hPl, ?_, hQl⟩
  · intro u huP huQ
    have h1 : u ∈ P₁.verts := (List.dropLast_sublist _).subset (hPv ▸ huP)
    have h2 : u ∈ P₂.verts := (List.dropLast_sublist _).subset (hQv ▸ huQ)
    exact hPnox ((hdisj u h1 h2) ▸ huP)
  · rw [hPh]; exact Equiv.apply_symm_apply pm z_i
  · rw [hQh]; exact Equiv.apply_symm_apply pm z_j

/-! ### Part 2: `DirPath` Suffix Splicing & Truncation Helpers -/

/-- Truncate a `DirPath` `P` to its suffix starting at `z ∈ P.verts`. -/
lemma dirPath_suffix_from {H : BipGraph U W} {pm : U ≃ W}
    (P : DirPath H pm) (z : U) (hz : z ∈ P.verts) :
    ∃ P' : DirPath H pm,
      P'.head = z ∧ P'.last = P.last ∧ ∀ u ∈ P'.verts, u ∈ P.verts := by
  obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem hz
  have hne' : P.verts.drop idx ≠ [] := by
    intro hemp; have := congrArg List.length hemp; simp at this; omega
  let P' : DirPath H pm :=
    { verts := P.verts.drop idx
      hne := hne'
      hnodup := P.hnodup.sublist (List.drop_sublist idx P.verts)
      hstep := fun k hk ↦ by
        simp only [List.length_drop] at hk
        simp only [List.getElem_drop]
        exact P.hstep (idx + k) (by omega) }
  refine ⟨P', ?_, ?_, fun u hu ↦ (List.drop_sublist idx P.verts).subset hu⟩
  · rw [DirPath.head, List.head_eq_getElem_zero hne']
    simp [P', hidx_eq]
  · rw [DirPath.last, List.getLast_eq_getElem, DirPath.last, List.getLast_eq_getElem]
    simp only [P', List.getElem_drop, List.length_drop]
    congr 1; omega

/-- Truncate a `DirPath` `P` to its prefix ending at `z ∈ P.verts`. -/
lemma dirPath_prefix_to {H : BipGraph U W} {pm : U ≃ W}
    (P : DirPath H pm) (z : U) (hz : z ∈ P.verts) :
    ∃ P' : DirPath H pm,
      P'.head = P.head ∧ P'.last = z ∧ ∀ u ∈ P'.verts, u ∈ P.verts := by
  obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem hz
  have hne' : P.verts.take (idx + 1) ≠ [] := by
    intro hemp; have := congrArg List.length hemp; simp [Nat.min_eq_left (by omega : idx + 1 ≤ P.verts.length)] at this
  let P' : DirPath H pm :=
    { verts := P.verts.take (idx + 1)
      hne := hne'
      hnodup := P.hnodup.sublist (List.take_sublist (idx + 1) P.verts)
      hstep := fun k hk ↦ by
        simp only [List.length_take, Nat.min_eq_left (by omega : idx + 1 ≤ P.verts.length)] at hk
        simp only [List.getElem_take]
        exact P.hstep k (by omega) }
  refine ⟨P', ?_, ?_, fun u hu ↦ (List.take_sublist (idx + 1) P.verts).subset hu⟩
  · rw [DirPath.head, List.head_eq_getElem_zero hne', DirPath.head, List.head_eq_getElem_zero P.hne]
    simp [P']
  · rw [DirPath.last, List.getLast_eq_getElem]
    simp only [P', List.getElem_take, List.length_take, Nat.min_eq_left (by omega : idx + 1 ≤ P.verts.length)]
    simpa using hidx_eq

/-- Splice `R` (whose last vertex lies in `P.verts` and whose `dropLast` is disjoint from `P.verts`)
onto the suffix of `P` starting at `R.last`. -/
lemma dirPath_splice_suffix {H : BipGraph U W} {pm : U ≃ W}
    (R P : DirPath H pm) (hRlast : R.last ∈ P.verts)
    (hR_disj : ∀ u ∈ R.verts.dropLast, u ∉ P.verts) :
    ∃ P' : DirPath H pm,
      P'.head = R.head ∧ P'.last = P.last ∧
      ∀ u ∈ P'.verts, u ∈ R.verts.dropLast ∨ u ∈ P.verts := by
  obtain ⟨P_suf, hPsh, hPsl, hPs_sub⟩ := dirPath_suffix_from P R.last hRlast
  let L : List U := R.verts.dropLast ++ P_suf.verts
  have hLne : L ≠ [] := fun h ↦ P_suf.hne (List.append_eq_nil_iff.mp h).2
  have hLnod : L.Nodup := by
    rw [List.nodup_append]
    refine ⟨R.hnodup.sublist (List.dropLast_sublist _), P_suf.hnodup, fun a ha b hb heq ↦ ?_⟩
    exact hR_disj a ha (heq ▸ hPs_sub b hb)
  have hRlen : 1 ≤ R.verts.length := List.length_pos_of_ne_nil R.hne
  have hdl_len : R.verts.dropLast.length = R.verts.length - 1 := List.length_dropLast
  let P' : DirPath H pm :=
    { verts := L
      hne := hLne
      hnodup := hLnod
      hstep := fun k hk ↦ by
        by_cases h1 : k + 1 < R.verts.dropLast.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
          simp only [List.getElem_dropLast]
          exact R.hstep k (by omega)
        · by_cases h2 : k < R.verts.dropLast.length
          · have hkeq : k + 1 = R.verts.dropLast.length := by omega
            rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
            simp only [List.getElem_dropLast, show k + 1 - R.verts.dropLast.length = 0 by omega]
            rw [← List.head_eq_getElem_zero P_suf.hne]; change H.adj _ (pm P_suf.head); rw [hPsh, DirPath.last, List.getLast_eq_getElem]
            have h := R.hstep k (by omega)
            exact (show pm (R.verts[k + 1]'(by omega)) = pm (R.verts[R.verts.length - 1]'(by omega)) from
              congrArg pm (by congr 1; omega)) ▸ h
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            have hsub : k + 1 - R.verts.dropLast.length = (k - R.verts.dropLast.length) + 1 := by omega
            have hlt : (k - R.verts.dropLast.length) + 1 < P_suf.verts.length := by
              simp only [L, List.length_append] at hk; omega
            have h := P_suf.hstep (k - R.verts.dropLast.length) hlt
            exact (show pm (P_suf.verts[(k - R.verts.dropLast.length) + 1]'hlt) =
              pm (P_suf.verts[k + 1 - R.verts.dropLast.length]'(by omega)) from
              congrArg pm (by congr 1; omega)) ▸ h }
  refine ⟨P', ?_, ?_, fun u hu ↦ ?_⟩
  · by_cases h1 : R.verts.length = 1
    · have hdl : R.verts.dropLast = [] := List.eq_nil_of_length_eq_zero (by simp [h1])
      have hRhl : R.head = R.last := by
        rw [DirPath.head, DirPath.last, List.head_eq_getElem_zero R.hne, List.getLast_eq_getElem]
        congr 1; omega
      change (R.verts.dropLast ++ P_suf.verts).head hLne = R.head; simp only [hdl, List.nil_append]; exact hPsh.trans hRhl.symm
    · have hpos : 0 < R.verts.dropLast.length := by omega
      rw [DirPath.head, List.head_eq_getElem_zero hLne]
      dsimp only [P', L]
      rw [List.getElem_append_left hpos, List.getElem_dropLast, ← List.head_eq_getElem_zero R.hne]
      rfl
  · rw [DirPath.last, List.getLast_append_of_ne_nil _ P_suf.hne]; exact hPsl
  · rcases List.mem_append.mp hu with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (hPs_sub u h2)

/-! ### Part 3: McCuaig Observation 2 (Boundary Shifts `i → 1`, `j → m`, `k → 1`, `l → n`) -/

/-- **Observation 2 (shift `i → 1`):**
Given disjoint `P, Q : DirPath H pm` (avoiding `x`) with `P` starting at `(M.σ^[i]) d_xy`
and `Q` starting at `(M.σ^[j]) d_xy` (`1 ≤ i < j < m_x`), produces `P' : DirPath H pm`
starting at `(M.σ^[1]) d_xy`, keeping `P'.last = P.last` and `P'` disjoint from `Q`! -/
theorem case7_obs2_shift_i {H : BipGraph U W} (hHbr : H.IsBrace) (M : SphereBipMap H)
    (hconn : IsBipConnected H) [Nonempty (U ⊕ W)] [Nonempty M.F]
    (x : U) (y : W) (hxy : H.adj x y)
    (m_x m_y : ℕ)
    (hσx_per : (M.σ^[m_x]) ⟨((x, y), false), hxy⟩ = ⟨((x, y), false), hxy⟩)
    (hσx_min : ∀ r, 0 < r → r < m_x → (M.σ^[r]) ⟨((x, y), false), hxy⟩ ≠ ⟨((x, y), false), hxy⟩)
    (hσy_per : (M.σ^[m_y]) ⟨((x, y), true), hxy⟩ = ⟨((x, y), true), hxy⟩)
    (hσy_min : ∀ r, 0 < r → r < m_y → (M.σ^[r]) ⟨((x, y), true), hxy⟩ ≠ ⟨((x, y), true), hxy⟩)
    (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u)) (hpm_xy : pm x = y)
    (P Q : DirPath H pm)
    (hP_nox : x ∉ P.verts) (hQ_nox : x ∉ Q.verts)
    (hPQ_disj : ∀ u ∈ P.verts, u ∉ Q.verts)
    (i j k l : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j < m_x)
    (hk : 1 ≤ k) (hkm : k < m_y) (hl : 1 ≤ l) (hlm : l < m_y)
    (hP_head : pm P.head = ((M.σ^[i]) ⟨((x, y), false), hxy⟩).1.1.2)
    (hP_last : P.last = ((M.σ^[l]) ⟨((x, y), true), hxy⟩).1.1.1)
    (hQ_head : pm Q.head = ((M.σ^[j]) ⟨((x, y), false), hxy⟩).1.1.2)
    (hQ_last : Q.last = ((M.σ^[k]) ⟨((x, y), true), hxy⟩).1.1.1) :
    ∃ P' : DirPath H pm,
      x ∉ P'.verts ∧ (∀ u ∈ P'.verts, u ∉ Q.verts) ∧
      pm P'.head = ((M.σ^[1]) ⟨((x, y), false), hxy⟩).1.1.2 ∧
      P'.last = P.last := by
  classical
  by_cases hi1 : i = 1
  · subst hi1; exact ⟨P, hP_nox, hPQ_disj, hP_head, rfl⟩
  have hkl : k < l := case7_obs1 M hconn x y hxy m_x m_y hσx_per hσx_min hσy_per hσy_min
    pm hpm hpm_xy P Q hP_nox hQ_nox hPQ_disj i j k l hi hij hj hk hkm hl hlm hP_head hP_last hQ_head hQ_last
  let d_xy : Dart H := ⟨((x, y), false), hxy⟩
  let z₁ : W := ((M.σ^[1]) d_xy).1.1.2
  let u₁ : U := pm.symm z₁
  have hz1_ne_y : z₁ ≠ y := by
    intro h
    have ht : ((M.σ^[1]) d_xy).tail = Sum.inl x := by rw [Function.iterate_one, M.tail_σ]; rfl
    rcases hd : (M.σ^[1]) d_xy with ⟨⟨⟨u', w'⟩, b⟩, _⟩
    rw [hd] at ht
    have hb : b = false := by cases b <;> simp [Dart.tail] at ht ⊢
    have hu' : u' = x := by rw [hb] at ht; simpa [Dart.tail] using ht
    have hw' : w' = y := by dsimp [z₁] at h; simp only [Function.iterate_one] at hd; rw [hd] at h; exact h
    exact hσx_min 1 (by omega) (by omega) (by rw [hd]; apply Subtype.ext; apply Prod.ext; exact Prod.ext hu' hw'; exact hb)
  have hu1_ne_x : u₁ ≠ x := fun h ↦ hz1_ne_y (by rw [← hpm_xy, ← h]; exact (Equiv.apply_symm_apply pm z₁).symm)
  by_cases hu1P : u₁ ∈ P.verts
  · obtain ⟨P', hP'h, hP'l, hP'sub⟩ := dirPath_suffix_from P u₁ hu1P
    exact ⟨P', fun h ↦ hP_nox (hP'sub x h), fun u hu ↦ hPQ_disj u (hP'sub u hu),
      by rw [hP'h]; exact Equiv.apply_symm_apply pm z₁, hP'l⟩
  · by_cases hu1Q : u₁ ∈ Q.verts
    · -- Impossible by Observation 1! Q[u₁, Q.last] starts at 1 < i, ends at k, while P starts at i, ends at l (k < l)!
      exfalso
      obtain ⟨Q', hQ'h, hQ'l, hQ'sub⟩ := dirPath_suffix_from Q u₁ hu1Q
      have hbad := case7_obs1 M hconn x y hxy m_x m_y hσx_per hσx_min hσy_per hσy_min
        pm hpm hpm_xy Q' P (fun h ↦ hQ_nox (hQ'sub x h)) hP_nox
        (fun u huQ' huP ↦ hPQ_disj u huP (hQ'sub u huQ'))
        1 i l k (by omega) (by omega) (by omega) hl hlm hk hkm
        (by rw [hQ'h]; exact Equiv.apply_symm_apply pm z₁) (hQ'l.trans hQ_last) hP_head hP_last
      omega
    · -- u₁ ∉ P ∪ Q: find R from {u₁} to P ∪ Q avoiding x via exists_dirPath_to_target_of_isBrace!
      let target : Finset U := P.verts.toFinset ∪ Q.verts.toFinset
      have htgt_ne : target.Nonempty := by
        rcases List.exists_mem_of_ne_nil P.verts P.hne with ⟨u, hu⟩
        exact ⟨u, Finset.mem_union_left _ (List.mem_toFinset.mpr hu)⟩
      have hdisj_u1 : Disjoint ({u₁} : Finset U) target := by
        rw [Finset.disjoint_singleton_left]; simp [target, hu1P, hu1Q]
      obtain ⟨R, hRhd, hRlast, hRlen, hRint⟩ := exists_dirPath_to_target_of_isBrace hHbr pm hpm
        {u₁} target x (Finset.singleton_nonempty u₁) hdisj_u1
        (by simp [hu1_ne_x.symm]) (by simp [target, hP_nox, hQ_nox]) htgt_ne
      rw [Finset.mem_singleton] at hRhd
      have hRdl_not_tgt : ∀ u ∈ R.verts.dropLast, u ∉ target ∧ u ≠ x := by
        intro u hu
        rcases List.getElem_of_mem hu with ⟨t, ht, hteq⟩
        simp only [List.length_dropLast, List.getElem_dropLast] at ht hteq
        by_cases ht0 : t = 0
        · subst ht0
          have hu_eq : u = u₁ := by rw [← hteq, ← List.head_eq_getElem_zero R.hne]; exact hRhd
          subst hu_eq; exact ⟨by simp [target, hu1P, hu1Q], hu1_ne_x⟩
        · have hmem_int : u ∈ R.verts.tail.dropLast := by
            rw [List.mem_iff_getElem]
            refine ⟨t - 1, by simp; omega, ?_⟩
            simp [List.getElem_dropLast, List.getElem_tail, show t - 1 + 1 = t by omega, hteq]
          exact ⟨(hRint u hmem_int).2.1, (hRint u hmem_int).2.2⟩
      rcases Finset.mem_union.mp hRlast with hR_in_P | hR_in_Q
      · have hRP : R.last ∈ P.verts := List.mem_toFinset.mp hR_in_P
        obtain ⟨P', hP'h, hP'l, hP'sub⟩ := dirPath_splice_suffix R P hRP
          (fun u hu hP ↦ (hRdl_not_tgt u hu).1 (Finset.mem_union_left _ (List.mem_toFinset.mpr hP)))
        refine ⟨P', ?_, ?_, by rw [hP'h, hRhd]; exact Equiv.apply_symm_apply pm z₁, hP'l⟩
        · intro hx
          rcases hP'sub x hx with h1 | h2
          · exact (hRdl_not_tgt x h1).2 rfl
          · exact hP_nox h2
        · intro u huP' huQ
          rcases hP'sub u huP' with h1 | h2
          · exact (hRdl_not_tgt u h1).1 (Finset.mem_union_right _ (List.mem_toFinset.mpr huQ))
          · exact hPQ_disj u h2 huQ
      · -- R hits Q: splice R onto Q to get Q' from 1 to k, contradicting Observation 1 with P (i to l)!
        exfalso
        have hRQ : R.last ∈ Q.verts := List.mem_toFinset.mp hR_in_Q
        obtain ⟨Q', hQ'h, hQ'l, hQ'sub⟩ := dirPath_splice_suffix R Q hRQ
          (fun u hu hQ ↦ (hRdl_not_tgt u hu).1 (Finset.mem_union_right _ (List.mem_toFinset.mpr hQ)))
        have hbad := case7_obs1 M hconn x y hxy m_x m_y hσx_per hσx_min hσy_per hσy_min
          pm hpm hpm_xy Q' P
          (fun hx ↦ (hQ'sub x hx).elim (fun h ↦ (hRdl_not_tgt x h).2 rfl) hQ_nox)
          hP_nox
          (fun u huQ' huP ↦ (hQ'sub u huQ').elim
            (fun h ↦ (hRdl_not_tgt u h).1 (Finset.mem_union_left _ (List.mem_toFinset.mpr huP)))
            (fun h ↦ hPQ_disj u huP h))
          1 i l k (by omega) (by omega) (by omega) hl hlm hk hkm
          (by rw [hQ'h, hRhd]; exact Equiv.apply_symm_apply pm z₁) (hQ'l.trans hQ_last) hP_head hP_last
        omega

/-- **Observation 2 (shift `j → m_x - 1`):**
Symmetrically shifts `Q.head` to `(M.σ^[m_x - 1]) d_xy`, keeping `Q.last` and `P` unchanged. -/
theorem case7_obs2_shift_j {H : BipGraph U W} (hHbr : H.IsBrace) (M : SphereBipMap H)
    (hconn : IsBipConnected H) [Nonempty (U ⊕ W)] [Nonempty M.F]
    (x : U) (y : W) (hxy : H.adj x y)
    (m_x m_y : ℕ)
    (hσx_per : (M.σ^[m_x]) ⟨((x, y), false), hxy⟩ = ⟨((x, y), false), hxy⟩)
    (hσx_min : ∀ r, 0 < r → r < m_x → (M.σ^[r]) ⟨((x, y), false), hxy⟩ ≠ ⟨((x, y), false), hxy⟩)
    (hσy_per : (M.σ^[m_y]) ⟨((x, y), true), hxy⟩ = ⟨((x, y), true), hxy⟩)
    (hσy_min : ∀ r, 0 < r → r < m_y → (M.σ^[r]) ⟨((x, y), true), hxy⟩ ≠ ⟨((x, y), true), hxy⟩)
    (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u)) (hpm_xy : pm x = y)
    (P Q : DirPath H pm)
    (hP_nox : x ∉ P.verts) (hQ_nox : x ∉ Q.verts)
    (hPQ_disj : ∀ u ∈ P.verts, u ∉ Q.verts)
    (i j k l : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j < m_x)
    (hk : 1 ≤ k) (hkm : k < m_y) (hl : 1 ≤ l) (hlm : l < m_y)
    (hP_head : pm P.head = ((M.σ^[i]) ⟨((x, y), false), hxy⟩).1.1.2)
    (hP_last : P.last = ((M.σ^[l]) ⟨((x, y), true), hxy⟩).1.1.1)
    (hQ_head : pm Q.head = ((M.σ^[j]) ⟨((x, y), false), hxy⟩).1.1.2)
    (hQ_last : Q.last = ((M.σ^[k]) ⟨((x, y), true), hxy⟩).1.1.1) :
    ∃ Q' : DirPath H pm,
      x ∉ Q'.verts ∧ (∀ u ∈ P.verts, u ∉ Q'.verts) ∧
      pm Q'.head = ((M.σ^[m_x - 1]) ⟨((x, y), false), hxy⟩).1.1.2 ∧
      Q'.last = Q.last := by
  classical
  by_cases hjm : j = m_x - 1
  · subst hjm; exact ⟨Q, hQ_nox, hPQ_disj, hQ_head, rfl⟩
  have hkl : k < l := case7_obs1 M hconn x y hxy m_x m_y hσx_per hσx_min hσy_per hσy_min
    pm hpm hpm_xy P Q hP_nox hQ_nox hPQ_disj i j k l hi hij hj hk hkm hl hlm hP_head hP_last hQ_head hQ_last
  let d_xy : Dart H := ⟨((x, y), false), hxy⟩
  let z_m : W := ((M.σ^[m_x - 1]) d_xy).1.1.2
  let u_m : U := pm.symm z_m
  have hzm_ne_y : z_m ≠ y := by
    intro h
    have ht : ((M.σ^[m_x - 1]) d_xy).tail = Sum.inl x := by
      have hi' : ∀ t, ((M.σ^[t]) d_xy).tail = Sum.inl x := fun t ↦ by
        induction t with | zero => rfl | succ t iht => rw [Function.iterate_succ_apply', M.tail_σ, iht]
      exact hi' (m_x - 1)
    rcases hd : (M.σ^[m_x - 1]) d_xy with ⟨⟨⟨u', w'⟩, b⟩, _⟩
    rw [hd] at ht
    have hb : b = false := by cases b <;> simp [Dart.tail] at ht ⊢
    have hu' : u' = x := by rw [hb] at ht; simpa [Dart.tail] using ht
    have hw' : w' = y := by simpa [z_m, hd] using h
    exact hσx_min (m_x - 1) (by omega) (by omega) (by rw [hd]; apply Subtype.ext; apply Prod.ext; exact Prod.ext hu' hw'; exact hb)
  have hum_ne_x : u_m ≠ x := fun h ↦ hzm_ne_y (by rw [← hpm_xy, ← h]; exact (Equiv.apply_symm_apply pm z_m).symm)
  by_cases humQ : u_m ∈ Q.verts
  · obtain ⟨Q', hQ'h, hQ'l, hQ'sub⟩ := dirPath_suffix_from Q u_m humQ
    exact ⟨Q', fun h ↦ hQ_nox (hQ'sub x h), fun u huP huQ' ↦ hPQ_disj u huP (hQ'sub u huQ'),
      by rw [hQ'h]; exact Equiv.apply_symm_apply pm z_m, hQ'l⟩
  · by_cases humP : u_m ∈ P.verts
    · exfalso
      obtain ⟨P', hP'h, hP'l, hP'sub⟩ := dirPath_suffix_from P u_m humP
      have hbad := case7_obs1 M hconn x y hxy m_x m_y hσx_per hσx_min hσy_per hσy_min
        pm hpm hpm_xy Q P' hQ_nox (fun h ↦ hP_nox (hP'sub x h))
        (fun u huQ huP' ↦ hPQ_disj u (hP'sub u huP') huQ)
        j (m_x - 1) l k (by omega) (by omega) (by omega) hl hlm hk hkm
        hQ_head hQ_last (by rw [hP'h]; exact Equiv.apply_symm_apply pm z_m) (hP'l.trans hP_last)
      omega
    · let target : Finset U := P.verts.toFinset ∪ Q.verts.toFinset
      have htgt_ne : target.Nonempty := by
        rcases List.exists_mem_of_ne_nil P.verts P.hne with ⟨u, hu⟩
        exact ⟨u, Finset.mem_union_left _ (List.mem_toFinset.mpr hu)⟩
      have hdisj_um : Disjoint ({u_m} : Finset U) target := by
        rw [Finset.disjoint_singleton_left]; simp [target, humP, humQ]
      obtain ⟨R, hRhd, hRlast, hRlen, hRint⟩ := exists_dirPath_to_target_of_isBrace hHbr pm hpm
        {u_m} target x (Finset.singleton_nonempty u_m) hdisj_um
        (by simp [hum_ne_x.symm]) (by simp [target, hP_nox, hQ_nox]) htgt_ne
      rw [Finset.mem_singleton] at hRhd
      have hRdl_not_tgt : ∀ u ∈ R.verts.dropLast, u ∉ target ∧ u ≠ x := by
        intro u hu
        rcases List.getElem_of_mem hu with ⟨t, ht, hteq⟩
        simp only [List.length_dropLast, List.getElem_dropLast] at ht hteq
        by_cases ht0 : t = 0
        · subst ht0
          have hu_eq : u = u_m := by rw [← hteq, ← List.head_eq_getElem_zero R.hne]; exact hRhd
          subst hu_eq; exact ⟨by simp [target, humP, humQ], hum_ne_x⟩
        · have hmem_int : u ∈ R.verts.tail.dropLast := by
            rw [List.mem_iff_getElem]
            refine ⟨t - 1, by simp; omega, ?_⟩
            simp [List.getElem_dropLast, List.getElem_tail, show t - 1 + 1 = t by omega, hteq]
          exact ⟨(hRint u hmem_int).2.1, (hRint u hmem_int).2.2⟩
      rcases Finset.mem_union.mp hRlast with hR_in_P | hR_in_Q
      · exfalso
        have hRP : R.last ∈ P.verts := List.mem_toFinset.mp hR_in_P
        obtain ⟨P', hP'h, hP'l, hP'sub⟩ := dirPath_splice_suffix R P hRP
          (fun u hu hP ↦ (hRdl_not_tgt u hu).1 (Finset.mem_union_left _ (List.mem_toFinset.mpr hP)))
        have hbad := case7_obs1 M hconn x y hxy m_x m_y hσx_per hσx_min hσy_per hσy_min
          pm hpm hpm_xy Q P' hQ_nox
          (fun hx ↦ (hP'sub x hx).elim (fun h ↦ (hRdl_not_tgt x h).2 rfl) hP_nox)
          (fun u huQ huP' ↦ (hP'sub u huP').elim
            (fun h ↦ (hRdl_not_tgt u h).1 (Finset.mem_union_right _ (List.mem_toFinset.mpr huQ)))
            (fun h ↦ hPQ_disj u h huQ))
          j (m_x - 1) l k (by omega) (by omega) (by omega) hl hlm hk hkm
          hQ_head hQ_last (by rw [hP'h, hRhd]; exact Equiv.apply_symm_apply pm z_m) (hP'l.trans hP_last)
        omega
      · have hRQ : R.last ∈ Q.verts := List.mem_toFinset.mp hR_in_Q
        obtain ⟨Q', hQ'h, hQ'l, hQ'sub⟩ := dirPath_splice_suffix R Q hRQ
          (fun u hu hQ ↦ (hRdl_not_tgt u hu).1 (Finset.mem_union_right _ (List.mem_toFinset.mpr hQ)))
        refine ⟨Q', ?_, ?_, by rw [hQ'h, hRhd]; exact Equiv.apply_symm_apply pm z_m, hQ'l⟩
        · intro hx
          rcases hQ'sub x hx with h1 | h2
          · exact (hRdl_not_tgt x h1).2 rfl
          · exact hQ_nox h2
        · intro u huP huQ'
          rcases hQ'sub u huQ' with h1 | h2
          · exact (hRdl_not_tgt u h1).1 (Finset.mem_union_left _ (List.mem_toFinset.mpr huP))
          · exact hPQ_disj u huP h2

/-- Helper: `IsBipConnected H.dual` from `IsBipConnected H`. -/
lemma isBipConnected_dual' {H : BipGraph U W} (h : IsBipConnected H) : IsBipConnected H.dual := by
  let swap : (U ⊕ W) ≃ (W ⊕ U) := Equiv.sumComm U W
  have hstep : ∀ a b, BipReach H a b → BipReach H.dual (swap a) (swap b) := by
    intro a b hr
    induction hr with
    | refl => exact BipReach.refl _
    | stepUW _ hadj ih => exact BipReach.stepWU ih hadj
    | stepWU _ hadj ih => exact BipReach.stepUW ih hadj
  intro a b
  simpa [swap] using hstep (swap.symm a) (swap.symm b) (h (swap.symm a) (swap.symm b))

/-- **Observation 2 (shift `k → 1`):**
Dual of `case7_obs2_shift_i` via `M.dual` and `dirPath_rev_dual`:
shifts `Q.last` to `(M.σ^[1]) d_yx`, keeping `Q.head` and `P` unchanged. -/
theorem case7_obs2_shift_k {H : BipGraph U W} (hHbr : H.IsBrace) (M : SphereBipMap H)
    (hconn : IsBipConnected H) [Nonempty (U ⊕ W)] [Nonempty M.F]
    (x : U) (y : W) (hxy : H.adj x y)
    (m_x m_y : ℕ)
    (hσx_per : (M.σ^[m_x]) ⟨((x, y), false), hxy⟩ = ⟨((x, y), false), hxy⟩)
    (hσx_min : ∀ r, 0 < r → r < m_x → (M.σ^[r]) ⟨((x, y), false), hxy⟩ ≠ ⟨((x, y), false), hxy⟩)
    (hσy_per : (M.σ^[m_y]) ⟨((x, y), true), hxy⟩ = ⟨((x, y), true), hxy⟩)
    (hσy_min : ∀ r, 0 < r → r < m_y → (M.σ^[r]) ⟨((x, y), true), hxy⟩ ≠ ⟨((x, y), true), hxy⟩)
    (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u)) (hpm_xy : pm x = y)
    (P Q : DirPath H pm)
    (hP_nox : x ∉ P.verts) (hQ_nox : x ∉ Q.verts)
    (hPQ_disj : ∀ u ∈ P.verts, u ∉ Q.verts)
    (i j k l : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j < m_x)
    (hk : 1 ≤ k) (hkm : k < m_y) (hl : 1 ≤ l) (hlm : l < m_y)
    (hP_head : pm P.head = ((M.σ^[i]) ⟨((x, y), false), hxy⟩).1.1.2)
    (hP_last : P.last = ((M.σ^[l]) ⟨((x, y), true), hxy⟩).1.1.1)
    (hQ_head : pm Q.head = ((M.σ^[j]) ⟨((x, y), false), hxy⟩).1.1.2)
    (hQ_last : Q.last = ((M.σ^[k]) ⟨((x, y), true), hxy⟩).1.1.1) :
    ∃ Q' : DirPath H pm,
      x ∉ Q'.verts ∧ (∀ u ∈ P.verts, u ∉ Q'.verts) ∧
      Q'.head = Q.head ∧
      Q'.last = ((M.σ^[1]) ⟨((x, y), true), hxy⟩).1.1.1 := by
  classical
  have hkl : k < l := case7_obs1 M hconn x y hxy m_x m_y hσx_per hσx_min hσy_per hσy_min
    pm hpm hpm_xy P Q hP_nox hQ_nox hPQ_disj i j k l hi hij hj hk hkm hl hlm hP_head hP_last hQ_head hQ_last
  have hconnD : IsBipConnected H.dual := isBipConnected_dual' hconn
  have : Nonempty (W ⊕ U) := ⟨Sum.inl y⟩
  have : Nonempty M.dual.F := ‹Nonempty M.F›
  let toD : Dart H → Dart H.dual := fun d ↦ ⟨((d.1.1.2, d.1.1.1), !d.1.2), d.2⟩
  have htoD_σ : ∀ r d, (M.dual.σ^[r]) (toD d) = toD ((M.σ^[r]) d) := fun r d ↦ by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      apply Subtype.ext; simp [SphereBipMap.dual, toD]
  have hσy_perD : (M.dual.σ^[m_y]) ⟨((y, x), false), hxy⟩ = ⟨((y, x), false), hxy⟩ := by
    have := htoD_σ m_y ⟨((x, y), true), hxy⟩; rw [hσy_per] at this; exact this
  have hσy_minD : ∀ r, 0 < r → r < m_y → (M.dual.σ^[r]) ⟨((y, x), false), hxy⟩ ≠ ⟨((y, x), false), hxy⟩ := by
    intro r hr0 hrm heq
    have := htoD_σ r ⟨((x, y), true), hxy⟩
    change (M.dual.σ^[r]) ⟨((y, x), false), hxy⟩ = _ at this
    rw [heq] at this
    exact hσy_min r hr0 hrm (by
      apply Subtype.ext; apply Prod.ext
      · exact Prod.ext (congrArg (fun z : Dart H.dual ↦ z.1.1.2) this.symm)
          (congrArg (fun z : Dart H.dual ↦ z.1.1.1) this.symm)
      · have hb := congrArg (fun z : Dart H.dual ↦ z.1.2) this.symm
        cases h : ((M.σ^[r]) ⟨((x, y), true), hxy⟩).1.2 <;> simp [toD, h] at hb ⊢)
  have hσx_perD : (M.dual.σ^[m_x]) ⟨((y, x), true), hxy⟩ = ⟨((y, x), true), hxy⟩ := by
    have := htoD_σ m_x ⟨((x, y), false), hxy⟩; rw [hσx_per] at this; exact this
  have hσx_minD : ∀ r, 0 < r → r < m_x → (M.dual.σ^[r]) ⟨((y, x), true), hxy⟩ ≠ ⟨((y, x), true), hxy⟩ := by
    intro r hr0 hrm heq
    have := htoD_σ r ⟨((x, y), false), hxy⟩
    change (M.dual.σ^[r]) ⟨((y, x), true), hxy⟩ = _ at this
    rw [heq] at this
    exact hσx_min r hr0 hrm (by
      apply Subtype.ext; apply Prod.ext
      · exact Prod.ext (congrArg (fun z : Dart H.dual ↦ z.1.1.2) this.symm)
          (congrArg (fun z : Dart H.dual ↦ z.1.1.1) this.symm)
      · have hb := congrArg (fun z : Dart H.dual ↦ z.1.2) this.symm
        cases h : ((M.σ^[r]) ⟨((x, y), false), hxy⟩).1.2 <;> simp [toD, h] at hb ⊢)
  obtain ⟨QD, hQDv, hQDh, hQDl⟩ := dirPath_rev_dual (H := H.dual) pm.symm Q
  obtain ⟨PD, hPDv, hPDh, hPDl⟩ := dirPath_rev_dual (H := H.dual) pm.symm P
  have hpmD_xy : pm.symm y = x := by rw [← hpm_xy, Equiv.symm_apply_apply]
  have hpmD : ∀ w, H.dual.adj w (pm.symm w) := fun w ↦ by
    have := hpm (pm.symm w); rwa [Equiv.apply_symm_apply] at this
  have hQDh' : pm.symm QD.head = ((M.dual.σ^[k]) ⟨((y, x), false), hxy⟩).1.1.2 := by
    rw [hQDh]; change pm.symm (pm Q.last) = _; rw [Equiv.symm_apply_apply, hQ_last]
    exact congrArg (fun d : Dart H.dual ↦ d.1.1.2) (htoD_σ k ⟨((x, y), true), hxy⟩).symm
  have hQDl' : QD.last = ((M.dual.σ^[j]) ⟨((y, x), true), hxy⟩).1.1.1 := by
    rw [hQDl]; change pm Q.head = _; rw [hQ_head]
    exact congrArg (fun d : Dart H.dual ↦ d.1.1.1) (htoD_σ j ⟨((x, y), false), hxy⟩).symm
  have hPDh' : pm.symm PD.head = ((M.dual.σ^[l]) ⟨((y, x), false), hxy⟩).1.1.2 := by
    rw [hPDh]; change pm.symm (pm P.last) = _; rw [Equiv.symm_apply_apply, hP_last]
    exact congrArg (fun d : Dart H.dual ↦ d.1.1.2) (htoD_σ l ⟨((x, y), true), hxy⟩).symm
  have hPDl' : PD.last = ((M.dual.σ^[i]) ⟨((y, x), true), hxy⟩).1.1.1 := by
    rw [hPDl]; change pm P.head = _; rw [hP_head]
    exact congrArg (fun d : Dart H.dual ↦ d.1.1.1) (htoD_σ i ⟨((x, y), false), hxy⟩).symm
  obtain ⟨QD', hQD'_noy, hQD'_disj, hQD'h, hQD'l⟩ := case7_obs2_shift_i (isBrace_dual hHbr) M.dual hconnD
    y x hxy m_y m_x hσy_perD hσy_minD hσx_perD hσx_minD pm.symm hpmD hpmD_xy
    QD PD
    (fun hy ↦ by
      rw [hQDv, List.mem_reverse, List.mem_map] at hy
      rcases hy with ⟨u, hu, heq⟩; exact hQ_nox ((pm.injective (heq.trans hpm_xy.symm)) ▸ hu))
    (fun hy ↦ by
      rw [hPDv, List.mem_reverse, List.mem_map] at hy
      rcases hy with ⟨u, hu, heq⟩; exact hP_nox ((pm.injective (heq.trans hpm_xy.symm)) ▸ hu))
    (fun w hwQ hwP ↦ by
      rw [hQDv, List.mem_reverse, List.mem_map] at hwQ
      rw [hPDv, List.mem_reverse, List.mem_map] at hwP
      rcases hwQ with ⟨u1, hu1, rfl⟩; rcases hwP with ⟨u2, hu2, heq⟩
      exact hPQ_disj u2 hu2 (pm.injective heq ▸ hu1))
    k l i j hk hkl hlm hi (by omega) (by omega) hj hQDh' hQDl' hPDh' hPDl'
  obtain ⟨Q', hQ'v, hQ'h, hQ'l⟩ := dirPath_rev_dual (H := H) pm QD'
  have hQ'verts : ∀ u ∈ Q'.verts, pm u ∈ QD'.verts := fun u hu ↦ by
    rw [hQ'v, List.mem_reverse, List.mem_map] at hu
    rcases hu with ⟨w, hw, heq⟩
    have : w = pm u := by rw [← heq, Equiv.apply_symm_apply]
    exact this ▸ hw
  refine ⟨Q', ?_, ?_, ?_, ?_⟩
  · intro hx; exact hQD'_noy (hpm_xy ▸ hQ'verts x hx)
  · intro u huP huQ'
    exact hQD'_disj (pm u) (hQ'verts u huQ') (by
      rw [hPDv, List.mem_reverse, List.mem_map]; exact ⟨u, huP, rfl⟩)
  · simp only [hQ'h, hQD'l, hQDl, Equiv.symm_symm, Equiv.symm_apply_apply]; rfl
  · rw [hQ'l, hQD'h]; exact congrArg (fun d : Dart H.dual ↦ d.1.1.2) (htoD_σ 1 ⟨((x, y), true), hxy⟩)

/-- **Observation 2 (shift `l → m_y - 1`):**
Dual of `case7_obs2_shift_j` via `M.dual` and `dirPath_rev_dual`:
shifts `P.last` to `(M.σ^[m_y - 1]) d_yx`, keeping `P.head` and `Q` unchanged. -/
theorem case7_obs2_shift_l {H : BipGraph U W} (hHbr : H.IsBrace) (M : SphereBipMap H)
    (hconn : IsBipConnected H) [Nonempty (U ⊕ W)] [Nonempty M.F]
    (x : U) (y : W) (hxy : H.adj x y)
    (m_x m_y : ℕ)
    (hσx_per : (M.σ^[m_x]) ⟨((x, y), false), hxy⟩ = ⟨((x, y), false), hxy⟩)
    (hσx_min : ∀ r, 0 < r → r < m_x → (M.σ^[r]) ⟨((x, y), false), hxy⟩ ≠ ⟨((x, y), false), hxy⟩)
    (hσy_per : (M.σ^[m_y]) ⟨((x, y), true), hxy⟩ = ⟨((x, y), true), hxy⟩)
    (hσy_min : ∀ r, 0 < r → r < m_y → (M.σ^[r]) ⟨((x, y), true), hxy⟩ ≠ ⟨((x, y), true), hxy⟩)
    (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u)) (hpm_xy : pm x = y)
    (P Q : DirPath H pm)
    (hP_nox : x ∉ P.verts) (hQ_nox : x ∉ Q.verts)
    (hPQ_disj : ∀ u ∈ P.verts, u ∉ Q.verts)
    (i j k l : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j < m_x)
    (hk : 1 ≤ k) (hkm : k < m_y) (hl : 1 ≤ l) (hlm : l < m_y)
    (hP_head : pm P.head = ((M.σ^[i]) ⟨((x, y), false), hxy⟩).1.1.2)
    (hP_last : P.last = ((M.σ^[l]) ⟨((x, y), true), hxy⟩).1.1.1)
    (hQ_head : pm Q.head = ((M.σ^[j]) ⟨((x, y), false), hxy⟩).1.1.2)
    (hQ_last : Q.last = ((M.σ^[k]) ⟨((x, y), true), hxy⟩).1.1.1) :
    ∃ P' : DirPath H pm,
      x ∉ P'.verts ∧ (∀ u ∈ P'.verts, u ∉ Q.verts) ∧
      P'.head = P.head ∧
      P'.last = ((M.σ^[m_y - 1]) ⟨((x, y), true), hxy⟩).1.1.1 := by
  classical
  have hkl : k < l := case7_obs1 M hconn x y hxy m_x m_y hσx_per hσx_min hσy_per hσy_min
    pm hpm hpm_xy P Q hP_nox hQ_nox hPQ_disj i j k l hi hij hj hk hkm hl hlm hP_head hP_last hQ_head hQ_last
  have hconnD : IsBipConnected H.dual := isBipConnected_dual' hconn
  have : Nonempty (W ⊕ U) := ⟨Sum.inl y⟩
  have : Nonempty M.dual.F := ‹Nonempty M.F›
  let toD : Dart H → Dart H.dual := fun d ↦ ⟨((d.1.1.2, d.1.1.1), !d.1.2), d.2⟩
  have htoD_σ : ∀ r d, (M.dual.σ^[r]) (toD d) = toD ((M.σ^[r]) d) := fun r d ↦ by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      apply Subtype.ext; simp [SphereBipMap.dual, toD]
  have hσy_perD : (M.dual.σ^[m_y]) ⟨((y, x), false), hxy⟩ = ⟨((y, x), false), hxy⟩ := by
    have := htoD_σ m_y ⟨((x, y), true), hxy⟩; rw [hσy_per] at this; exact this
  have hσy_minD : ∀ r, 0 < r → r < m_y → (M.dual.σ^[r]) ⟨((y, x), false), hxy⟩ ≠ ⟨((y, x), false), hxy⟩ := by
    intro r hr0 hrm heq
    have := htoD_σ r ⟨((x, y), true), hxy⟩
    change (M.dual.σ^[r]) ⟨((y, x), false), hxy⟩ = _ at this
    rw [heq] at this
    exact hσy_min r hr0 hrm (by
      apply Subtype.ext; apply Prod.ext
      · exact Prod.ext (congrArg (fun z : Dart H.dual ↦ z.1.1.2) this.symm)
          (congrArg (fun z : Dart H.dual ↦ z.1.1.1) this.symm)
      · have hb := congrArg (fun z : Dart H.dual ↦ z.1.2) this.symm
        cases h : ((M.σ^[r]) ⟨((x, y), true), hxy⟩).1.2 <;> simp [toD, h] at hb ⊢)
  have hσx_perD : (M.dual.σ^[m_x]) ⟨((y, x), true), hxy⟩ = ⟨((y, x), true), hxy⟩ := by
    have := htoD_σ m_x ⟨((x, y), false), hxy⟩; rw [hσx_per] at this; exact this
  have hσx_minD : ∀ r, 0 < r → r < m_x → (M.dual.σ^[r]) ⟨((y, x), true), hxy⟩ ≠ ⟨((y, x), true), hxy⟩ := by
    intro r hr0 hrm heq
    have := htoD_σ r ⟨((x, y), false), hxy⟩
    change (M.dual.σ^[r]) ⟨((y, x), true), hxy⟩ = _ at this
    rw [heq] at this
    exact hσx_min r hr0 hrm (by
      apply Subtype.ext; apply Prod.ext
      · exact Prod.ext (congrArg (fun z : Dart H.dual ↦ z.1.1.2) this.symm)
          (congrArg (fun z : Dart H.dual ↦ z.1.1.1) this.symm)
      · have hb := congrArg (fun z : Dart H.dual ↦ z.1.2) this.symm
        cases h : ((M.σ^[r]) ⟨((x, y), false), hxy⟩).1.2 <;> simp [toD, h] at hb ⊢)
  obtain ⟨QD, hQDv, hQDh, hQDl⟩ := dirPath_rev_dual (H := H.dual) pm.symm Q
  obtain ⟨PD, hPDv, hPDh, hPDl⟩ := dirPath_rev_dual (H := H.dual) pm.symm P
  have hpmD_xy : pm.symm y = x := by rw [← hpm_xy, Equiv.symm_apply_apply]
  have hpmD : ∀ w, H.dual.adj w (pm.symm w) := fun w ↦ by
    have := hpm (pm.symm w); rwa [Equiv.apply_symm_apply] at this
  have hQDh' : pm.symm QD.head = ((M.dual.σ^[k]) ⟨((y, x), false), hxy⟩).1.1.2 := by
    rw [hQDh]; change pm.symm (pm Q.last) = _; rw [Equiv.symm_apply_apply, hQ_last]
    exact congrArg (fun d : Dart H.dual ↦ d.1.1.2) (htoD_σ k ⟨((x, y), true), hxy⟩).symm
  have hQDl' : QD.last = ((M.dual.σ^[j]) ⟨((y, x), true), hxy⟩).1.1.1 := by
    rw [hQDl]; change pm Q.head = _; rw [hQ_head]
    exact congrArg (fun d : Dart H.dual ↦ d.1.1.1) (htoD_σ j ⟨((x, y), false), hxy⟩).symm
  have hPDh' : pm.symm PD.head = ((M.dual.σ^[l]) ⟨((y, x), false), hxy⟩).1.1.2 := by
    rw [hPDh]; change pm.symm (pm P.last) = _; rw [Equiv.symm_apply_apply, hP_last]
    exact congrArg (fun d : Dart H.dual ↦ d.1.1.2) (htoD_σ l ⟨((x, y), true), hxy⟩).symm
  have hPDl' : PD.last = ((M.dual.σ^[i]) ⟨((y, x), true), hxy⟩).1.1.1 := by
    rw [hPDl]; change pm P.head = _; rw [hP_head]
    exact congrArg (fun d : Dart H.dual ↦ d.1.1.1) (htoD_σ i ⟨((x, y), false), hxy⟩).symm
  obtain ⟨PD', hPD'_noy, hPD'_disj, hPD'h, hPD'l⟩ := case7_obs2_shift_j (isBrace_dual hHbr) M.dual hconnD
    y x hxy m_y m_x hσy_perD hσy_minD hσx_perD hσx_minD pm.symm hpmD hpmD_xy
    QD PD
    (fun hy ↦ by
      rw [hQDv, List.mem_reverse, List.mem_map] at hy
      rcases hy with ⟨u, hu, heq⟩; exact hQ_nox ((pm.injective (heq.trans hpm_xy.symm)) ▸ hu))
    (fun hy ↦ by
      rw [hPDv, List.mem_reverse, List.mem_map] at hy
      rcases hy with ⟨u, hu, heq⟩; exact hP_nox ((pm.injective (heq.trans hpm_xy.symm)) ▸ hu))
    (fun w hwQ hwP ↦ by
      rw [hQDv, List.mem_reverse, List.mem_map] at hwQ
      rw [hPDv, List.mem_reverse, List.mem_map] at hwP
      rcases hwQ with ⟨u1, hu1, rfl⟩; rcases hwP with ⟨u2, hu2, heq⟩
      exact hPQ_disj u2 hu2 (pm.injective heq ▸ hu1))
    k l i j hk hkl hlm hi (by omega) (by omega) hj hQDh' hQDl' hPDh' hPDl'
  obtain ⟨P', hP'v, hP'h, hP'l⟩ := dirPath_rev_dual (H := H) pm PD'
  have hP'verts : ∀ u ∈ P'.verts, pm u ∈ PD'.verts := fun u hu ↦ by
    rw [hP'v, List.mem_reverse, List.mem_map] at hu
    rcases hu with ⟨w, hw, heq⟩
    have : w = pm u := by rw [← heq, Equiv.apply_symm_apply]
    exact this ▸ hw
  refine ⟨P', ?_, ?_, ?_, ?_⟩
  · intro hx; exact hPD'_noy (hpm_xy ▸ hP'verts x hx)
  · intro u huP' huQ
    exact hPD'_disj (pm u) (by rw [hQDv, List.mem_reverse, List.mem_map]; exact ⟨u, huQ, rfl⟩) (hP'verts u huP')
  · simp only [hP'h, hPD'l, hPDl, Equiv.symm_symm, Equiv.symm_apply_apply]; rfl
  · rw [hP'l, hPD'h]; exact congrArg (fun d : Dart H.dual ↦ d.1.1.2) (htoD_σ (m_y - 1) ⟨((x, y), true), hxy⟩)

/-- In any brace with `|U| ≥ 4`, every edge `xy` extends to a perfect matching. -/
lemma exists_pm_with_edge {H : BipGraph U W} (hHbr : H.IsBrace) (h4 : 4 ≤ Fintype.card U)
    (x : U) (y : W) (hxy : H.adj x y) :
    ∃ pm : U ≃ W, (∀ u, H.adj u (pm u)) ∧ pm x = y := by
  classical
  let H' : BipGraph {u : U // u ≠ x} {w : W // w ≠ y} :=
    { adj := fun u w ↦ H.adj u.1 w.1
      decAdj := fun u w ↦ H.decAdj u.1 w.1 }
  have hcardU' : Fintype.card {u : U // u ≠ x} = Fintype.card U - 1 := by
    simpa using Fintype.card_subtype_compl (fun u : U ↦ u = x)
  have hcardW' : Fintype.card {w : W // w ≠ y} = Fintype.card W - 1 := by
    simpa using Fintype.card_subtype_compl (fun w : W ↦ w = y)
  have hcardUW : Fintype.card U = Fintype.card W := hHbr.1
  have hsh : StrictHall H' := by
    refine ⟨by omega, ?_, ?_⟩
    · intro S hSne hSlt
      let S0 : Finset U := S.map ⟨Subtype.val, Subtype.val_injective⟩
      have hS0ne : S0.Nonempty := hSne.map
      have hS0card : S0.card = S.card := Finset.card_map _
      have hS0le : S0.card + 2 ≤ Fintype.card U := by omega
      have hN := hHbr.2 S0 hS0ne (by omega)
      have hN_card : S0.card + 2 ≤ (nbrU H S0).card := hN
      have hsub : (nbrU H S0).erase y ⊆ (nbrU H' S).map ⟨Subtype.val, Subtype.val_injective⟩ := by
        intro w hw
        rw [Finset.mem_erase, nbrU, Finset.mem_filter] at hw
        rcases hw with ⟨hwy, _, u, huS0, hadj⟩
        rw [Finset.mem_map] at huS0 ⊢
        rcases huS0 with ⟨u', hu'S, rfl⟩
        exact ⟨⟨w, hwy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u', hu'S, hadj⟩, rfl⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_map] at h1
      have h2 : (nbrU H S0).card - 1 ≤ ((nbrU H S0).erase y).card := Finset.pred_card_le_card_erase
      omega
    · intro T hTne hTlt
      let T0 : Finset W := T.map ⟨Subtype.val, Subtype.val_injective⟩
      have hT0ne : T0.Nonempty := hTne.map
      have hT0card : T0.card = T.card := Finset.card_map _
      have hT0le : T0.card + 2 ≤ Fintype.card W := by omega
      have hN := (isBrace_dual hHbr).2 T0 hT0ne (by omega)
      have hN_card : T0.card + 2 ≤ (nbrW H T0).card := hN
      have hsub : (nbrW H T0).erase x ⊆ (nbrW H' T).map ⟨Subtype.val, Subtype.val_injective⟩ := by
        intro u hu
        rw [Finset.mem_erase, nbrW, Finset.mem_filter] at hu
        rcases hu with ⟨hux, _, w, hwT0, hadj⟩
        rw [Finset.mem_map] at hwT0 ⊢
        rcases hwT0 with ⟨w', hw'T, rfl⟩
        exact ⟨⟨u, hux⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w', hw'T, hadj⟩, rfl⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_map] at h1
      have h2 : (nbrW H T0).card - 1 ≤ ((nbrW H T0).erase x).card := Finset.pred_card_le_card_erase
      omega
  obtain ⟨pm', hpm'⟩ := exists_pm_of_strictHall hsh (by omega)
  let pm : U ≃ W :=
    { toFun := fun u ↦ if h : u = x then y else (pm' ⟨u, h⟩).1
      invFun := fun w ↦ if h : w = y then x else (pm'.symm ⟨w, h⟩).1
      left_inv := fun u ↦ by
        by_cases h : u = x
        · simp [h]
        · simp [h, (pm' ⟨u, h⟩).2]
      right_inv := fun w ↦ by
        by_cases h : w = y
        · simp [h]
        · simp [h, (pm'.symm ⟨w, h⟩).2] }
  refine ⟨pm, fun u ↦ ?_, by simp [pm]⟩
  by_cases h : u = x
  · subst h; simp [pm, hxy]
  · simp [pm, h]; exact hpm' ⟨u, h⟩

/-! ### Part 4: Subcase 7.2b (Crossing `H38f → H37c → False`) & Subcase 7.3 (Same-Color `H39b → H37c → False`) -/

/-- **Subcase 7.2b (Crossing at `x`, Figure 38f):**
If `G.adj u₁ w₁.1`, `w₁y` is a `y2`-edge, `w_n y` is a `y1`-edge, and there exist `1 ≤ i < j < m_x`
with `xz_i` an `x2`-edge and `xz_j` an `x1`-edge, then `False`. -/
theorem hbicBoth_case7_crossing
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (M : SphereBipMap (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hu1w1 : G.adj u₁ w₁.1)
    (hxy : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩)
    (m_x m_y : ℕ) (hm_x : 3 ≤ m_x) (hm_y : 3 ≤ m_y)
    (hσx_per : (M.σ^[m_x]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩ =
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩)
    (hσx_min : ∀ r, 0 < r → r < m_x → (M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩ ≠
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩)
    (hσy_per : (M.σ^[m_y]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩ =
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩)
    (hσy_min : ∀ r, 0 < r → r < m_y → (M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩ ≠
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩)
    (hσy_surj : ∀ d : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂), d.tail = Sum.inr ⟨w₁, hdegU.1⟩ →
      ∃ r < m_y, (M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩ = d)
    (hw1_y2 : G.adj ((M.σ^[1]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1.1.1 w₂.1)
    (hwn_y1 : G.adj ((M.σ^[m_y - 1]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1.1.1 w₁.1)
    (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j < m_x)
    (hzi_x2 : G.adj u₂ ((M.σ^[i]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2.1.1)
    (hzj_x1 : G.adj u₁ ((M.σ^[j]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2.1.1) :
    False := by
  classical
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  let d_xy : Dart H := ⟨((x, y), false), hxy⟩
  let d_yx : Dart H := ⟨((x, y), true), hxy⟩
  have h4H : 4 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    bicBoth_card_U_ge_four h5 hGbr hpf hadj hdegW hdegU hHbr
  have hconn : IsBipConnected H := isBipConnected_of_isBrace hHbr h4H
  have : Nonempty ({u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ⊕ {w : {w : W // w ≠ w₀} // w ≠ w₂}) := ⟨Sum.inl x⟩
  have : Nonempty M.F := ⟨M.faceOf d_xy⟩
  obtain ⟨pm, hpm, hpm_xy⟩ := exists_pm_with_edge hHbr (by omega) x y hxy
  have hσx_iter : ∀ r, ((M.σ^[r]) d_xy).1.1.1 = x ∧ ((M.σ^[r]) d_xy).1.2 = false := fun r ↦ by
    have ht : ((M.σ^[r]) d_xy).tail = Sum.inl x := by
      induction r with | zero => rfl | succ r ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
    rcases hd : (M.σ^[r]) d_xy with ⟨⟨⟨u', w'⟩, b⟩, _⟩
    rw [hd] at ht; cases b <;> simp [Dart.tail] at ht; exact ⟨ht, rfl⟩
  have hσx_inj : ∀ a b, a < m_x → b < m_x → ((M.σ^[a]) d_xy).1.1.2 = ((M.σ^[b]) d_xy).1.1.2 → a = b := by
    intro a b ha hb hw
    have hdeq : (M.σ^[a]) d_xy = (M.σ^[b]) d_xy := by
      apply Subtype.ext; apply Prod.ext
      · exact Prod.ext ((hσx_iter a).1.trans (hσx_iter b).1.symm) hw
      · exact (hσx_iter a).2.trans (hσx_iter b).2.symm
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (M.σ^[b - a]) d_xy = d_xy := by
        have h2 : (M.σ^[a]) ((M.σ^[b - a]) d_xy) = (M.σ^[a]) d_xy := by
          rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]; exact hdeq.symm
        exact (Equiv.Perm.iterate_eq_pow _ _ ▸ (M.σ ^ a).injective) h2
      exact hσx_min (b - a) (by omega) (by omega) h1
    · have h1 : (M.σ^[a - b]) d_xy = d_xy := by
        have h2 : (M.σ^[b]) ((M.σ^[a - b]) d_xy) = (M.σ^[b]) d_xy := by
          rw [← Function.iterate_add_apply, show b + (a - b) = a by omega]; exact hdeq
        exact (Equiv.Perm.iterate_eq_pow _ _ ▸ (M.σ ^ b).injective) h2
      exact hσx_min (a - b) (by omega) (by omega) h1
  let z_i := ((M.σ^[i]) d_xy).1.1.2
  let z_j := ((M.σ^[j]) d_xy).1.1.2
  have hzi_ne : z_i ≠ y := fun h ↦ by
    have := hσx_inj i 0 (by omega) (by omega) h; omega
  have hzj_ne : z_j ≠ y := fun h ↦ by
    have := hσx_inj j 0 (by omega) (by omega) h; omega
  have hzij : z_i ≠ z_j := fun h ↦ by
    have := hσx_inj i j (by omega) hj h; omega
  have hxi : H.adj x z_i := by have h := ((M.σ^[i]) d_xy).2; rwa [(hσx_iter i).1] at h
  have hxj : H.adj x z_j := by have h := ((M.σ^[j]) d_xy).2; rwa [(hσx_iter j).1] at h
  obtain ⟨P, Q, hP_nox, hQ_nox, hPQ_disj, hPh, hPl, hQh, hQl⟩ :=
    case7_lemma51 hHbr pm x y hpm_xy z_i z_j hzi_ne hzj_ne hzij hxi hxj
  -- Express P.last and Q.last as σ-iterates at y
  obtain ⟨l, hl_lt, hl_eq⟩ := hσy_surj ⟨((P.last, y), true), hPl⟩ rfl
  obtain ⟨k, hk_lt, hk_eq⟩ := hσy_surj ⟨((Q.last, y), true), hQl⟩ rfl
  have hl_pos : 1 ≤ l := by
    by_contra h0; have : l = 0 := by omega
    subst this; simp at hl_eq
    have hxp : x = P.last := hl_eq.1
    exact hP_nox (hxp ▸ List.getLast_mem P.hne)
  have hk_pos : 1 ≤ k := by
    by_contra h0; have : k = 0 := by omega
    subst this; simp at hk_eq
    have hxq : x = Q.last := hk_eq.1
    exact hQ_nox (hxq ▸ List.getLast_mem Q.hne)
  have hP_last_eq : P.last = ((M.σ^[l]) d_yx).1.1.1 := by rw [hl_eq]
  have hQ_last_eq : Q.last = ((M.σ^[k]) d_yx).1.1.1 := by rw [hk_eq]
  -- Shift k → 1 (on Q) and l → m_y - 1 (on P)!
  obtain ⟨Q', hQ'_nox, hPQ'_disj, hQ'h, hQ'l⟩ := case7_obs2_shift_k hHbr M hconn x y hxy m_x m_y
    hσx_per hσx_min hσy_per hσy_min pm hpm hpm_xy P Q hP_nox hQ_nox hPQ_disj
    i j k l hi hij hj hk_pos hk_lt hl_pos hl_lt hPh hP_last_eq hQh hQ_last_eq
  obtain ⟨P', hP'_nox, hP'Q'_disj, hP'h, hP'l⟩ := case7_obs2_shift_l hHbr M hconn x y hxy m_x m_y
    hσx_per hσx_min hσy_per hσy_min pm hpm hpm_xy P Q' hP_nox hQ'_nox hPQ'_disj
    i j 1 l hi hij hj (by omega) (by omega) hl_pos hl_lt hPh hP_last_eq (hQ'h ▸ hQh) hQ'l
  -- Now Q' has (x1, y2) and P' has (x2, y1) → not_pfaffian_bicBoth_H37c!
  exact not_pfaffian_bicBoth_H37c hpf hadj hdegW hdegU hHbr hu1w1 pm hpm hpm_xy
    Q' P' hQ'_nox hP'_nox (fun u huQ' huP' ↦ hP'Q'_disj u huP' huQ')
    (by rw [hQ'h, hQh]; exact hzj_x1) (by rw [hQ'l]; exact hw1_y2)
    (by rw [hP'h, hPh]; exact hzi_x2) (by rw [hP'l]; exact hwn_y1)

/-- **Subcase 7.3 (Same boundary color at `x` with ≥ 2 opposite-color edges, Figure 39b):**
If `G.adj u₁ w₁.1`, `xz₁` and `xz_m` are both `x1`-edges (resp. `x2`-edges), and there exist
`1 ≤ i < j < m_x` with `xz_i` and `xz_j` both `x2`-edges (resp. `x1`-edges), then `False`. -/
theorem hbicBoth_case7_same_two
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (M : SphereBipMap (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hu1w1 : G.adj u₁ w₁.1)
    (hxy : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩)
    (m_x m_y : ℕ) (hm_x : 3 ≤ m_x) (hm_y : 3 ≤ m_y)
    (hσx_per : (M.σ^[m_x]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩ =
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩)
    (hσx_min : ∀ r, 0 < r → r < m_x → (M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩ ≠
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩)
    (hσy_per : (M.σ^[m_y]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩ =
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩)
    (hσy_min : ∀ r, 0 < r → r < m_y → (M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩ ≠
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩)
    (hσy_surj : ∀ d : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂), d.tail = Sum.inr ⟨w₁, hdegU.1⟩ →
      ∃ r < m_y, (M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩ = d)
    (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j < m_x)
    (hcolors :
      (G.adj u₁ ((M.σ^[1]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2.1.1 ∧
       G.adj u₁ ((M.σ^[m_x - 1]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2.1.1 ∧
       G.adj u₂ ((M.σ^[i]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2.1.1 ∧
       G.adj u₂ ((M.σ^[j]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2.1.1) ∨
      (G.adj u₂ ((M.σ^[1]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2.1.1 ∧
       G.adj u₂ ((M.σ^[m_x - 1]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2.1.1 ∧
       G.adj u₁ ((M.σ^[i]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2.1.1 ∧
       G.adj u₁ ((M.σ^[j]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2.1.1)) :
    False := by
  classical
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  let d_xy : Dart H := ⟨((x, y), false), hxy⟩
  let d_yx : Dart H := ⟨((x, y), true), hxy⟩
  have h4H : 4 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    bicBoth_card_U_ge_four h5 hGbr hpf hadj hdegW hdegU hHbr
  have hconn : IsBipConnected H := isBipConnected_of_isBrace hHbr h4H
  have : Nonempty ({u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ⊕ {w : {w : W // w ≠ w₀} // w ≠ w₂}) := ⟨Sum.inl x⟩
  have : Nonempty M.F := ⟨M.faceOf d_xy⟩
  obtain ⟨pm, hpm, hpm_xy⟩ := exists_pm_with_edge hHbr (by omega) x y hxy
  have hσx_iter : ∀ r, ((M.σ^[r]) d_xy).1.1.1 = x ∧ ((M.σ^[r]) d_xy).1.2 = false := fun r ↦ by
    have ht : ((M.σ^[r]) d_xy).tail = Sum.inl x := by
      induction r with | zero => rfl | succ r ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
    rcases hd : (M.σ^[r]) d_xy with ⟨⟨⟨u', w'⟩, b⟩, _⟩
    rw [hd] at ht; cases b <;> simp [Dart.tail] at ht; exact ⟨ht, rfl⟩
  have hσx_inj : ∀ a b, a < m_x → b < m_x → ((M.σ^[a]) d_xy).1.1.2 = ((M.σ^[b]) d_xy).1.1.2 → a = b := by
    intro a b ha hb hw
    have hdeq : (M.σ^[a]) d_xy = (M.σ^[b]) d_xy := by
      apply Subtype.ext; apply Prod.ext
      · exact Prod.ext ((hσx_iter a).1.trans (hσx_iter b).1.symm) hw
      · exact (hσx_iter a).2.trans (hσx_iter b).2.symm
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (M.σ^[b - a]) d_xy = d_xy := by
        have h2 : (M.σ^[a]) ((M.σ^[b - a]) d_xy) = (M.σ^[a]) d_xy := by
          rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]; exact hdeq.symm
        exact (Equiv.Perm.iterate_eq_pow _ _ ▸ (M.σ ^ a).injective) h2
      exact hσx_min (b - a) (by omega) (by omega) h1
    · have h1 : (M.σ^[a - b]) d_xy = d_xy := by
        have h2 : (M.σ^[b]) ((M.σ^[a - b]) d_xy) = (M.σ^[b]) d_xy := by
          rw [← Function.iterate_add_apply, show b + (a - b) = a by omega]; exact hdeq
        exact (Equiv.Perm.iterate_eq_pow _ _ ▸ (M.σ ^ b).injective) h2
      exact hσx_min (a - b) (by omega) (by omega) h1
  let z_i := ((M.σ^[i]) d_xy).1.1.2
  let z_j := ((M.σ^[j]) d_xy).1.1.2
  have hzi_ne : z_i ≠ y := fun h ↦ by have := hσx_inj i 0 (by omega) (by omega) h; omega
  have hzj_ne : z_j ≠ y := fun h ↦ by have := hσx_inj j 0 (by omega) (by omega) h; omega
  have hzij : z_i ≠ z_j := fun h ↦ by have := hσx_inj i j (by omega) hj h; omega
  have hxi : H.adj x z_i := by have h := ((M.σ^[i]) d_xy).2; rwa [(hσx_iter i).1] at h
  have hxj : H.adj x z_j := by have h := ((M.σ^[j]) d_xy).2; rwa [(hσx_iter j).1] at h
  obtain ⟨P₀, Q₀, hP0_nox, hQ0_nox, hP0Q0_disj, hP0h, hP0l, hQ0h, hQ0l⟩ :=
    case7_lemma51 hHbr pm x y hpm_xy z_i z_j hzi_ne hzj_ne hzij hxi hxj
  -- Helper: given ANY neighbor w_t ∈ U_H  {x} of y, reroute either P₀ or Q₀ to end at w_t!
  have hreroute_y : ∀ (w_t : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}), w_t ≠ x → H.adj w_t y →
      ∃ (P Q : DirPath H pm),
        x ∉ P.verts ∧ x ∉ Q.verts ∧ (∀ u ∈ P.verts, u ∉ Q.verts) ∧
        pm P.head = z_i ∧ pm Q.head = z_j ∧ H.adj P.last y ∧ H.adj Q.last y ∧
        ((P.last = w_t ∧ Q.last = Q₀.last) ∨ (P.last = P₀.last ∧ Q.last = w_t)) := by
    intro w_t hwt_x hwt_y
    by_cases hwtP : w_t ∈ P₀.verts
    · obtain ⟨P', hP'h, hP'l, hP'sub⟩ := dirPath_prefix_to P₀ w_t hwtP
      exact ⟨P', Q₀, fun h ↦ hP0_nox (hP'sub x h), hQ0_nox,
        fun u huP' huQ0 ↦ hP0Q0_disj u (hP'sub u huP') huQ0,
        hP'h ▸ hP0h, hQ0h, hP'l ▸ hwt_y, hQ0l, Or.inl ⟨hP'l, rfl⟩⟩
    · by_cases hwtQ : w_t ∈ Q₀.verts
      · obtain ⟨Q', hQ'h, hQ'l, hQ'sub⟩ := dirPath_prefix_to Q₀ w_t hwtQ
        exact ⟨P₀, Q', hP0_nox, fun h ↦ hQ0_nox (hQ'sub x h),
          fun u huP0 huQ' ↦ hP0Q0_disj u huP0 (hQ'sub u huQ'),
          hP0h, hQ'h ▸ hQ0h, hP0l, hQ'l ▸ hwt_y, Or.inr ⟨rfl, hQ'l⟩⟩
      · -- Find a DirPath from P₀ ∪ Q₀ to {w_t} avoiding x via exists_dirPath_to_target_of_isBrace!
        let src : Finset {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := P₀.verts.toFinset ∪ Q₀.verts.toFinset
        have hsrc_ne : src.Nonempty := by
          rcases List.exists_mem_of_ne_nil P₀.verts P₀.hne with ⟨u, hu⟩
          exact ⟨u, Finset.mem_union_left _ (List.mem_toFinset.mpr hu)⟩
        have hdisj_wt : Disjoint src {w_t} := by
          rw [Finset.disjoint_singleton_right]; simp [src, hwtP, hwtQ]
        obtain ⟨S, hShd, hSlast, hSlen, hSint⟩ := exists_dirPath_to_target_of_isBrace hHbr pm hpm
          src {w_t} x hsrc_ne hdisj_wt
          (by simp [src, hP0_nox, hQ0_nox]) (by simp [hwt_x.symm]) (Finset.singleton_nonempty w_t)
        rw [Finset.mem_singleton] at hSlast
        have hStail_not : ∀ u ∈ S.verts.tail, u ∉ src ∧ u ≠ x := by
          intro u hu
          rcases List.getElem_of_mem hu with ⟨t, ht, hteq⟩
          simp only [List.length_tail, List.getElem_tail] at ht hteq
          by_cases hlast : t + 1 = S.verts.length - 1
          · have hu_eq : u = w_t := by
              rw [← hteq, ← hSlast, DirPath.last, List.getLast_eq_getElem]; congr 1
            subst hu_eq; exact ⟨by simp [src, hwtP, hwtQ], hwt_x⟩
          · have hmem_int : u ∈ S.verts.tail.dropLast := by
              rw [List.mem_iff_getElem]
              refine ⟨t, by simp; omega, ?_⟩
              simp [List.getElem_dropLast, List.getElem_tail, hteq]
            exact ⟨(hSint u hmem_int).1, (hSint u hmem_int).2.2⟩
        -- Splice prefix of P₀ (or Q₀) with S via dirPath_rev_dual + dirPath_splice_suffix!
        have hsplice_prefix : ∀ (D : DirPath H pm), S.head ∈ D.verts →
            (∀ u ∈ S.verts.tail, u ∉ D.verts) →
            ∃ D' : DirPath H pm,
              D'.head = D.head ∧ D'.last = w_t ∧
              ∀ u ∈ D'.verts, u ∈ D.verts ∨ u ∈ S.verts.tail := by
          intro D hSD hSt_D
          obtain ⟨DD, hDDv, hDDh, hDDl⟩ := dirPath_rev_dual (H := H.dual) pm.symm D
          obtain ⟨SD, hSDv, hSDh, hSDl⟩ := dirPath_rev_dual (H := H.dual) pm.symm S
          have hSDlast : SD.last ∈ DD.verts := by
            simp only [hSDl, hDDv, List.mem_reverse, List.mem_map]
            exact ⟨S.head, hSD, rfl⟩
          have hSD_disj : ∀ w ∈ SD.verts.dropLast, w ∉ DD.verts := by
            intro w hw hwD
            rw [hDDv, List.mem_reverse, List.mem_map] at hwD
            rcases hwD with ⟨u, huD, rfl⟩
            rcases List.getElem_of_mem hw with ⟨t, ht, hteq⟩
            simp only [List.length_dropLast, List.getElem_dropLast] at ht hteq
            have hSDlen : SD.verts.length = S.verts.length := by rw [hSDv]; simp
            have hw_eq : pm u = pm (S.verts[S.verts.length - 1 - t]'(by omega)) := by
              have h1 : pm u = ((S.verts.map pm.symm.symm).reverse)[t]'(by rw [← hSDv]; omega) :=
                hteq.symm.trans (by congr 1)
              simpa only [List.getElem_reverse, List.getElem_map, List.length_map, Equiv.symm_symm] using h1
            have hu_eq : u = S.verts[S.verts.length - 1 - t]'(by omega) := pm.injective hw_eq
            have hu_tail : u ∈ S.verts.tail := by
              rw [List.mem_iff_getElem]
              refine ⟨S.verts.length - 2 - t, by simp; omega, ?_⟩
              simp only [List.getElem_tail, hu_eq]; congr 1; omega
            exact hSt_D u hu_tail huD
          obtain ⟨DD', hDD'h, hDD'l, hDD'sub⟩ := dirPath_splice_suffix SD DD hSDlast hSD_disj
          obtain ⟨D', hD'v, hD'h, hD'l⟩ := dirPath_rev_dual (H := H) pm DD'
          refine ⟨D', ?_, ?_, fun u hu ↦ ?_⟩
          · simp only [hD'h, hDD'l, hDDl, Equiv.symm_symm, Equiv.symm_apply_apply]; rfl
          · simp only [hD'l, hDD'h, hSDh, Equiv.symm_symm, Equiv.symm_apply_apply]; exact hSlast
          · rw [hD'v, List.mem_reverse, List.mem_map] at hu
            rcases hu with ⟨w, hw, heq⟩
            have hw_eq : w = pm u := by rw [← heq, Equiv.apply_symm_apply]
            subst hw_eq
            rcases hDD'sub (pm u) hw with h1 | h2
            · right
              rcases List.getElem_of_mem h1 with ⟨t, ht, hteq⟩
              simp only [List.length_dropLast, List.getElem_dropLast] at ht hteq
              have hSDlen : SD.verts.length = S.verts.length := by rw [hSDv]; simp
              have hw_eq : pm u = pm (S.verts[S.verts.length - 1 - t]'(by omega)) := by
                have h1 : pm u = ((S.verts.map pm.symm.symm).reverse)[t]'(by rw [← hSDv]; omega) :=
                  hteq.symm.trans (by congr 1)
                simpa only [List.getElem_reverse, List.getElem_map, List.length_map, Equiv.symm_symm] using h1
              have hu_eq : u = S.verts[S.verts.length - 1 - t]'(by omega) := pm.injective hw_eq
              rw [List.mem_iff_getElem]
              refine ⟨S.verts.length - 2 - t, by simp; omega, ?_⟩
              simp only [List.getElem_tail, hu_eq]; congr 1; omega
            · left
              rw [hDDv, List.mem_reverse, List.mem_map] at h2
              rcases h2 with ⟨u', hu', heq'⟩
              exact pm.injective heq' ▸ hu'
        rcases Finset.mem_union.mp hShd with hS_P | hS_Q
        · obtain ⟨P', hP'h, hP'l, hP'sub⟩ := hsplice_prefix P₀ (List.mem_toFinset.mp hS_P)
            (fun u hu hP ↦ (hStail_not u hu).1 (Finset.mem_union_left _ (List.mem_toFinset.mpr hP)))
          refine ⟨P', Q₀,
            fun hx ↦ (hP'sub x hx).elim hP0_nox (fun h ↦ (hStail_not x h).2 rfl),
            hQ0_nox,
            fun u huP' huQ0 ↦ (hP'sub u huP').elim (fun h ↦ hP0Q0_disj u h huQ0)
              (fun h ↦ (hStail_not u h).1 (Finset.mem_union_right _ (List.mem_toFinset.mpr huQ0))),
            hP'h ▸ hP0h, hQ0h, hP'l ▸ hwt_y, hQ0l, Or.inl ⟨hP'l, rfl⟩⟩
        · obtain ⟨Q', hQ'h, hQ'l, hQ'sub⟩ := hsplice_prefix Q₀ (List.mem_toFinset.mp hS_Q)
            (fun u hu hQ ↦ (hStail_not u hu).1 (Finset.mem_union_right _ (List.mem_toFinset.mpr hQ)))
          refine ⟨P₀, Q', hP0_nox,
            fun hx ↦ (hQ'sub x hx).elim hQ0_nox (fun h ↦ (hStail_not x h).2 rfl),
            fun u huP0 huQ' ↦ (hQ'sub u huQ').elim (fun h ↦ hP0Q0_disj u huP0 h)
              (fun h ↦ (hStail_not u h).1 (Finset.mem_union_left _ (List.mem_toFinset.mpr huP0))),
            hP0h, hQ'h ▸ hQ0h, hP0l, hQ'l ▸ hwt_y, Or.inr ⟨rfl, hQ'l⟩⟩
  -- Helper: from G.dual.IsBrace on {w₀, w_a}, w_a ∈ {w₁, w₂} has a neighbor u_a ∉ {u₀, u₁, u₂}!
  have hex_y_nbr : ∀ w_a : W, w_a = w₁.1 ∨ w_a = w₂.1 →
      ∃ u_a : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}, u_a ≠ x ∧ G.adj u_a.1.1 w_a ∧ H.adj u_a y := by
    intro w_a hwa
    have hwa_ne0 : w_a ≠ w₀ := by rcases hwa with rfl | rfl; exact w₁.2; exact w₂.2
    have hcardW : 5 ≤ Fintype.card W := by rw [← hGbr.1]; exact h5
    let S : Finset W := {w₀, w_a}
    have hScard : S.card = 2 := Finset.card_pair hwa_ne0.symm
    have hN := (isBrace_dual hGbr).2 S (by simp [S]) (by omega)
    let bad : Finset U := {u₀, u₁, u₂}
    have hbad_le : bad.card ≤ 3 := by
      calc bad.card ≤ ({u₁, u₂} : Finset U).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({u₂} : Finset U).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 3 := by simp
    have hdiff : (Finset.univ.filter (fun u : U ↦ ∃ w ∈ S, G.adj u w) \ bad).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have hsub := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle := Finset.card_le_card hsub
      have hN' : S.card + 2 ≤ (Finset.univ.filter (fun u : U ↦ ∃ w ∈ S, G.adj u w)).card := hN
      omega
    rcases hdiff with ⟨u, hu⟩
    rw [Finset.mem_sdiff, Finset.mem_filter] at hu
    rcases hu with ⟨⟨_, w, hwS, hGuw⟩, hubad⟩
    have hu0 : u ≠ u₀ := fun h ↦ hubad (by simp [bad, h])
    have hu1 : u ≠ u₁ := fun h ↦ hubad (by simp [bad, h])
    have hu2 : u ≠ u₂ := fun h ↦ hubad (by simp [bad, h])
    have hww : w = w_a := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hwS
      rcases hwS with hw0 | hwa'
      · exfalso; rw [hw0] at hGuw
        have : (deleteEdge G u₀ w₀).adj u w₀ := ⟨hGuw, fun ⟨h, _⟩ ↦ hu0 h⟩
        rcases (hdegW.2 u).mp this with h1 | h2
        · exact hu1 h1
        · exact hu2 h2
      · exact hwa'
    rw [hww] at hGuw
    let uH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u, hu2⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩
    refine ⟨uH, fun h ↦ hu1 (congrArg (fun z : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ z.1.1) h), hGuw, ?_⟩
    simp only [H, bicBothGraph, bicontractU, bicontractW, BipGraph.dual, y, ↓reduceIte]
    rcases hwa with h1 | h2
    · left; simp only [deleteEdge, uH, hu1, ↓reduceIte]; exact ⟨h1 ▸ hGuw, fun ⟨h, _⟩ ↦ hu0 h⟩
    · right; simp only [deleteEdge, uH, hu1, ↓reduceIte]; exact ⟨h2 ▸ hGuw, fun ⟨h, _⟩ ↦ hu0 h⟩
  -- Helper: finish once we have disjoint P, Q starting at z_i, z_j with opposite y-colors on P.last, Q.last!
  have hfinish : ∀ (P Q : DirPath H pm),
      x ∉ P.verts → x ∉ Q.verts → (∀ u ∈ P.verts, u ∉ Q.verts) →
      pm P.head = z_i → pm Q.head = z_j → H.adj P.last y → H.adj Q.last y →
      ((G.adj P.last.1.1 w₂.1 ∧ G.adj Q.last.1.1 w₁.1) ∨
       (G.adj P.last.1.1 w₁.1 ∧ G.adj Q.last.1.1 w₂.1)) →
      False := by
    intro P Q hPnox hQnox hPQ hPh hQh hPl hQl hy_opp
    obtain ⟨l, hl_lt, hl_eq⟩ := hσy_surj ⟨((P.last, y), true), hPl⟩ rfl
    obtain ⟨k, hk_lt, hk_eq⟩ := hσy_surj ⟨((Q.last, y), true), hQl⟩ rfl
    have hl_pos : 1 ≤ l := by
      by_contra h0; have : l = 0 := by omega
      subst this; simp at hl_eq; have hxp : x = P.last := hl_eq.1; exact hPnox (hxp ▸ List.getLast_mem P.hne)
    have hk_pos : 1 ≤ k := by
      by_contra h0; have : k = 0 := by omega
      subst this; simp at hk_eq; have hxq : x = Q.last := hk_eq.1; exact hQnox (hxq ▸ List.getLast_mem Q.hne)
    have hP_last_eq : P.last = ((M.σ^[l]) d_yx).1.1.1 := by rw [hl_eq]
    have hQ_last_eq : Q.last = ((M.σ^[k]) d_yx).1.1.1 := by rw [hk_eq]
    rcases hcolors with ⟨hz1_1, hzm_1, hzi_2, hzj_2⟩ | ⟨hz1_2, hzm_2, hzi_1, hzj_1⟩
    · rcases hy_opp with ⟨hP_y2, hQ_y1⟩ | ⟨hP_y1, hQ_y2⟩
      · -- Shift P.head i → 1 (x1): P' has (x1, y2), Q has (x2, y1)!
        obtain ⟨P', hP'nox, hP'Q, hP'h, hP'l⟩ := case7_obs2_shift_i hHbr M hconn x y hxy m_x m_y
          hσx_per hσx_min hσy_per hσy_min pm hpm hpm_xy P Q hPnox hQnox hPQ
          i j k l hi hij hj hk_pos hk_lt hl_pos hl_lt hPh hP_last_eq hQh hQ_last_eq
        exact not_pfaffian_bicBoth_H37c hpf hadj hdegW hdegU hHbr hu1w1 pm hpm hpm_xy
          P' Q hP'nox hQnox hP'Q (by rw [hP'h]; exact hz1_1) (by rw [hP'l]; exact hP_y2)
          (by rw [hQh]; exact hzj_2) hQ_y1
      · -- Shift Q.head j → m_x - 1 (x1): Q' has (x1, y2), P has (x2, y1)!
        obtain ⟨Q', hQ'nox, hPQ', hQ'h, hQ'l⟩ := case7_obs2_shift_j hHbr M hconn x y hxy m_x m_y
          hσx_per hσx_min hσy_per hσy_min pm hpm hpm_xy P Q hPnox hQnox hPQ
          i j k l hi hij hj hk_pos hk_lt hl_pos hl_lt hPh hP_last_eq hQh hQ_last_eq
        exact not_pfaffian_bicBoth_H37c hpf hadj hdegW hdegU hHbr hu1w1 pm hpm hpm_xy
          Q' P hQ'nox hPnox (fun u huQ' huP ↦ hPQ' u huP huQ') (by rw [hQ'h]; exact hzm_1) (by rw [hQ'l]; exact hQ_y2)
          (by rw [hPh]; exact hzi_2) hP_y1
    · rcases hy_opp with ⟨hP_y2, hQ_y1⟩ | ⟨hP_y1, hQ_y2⟩
      · -- Shift Q.head j → m_x - 1 (x2): P has (x1, y2), Q' has (x2, y1)!
        obtain ⟨Q', hQ'nox, hPQ', hQ'h, hQ'l⟩ := case7_obs2_shift_j hHbr M hconn x y hxy m_x m_y
          hσx_per hσx_min hσy_per hσy_min pm hpm hpm_xy P Q hPnox hQnox hPQ
          i j k l hi hij hj hk_pos hk_lt hl_pos hl_lt hPh hP_last_eq hQh hQ_last_eq
        exact not_pfaffian_bicBoth_H37c hpf hadj hdegW hdegU hHbr hu1w1 pm hpm hpm_xy
          P Q' hPnox hQ'nox hPQ' (by rw [hPh]; exact hzi_1) hP_y2
          (by rw [hQ'h]; exact hzm_2) (by rw [hQ'l]; exact hQ_y1)
      · -- Shift P.head i → 1 (x2): Q has (x1, y2), P' has (x2, y1)!
        obtain ⟨P', hP'nox, hP'Q, hP'h, hP'l⟩ := case7_obs2_shift_i hHbr M hconn x y hxy m_x m_y
          hσx_per hσx_min hσy_per hσy_min pm hpm hpm_xy P Q hPnox hQnox hPQ
          i j k l hi hij hj hk_pos hk_lt hl_pos hl_lt hPh hP_last_eq hQh hQ_last_eq
        exact not_pfaffian_bicBoth_H37c hpf hadj hdegW hdegU hHbr hu1w1 pm hpm hpm_xy
          Q P' hQnox hP'nox (fun u huQ huP' ↦ hP'Q u huP' huQ) (by rw [hQh]; exact hzj_1) hQ_y2
          (by rw [hP'h]; exact hz1_2) (by rw [hP'l]; exact hP_y1)
  -- Check y-colors of P₀.last and Q₀.last (each is adjacent to w₁.1 or w₂.1 in G!)
  have hy_col : ∀ u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}, u ≠ x → H.adj u y →
      G.adj u.1.1 w₁.1 ∨ G.adj u.1.1 w₂.1 := by
    intro u hux huy
    have hu1 : u.1.1 ≠ u₁ := fun h ↦ hux (Subtype.ext (Subtype.ext h))
    have huy' : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj u.1 w₁ ∨
                (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj u.1 w₂ := by
      simpa [H, bicBothGraph, bicontractU, bicontractW, BipGraph.dual, y] using huy
    rcases huy' with h1 | h2
    · left; simp only [bicontractW, deleteEdge, hu1, ↓reduceIte] at h1; exact h1.1
    · right; simp only [bicontractW, deleteEdge, hu1, ↓reduceIte] at h2; exact h2.1
  rcases hy_col P₀.last (fun h ↦ hP0_nox (h ▸ List.getLast_mem P₀.hne)) hP0l with hP1 | hP2 <;>
  rcases hy_col Q₀.last (fun h ↦ hQ0_nox (h ▸ List.getLast_mem Q₀.hne)) hQ0l with hQ1 | hQ2
  · -- Both y1: reroute one to a y2-neighbor!
    obtain ⟨w_t, hwt_x, hwt_y2, hwt_H⟩ := hex_y_nbr w₂.1 (Or.inr rfl)
    obtain ⟨P, Q, hPn, hQn, hPQ, hPh, hQh, hPl, hQl, hlast⟩ := hreroute_y w_t hwt_x hwt_H
    exact hfinish P Q hPn hQn hPQ hPh hQh hPl hQl (hlast.imp
      (fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ hwt_y2, h2 ▸ hQ1⟩)
      (fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ hP1, h2 ▸ hwt_y2⟩))
  · exact hfinish P₀ Q₀ hP0_nox hQ0_nox hP0Q0_disj hP0h hQ0h hP0l hQ0l (Or.inr ⟨hP1, hQ2⟩)
  · exact hfinish P₀ Q₀ hP0_nox hQ0_nox hP0Q0_disj hP0h hQ0h hP0l hQ0l (Or.inl ⟨hP2, hQ1⟩)
  · -- Both y2: reroute one to a y1-neighbor!
    obtain ⟨w_t, hwt_x, hwt_y1, hwt_H⟩ := hex_y_nbr w₁.1 (Or.inl rfl)
    obtain ⟨P, Q, hPn, hQn, hPQ, hPh, hQh, hPl, hQl, hlast⟩ := hreroute_y w_t hwt_x hwt_H
    exact hfinish P Q hPn hQn hPQ hPh hQh hPl hQl (hlast.elim
      (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1 ▸ hwt_y1, h2 ▸ hQ2⟩)
      (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1 ▸ hP2, h2 ▸ hwt_y1⟩))

end Case7Part3

end MathLean.Erdos151.D5.BicBoth

-- === Merged from hbicBoth_caseB_case7_part4.lean ===
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000

/-!
# D5 Case B — Case 7 Part 4: Mirror Map, Subcase 7.1 (Fig 38a), Subcase 7.4 (Fig 39d/e/c), & Assembly

This module proves:
1. `SphereBipMap.mirror`: reverses the cyclic rotation `σ ↦ σ⁻¹` (swapping the two faces on each edge).
2. `hbicBoth_case7_opp_face` & `hbicBoth_case7_opp_face_mirror`: Subcase 7.1 (Figure 38a).
3. `hbicBoth_case7_unique_disconnected`: Subcase 7.4 when `K = H - {z_i, x, y, w_k}` is disconnected
   (builds a `Trisector G` with all 3 pieces matching minors of `G`).
4. `hbicBoth_case7_unique_connected`: Subcase 7.4 when `K` is connected (McCuaig p. 71 → `False`).
5. `hbicBoth_case7`: Unconditional Case 7 (`H.adj x y`) theorem.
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
open MathLean.Erdos151.D5.BicWCaseB

section Case7Part4

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-! ### Part 1: `mirrorSphereBipMap` (reversing rotation `σ ↦ σ⁻¹`) -/

lemma exists_min_period_perm {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) (a : α) :
    ∃ n : ℕ, 0 < n ∧ (π^[n]) a = a ∧ ∀ r, 0 < r → r < n → (π^[r]) a ≠ a := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ (π^[n]) a = a := by
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ (π^[k]) a)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine ⟨j - i, by omega, ?_⟩
      apply (π ^ i).injective
      change (π^[i]) ((π^[j - i]) a) = (π^[i]) a
      rw [← Function.iterate_add_apply, show i + (j - i) = j by omega, heq.symm]
    · refine ⟨i - j, by omega, ?_⟩
      apply (π ^ j).injective
      change (π^[j]) ((π^[i - j]) a) = (π^[j]) a
      rw [← Function.iterate_add_apply, show j + (i - j) = i by omega, heq]
  let n := Nat.find hex
  have hn := Nat.find_spec hex
  exact ⟨n, hn.1, hn.2, fun r hr1 hr2 h ↦ Nat.find_min hex hr2 ⟨hr1, h⟩⟩

/-- Mirror (orientation-reversed) sphere embedding: `σ' = σ⁻¹`, `faceOf' d = faceOf (rev d)`. -/
def mirrorSphereBipMap {H : BipGraph U W} (M : SphereBipMap H) : SphereBipMap H where
  σ := M.σ.symm
  tail_σ d := by
    have h := M.tail_σ (M.σ.symm d)
    simpa using h.symm
  σ_trans d₁ d₂ h := by
    obtain ⟨k, hk⟩ := M.σ_trans d₂ d₁ h.symm
    refine ⟨k, ?_⟩
    rw [← hk]
    clear hk h
    induction k generalizing d₂ with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
      rw [ih (M.σ d₂)]; simp
  F := M.F
  instFintypeF := M.instFintypeF
  instDecEqF := M.instDecEqF
  faceOf d := M.faceOf (Dart.rev d)
  faceOf_surj f := by
    obtain ⟨d, rfl⟩ := M.faceOf_surj f
    exact ⟨Dart.rev d, by simp⟩
  faceOf_eq_iff d₁ d₂ := by
    have hφ_step : ∀ d : Dart H, (M.σ.symm * (Dart.rev : Equiv.Perm (Dart H))) d =
        Dart.rev (M.φ.symm (Dart.rev d)) := by
      intro d
      change M.σ.symm (Dart.rev d) = Dart.rev ((M.σ * Dart.rev).symm (Dart.rev d))
      rw [Equiv.Perm.mul_def]
      simp
    have hφ_iter : ∀ (k : ℕ) (d : Dart H),
        ((M.σ.symm * (Dart.rev : Equiv.Perm (Dart H)))^[k]) d =
          Dart.rev ((M.φ.symm^[k]) (Dart.rev d)) := by
      intro k
      induction k with
      | zero => intro d; simp
      | succ k ih =>
        intro d
        rw [Function.iterate_succ_apply', ih, hφ_step, Dart.rev_rev, Function.iterate_succ_apply']
    have hrev_orb : ∀ (a b : Dart H), (∃ k : ℕ, (M.φ^[k]) a = b) ↔ (∃ k : ℕ, (M.φ.symm^[k]) a = b) := by
      intro a b
      constructor
      · rintro ⟨k, hk⟩
        obtain ⟨n, hn_pos, hn_per, _⟩ := exists_min_period_perm M.φ a
        have hpow : ∀ m, (M.φ^[m]) a = (M.φ^[m % n]) a := by
          intro m
          have hdiv := Nat.div_add_mod m n
          conv_lhs => rw [← hdiv, Nat.add_comm, Function.iterate_add_apply]
          clear hdiv
          induction (m / n) with
          | zero => simp
          | succ q ih =>
            rw [Nat.mul_succ, Function.iterate_add_apply, hn_per]; exact ih
        have hk' : (M.φ^[k % n]) a = b := by rw [← hpow k, hk]
        refine ⟨n - k % n, ?_⟩
        have hlt : k % n < n := Nat.mod_lt k hn_pos
        have hinv : ∀ j x, (M.φ.symm^[j]) ((M.φ^[j]) x) = x := by
          intro j; induction j with
          | zero => intro x; rfl
          | succ j ih =>
            intro x
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
            rw [ih (M.φ x)]; simp
        have h1 : (M.φ^[n - k % n]) b = a := by
          rw [← hk', ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt), hn_per]
        rw [← h1]
        exact hinv (n - k % n) b
      · rintro ⟨k, hk⟩
        obtain ⟨n, hn_pos, hn_per, _⟩ := exists_min_period_perm M.φ.symm a
        have hpow : ∀ m, (M.φ.symm^[m]) a = (M.φ.symm^[m % n]) a := by
          intro m
          have hdiv := Nat.div_add_mod m n
          conv_lhs => rw [← hdiv, Nat.add_comm, Function.iterate_add_apply]
          clear hdiv
          induction (m / n) with
          | zero => simp
          | succ q ih =>
            rw [Nat.mul_succ, Function.iterate_add_apply, hn_per]; exact ih
        have hk' : (M.φ.symm^[k % n]) a = b := by rw [← hpow k, hk]
        refine ⟨n - k % n, ?_⟩
        have hlt : k % n < n := Nat.mod_lt k hn_pos
        have hinv : ∀ j x, (M.φ^[j]) ((M.φ.symm^[j]) x) = x := by
          intro j; induction j with
          | zero => intro x; rfl
          | succ j ih =>
            intro x
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
            rw [ih (M.φ.symm x)]; simp
        have h1 : (M.φ.symm^[n - k % n]) b = a := by
          rw [← hk', ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt), hn_per]
        rw [← h1]
        exact hinv (n - k % n) b
    rw [M.faceOf_eq_iff]; change (∃ k, (M.φ^[k]) (Dart.rev d₁) = Dart.rev d₂) ↔ _; rw [hrev_orb]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [hφ_iter, hk, Dart.rev_rev]⟩
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [hφ_iter] at hk
      have := congrArg Dart.rev hk
      simpa using this
  euler := M.euler

lemma mirrorSphereBipMap_σ_iter {H : BipGraph U W} (M : SphereBipMap H)
    (d : Dart H) (m : ℕ) (hper : (M.σ^[m]) d = d) :
    ∀ r ≤ m, ((mirrorSphereBipMap M).σ^[r]) d = (M.σ^[m - r]) d := by
  intro r hr
  have hinv : ∀ j x, (M.σ.symm^[j]) ((M.σ^[j]) x) = x := by
    intro j; induction j with
    | zero => intro x; rfl
    | succ j ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
      rw [ih (M.σ x)]; simp
  change (M.σ.symm^[r]) d = (M.σ^[m - r]) d
  conv_lhs => rw [← hper, show m = r + (m - r) by omega, Function.iterate_add_apply]
  exact hinv r ((M.σ^[m - r]) d)

/-! ### Part 2: Subcase 7.1 (Figure 38a, Opposite Colors on Same Facial Cycle) -/

/-- **Subcase 7.1 (Figure 38a):**
In Case 7 (`H.adj x y`, `G.adj u₁ w₁.1`), consider the face `F = M.faceOf d_yx` containing
`w_{m_y - 1} - y - x - z₁`. If:
- `xz₁` has color `c` and `w_{m_y - 1} y` has the opposite color `¬ c`, AND
- there exists an `x`-neighbor `z_j` (`2 ≤ j < m_x`) of color `¬ c`, AND
- there exists a `y`-neighbor `w_k` (`1 ≤ k < m_y - 1`) of color `c`,
then `False`. -/
theorem hbicBoth_case7_opp_face
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (M : SphereBipMap (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hu1w1 : G.adj u₁ w₁.1)
    (hxy : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩)
    (m_x m_y : ℕ) (hm_x : 3 ≤ m_x) (hm_y : 3 ≤ m_y)
    (hσx_per : (M.σ^[m_x]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩ =
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩)
    (hσx_min : ∀ r, 0 < r → r < m_x → (M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩ ≠
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩)
    (hσy_per : (M.σ^[m_y]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩ =
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩)
    (hσy_min : ∀ r, 0 < r → r < m_y → (M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩ ≠
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩)
    (j k : ℕ) (hj1 : 2 ≤ j) (hj2 : j < m_x) (hk1 : 1 ≤ k) (hk2 : k < m_y - 1)
    (hcolors :
      (G.adj u₁ ((M.σ^[1]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2.1.1 ∧
       G.adj ((M.σ^[m_y - 1]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1.1.1 w₂.1 ∧
       G.adj u₂ ((M.σ^[j]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2.1.1 ∧
       G.adj ((M.σ^[k]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1.1.1 w₁.1) ∨
      (G.adj u₂ ((M.σ^[1]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2.1.1 ∧
       G.adj ((M.σ^[m_y - 1]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1.1.1 w₁.1 ∧
       G.adj u₁ ((M.σ^[j]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2.1.1 ∧
       G.adj ((M.σ^[k]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1.1.1 w₂.1)) :
    False := by
  classical
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  let d_xy : Dart H := ⟨((x, y), false), hxy⟩
  let d_yx : Dart H := ⟨((x, y), true), hxy⟩
  have h4H : 4 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    bicBoth_card_U_ge_four h5 hGbr hpf hadj hdegW hdegU hHbr
  have hshH : StrictHall H := strictHall_of_isBrace hHbr (by omega)
  have h2H : IsBip2Connected H := isBip2Connected_of_strictHall hshH (by omega)
  have : Nonempty ({u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ⊕ {w : {w : W // w ≠ w₀} // w ≠ w₂}) := ⟨Sum.inl x⟩
  -- Facial cycle F = M.faceOf d_yx
  let F := M.faceOf d_yx
  obtain ⟨L, hL_pos, hL_per, hL_min⟩ := exists_min_period_perm M.φ d_yx
  have hdir_iter : ∀ r, ((M.φ^[r]) d_yx).dir = (r % 2 == 0) := fun r ↦ by
    rw [φ_iter_dir]; rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [d_yx, Dart.dir, h]
  have hL_even : L % 2 = 0 := by
    have h1 := hdir_iter L
    rw [hL_per] at h1
    change true = (L % 2 == 0) at h1
    simpa using h1.symm
  let n := L / 2
  have hL_eq : L = 2 * n := by omega
  have hper : (M.φ^[2 * n]) d_yx = d_yx := hL_eq ▸ hL_per
  have hmin : ∀ r, 0 < r → r < 2 * n → (M.φ^[r]) d_yx ≠ d_yx := fun r hr1 hr2 ↦ hL_min r hr1 (by omega)
  have hface_iter : ∀ r, M.faceOf ((M.φ^[r]) d_yx) = F := fun r ↦ by
    induction r with | zero => rfl | succ r ih => rw [Function.iterate_succ_apply', M.faceOf_φ, ih]
  have hn : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    have h2eq : (M.φ^[2]) d_yx = d_yx := by simpa [hn1] using hper
    -- φ d_yx = σ (rev d_yx) = σ d_xy, and φ² d_yx = d_yx implies σ d_xy = rev (σ⁻¹ d_yx) = rev ((σ^[m_y-1]) d_yx),
    -- so ((M.σ^[1]) d_xy).1.1.2 = y, contradicting hσx_min!
    have hφ1 : M.φ d_yx = M.σ d_xy := rfl
    have hφ2 : M.σ (Dart.rev (M.σ d_xy)) = d_yx := by
      have hrev : Dart.rev d_yx = d_xy := rfl
      simpa [Function.iterate_succ_apply', SphereBipMap.φ, hrev] using h2eq
    have htail1 : (M.σ d_xy).tail = Sum.inl x := M.tail_σ d_xy
    have hhead1 : (Dart.rev (M.σ d_xy)).tail = (M.σ d_xy).head := Dart.tail_rev _
    have hhead2 : (M.σ (Dart.rev (M.σ d_xy))).tail = (Dart.rev (M.σ d_xy)).tail := M.tail_σ _
    rw [hφ2] at hhead2
    have hheq : (M.σ d_xy).head = Sum.inr y := hhead1.symm.trans hhead2.symm
    have hdeq : M.σ d_xy = d_xy := by
      rcases hd : M.σ d_xy with ⟨⟨⟨u', w'⟩, b⟩, _⟩
      rw [hd] at htail1 hheq
      cases b <;> simp [Dart.tail, Dart.head] at htail1 hheq
      exact Subtype.ext (Prod.ext (Prod.ext htail1 hheq) rfl)
    exact hσx_min 1 (by omega) (by omega) (by simpa using hdeq)
  have hsurj : ∀ d : Dart H, M.faceOf d = F → ∃ r < 2 * n, (M.φ^[r]) d_yx = d := by
    intro d hd
    obtain ⟨m, hm⟩ := (M.faceOf_eq_iff d_yx d).mp hd.symm
    refine ⟨m % (2 * n), Nat.mod_lt m (by omega), ?_⟩
    have hpow : ∀ q, (M.φ^[q]) d_yx = (M.φ^[q % (2 * n)]) d_yx := by
      intro q
      have hdiv := Nat.div_add_mod q (2 * n)
      conv_lhs => rw [← hdiv, Nat.add_comm, Function.iterate_add_apply]
      clear hdiv
      suffices h : (M.φ^[2 * n * (q / (2 * n))]) d_yx = d_yx by rw [h]
      induction (q / (2 * n)) with
      | zero => simp
      | succ s ih => rw [Nat.mul_succ, Function.iterate_add_apply, hper]; exact ih
    rw [← hpow m]; exact hm
  -- Apply exists_pm_fitting_face to F = M.faceOf d_yx!
  obtain ⟨pm, hpm, hpm_face⟩ := exists_pm_fitting_face M hshH (by omega) F n hn d_yx rfl rfl hper hmin
  let uF : Fin n → {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := fun r ↦ ((M.φ^[2 * r.val]) d_yx).1.1.1
  let wF : Fin n → {w : {w : W // w ≠ w₀} // w ≠ w₂} := fun r ↦ ((M.φ^[2 * r.val]) d_yx).1.1.2
  have huF0 : uF ⟨0, by omega⟩ = x := rfl
  have hwF0 : wF ⟨0, by omega⟩ = y := rfl
  have hpm_xy : pm x = y := by simpa [uF, wF] using hpm_face ⟨0, by omega⟩
  have htail_even : ∀ r : Fin n, ((M.φ^[2 * r.val]) d_yx).tail = Sum.inr (wF r) := fun r ↦ by
    have hdir := hdir_iter (2 * r.val)
    rcases hd : (M.φ^[2 * r.val]) d_yx with ⟨⟨⟨u', w'⟩, b⟩, _⟩
    rw [hd] at hdir; simp [Dart.dir] at hdir; subst hdir; simp [Dart.tail, wF, hd]
  have hhead_even : ∀ r : Fin n, ((M.φ^[2 * r.val]) d_yx).head = Sum.inl (uF r) := fun r ↦ by
    have hdir := hdir_iter (2 * r.val)
    rcases hd : (M.φ^[2 * r.val]) d_yx with ⟨⟨⟨u', w'⟩, b⟩, _⟩
    rw [hd] at hdir; simp [Dart.dir] at hdir; subst hdir; simp [Dart.head, uF, hd]
  have htail_odd : ∀ r : Fin n, ((M.φ^[2 * r.val + 1]) d_yx).tail = Sum.inl (uF r) := fun r ↦ by
    rw [Function.iterate_succ_apply', M.tail_φ, hhead_even r]
  have hhead_odd : ∀ r : Fin n, ((M.φ^[2 * r.val + 1]) d_yx).head =
      Sum.inr (wF ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := fun r ↦ by
    have h1 : ((M.φ^[2 * r.val + 2]) d_yx).tail = ((M.φ^[2 * r.val + 1]) d_yx).head := by
      rw [show 2 * r.val + 2 = (2 * r.val + 1) + 1 by omega, Function.iterate_succ_apply', M.tail_φ]
    rw [← h1]
    by_cases hlast : r.val + 1 = n
    · have h2n : 2 * r.val + 2 = 2 * n := by omega
      have hmod : (r.val + 1) % n = 0 := by rw [hlast, Nat.mod_self]
      rw [h2n, hper]; simp only [hmod]; exact htail_even ⟨0, by omega⟩
    · have hmod : (r.val + 1) % n = r.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod]
      simpa [show 2 * (r.val + 1) = 2 * r.val + 2 by omega] using htail_even ⟨r.val + 1, by omega⟩
  have hadj_odd : ∀ r : Fin n, H.adj (uF r) (wF ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := fun r ↦ by
    have ht := htail_odd r
    have hh := hhead_odd r
    rcases hd : (M.φ^[2 * r.val + 1]) d_yx with ⟨⟨⟨u', w'⟩, b⟩, hadj'⟩
    rw [hd] at ht hh
    have hdir := hdir_iter (2 * r.val + 1)
    rw [hd] at hdir; simp [Dart.dir] at hdir; subst hdir
    simp [Dart.tail, Dart.head] at ht hh
    rw [← ht, ← hh]; exact hadj'
  have htail_inj : ∀ a b, a < 2 * n → b < 2 * n →
      ((M.φ^[a]) d_yx).tail = ((M.φ^[b]) d_yx).tail → a = b := by
    intro a b ha hb ht
    by_contra hne
    have hneq_d : (M.φ^[a]) d_yx ≠ (M.φ^[b]) d_yx := by
      intro h
      rcases lt_or_gt_of_ne hne with hab | hba
      · apply hmin (b - a) (by omega) (by omega)
        apply (M.φ ^ a).injective
        change (M.φ^[a]) ((M.φ^[b - a]) d_yx) = (M.φ^[a]) d_yx
        rw [← Function.iterate_add_apply, show a + (b - a) = b by omega, h]
      · apply hmin (a - b) (by omega) (by omega)
        apply (M.φ ^ b).injective
        change (M.φ^[b]) ((M.φ^[a - b]) d_yx) = (M.φ^[b]) d_yx
        rw [← Function.iterate_add_apply, show b + (a - b) = a by omega, h.symm]
    exact hneq_d (CaseB2.SphereBipMap.face_simple_tail M h2H _ _ ((hface_iter a).trans (hface_iter b).symm) ht)
  have huF_inj : Function.Injective uF := by
    intro r₁ r₂ heq
    have h1 : ((M.φ^[2 * r₁.val + 1]) d_yx).tail = ((M.φ^[2 * r₂.val + 1]) d_yx).tail := by
      rw [htail_odd, htail_odd, heq]
    have h2 := htail_inj _ _ (by omega) (by omega) h1
    exact Fin.ext (by omega)
  -- Identify wF 1 = z₁ and uF (n - 1) = w_n!
  have hwF1 : wF ⟨1, by omega⟩ = ((M.σ^[1]) d_xy).1.1.2 := by
    have h1 : (M.φ^[1]) d_yx = (M.σ^[1]) d_xy := rfl
    have hh := hhead_odd ⟨0, by omega⟩
    rw [show 2 * 0 + 1 = 1 by omega, h1] at hh
    have hmod : (0 + 1) % n = 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hmod] at hh
    have htail_σ : ((M.σ^[1]) d_xy).tail = Sum.inl x := M.tail_σ d_xy
    rcases hd : (M.σ^[1]) d_xy with ⟨⟨⟨u', w'⟩, b⟩, _⟩
    rw [hd] at htail_σ hh
    cases b <;> simp [Dart.tail, Dart.head] at htail_σ hh
    exact hh.symm
  have huFn1 : uF ⟨n - 1, by omega⟩ = ((M.σ^[m_y - 1]) d_yx).1.1.1 := by
    have hφ_last : (M.φ^[2 * n - 1]) d_yx = Dart.rev ((M.σ^[m_y - 1]) d_yx) := by
      apply M.φ.injective
      rw [← Function.iterate_succ_apply' M.φ (2 * n - 1), show (2 * n - 1).succ = 2 * n by omega, hper]
      change d_yx = M.σ (Dart.rev (Dart.rev ((M.σ^[m_y - 1]) d_yx)))
      rw [Dart.rev_rev, ← Function.iterate_succ_apply' M.σ (m_y - 1), show (m_y - 1).succ = m_y by omega, hσy_per]
    have ht := htail_odd ⟨n - 1, by omega⟩
    rw [show 2 * (n - 1) + 1 = 2 * n - 1 by omega, hφ_last] at ht
    have htail_σ : ((M.σ^[m_y - 1]) d_yx).tail = Sum.inr y := by
      have hiter : ∀ r, ((M.σ^[r]) d_yx).tail = Sum.inr y := fun r ↦ by
        induction r with | zero => rfl | succ r ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
      exact hiter (m_y - 1)
    rcases hd : (M.σ^[m_y - 1]) d_yx with ⟨⟨⟨u', w'⟩, b⟩, _⟩
    rw [hd] at htail_σ ht
    cases b <;> simp [Dart.tail, Dart.rev] at htail_σ ht
    exact ht.symm
  -- Build DirPath P = [uF 1, uF 2, ..., uF (n - 1)] along F!
  let P_verts : List {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    (List.range (n - 1)).map (fun r ↦ if hr : r + 1 < n then uF ⟨r + 1, hr⟩ else x)
  have hP_len : P_verts.length = n - 1 := by simp [P_verts]
  have hP_ne : P_verts ≠ [] := by
    intro h
    have h1 : P_verts.length = 0 := by rw [h]; rfl
    omega
  have hP_get : ∀ i (hi : i < P_verts.length),
      P_verts[i]'hi = uF ⟨i + 1, by rw [hP_len] at hi; omega⟩ := by
    intro i hi
    have hi' : i + 1 < n := by rw [hP_len] at hi; omega
    simp [P_verts, hi']
  have hP_nd : P_verts.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    dsimp only at hab
    rw [hP_get a ha, hP_get b hb] at hab
    have := huF_inj hab
    exact Fin.ext (by simpa using congrArg Fin.val this)
  have hP_step : ∀ i (hi : i + 1 < P_verts.length),
      H.adj (P_verts[i]'(by omega)) (pm (P_verts[i + 1]'hi)) := by
    intro i hi
    have hi' : i + 1 < n - 1 := by omega
    rw [hP_get i (by omega), hP_get (i + 1) hi, hpm_face ⟨i + 2, by omega⟩]
    have hmod : (i + 1 + 1) % n = i + 2 := Nat.mod_eq_of_lt (by omega)
    simpa [hmod] using hadj_odd ⟨i + 1, by omega⟩
  let P : DirPath H pm := ⟨P_verts, hP_ne, hP_nd, hP_step⟩
  have hP_nox : x ∉ P.verts := by
    intro hxP
    obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hxP
    rw [hP_get i hi] at hix
    have := huF_inj (hix.trans huF0.symm)
    have : i + 1 = 0 := congrArg Fin.val this
    omega
  have hP_head : pm P.head = ((M.σ^[1]) d_xy).1.1.2 := by
    have h0 : P.head = P_verts[0]'(by rw [hP_len]; omega) := List.head_eq_getElem_zero hP_ne
    rw [h0, hP_get 0 (by rw [hP_len]; omega)]; exact (hpm_face ⟨1, by omega⟩).trans hwF1
  have hP_last : P.last = ((M.σ^[m_y - 1]) d_yx).1.1.1 := by
    have hl : P.last = P_verts[n - 2]'(by rw [hP_len]; omega) := by
      change P_verts.getLast hP_ne = _
      rw [List.getLast_eq_getElem]; congr 1; omega
    rw [hl, hP_get (n - 2) (by rw [hP_len]; omega)]
    simpa [show n - 2 + 1 = n - 1 by omega] using huFn1
  -- Now use StrictHall on H' = H - VF to build DirPath Q disjoint from VF!
  let VF : Set ({u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ⊕ {w : {w : W // w ≠ w₀} // w ≠ w₂}) :=
    { v | ∃ r < 2 * n, v = ((M.φ^[r]) d_yx).tail }
  have hVF_def : ∀ v, v ∈ VF ↔ ∃ r < 2 * n, v = ((M.φ^[r]) d_yx).tail := fun _ ↦ Iff.rfl
  let U' := {u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} // Sum.inl u ∉ VF}
  let W' := {w : {w : {w : W // w ≠ w₀} // w ≠ w₂} // Sum.inr w ∉ VF}
  let H' : BipGraph U' W' := { adj := fun u w ↦ H.adj u.1 w.1, decAdj := fun u w ↦ H.decAdj u.1 w.1 }
  have hsh' : StrictHall H' :=
    strictHall_face_complement hHbr h4H M h2H F n hn d_yx rfl rfl hper hmin hsurj VF hVF_def
  -- Show z_j ∉ VF and w_k ∉ VF via face_chordless!
  let z_j := ((M.σ^[j]) d_xy).1.1.2
  let w_k := ((M.σ^[k]) d_yx).1.1.1
  have hσx_iter : ∀ r, ((M.σ^[r]) d_xy).1.1.1 = x ∧ ((M.σ^[r]) d_xy).1.2 = false := fun r ↦ by
    have ht : ((M.σ^[r]) d_xy).tail = Sum.inl x := by
      induction r with | zero => rfl | succ r ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
    rcases hd : (M.σ^[r]) d_xy with ⟨⟨⟨u', w'⟩, b⟩, _⟩
    rw [hd] at ht; cases b <;> simp [Dart.tail] at ht; exact ⟨ht, rfl⟩
  have hσy_iter : ∀ r, ((M.σ^[r]) d_yx).1.1.2 = y ∧ ((M.σ^[r]) d_yx).1.2 = true := fun r ↦ by
    have ht : ((M.σ^[r]) d_yx).tail = Sum.inr y := by
      induction r with | zero => rfl | succ r ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
    rcases hd : (M.σ^[r]) d_yx with ⟨⟨⟨u', w'⟩, b⟩, _⟩
    rw [hd] at ht; cases b <;> simp [Dart.tail] at ht; exact ⟨ht, rfl⟩
  have hσx_inj : ∀ a b, a < m_x → b < m_x → ((M.σ^[a]) d_xy).1.1.2 = ((M.σ^[b]) d_xy).1.1.2 → a = b := by
    intro a b ha hb hw
    have hdeq : (M.σ^[a]) d_xy = (M.σ^[b]) d_xy := by
      have ha' := hσx_iter a; have hb' := hσx_iter b
      exact Subtype.ext (Prod.ext (Prod.ext (ha'.1.trans hb'.1.symm) hw) (ha'.2.trans hb'.2.symm))
    by_contra hne
    rcases lt_or_gt_of_ne hne with hab | hba
    · apply hσx_min (b - a) (by omega) (by omega)
      apply (M.σ ^ a).injective
      change (M.σ^[a]) ((M.σ^[b - a]) d_xy) = (M.σ^[a]) d_xy
      rw [← Function.iterate_add_apply, show a + (b - a) = b by omega, hdeq.symm]
    · apply hσx_min (a - b) (by omega) (by omega)
      apply (M.σ ^ b).injective
      change (M.σ^[b]) ((M.σ^[a - b]) d_xy) = (M.σ^[b]) d_xy
      rw [← Function.iterate_add_apply, show b + (a - b) = a by omega, hdeq]
  have hσy_inj : ∀ a b, a < m_y → b < m_y → ((M.σ^[a]) d_yx).1.1.1 = ((M.σ^[b]) d_yx).1.1.1 → a = b := by
    intro a b ha hb hu
    have hdeq : (M.σ^[a]) d_yx = (M.σ^[b]) d_yx := by
      have ha' := hσy_iter a; have hb' := hσy_iter b
      exact Subtype.ext (Prod.ext (Prod.ext hu (ha'.1.trans hb'.1.symm)) (ha'.2.trans hb'.2.symm))
    by_contra hne
    rcases lt_or_gt_of_ne hne with hab | hba
    · apply hσy_min (b - a) (by omega) (by omega)
      apply (M.σ ^ a).injective
      change (M.σ^[a]) ((M.σ^[b - a]) d_yx) = (M.σ^[a]) d_yx
      rw [← Function.iterate_add_apply, show a + (b - a) = b by omega, hdeq.symm]
    · apply hσy_min (a - b) (by omega) (by omega)
      apply (M.σ ^ b).injective
      change (M.σ^[b]) ((M.σ^[a - b]) d_yx) = (M.σ^[b]) d_yx
      rw [← Function.iterate_add_apply, show b + (a - b) = a by omega, hdeq]
  have hzj_adj : H.adj x z_j := by
    have h1 := ((M.σ^[j]) d_xy).2
    rw [(hσx_iter j).1] at h1; exact h1
  have hwk_adj : H.adj w_k y := by
    have h1 := ((M.σ^[k]) d_yx).2
    rw [(hσy_iter k).1] at h1; exact h1
  have hzj_notVF : Sum.inr z_j ∉ VF := by
    rintro ⟨r, hr, hreq⟩
    have hr_even : r % 2 = 0 := by
      have hdir := hdir_iter r
      rcases hd : (M.φ^[r]) d_yx with ⟨⟨⟨u', w'⟩, b⟩, _⟩
      rw [hd] at hdir hreq
      cases b <;> simp [Dart.tail, Dart.dir] at hdir hreq
      simpa using hdir
    let r' : Fin n := ⟨r / 2, by omega⟩
    have hreq' : r = 2 * r'.val := by dsimp [r']; omega
    rw [hreq', htail_even r'] at hreq
    have hzj_eq : z_j = wF r' := Sum.inr.inj hreq
    by_cases hr0 : r'.val = 0
    · have : z_j = y := by rw [hzj_eq, show r' = ⟨0, by omega⟩ from Fin.ext hr0, hwF0]
      exact absurd (hσx_inj j 0 hj2 (by omega) this) (by omega)
    · by_cases hr1 : r'.val = 1
      · have : z_j = ((M.σ^[1]) d_xy).1.1.2 := by
          rw [hzj_eq, show r' = ⟨1, by omega⟩ from Fin.ext hr1, hwF1]
        exact absurd (hσx_inj j 1 hj2 (by omega) this) (by omega)
      · have hadj_ch : BipAdj H ((M.φ^[1]) d_yx).tail ((M.φ^[2 * r'.val]) d_yx).tail := by
          rw [show (1 : ℕ) = 2 * 0 + 1 by omega, htail_odd ⟨0, by omega⟩, huF0, htail_even r', ← hzj_eq]
          exact hzj_adj
        rcases face_chordless hHbr h4H M h2H F n hn d_yx rfl hper hmin 1 (2 * r'.val)
            (by omega) (by omega) hadj_ch with h | ⟨h0, _⟩ <;> omega
  have hwk_notVF : Sum.inl w_k ∉ VF := by
    rintro ⟨r, hr, hreq⟩
    have hr_odd : r % 2 = 1 := by
      have hdir := hdir_iter r
      rcases hd : (M.φ^[r]) d_yx with ⟨⟨⟨u', w'⟩, b⟩, _⟩
      rw [hd] at hdir hreq
      cases b <;> simp [Dart.tail, Dart.dir] at hdir hreq
      omega
    let r' : Fin n := ⟨r / 2, by omega⟩
    have hreq' : r = 2 * r'.val + 1 := by dsimp [r']; omega
    rw [hreq', htail_odd r'] at hreq
    have hwk_eq : w_k = uF r' := Sum.inl.inj hreq
    by_cases hr0 : r'.val = 0
    · have : w_k = x := by rw [hwk_eq, show r' = ⟨0, by omega⟩ from Fin.ext hr0, huF0]
      exact absurd (hσy_inj k 0 (by omega) (by omega) this) (by omega)
    · by_cases hrn : r'.val = n - 1
      · have : w_k = ((M.σ^[m_y - 1]) d_yx).1.1.1 := by
          rw [hwk_eq, show r' = ⟨n - 1, by omega⟩ from Fin.ext hrn, huFn1]
        exact absurd (hσy_inj k (m_y - 1) (by omega) (by omega) this) (by omega)
      · have hadj_ch : BipAdj H ((M.φ^[0]) d_yx).tail ((M.φ^[2 * r'.val + 1]) d_yx).tail := by
          rw [show (0 : ℕ) = 2 * 0 by omega, htail_even ⟨0, by omega⟩, hwF0, htail_odd r', ← hwk_eq]
          exact hwk_adj
        rcases face_chordless hHbr h4H M h2H F n hn d_yx rfl hper hmin 0 (2 * r'.val + 1)
            (by omega) (by omega) hadj_ch with h | ⟨_, hn1⟩ <;> omega
  -- Restrict pm to H' = H - VF!
  have hVF_u_iff : ∀ u, Sum.inl u ∈ VF ↔ ∃ r : Fin n, u = uF r := by
    intro u; constructor
    · rintro ⟨r, hr, hreq⟩
      have hr_odd : r % 2 = 1 := by
        have hdir := hdir_iter r
        rcases hd : (M.φ^[r]) d_yx with ⟨⟨⟨u', w'⟩, b⟩, _⟩
        rw [hd] at hdir hreq; cases b <;> simp [Dart.tail, Dart.dir] at hdir hreq; omega
      let r' : Fin n := ⟨r / 2, by omega⟩
      rw [show r = 2 * r'.val + 1 by dsimp [r']; omega, htail_odd r'] at hreq
      exact ⟨r', Sum.inl.inj hreq⟩
    · rintro ⟨r, rfl⟩
      exact ⟨2 * r.val + 1, by omega, (htail_odd r).symm⟩
  have hVF_w_iff : ∀ w, Sum.inr w ∈ VF ↔ ∃ r : Fin n, w = wF r := by
    intro w; constructor
    · rintro ⟨r, hr, hreq⟩
      have hr_even : r % 2 = 0 := by
        have hdir := hdir_iter r
        rcases hd : (M.φ^[r]) d_yx with ⟨⟨⟨u', w'⟩, b⟩, _⟩
        rw [hd] at hdir hreq; cases b <;> simp [Dart.tail, Dart.dir] at hdir hreq; simpa using hdir
      let r' : Fin n := ⟨r / 2, by omega⟩
      rw [show r = 2 * r'.val by dsimp [r']; omega, htail_even r'] at hreq
      exact ⟨r', Sum.inr.inj hreq⟩
    · rintro ⟨r, rfl⟩
      exact ⟨2 * r.val, by omega, (htail_even r).symm⟩
  have hpm_notVF : ∀ u : U', Sum.inr (pm u.1) ∉ VF := fun u hm ↦ by
    obtain ⟨r, hr⟩ := (hVF_w_iff _).mp hm
    have : u.1 = uF r := pm.injective (hr.trans (hpm_face r).symm)
    exact u.2 (this ▸ (hVF_u_iff _).mpr ⟨r, rfl⟩)
  have hpmsym_notVF : ∀ w : W', Sum.inl (pm.symm w.1) ∉ VF := fun w hm ↦ by
    obtain ⟨r, hr⟩ := (hVF_u_iff _).mp hm
    have : w.1 = wF r := by rw [← pm.apply_symm_apply w.1, hr]; exact hpm_face r
    exact w.2 (this ▸ (hVF_w_iff _).mpr ⟨r, rfl⟩)
  let pm' : U' ≃ W' :=
    { toFun := fun u ↦ ⟨pm u.1, hpm_notVF u⟩
      invFun := fun w ↦ ⟨pm.symm w.1, hpmsym_notVF w⟩
      left_inv := fun u ↦ Subtype.ext (pm.symm_apply_apply u.1)
      right_inv := fun w ↦ Subtype.ext (pm.apply_symm_apply w.1) }
  obtain ⟨Q', hQ'h, hQ'l⟩ := exists_dirPath_of_strictHall hsh' pm'
    ⟨pm.symm z_j, hpmsym_notVF ⟨z_j, hzj_notVF⟩⟩ ⟨w_k, hwk_notVF⟩
  -- Lift Q' to a DirPath Q in H avoiding VF (hence avoiding x and disjoint from P)!
  let Q : DirPath H pm :=
    { verts := Q'.verts.map Subtype.val
      hne := by simp [Q'.hne]
      hnodup := Q'.hnodup.map Subtype.val_injective
      hstep := fun i hi ↦ by
        simp only [List.length_map] at hi
        simp only [List.getElem_map]; exact Q'.hstep i hi }
  have hQ_notVF : ∀ u ∈ Q.verts, Sum.inl u ∉ VF := by
    intro u hu
    obtain ⟨u', _, rfl⟩ := List.mem_map.mp hu
    exact u'.2
  have hQ_nox : x ∉ Q.verts := fun hx ↦
    hQ_notVF x hx ((hVF_u_iff x).mpr ⟨⟨0, by omega⟩, huF0.symm⟩)
  have hPQ_disj : ∀ u, u ∈ P.verts → u ∉ Q.verts := by
    intro u huP huQ
    obtain ⟨idx, hidx, hiu⟩ := List.getElem_of_mem huP
    rw [hP_get idx hidx] at hiu
    exact hQ_notVF u huQ ((hVF_u_iff u).mpr ⟨⟨idx + 1, by rw [hP_len] at hidx; omega⟩, hiu.symm⟩)
  have hQ_head : pm Q.head = z_j := by
    have : Q.head = (Q'.head).1 := by
      simp [DirPath.head, Q, List.head_map]
    rw [this, hQ'h]; exact pm.apply_symm_apply z_j
  have hQ_last : Q.last = w_k := by
    have : Q.last = (Q'.last).1 := by
      simp [DirPath.last, Q, List.getLast_map]
    rw [this, hQ'l]
  -- Finish via not_pfaffian_bicBoth_H37c!
  rcases hcolors with ⟨hz1_1, hwn_2, hzj_2, hwk_1⟩ | ⟨hz1_2, hwn_1, hzj_1, hwk_2⟩
  · exact not_pfaffian_bicBoth_H37c hpf hadj hdegW hdegU hHbr hu1w1 pm hpm hpm_xy
      P Q hP_nox hQ_nox hPQ_disj (by rw [hP_head]; exact hz1_1) (by rw [hP_last]; exact hwn_2)
      (by rw [hQ_head]; exact hzj_2) (by rw [hQ_last]; exact hwk_1)
  · exact not_pfaffian_bicBoth_H37c hpf hadj hdegW hdegU hHbr hu1w1 pm hpm hpm_xy
      Q P hQ_nox hP_nox (fun u huQ huP ↦ hPQ_disj u huP huQ)
      (by rw [hQ_head]; exact hzj_1) (by rw [hQ_last]; exact hwk_2)
      (by rw [hP_head]; exact hz1_2) (by rw [hP_last]; exact hwn_1)

/-- Mirror of `hbicBoth_case7_opp_face` on the other face `M.faceOf d_xy`
(containing `z_{m_x - 1} - x - y - w₁`). -/
theorem hbicBoth_case7_opp_face_mirror
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (M : SphereBipMap (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hu1w1 : G.adj u₁ w₁.1)
    (hxy : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩)
    (m_x m_y : ℕ) (hm_x : 3 ≤ m_x) (hm_y : 3 ≤ m_y)
    (hσx_per : (M.σ^[m_x]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩ =
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩)
    (hσx_min : ∀ r, 0 < r → r < m_x → (M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩ ≠
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩)
    (hσy_per : (M.σ^[m_y]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩ =
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩)
    (hσy_min : ∀ r, 0 < r → r < m_y → (M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩ ≠
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩)
    (j k : ℕ) (hj1 : 1 ≤ j) (hj2 : j < m_x - 1) (hk1 : 2 ≤ k) (hk2 : k < m_y)
    (hcolors :
      (G.adj u₁ ((M.σ^[m_x - 1]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2.1.1 ∧
       G.adj ((M.σ^[1]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1.1.1 w₂.1 ∧
       G.adj u₂ ((M.σ^[j]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2.1.1 ∧
       G.adj ((M.σ^[k]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1.1.1 w₁.1) ∨
      (G.adj u₂ ((M.σ^[m_x - 1]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2.1.1 ∧
       G.adj ((M.σ^[1]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1.1.1 w₁.1 ∧
       G.adj u₁ ((M.σ^[j]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2.1.1 ∧
       G.adj ((M.σ^[k]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1.1.1 w₂.1)) :
    False := by
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let d_xy : Dart H := ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩
  let d_yx : Dart H := ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩
  have hmx_per : ((mirrorSphereBipMap M).σ^[m_x]) d_xy = d_xy := by
    rw [mirrorSphereBipMap_σ_iter M d_xy m_x hσx_per m_x le_rfl]; simp
  have hmx_min : ∀ r, 0 < r → r < m_x → ((mirrorSphereBipMap M).σ^[r]) d_xy ≠ d_xy := by
    intro r hr1 hr2
    rw [mirrorSphereBipMap_σ_iter M d_xy m_x hσx_per r (le_of_lt hr2)]
    exact hσx_min (m_x - r) (by omega) (by omega)
  have hmy_per : ((mirrorSphereBipMap M).σ^[m_y]) d_yx = d_yx := by
    rw [mirrorSphereBipMap_σ_iter M d_yx m_y hσy_per m_y le_rfl]; simp
  have hmy_min : ∀ r, 0 < r → r < m_y → ((mirrorSphereBipMap M).σ^[r]) d_yx ≠ d_yx := by
    intro r hr1 hr2
    rw [mirrorSphereBipMap_σ_iter M d_yx m_y hσy_per r (le_of_lt hr2)]
    exact hσy_min (m_y - r) (by omega) (by omega)
  apply hbicBoth_case7_opp_face h5 hGbr hpf hadj hdegW hdegU hHbr (mirrorSphereBipMap M) hu1w1 hxy
    m_x m_y hm_x hm_y hmx_per hmx_min hmy_per hmy_min (m_x - j) (m_y - k) (by omega) (by omega) (by omega) (by omega)
  rw [mirrorSphereBipMap_σ_iter M d_xy m_x hσx_per 1 (by omega),
      mirrorSphereBipMap_σ_iter M d_yx m_y hσy_per (m_y - 1) (by omega),
      mirrorSphereBipMap_σ_iter M d_xy m_x hσx_per (m_x - j) (by omega),
      mirrorSphereBipMap_σ_iter M d_yx m_y hσy_per (m_y - k) (by omega),
      show m_y - (m_y - 1) = 1 by omega,
      show m_x - (m_x - j) = j by omega,
      show m_y - (m_y - k) = k by omega]
  exact hcolors

end Case7Part4

end MathLean.Erdos151.D5.BicBoth

-- === Merged from hbicBoth_caseB_case7_part5.lean ===
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000

/-!
# D5 Case B — Case 7 Part 5: Subcase 7.4 (Fig 39d/e/c, Unique x₁-edge & Unique y₁-edge)

This module proves:
1. `hasMatchingMinor_fourCut_piece1_of_three_edges`: if a `FourCut H` has at least 3 of the 4
   cut edges (`u₁ w₁`, `u₁ w₂`, `u₂ w₁`), then `HasMatchingMinor F.piece1 H`.
2. `hbicBoth_case7_unique_disconnected`: when `K = H - {z_i, x, y, w_k}` is disconnected,
   constructs a `Trisector G` whose three pieces are all matching minors of `G`.
3. `hbicBoth_case7_unique_connected`: when `K` is connected, derives `False` via McCuaig p. 71.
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
open MathLean.Erdos151.D5.BicWCaseB

section Case7Part5

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-! ### Part 1: `FourCut.piece1` is a matching minor whenever 3 of the 4 cut edges exist -/

lemma hasMatchingMinor_fourCut_piece1_of_three_edges
    {H : BipGraph U W} (hHbr : H.IsBrace) (h4H : 4 ≤ Fintype.card U)
    (F : FourCut H)
    (h11 : H.adj F.u₁ F.w₁) (h12 : H.adj F.u₁ F.w₂) (h21 : H.adj F.u₂ F.w₁) :
    HasMatchingMinor F.piece1 H := by
  classical
  by_cases h22 : H.adj F.u₂ F.w₂
  · exact F.hasMatchingMinor_piece1_of_isSepC4 hHbr h4H ⟨h11, h12, h21, h22⟩
  -- Otherwise, find a DirPath in side 2 (with its perfect matching M₂) from a neighbor of F.u₂ to a neighbor of F.w₂!
  obtain ⟨M₂, hM₂⟩ := F.exists_matching_side2 hHbr h4H
  have hcompU : ∀ u : U, (u ∉ Set.range (Subtype.val : F.Piece1U → U)) ↔ u ∈ F.U₂ := by
    intro u
    simp only [Set.mem_range, Subtype.exists, exists_prop, exists_eq_right, FourCut.U₂,
      Finset.mem_sdiff, Finset.mem_univ, true_and, FourCut.S_U]
  have hcompW : ∀ w : W, (w ∉ Set.range (Subtype.val : F.Piece1W → W)) ↔ w ∈ F.W₂ := by
    intro w
    simp only [Set.mem_range, Subtype.exists, exists_prop, exists_eq_right, FourCut.W₂,
      Finset.mem_sdiff, Finset.mem_univ, true_and, FourCut.S_W]
  let eU : {u : U // u ∉ Set.range (Subtype.val : F.Piece1U → U)} ≃ {u : U // u ∈ F.U₂} :=
    Equiv.subtypeEquivRight hcompU
  let eW : {w : W // w ∉ Set.range (Subtype.val : F.Piece1W → W)} ≃ {w : W // w ∈ F.W₂} :=
    Equiv.subtypeEquivRight hcompW
  -- Induced subgraph K₀ on F.Piece1U × F.Piece1W (edges of H only, without the missing edge (F.u₂, F.w₂))
  let K₀ : BipGraph F.Piece1U F.Piece1W :=
    { adj := fun u w ↦ H.adj u.1 w.1
      decAdj := fun u w ↦ H.decAdj u.1 w.1 }
  let cs : ConformalSubgraph K₀ H :=
    { ιU := ⟨Subtype.val, Subtype.val_injective⟩
      ιW := ⟨Subtype.val, Subtype.val_injective⟩
      map_adj := fun _ _ h ↦ h
      M_rest := (eU.trans M₂).trans eW.symm
      M_rest_adj := fun u ↦ hM₂ (eU u) }
  -- F.u₂ has a neighbor w₀ ∈ F.W₂ (because F.swap.piece1 is a brace with ≥ 3 vertices per side, so deg_{F.swap.piece1}(F.u₂) ≥ 3!)
  have hF2br : F.swap.piece1.IsBrace := F.swap.piece1_isBrace hHbr h4H
  have hF2card : 3 ≤ Fintype.card F.swap.Piece1U := (F.swap.piece1_card hHbr h4H).1
  have hu2_nbr : ∃ w₀ : {w : W // w ∈ F.W₂}, H.adj F.u₂ w₀.1 := by
    by_contra hno
    push Not at hno
    have hdeg3 : 3 ≤ (nbrU F.swap.piece1 {⟨F.u₂, by simp [FourCut.swap, FourCut.S_U]⟩}).card := by
      have h1 : ({⟨F.u₂, by simp [FourCut.swap, FourCut.S_U]⟩} : Finset F.swap.Piece1U).card + 2 ≤ Fintype.card F.swap.Piece1U := by
        rw [Finset.card_singleton]; omega
      have := hF2br.2 {⟨F.u₂, by simp [FourCut.swap, FourCut.S_U]⟩} (Finset.singleton_nonempty _) h1
      simpa [nbrU] using this
    have hsub : nbrU F.swap.piece1 {⟨F.u₂, by simp [FourCut.swap, FourCut.S_U]⟩} ⊆
        {⟨F.w₁, by simp [FourCut.swap, FourCut.S_W]⟩, ⟨F.w₂, by simp [FourCut.swap, FourCut.S_W]⟩} := by
      intro w hw
      simp only [nbrU, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        exists_eq_left] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hwS : w.1 ∈ F.S_W
      · simp only [FourCut.S_W, Finset.mem_insert, Finset.mem_singleton] at hwS
        rcases hwS with h | h
        · left; exact Subtype.ext h
        · right; exact Subtype.ext h
      · exfalso
        have hwW2 : w.1 ∈ F.W₂ := by
          have hw_mem := w.2
          simp only [FourCut.swap, Finset.mem_union] at hw_mem
          rcases hw_mem with h | h
          · exact h
          · exact absurd h hwS
        rcases hw with hadj | ⟨_, hwS'⟩
        · exact hno ⟨w.1, hwW2⟩ hadj
        · exact hwS (by simpa [FourCut.swap, FourCut.S_W] using hwS')
    have hle2 : ({⟨F.w₁, by simp [FourCut.swap, FourCut.S_W]⟩,
        ⟨F.w₂, by simp [FourCut.swap, FourCut.S_W]⟩} : Finset F.swap.Piece1W).card ≤ 2 := Finset.card_le_two
    have := Finset.card_le_card hsub
    omega
  obtain ⟨w₀, hw₀_adj⟩ := hu2_nbr
  -- Consider the induced subgraph H₂ on F.U₂ × F.W₂ with perfect matching M₂
  let H₂ : BipGraph {u : U // u ∈ F.U₂} {w : W // w ∈ F.W₂} :=
    { adj := fun u w ↦ H.adj u.1 w.1, decAdj := fun u w ↦ H.decAdj u.1 w.1 }
  let s₀ : {u : U // u ∈ F.U₂} := M₂.symm w₀
  -- Reachable set R in D(H₂, M₂) from s₀ must contain a neighbor of F.w₂!
  obtain ⟨n₀, hstab⟩ := dirReach_stabilizes H₂ M₂ ∅ s₀
  let R := dirReach H₂ M₂ ∅ s₀ n₀
  have hs0_R : s₀ ∈ R := by
    have h0 : s₀ ∈ dirReach H₂ M₂ ∅ s₀ 0 := by simp [dirReach]
    have hmono : ∀ n, dirReach H₂ M₂ ∅ s₀ 0 ⊆ dirReach H₂ M₂ ∅ s₀ n := by
      intro n; induction n with
      | zero => exact Finset.Subset.refl _
      | succ n ih => exact ih.trans (dirReach_mono H₂ M₂ ∅ s₀ n)
    exact hmono n₀ h0
  have hex_t : ∃ t ∈ R, H.adj t.1 F.w₂ := by
    by_contra hno
    push Not at hno
    let R_U : Finset U := R.image Subtype.val
    have hRU_ne : R_U.Nonempty := ⟨s₀.1, Finset.mem_image.mpr ⟨s₀, hs0_R, rfl⟩⟩
    have hRU_sub_U2 : R_U ⊆ F.U₂ := by
      intro u hu; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu; exact a.2
    have hU2_lt : F.U₂.card ≤ Fintype.card U - 3 := by
      have hU1_ne : F.U₁.Nonempty := by
        have h3 := (F.piece1_card hHbr h4H).1
        have hcard : Fintype.card F.Piece1U = F.U₁.card + 2 := by
          have hdisjS : Disjoint F.U₁ F.S_U := Finset.disjoint_left.mpr fun u hu huS ↦ by
            simp only [FourCut.S_U, Finset.mem_insert, Finset.mem_singleton] at huS
            rcases huS with rfl | rfl; exact F.hU₁_disj.1 hu; exact F.hU₁_disj.2 hu
          rw [Fintype.card_coe, Finset.card_union_of_disjoint hdisjS]
          simp [FourCut.S_U, Finset.card_pair F.hu]
        have : 1 ≤ F.U₁.card := by omega
        exact Finset.card_pos.mp (by omega)
      have hdisj : Disjoint F.U₂ (F.U₁ ∪ F.S_U) := by
        rw [Finset.disjoint_left]; intro u hu2 hu1
        simp only [FourCut.U₂, Finset.mem_sdiff] at hu2
        exact hu2.2 hu1
      have hsum : F.U₂.card + (F.U₁ ∪ F.S_U).card ≤ Fintype.card U := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_univ _
      have hcard1 : 3 ≤ (F.U₁ ∪ F.S_U).card := by
        have hdisjS : Disjoint F.U₁ F.S_U := Finset.disjoint_left.mpr fun u hu huS ↦ by
          simp only [FourCut.S_U, Finset.mem_insert, Finset.mem_singleton] at huS
          rcases huS with rfl | rfl; exact F.hU₁_disj.1 hu; exact F.hU₁_disj.2 hu
        rw [Finset.card_union_of_disjoint hdisjS]
        have : 1 ≤ F.U₁.card := Finset.card_pos.mpr hU1_ne
        simp [FourCut.S_U, Finset.card_pair F.hu]; omega
      omega
    have hRU_lt : R_U.card + 2 ≤ Fintype.card U := by
      have := Finset.card_le_card hRU_sub_U2; omega
    have hN : R_U.card + 2 ≤ (nbrU H R_U).card := hHbr.2 R_U hRU_ne hRU_lt
    -- Every H-neighbor of R_U lies in (R.image (fun a ↦ (M₂ a).1)) ∪ {F.w₁} (size ≤ R_U.card + 1)!
    have hsub : nbrU H R_U ⊆ insert F.w₁ (R.image (fun a ↦ (M₂ a).1)) := by
      intro w hw
      simp only [nbrU, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨u, huRU, hadj⟩ := hw
      obtain ⟨a, haR, rfl⟩ := Finset.mem_image.mp huRU
      rw [Finset.mem_insert]
      by_cases hw1 : w = F.w₁
      · exact Or.inl hw1
      · right
        have hw2 : w ≠ F.w₂ := fun h ↦ hno a haR (h ▸ hadj)
        have hw_notW1 : w ∉ F.W₁ := fun hwW1 ↦ F.hno_21 a.1 a.2 w hwW1 hadj
        have hwW2 : w ∈ F.W₂ := by
          simp only [FourCut.W₂, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h | h)
          · exact hw_notW1 h
          · exact hw1 h
          · exact hw2 h
        let b : {u : U // u ∈ F.U₂} := M₂.symm ⟨w, hwW2⟩
        have hbR : b ∈ R := by
          have : b ∈ dirReach H₂ M₂ ∅ s₀ (n₀ + 1) := by
            simp only [dirReach, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, not_false_eq_true]
            right
            refine ⟨a, haR, ?_⟩
            change H.adj a.1 (M₂ (M₂.symm ⟨w, hwW2⟩)).1
            simpa using hadj
          rwa [hstab] at this
        exact Finset.mem_image.mpr ⟨b, hbR, by simp [b]⟩
    have hcard_le : (nbrU H R_U).card ≤ R_U.card + 1 := by
      calc (nbrU H R_U).card
          ≤ (insert F.w₁ (R.image (fun a ↦ (M₂ a).1))).card := Finset.card_le_card hsub
        _ ≤ (R.image (fun a ↦ (M₂ a).1)).card + 1 := Finset.card_insert_le _ _
        _ ≤ R.card + 1 := by have := Finset.card_image_le (f := fun a ↦ (M₂ a).1) (s := R); omega
        _ = R_U.card + 1 := by
            rw [Finset.card_image_of_injective R Subtype.val_injective]
    omega
  obtain ⟨t, htR, ht_adj⟩ := hex_t
  obtain ⟨P, hPh, hPl, _⟩ := exists_dirPath_of_mem_dirReach H₂ M₂ ∅ s₀ n₀ t htR
  -- Convert P into an AltPath cs u₂_K w₂_K!
  let u₂_K : F.Piece1U := ⟨F.u₂, by simp [FourCut.S_U]⟩
  let w₂_K : F.Piece1W := ⟨F.w₂, by simp [FourCut.S_W]⟩
  have hlen_pos : 0 < P.verts.length := List.length_pos_of_ne_nil P.hne
  let ap : AltPath cs u₂_K w₂_K :=
    { len := P.verts.length
      us := fun i ↦ eU.symm (P.verts[i.val]'i.isLt)
      us_inj := fun a b hab ↦ by
        have h1 : P.verts[a.val]'a.isLt = P.verts[b.val]'b.isLt := eU.symm.injective hab
        exact Fin.ext ((List.nodup_iff_injective_getElem.mp P.hnodup) h1 |> congrArg Fin.val)
      adj_first := by
        split_ifs with h0
        · omega
        · have hhead : P.verts[0]'(Nat.pos_of_ne_zero h0) = s₀ := by
            rw [← List.head_eq_getElem_zero P.hne]; exact hPh
          change H.adj F.u₂ (M₂ (eU (eU.symm (P.verts[0]'(Nat.pos_of_ne_zero h0))))).1
          rw [eU.apply_symm_apply, hhead]
          simpa [s₀] using hw₀_adj
      adj_mid := fun i hi ↦ by
        change H.adj (P.verts[i.val]'i.isLt).1 (M₂ (eU (eU.symm (P.verts[i.val + 1]'hi)))).1
        rw [eU.apply_symm_apply]
        exact P.hstep i.val hi
      adj_last := fun h ↦ by
        have hlast : P.verts[P.verts.length - 1]'(Nat.sub_lt h Nat.one_pos) = t := by
          rw [← List.getLast_eq_getElem P.hne]; exact hPl
        change H.adj (P.verts[P.verts.length - 1]'(Nat.sub_lt h Nat.one_pos)).1 F.w₂
        rw [hlast]; exact ht_adj }
  let xs : Fin 1 → F.Piece1U := fun _ ↦ u₂_K
  let ys : Fin 1 → F.Piece1W := fun _ ↦ w₂_K
  let Ps : ∀ k : Fin 1, AltPath cs (xs k) (ys k) := fun _ ↦ ap
  have hdisj : ∀ k₁ k₂ : Fin 1, k₁ ≠ k₂ → ∀ a b, (Ps k₁).us a ≠ (Ps k₂).us b := by
    intro k₁ k₂ hne; exact absurd (Subsingleton.elim k₁ k₂) hne
  have hm := hasMatchingMinor_addEdgesList_of_altPaths cs 1 xs ys Ps hdisj
  have hiso : BipGraph.Iso F.piece1 (addEdgesList K₀ (List.ofFn (fun k : Fin 1 ↦ (xs k, ys k)))) := by
    refine ⟨Equiv.refl _, Equiv.refl _, fun u w ↦ ?_⟩
    change (addEdgesList K₀ (List.ofFn (fun k : Fin 1 ↦ (xs k, ys k)))).adj u w ↔
      (H.adj u.1 w.1 ∨ (u.1 ∈ F.S_U ∧ w.1 ∈ F.S_W))
    rw [addEdgesList_adj_iff]
    simp only [List.mem_ofFn, K₀]
    constructor
    · rintro (hadj | ⟨k, hk⟩)
      · exact Or.inl hadj
      · right
        rcases Prod.mk.inj hk with ⟨h1, h2⟩
        exact ⟨by rw [← h1]; simp [xs, u₂_K, FourCut.S_U], by rw [← h2]; simp [ys, w₂_K, FourCut.S_W]⟩
    · rintro (hadj | ⟨huS, hwS⟩)
      · exact Or.inl hadj
      · simp only [FourCut.S_U, FourCut.S_W, Finset.mem_insert, Finset.mem_singleton] at huS hwS
        rcases huS with h1 | h2 <;> rcases hwS with h3 | h4
        · left; rw [h1, h3]; exact h11
        · left; rw [h1, h4]; exact h12
        · left; rw [h2, h3]; exact h21
        · right; exact ⟨0, Prod.ext (Subtype.ext h2.symm) (Subtype.ext h4.symm)⟩
  exact HasMatchingMinor.trans (HasMatchingMinor.iso hiso) hm

/-! ### Part 2: Subcase 7.4 Disconnected Case (`K = H - {z_i, x, y, w_k}` disconnected → `Trisector G`) -/

abbrev case7SubgraphK {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂}
    {w₁ w₂ : {w : W // w ≠ w₀}}
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (z_i : {w : {w : W // w ≠ w₀} // w ≠ w₂})
    (w_k : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) :
    BipGraph
      {u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} //
        u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧ u ≠ w_k}
      {w : {w : {w : W // w ≠ w₀} // w ≠ w₂} // w ≠ ⟨w₁, hdegU.1⟩ ∧ w ≠ z_i} where
  adj u w := (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj u.1 w.1
  decAdj u w := (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).decAdj u.1 w.1

/-- **Subcase 7.4 (Disconnected `K`, Figure 39d/e):**
If `z_i` is the unique `x₁`-neighbor of `x` (other than `y`), `w_k` is the unique `y₁`-neighbor of `y`
(other than `x`), and `K = H - {x, w_k, y, z_i}` is disconnected, then `G` has a `Trisector` whose
three pieces are all matching minors of `G`. -/
theorem hbicBoth_case7_unique_disconnected
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (hu1w1 : G.adj u₁ w₁.1)
    (z_i : {w : {w : W // w ≠ w₀} // w ≠ w₂})
    (w_k : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
    (hzi_ne : z_i ≠ ⟨w₁, hdegU.1⟩)
    (hwk_ne : w_k ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩)
    (hzi_adj : G.adj u₁ z_i.1.1)
    (hwk_adj : G.adj w_k.1.1 w₁.1)
    (hzi_unique : ∀ w : {w : {w : W // w ≠ w₀} // w ≠ w₂},
      w ≠ ⟨w₁, hdegU.1⟩ → w ≠ z_i → ¬ G.adj u₁ w.1.1)
    (hwk_unique : ∀ u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩},
      u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ →
      u ≠ w_k → ¬ G.adj u.1.1 w₁.1)
    (hK_disconn : ¬ IsBipConnected (case7SubgraphK hdegW hdegU z_i w_k)) :
    ∃ T : Trisector G,
      HasMatchingMinor T.piece1 G ∧ HasMatchingMinor T.piece2 G ∧ HasMatchingMinor T.piece3 G := by
  classical
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  have h4H : 4 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    bicBoth_card_U_ge_four h5 hGbr hpf hadj hdegW hdegU hHbr
  let K := case7SubgraphK hdegW hdegU z_i w_k
  -- Extract two vertices v₁, v₂ in K that are not connected by a path in K
  simp only [IsBipConnected, not_forall] at hK_disconn
  obtain ⟨v₁, v₂, hnotreach⟩ := hK_disconn
  -- Partition KU and KW into C₁ = {v | BipReach K v₁ v} and C₂ = complement
  let C1U_H : Finset {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    Finset.univ.filter (fun u ↦ ∃ h : u ≠ x ∧ u ≠ w_k, BipReach K v₁ (Sum.inl ⟨u, h⟩))
  let C1W_H : Finset {w : {w : W // w ≠ w₀} // w ≠ w₂} :=
    Finset.univ.filter (fun w ↦ ∃ h : w ≠ y ∧ w ≠ z_i, BipReach K v₁ (Sum.inr ⟨w, h⟩))
  let C2U_H : Finset {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    Finset.univ.filter (fun u ↦ ∃ h : u ≠ x ∧ u ≠ w_k, ¬ BipReach K v₁ (Sum.inl ⟨u, h⟩))
  let C2W_H : Finset {w : {w : W // w ≠ w₀} // w ≠ w₂} :=
    Finset.univ.filter (fun w ↦ ∃ h : w ≠ y ∧ w ≠ z_i, ¬ BipReach K v₁ (Sum.inr ⟨w, h⟩))
  have hC1_ne : C1U_H.Nonempty ∨ C1W_H.Nonempty := by
    cases v₁ with
    | inl u => left; exact ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, BipReach.refl _⟩⟩
    | inr w => right; exact ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, BipReach.refl _⟩⟩
  have hC2_ne : C2U_H.Nonempty ∨ C2W_H.Nonempty := by
    cases v₂ with
    | inl u => left; exact ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, hnotreach⟩⟩
    | inr w => right; exact ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, hnotreach⟩⟩
  have hno12_H : ∀ u ∈ C1U_H, ∀ w ∈ C2W_H, ¬ H.adj u w := by
    intro u hu w hw hadj'
    obtain ⟨hu', hru⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨hw', hnrw⟩ := (Finset.mem_filter.mp hw).2
    exact hnrw (BipReach.stepUW hru hadj')
  have hno21_H : ∀ u ∈ C2U_H, ∀ w ∈ C1W_H, ¬ H.adj u w := by
    intro u hu w hw hadj'
    obtain ⟨hu', hnru⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨hw', hrw⟩ := (Finset.mem_filter.mp hw).2
    exact hnru (BipReach.stepWU hrw hadj')
  -- Build FourCut F_H of H on {x, w_k, y, z_i} with side 1 = (C1U_H, C1W_H), side 2 = (C2U_H, C2W_H)!
  let F_H : FourCut H :=
    { u₁ := x
      u₂ := w_k
      w₁ := y
      w₂ := z_i
      hu := hwk_ne.symm
      hw := hzi_ne.symm
      U₁ := C1U_H
      W₁ := C1W_H
      hU₁_disj := ⟨fun h ↦ (Finset.mem_filter.mp h).2.1.1 rfl, fun h ↦ (Finset.mem_filter.mp h).2.1.2 rfl⟩
      hW₁_disj := ⟨fun h ↦ (Finset.mem_filter.mp h).2.1.1 rfl, fun h ↦ (Finset.mem_filter.mp h).2.1.2 rfl⟩
      hside1_ne := hC1_ne
      hside2_ne := by
        rcases hC2_ne with ⟨u, hu⟩ | ⟨w, hw⟩
        · left; refine ⟨u, ?_⟩
          obtain ⟨⟨h1, h2⟩, hnr⟩ := (Finset.mem_filter.mp hu).2
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_insert, Finset.mem_singleton]
          rintro (hC1 | rfl | rfl)
          · obtain ⟨_, hr⟩ := (Finset.mem_filter.mp hC1).2; exact hnr hr
          · exact h1 rfl
          · exact h2 rfl
        · right; refine ⟨w, ?_⟩
          obtain ⟨⟨h1, h2⟩, hnr⟩ := (Finset.mem_filter.mp hw).2
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_insert, Finset.mem_singleton]
          rintro (hC1 | rfl | rfl)
          · obtain ⟨_, hr⟩ := (Finset.mem_filter.mp hC1).2; exact hnr hr
          · exact h1 rfl
          · exact h2 rfl
      hno_12 := by
        intro u hu w hw
        have hwC2 : w ∈ C2W_H := by
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_insert, Finset.mem_singleton] at hw
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun h ↦ hw (Or.inr (Or.inl h)),
            fun h ↦ hw (Or.inr (Or.inr h))⟩, fun hr ↦ hw (Or.inl (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ⟨fun h ↦ hw (Or.inr (Or.inl h)), fun h ↦ hw (Or.inr (Or.inr h))⟩, hr⟩))⟩
        exact hno12_H u hu w hwC2
      hno_21 := by
        intro u hu w hw
        have huC2 : u ∈ C2U_H := by
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_insert, Finset.mem_singleton] at hu
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun h ↦ hu (Or.inr (Or.inl h)),
            fun h ↦ hu (Or.inr (Or.inr h))⟩, fun hr ↦ hu (Or.inl (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ⟨fun h ↦ hu (Or.inr (Or.inl h)), fun h ↦ hu (Or.inr (Or.inr h))⟩, hr⟩))⟩
        exact hno21_H u huC2 w hw }
  -- Check the 3 edges of F_H in H: (x, y), (x, z_i), (w_k, y)!
  have hxy_H : H.adj x y := by
    have h1 : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj x.1 w₁ := by
      simp only [bicontractW, deleteEdge, x, ↓reduceIte]
      left; exact ⟨hu1w1, fun h ↦ w₁.2 h.2⟩
    simpa [H, bicBothGraph, bicontractU, bicontractW, BipGraph.dual, y] using Or.inl h1
  have hxzi_H : H.adj x z_i := by
    have h1 : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj x.1 z_i.1 := by
      simp only [bicontractW, deleteEdge, x, ↓reduceIte]
      left; exact ⟨hzi_adj, fun h ↦ z_i.1.2 h.2⟩
    have hne : z_i.1 ≠ w₁ := fun h ↦ hzi_ne (Subtype.ext h)
    simpa [H, bicBothGraph, bicontractU, bicontractW, BipGraph.dual, hne] using h1
  have hwky_H : H.adj w_k y := by
    have hu1_ne : w_k.1.1 ≠ u₁ := fun h ↦ hwk_ne (Subtype.ext (Subtype.ext h))
    have h1 : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj w_k.1 w₁ := by
      simp only [bicontractW, deleteEdge, hu1_ne, ↓reduceIte]
      exact ⟨hwk_adj, fun h ↦ w₁.2 h.2⟩
    simpa [H, bicBothGraph, bicontractU, bicontractW, BipGraph.dual, y] using Or.inl h1
  have hm_FH1 : HasMatchingMinor F_H.piece1 H :=
    hasMatchingMinor_fourCut_piece1_of_three_edges hHbr h4H F_H hxy_H hxzi_H hwky_H
  have hm_FH2 : HasMatchingMinor F_H.swap.piece1 H :=
    hasMatchingMinor_fourCut_piece1_of_three_edges hHbr h4H F_H.swap hxy_H hxzi_H hwky_H
  -- Now build Trisector T of G on S = {u₂, w_k.1.1, w₂.1, z_i.1.1}!
  have hu0_ne_u1 : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
  have hu2_ne_wk : u₂ ≠ w_k.1.1 := w_k.1.2.symm
  have hw2_ne_zi : w₂.1 ≠ z_i.1.1 := fun h ↦ z_i.2 (Subtype.ext h.symm)
  let U1_G : Finset U := {u₀, u₁}
  let W1_G : Finset W := {w₀, w₁.1}
  let U2_G : Finset U := C1U_H.image (fun u ↦ u.1.1)
  let W2_G : Finset W := C1W_H.image (fun w ↦ w.1.1)
  let U3_G : Finset U := C2U_H.image (fun u ↦ u.1.1)
  let W3_G : Finset W := C2W_H.image (fun w ↦ w.1.1)
  -- Helper: membership in U2_G / U3_G / W2_G / W3_G implies disjoint from {u₀, u₁, u₂, w_k} / {w₀, w₁, w₂, z_i}
  have hU2_props : ∀ u ∈ U2_G, u ≠ u₀ ∧ u ≠ u₁ ∧ u ≠ u₂ ∧ u ≠ w_k.1.1 := by
    intro u hu; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨⟨hax, hawk⟩, _⟩ := (Finset.mem_filter.mp ha).2
    exact ⟨fun h ↦ a.2 (Subtype.ext h), fun h ↦ hax (Subtype.ext (Subtype.ext h)), a.1.2,
      fun h ↦ hawk (Subtype.ext (Subtype.ext h))⟩
  have hU3_props : ∀ u ∈ U3_G, u ≠ u₀ ∧ u ≠ u₁ ∧ u ≠ u₂ ∧ u ≠ w_k.1.1 := by
    intro u hu; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨⟨hax, hawk⟩, _⟩ := (Finset.mem_filter.mp ha).2
    exact ⟨fun h ↦ a.2 (Subtype.ext h), fun h ↦ hax (Subtype.ext (Subtype.ext h)), a.1.2,
      fun h ↦ hawk (Subtype.ext (Subtype.ext h))⟩
  have hW2_props : ∀ w ∈ W2_G, w ≠ w₀ ∧ w ≠ w₁.1 ∧ w ≠ w₂.1 ∧ w ≠ z_i.1.1 := by
    intro w hw; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨⟨hay, hazi⟩, _⟩ := (Finset.mem_filter.mp ha).2
    exact ⟨a.1.2, fun h ↦ hay (Subtype.ext (Subtype.ext h)), fun h ↦ a.2 (Subtype.ext h),
      fun h ↦ hazi (Subtype.ext (Subtype.ext h))⟩
  have hW3_props : ∀ w ∈ W3_G, w ≠ w₀ ∧ w ≠ w₁.1 ∧ w ≠ w₂.1 ∧ w ≠ z_i.1.1 := by
    intro w hw; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨⟨hay, hazi⟩, _⟩ := (Finset.mem_filter.mp ha).2
    exact ⟨a.1.2, fun h ↦ hay (Subtype.ext (Subtype.ext h)), fun h ↦ a.2 (Subtype.ext h),
      fun h ↦ hazi (Subtype.ext (Subtype.ext h))⟩
  -- Helper: u₀'s only G-neighbors are in {w₀, w₁.1, w₂.1}
  have hu0_nbrs : ∀ w : W, G.adj u₀ w → w = w₀ ∨ w = w₁.1 ∨ w = w₂.1 := by
    intro w h
    by_cases hw0 : w = w₀
    · exact Or.inl hw0
    · right
      have hbic : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj ⟨u₀, hu₀⟩ ⟨w, hw0⟩ := by
        simp only [bicontractW, deleteEdge, hu0_ne_u1, ↓reduceIte]
        exact ⟨h, fun hc ↦ hw0 hc.2⟩
      rcases (hdegU.2 ⟨w, hw0⟩).mp hbic with h1 | h2
      · left; exact congrArg Subtype.val h1
      · right; exact congrArg Subtype.val h2
  -- Helper: w₀'s only G-neighbors are in {u₀, u₁, u₂}
  have hw0_nbrs : ∀ u : U, G.adj u w₀ → u = u₀ ∨ u = u₁ ∨ u = u₂ := by
    intro u h
    by_cases hu0' : u = u₀
    · exact Or.inl hu0'
    · right
      have hdel : (deleteEdge G u₀ w₀).adj u w₀ := ⟨h, fun hc ↦ hu0' hc.1⟩
      exact (hdegW.2 u).mp hdel
  -- Helper: for u ∈ C1U_H ∪ C2U_H and w ∈ C1W_H ∪ C2W_H, G.adj u w ↔ H.adj u w
  have hadj_K : ∀ (u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) (w : {w : {w : W // w ≠ w₀} // w ≠ w₂}),
      u ≠ x → w ≠ y → (G.adj u.1.1 w.1.1 ↔ H.adj u w) := by
    intro u w hux hwy
    have hu1 : u.1.1 ≠ u₁ := fun h ↦ hux (Subtype.ext (Subtype.ext h))
    have hw1 : w.1 ≠ w₁ := fun h ↦ hwy (Subtype.ext h)
    have h0 : w.1.1 ≠ w₀ := w.1.2
    simp only [H, bicontractU, bicontractW, BipGraph.dual, deleteEdge, hw1, hu1, ↓reduceIte]
    exact ⟨fun h ↦ ⟨h, fun hc ↦ h0 hc.2⟩, fun h ↦ h.1⟩
  let T : Trisector G :=
    { u₁ := u₂
      u₂ := w_k.1.1
      w₁ := w₂.1
      w₂ := z_i.1.1
      hu := hu2_ne_wk
      hw := hw2_ne_zi
      U₁ := U1_G
      U₂ := U2_G
      U₃ := U3_G
      W₁ := W1_G
      W₂ := W2_G
      W₃ := W3_G
      hU_disj12 := Finset.disjoint_left.mpr fun u hu1 hu2 ↦ by
        simp only [U1_G, Finset.mem_insert, Finset.mem_singleton] at hu1
        have hp := hU2_props u hu2; rcases hu1 with rfl | rfl <;> [exact hp.1 rfl; exact hp.2.1 rfl]
      hU_disj13 := Finset.disjoint_left.mpr fun u hu1 hu3 ↦ by
        simp only [U1_G, Finset.mem_insert, Finset.mem_singleton] at hu1
        have hp := hU3_props u hu3; rcases hu1 with rfl | rfl <;> [exact hp.1 rfl; exact hp.2.1 rfl]
      hU_disj23 := Finset.disjoint_left.mpr fun u hu2 hu3 ↦ by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu2
        obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hu3
        have hab : a = b := Subtype.ext (Subtype.ext hba.symm)
        subst hab
        obtain ⟨_, hr⟩ := (Finset.mem_filter.mp ha).2
        obtain ⟨_, hnr⟩ := (Finset.mem_filter.mp hb).2
        exact hnr hr
      hU_disjS := Finset.disjoint_left.mpr fun u hu huS ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at huS
        simp only [Finset.mem_union] at hu
        rcases hu with (hu1 | hu2) | hu3
        · simp only [U1_G, Finset.mem_insert, Finset.mem_singleton] at hu1
          rcases hu1 with rfl | rfl <;> rcases huS with h | h
          · exact hu₀ h
          · exact w_k.2 (Subtype.ext h.symm)
          · exact hdegW.1 h
          · exact hwk_ne (Subtype.ext (Subtype.ext h.symm))
        · have hp := hU2_props u hu2; rcases huS with rfl | rfl <;> [exact hp.2.2.1 rfl; exact hp.2.2.2 rfl]
        · have hp := hU3_props u hu3; rcases huS with rfl | rfl <;> [exact hp.2.2.1 rfl; exact hp.2.2.2 rfl]
      hU_cover := by
        ext u; simp only [U1_G, Finset.mem_univ, iff_true, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        by_cases h2 : u = u₂
        · exact Or.inr (Or.inl h2)
        · by_cases h0 : u = u₀
          · exact Or.inl (Or.inl (Or.inl (Or.inl h0)))
          · by_cases h1 : u = u₁
            · exact Or.inl (Or.inl (Or.inl (Or.inr h1)))
            · by_cases hwk : u = w_k.1.1
              · exact Or.inr (Or.inr hwk)
              · let uH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
                  ⟨⟨u, h2⟩, fun h ↦ h0 (congrArg Subtype.val h)⟩
                have huH_ne : uH ≠ x ∧ uH ≠ w_k :=
                  ⟨fun h ↦ h1 (congrArg (fun z ↦ z.1.1) h), fun h ↦ hwk (congrArg (fun z ↦ z.1.1) h)⟩
                by_cases hr : BipReach K v₁ (Sum.inl ⟨uH, huH_ne⟩)
                · exact Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr
                    ⟨uH, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huH_ne, hr⟩, rfl⟩)))
                · exact Or.inl (Or.inr (Finset.mem_image.mpr
                    ⟨uH, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huH_ne, hr⟩, rfl⟩))
      hW_disj12 := Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
        simp only [W1_G, Finset.mem_insert, Finset.mem_singleton] at hw1
        have hp := hW2_props w hw2; rcases hw1 with rfl | rfl <;> [exact hp.1 rfl; exact hp.2.1 rfl]
      hW_disj13 := Finset.disjoint_left.mpr fun w hw1 hw3 ↦ by
        simp only [W1_G, Finset.mem_insert, Finset.mem_singleton] at hw1
        have hp := hW3_props w hw3; rcases hw1 with rfl | rfl <;> [exact hp.1 rfl; exact hp.2.1 rfl]
      hW_disj23 := Finset.disjoint_left.mpr fun w hw2 hw3 ↦ by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw2
        obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hw3
        have hab : a = b := Subtype.ext (Subtype.ext hba.symm)
        subst hab
        obtain ⟨_, hr⟩ := (Finset.mem_filter.mp ha).2
        obtain ⟨_, hnr⟩ := (Finset.mem_filter.mp hb).2
        exact hnr hr
      hW_disjS := Finset.disjoint_left.mpr fun w hw hwS ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
        simp only [Finset.mem_union] at hw
        rcases hw with (hw1 | hw2) | hw3
        · simp only [W1_G, Finset.mem_insert, Finset.mem_singleton] at hw1
          rcases hw1 with rfl | rfl <;> rcases hwS with h | h
          · exact w₂.2 h.symm
          · exact z_i.1.2 h.symm
          · exact hdegU.1 (Subtype.ext h)
          · exact hzi_ne (Subtype.ext (Subtype.ext h.symm))
        · have hp := hW2_props w hw2; rcases hwS with rfl | rfl <;> [exact hp.2.2.1 rfl; exact hp.2.2.2 rfl]
        · have hp := hW3_props w hw3; rcases hwS with rfl | rfl <;> [exact hp.2.2.1 rfl; exact hp.2.2.2 rfl]
      hW_cover := by
        ext w; simp only [W1_G, Finset.mem_univ, iff_true, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        by_cases h0 : w = w₀
        · exact Or.inl (Or.inl (Or.inl (Or.inl h0)))
        · by_cases h2 : w = w₂.1
          · exact Or.inr (Or.inl h2)
          · by_cases h1 : w = w₁.1
            · exact Or.inl (Or.inl (Or.inl (Or.inr h1)))
            · by_cases hzi : w = z_i.1.1
              · exact Or.inr (Or.inr hzi)
              · let wH : {w : {w : W // w ≠ w₀} // w ≠ w₂} :=
                  ⟨⟨w, h0⟩, fun h ↦ h2 (congrArg Subtype.val h)⟩
                have hwH_ne : wH ≠ y ∧ wH ≠ z_i :=
                  ⟨fun h ↦ h1 (congrArg (fun z ↦ z.1.1) h), fun h ↦ hzi (congrArg (fun z ↦ z.1.1) h)⟩
                by_cases hr : BipReach K v₁ (Sum.inr ⟨wH, hwH_ne⟩)
                · exact Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr
                    ⟨wH, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwH_ne, hr⟩, rfl⟩)))
                · exact Or.inl (Or.inr (Finset.mem_image.mpr
                    ⟨wH, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwH_ne, hr⟩, rfl⟩))
      hne1 := Or.inl ⟨u₀, by simp [U1_G]⟩
      hne2 := hC1_ne.imp (fun ⟨u, hu⟩ ↦ ⟨u.1.1, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩)
        (fun ⟨w, hw⟩ ↦ ⟨w.1.1, Finset.mem_image.mpr ⟨w, hw, rfl⟩⟩)
      hne3 := hC2_ne.imp (fun ⟨u, hu⟩ ↦ ⟨u.1.1, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩)
        (fun ⟨w, hw⟩ ↦ ⟨w.1.1, Finset.mem_image.mpr ⟨w, hw, rfl⟩⟩)
      hno12 := fun u hu w hw hadj' ↦ by
        simp only [U1_G, Finset.mem_insert, Finset.mem_singleton] at hu
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨⟨hay, hazi⟩, _⟩ := (Finset.mem_filter.mp ha).2
        rcases hu with rfl | rfl
        · rcases hu0_nbrs a.1.1 hadj' with h | h | h
          · exact a.1.2 h
          · exact hay (Subtype.ext (Subtype.ext h))
          · exact a.2 (Subtype.ext h)
        · exact hzi_unique a hay hazi hadj'
      hno13 := fun u hu w hw hadj' ↦ by
        simp only [U1_G, Finset.mem_insert, Finset.mem_singleton] at hu
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨⟨hay, hazi⟩, _⟩ := (Finset.mem_filter.mp ha).2
        rcases hu with rfl | rfl
        · rcases hu0_nbrs a.1.1 hadj' with h | h | h
          · exact a.1.2 h
          · exact hay (Subtype.ext (Subtype.ext h))
          · exact a.2 (Subtype.ext h)
        · exact hzi_unique a hay hazi hadj'
      hno21 := fun u hu w hw hadj' ↦ by
        simp only [W1_G, Finset.mem_insert, Finset.mem_singleton] at hw
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨⟨hax, hawk⟩, _⟩ := (Finset.mem_filter.mp ha).2
        rcases hw with rfl | rfl
        · rcases hw0_nbrs a.1.1 hadj' with h | h | h
          · exact a.2 (Subtype.ext h)
          · exact hax (Subtype.ext (Subtype.ext h))
          · exact a.1.2 h
        · exact hwk_unique a hax hawk hadj'
      hno23 := fun u hu w hw hadj' ↦ by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨⟨hax, _⟩, _⟩ := (Finset.mem_filter.mp ha).2
        obtain ⟨⟨hby, _⟩, _⟩ := (Finset.mem_filter.mp hb).2
        exact hno12_H a ha b hb ((hadj_K a b hax hby).mp hadj')
      hno31 := fun u hu w hw hadj' ↦ by
        simp only [W1_G, Finset.mem_insert, Finset.mem_singleton] at hw
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨⟨hax, hawk⟩, _⟩ := (Finset.mem_filter.mp ha).2
        rcases hw with rfl | rfl
        · rcases hw0_nbrs a.1.1 hadj' with h | h | h
          · exact a.2 (Subtype.ext h)
          · exact hax (Subtype.ext (Subtype.ext h))
          · exact a.1.2 h
        · exact hwk_unique a hax hawk hadj'
      hno32 := fun u hu w hw hadj' ↦ by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨⟨hax, _⟩, _⟩ := (Finset.mem_filter.mp ha).2
        obtain ⟨⟨hby, _⟩, _⟩ := (Finset.mem_filter.mp hb).2
        exact hno21_H a ha b hb ((hadj_K a b hax hby).mp hadj') }
  -- Helper: for a ∈ C1U_H ∪ C2U_H, G.adj a.1.1 w₂.1 ↔ H.adj a y (since ¬ G.adj a.1.1 w₁.1!)
  have hadj_y_G : ∀ a : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩},
      a ≠ x → a ≠ w_k → (G.adj a.1.1 w₂.1 ↔ H.adj a y) := by
    intro a hax hawk
    have hu1 : a.1.1 ≠ u₁ := fun h ↦ hax (Subtype.ext (Subtype.ext h))
    have hnow1 : ¬ G.adj a.1.1 w₁.1 := hwk_unique a hax hawk
    simp only [H, bicontractU, bicontractW, BipGraph.dual, deleteEdge, y, hu1, ↓reduceIte]
    constructor
    · intro h; right; exact ⟨h, fun hc ↦ w₂.2 hc.2⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact absurd h hnow1
      · exact h
  -- Helper: for b ∈ C1W_H ∪ C2W_H, G.adj u₂ b.1.1 ↔ H.adj x b (since ¬ G.adj u₁ b.1.1!)
  have hadj_x_G : ∀ b : {w : {w : W // w ≠ w₀} // w ≠ w₂},
      b ≠ y → b ≠ z_i → (G.adj u₂ b.1.1 ↔ H.adj x b) := by
    intro b hby hbzi
    have hw1 : b.1 ≠ w₁ := fun h ↦ hby (Subtype.ext h)
    have hnou1 : ¬ G.adj u₁ b.1.1 := hzi_unique b hby hbzi
    simp only [H, bicontractU, bicontractW, BipGraph.dual, deleteEdge, x, hw1, ↓reduceIte]
    constructor
    · intro h; right; exact ⟨h, fun hc ↦ b.1.2 hc.2⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact absurd h hnou1
      · exact h
  -- Unified helper: isomorphism between a side piece of T and the corresponding FourCut piece of H!
  have hvalU_inj : Function.Injective (fun u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ u.1.1) :=
    fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  have hvalW_inj : Function.Injective (fun w : {w : {w : W // w ≠ w₀} // w ≠ w₂} ↦ w.1.1) :=
    fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  have mk_iso : ∀ (CU_H : Finset {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
      (CW_H : Finset {w : {w : W // w ≠ w₀} // w ≠ w₂})
      (K_G : FourCut G) (K_H : FourCut H)
      (hKG_u1 : K_G.u₁ = u₂) (hKG_u2 : K_G.u₂ = w_k.1.1)
      (hKG_w1 : K_G.w₁ = w₂.1) (hKG_w2 : K_G.w₂ = z_i.1.1)
      (hKG_U1 : K_G.U₁ = CU_H.image (fun u ↦ u.1.1))
      (hKG_W1 : K_G.W₁ = CW_H.image (fun w ↦ w.1.1))
      (hKH_u1 : K_H.u₁ = x) (hKH_u2 : K_H.u₂ = w_k)
      (hKH_w1 : K_H.w₁ = y) (hKH_w2 : K_H.w₂ = z_i)
      (hKH_U1 : K_H.U₁ = CU_H) (hKH_W1 : K_H.W₁ = CW_H)
      (hCU_props : ∀ u ∈ CU_H, u ≠ x ∧ u ≠ w_k)
      (hCW_props : ∀ w ∈ CW_H, w ≠ y ∧ w ≠ z_i),
      BipGraph.Iso K_G.piece1 K_H.piece1 := by
    intro CU_H CW_H K_G K_H hKG_u1 hKG_u2 hKG_w1 hKG_w2 hKG_U1 hKG_W1
      hKH_u1 hKH_u2 hKH_w1 hKH_w2 hKH_U1 hKH_W1 hCU_props hCW_props
    have hKGU_mem : ∀ u : K_G.Piece1U, u.1 ≠ u₂ → u.1 ≠ w_k.1.1 →
        ∃ a ∈ CU_H, a.1.1 = u.1 := by
      intro u h1 h2
      have hm := u.2
      simp only [FourCut.S_U, hKG_u1, hKG_u2, hKG_U1, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at hm
      rcases hm with hm | hm | hm
      · exact Finset.mem_image.mp hm
      · exact absurd hm h1
      · exact absurd hm h2
    have hKGW_mem : ∀ w : K_G.Piece1W, w.1 ≠ w₂.1 → w.1 ≠ z_i.1.1 →
        ∃ b ∈ CW_H, b.1.1 = w.1 := by
      intro w h1 h2
      have hm := w.2
      simp only [FourCut.S_W, hKG_w1, hKG_w2, hKG_W1, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at hm
      rcases hm with hm | hm | hm
      · exact Finset.mem_image.mp hm
      · exact absurd hm h1
      · exact absurd hm h2
    let fU : K_G.Piece1U → K_H.Piece1U := fun u ↦
      if h1 : u.1 = u₂ then ⟨x, by simp [FourCut.S_U, hKH_u1]⟩
      else if h2 : u.1 = w_k.1.1 then ⟨w_k, by simp [FourCut.S_U, hKH_u2]⟩
      else ⟨(hKGU_mem u h1 h2).choose,
        Finset.mem_union_left _ (hKH_U1 ▸ (hKGU_mem u h1 h2).choose_spec.1)⟩
    let gU : K_H.Piece1U → K_G.Piece1U := fun u ↦
      if h1 : u.1 = x then ⟨u₂, by simp [FourCut.S_U, hKG_u1]⟩
      else if h2 : u.1 = w_k then ⟨w_k.1.1, by simp [FourCut.S_U, hKG_u2]⟩
      else ⟨u.1.1.1, by
        have hm := u.2
        simp only [FourCut.S_U, hKH_u1, hKH_u2, hKH_U1, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton] at hm
        rcases hm with hm | hm | hm
        · exact Finset.mem_union_left _ (hKG_U1 ▸ Finset.mem_image.mpr ⟨u.1, hm, rfl⟩)
        · exact absurd hm h1
        · exact absurd hm h2⟩
    let fW : K_G.Piece1W → K_H.Piece1W := fun w ↦
      if h1 : w.1 = w₂.1 then ⟨y, by simp [FourCut.S_W, hKH_w1]⟩
      else if h2 : w.1 = z_i.1.1 then ⟨z_i, by simp [FourCut.S_W, hKH_w2]⟩
      else ⟨(hKGW_mem w h1 h2).choose,
        Finset.mem_union_left _ (hKH_W1 ▸ (hKGW_mem w h1 h2).choose_spec.1)⟩
    let gW : K_H.Piece1W → K_G.Piece1W := fun w ↦
      if h1 : w.1 = y then ⟨w₂.1, by simp [FourCut.S_W, hKG_w1]⟩
      else if h2 : w.1 = z_i then ⟨z_i.1.1, by simp [FourCut.S_W, hKG_w2]⟩
      else ⟨w.1.1.1, by
        have hm := w.2
        simp only [FourCut.S_W, hKH_w1, hKH_w2, hKH_W1, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton] at hm
        rcases hm with hm | hm | hm
        · exact Finset.mem_union_left _ (hKG_W1 ▸ Finset.mem_image.mpr ⟨w.1, hm, rfl⟩)
        · exact absurd hm h1
        · exact absurd hm h2⟩
    have hfU_val : ∀ u, (fU u).1 =
        if h1 : u.1 = u₂ then x else if h2 : u.1 = w_k.1.1 then w_k else (hKGU_mem u h1 h2).choose := by
      intro u; dsimp only [fU]; split_ifs <;> rfl
    have hgU_val : ∀ u, (gU u).1 =
        if u.1 = x then u₂ else if u.1 = w_k then w_k.1.1 else u.1.1.1 := by
      intro u; dsimp only [gU]; split_ifs <;> rfl
    have hfW_val : ∀ w, (fW w).1 =
        if h1 : w.1 = w₂.1 then y else if h2 : w.1 = z_i.1.1 then z_i else (hKGW_mem w h1 h2).choose := by
      intro w; dsimp only [fW]; split_ifs <;> rfl
    have hgW_val : ∀ w, (gW w).1 =
        if w.1 = y then w₂.1 else if w.1 = z_i then z_i.1.1 else w.1.1.1 := by
      intro w; dsimp only [gW]; split_ifs <;> rfl
    have hfU_left : ∀ u, gU (fU u) = u := by
      intro u; apply Subtype.ext; rw [hgU_val, hfU_val]
      by_cases h1 : u.1 = u₂
      · rw [dif_pos h1, if_pos rfl]; exact h1.symm
      · by_cases h2 : u.1 = w_k.1.1
        · rw [dif_neg h1, dif_pos h2, if_neg hwk_ne, if_pos rfl]; exact h2.symm
        · have ha := (hKGU_mem u h1 h2).choose_spec
          have hp := hCU_props _ ha.1
          simp [h1, h2, hp.1, hp.2, ha.2]
    have hfU_right : ∀ u, fU (gU u) = u := by
      intro u; apply Subtype.ext; rw [hfU_val]
      have hv := hgU_val u
      by_cases h1 : u.1 = x
      · rw [if_pos h1] at hv; rw [dif_pos hv]; exact h1.symm
      · by_cases h2 : u.1 = w_k
        · rw [if_neg h1, if_pos h2] at hv; rw [dif_neg (hv.symm ▸ hu2_ne_wk.symm), dif_pos hv]; exact h2.symm
        · rw [if_neg h1, if_neg h2] at hv
          have hne1 : (gU u).1 ≠ u₂ := by rw [hv]; exact u.1.1.2
          have hne2 : (gU u).1 ≠ w_k.1.1 := by rw [hv]; exact fun h ↦ h2 (hvalU_inj h)
          rw [dif_neg hne1, dif_neg hne2]
          exact hvalU_inj ((hKGU_mem (gU u) hne1 hne2).choose_spec.2.trans hv)
    have hfW_left : ∀ w, gW (fW w) = w := by
      intro w; apply Subtype.ext; rw [hgW_val, hfW_val]
      by_cases h1 : w.1 = w₂.1
      · rw [dif_pos h1, if_pos rfl]; exact h1.symm
      · by_cases h2 : w.1 = z_i.1.1
        · rw [dif_neg h1, dif_pos h2, if_neg hzi_ne, if_pos rfl]; exact h2.symm
        · have hb := (hKGW_mem w h1 h2).choose_spec
          have hp := hCW_props _ hb.1
          simp [h1, h2, hp.1, hp.2, hb.2]
    have hfW_right : ∀ w, fW (gW w) = w := by
      intro w; apply Subtype.ext; rw [hfW_val]
      have hv := hgW_val w
      by_cases h1 : w.1 = y
      · rw [if_pos h1] at hv; rw [dif_pos hv]; exact h1.symm
      · by_cases h2 : w.1 = z_i
        · rw [if_neg h1, if_pos h2] at hv; rw [dif_neg (hv.symm ▸ hw2_ne_zi.symm), dif_pos hv]; exact h2.symm
        · rw [if_neg h1, if_neg h2] at hv
          have hne1 : (gW w).1 ≠ w₂.1 := by rw [hv]; exact fun h ↦ w.1.2 (Subtype.ext h)
          have hne2 : (gW w).1 ≠ z_i.1.1 := by rw [hv]; exact fun h ↦ h2 (hvalW_inj h)
          rw [dif_neg hne1, dif_neg hne2]
          exact hvalW_inj ((hKGW_mem (gW w) hne1 hne2).choose_spec.2.trans hv)
    refine ⟨⟨fU, gU, hfU_left, hfU_right⟩, ⟨fW, gW, hfW_left, hfW_right⟩, fun u w ↦ ?_⟩
    change (H.adj (fU u).1 (fW w).1 ∨ ((fU u).1 ∈ K_H.S_U ∧ (fW w).1 ∈ K_H.S_W)) ↔
      (G.adj u.1 w.1 ∨ (u.1 ∈ K_G.S_U ∧ w.1 ∈ K_G.S_W))
    have hSU_H : ∀ z, z ∈ K_H.S_U ↔ z = x ∨ z = w_k := fun z ↦ by
      simp only [FourCut.S_U, hKH_u1, hKH_u2, Finset.mem_insert, Finset.mem_singleton]
    have hSW_H : ∀ z, z ∈ K_H.S_W ↔ z = y ∨ z = z_i := fun z ↦ by
      simp only [FourCut.S_W, hKH_w1, hKH_w2, Finset.mem_insert, Finset.mem_singleton]
    have hSU_G : ∀ z, z ∈ K_G.S_U ↔ z = u₂ ∨ z = w_k.1.1 := fun z ↦ by
      simp only [FourCut.S_U, hKG_u1, hKG_u2, Finset.mem_insert, Finset.mem_singleton]
    have hSW_G : ∀ z, z ∈ K_G.S_W ↔ z = w₂.1 ∨ z = z_i.1.1 := fun z ↦ by
      simp only [FourCut.S_W, hKG_w1, hKG_w2, Finset.mem_insert, Finset.mem_singleton]
    rw [hSU_H, hSW_H, hSU_G, hSW_G, hfU_val, hfW_val]
    by_cases hu1 : u.1 = u₂
    · rw [dif_pos hu1]
      by_cases hw1 : w.1 = w₂.1
      · rw [dif_pos hw1]; simp [hu1, hw1]
      · by_cases hw2 : w.1 = z_i.1.1
        · rw [dif_neg hw1, dif_pos hw2]; simp [hu1, hw2]
        · rw [dif_neg hw1, dif_neg hw2]
          have hb := (hKGW_mem w hw1 hw2).choose_spec
          have hp := hCW_props _ hb.1
          simp only [hp.1, hp.2, or_self, and_false, or_false, hw1, hw2]
          have h := (hadj_x_G _ hp.1 hp.2).symm; rw [hb.2] at h; rw [hu1]; exact h
    · by_cases hu2 : u.1 = w_k.1.1
      · rw [dif_neg hu1, dif_pos hu2]
        by_cases hw1 : w.1 = w₂.1
        · rw [dif_pos hw1]; simp [hu2, hw1]
        · by_cases hw2 : w.1 = z_i.1.1
          · rw [dif_neg hw1, dif_pos hw2]; simp [hu2, hw2]
          · rw [dif_neg hw1, dif_neg hw2]
            have hb := (hKGW_mem w hw1 hw2).choose_spec
            have hp := hCW_props _ hb.1
            simp only [hp.1, hp.2, or_self, and_false, or_false, hw1, hw2]
            have h := (hadj_K w_k _ hwk_ne hp.1).symm; rw [hb.2] at h; rw [hu2]; exact h
      · rw [dif_neg hu1, dif_neg hu2]
        have ha := (hKGU_mem u hu1 hu2).choose_spec
        have hpa := hCU_props _ ha.1
        by_cases hw1 : w.1 = w₂.1
        · rw [dif_pos hw1]
          simp only [hpa.1, hpa.2, or_self, false_and, or_false, hu1, hu2]
          have h := (hadj_y_G _ hpa.1 hpa.2).symm; rw [ha.2] at h; rw [hw1]; exact h
        · by_cases hw2 : w.1 = z_i.1.1
          · rw [dif_neg hw1, dif_pos hw2]
            simp only [hpa.1, hpa.2, or_self, false_and, or_false, hu1, hu2]
            have h := (hadj_K _ z_i hpa.1 hzi_ne).symm; rw [ha.2] at h; rw [hw2]; exact h
          · rw [dif_neg hw1, dif_neg hw2]
            have hb := (hKGW_mem w hw1 hw2).choose_spec
            have hpb := hCW_props _ hb.1
            simp only [hpa.1, hpa.2, or_self, false_and, or_false, hu1, hu2]
            have h := (hadj_K _ _ hpa.1 hpb.1).symm; rw [ha.2, hb.2] at h; exact h
  have hFH_U2_eq : F_H.U₂ = C2U_H := by
    ext u
    change u ∈ Finset.univ \ (C1U_H ∪ {x, w_k}) ↔ u ∈ C2U_H
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro h
      have hne : u ≠ x ∧ u ≠ w_k := ⟨fun h1 ↦ h (Or.inr (Or.inl h1)), fun h2 ↦ h (Or.inr (Or.inr h2))⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, fun hr ↦ h (Or.inl ?_)⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hr⟩
    · intro h
      obtain ⟨⟨h1, h2⟩, hnr⟩ := (Finset.mem_filter.mp h).2
      rintro (hC1 | hux | huwk)
      · rcases (Finset.mem_filter.mp hC1).2 with ⟨_, hr⟩; exact hnr hr
      · exact h1 hux
      · exact h2 huwk
  have hFH_W2_eq : F_H.W₂ = C2W_H := by
    ext w
    change w ∈ Finset.univ \ (C1W_H ∪ {y, z_i}) ↔ w ∈ C2W_H
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro h
      have hne : w ≠ y ∧ w ≠ z_i := ⟨fun h1 ↦ h (Or.inr (Or.inl h1)), fun h2 ↦ h (Or.inr (Or.inr h2))⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, fun hr ↦ h (Or.inl ?_)⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hr⟩
    · intro h
      obtain ⟨⟨h1, h2⟩, hnr⟩ := (Finset.mem_filter.mp h).2
      rintro (hC1 | hwy | hwzi)
      · rcases (Finset.mem_filter.mp hC1).2 with ⟨_, hr⟩; exact hnr hr
      · exact h1 hwy
      · exact h2 hwzi
  have hiso2 : BipGraph.Iso T.piece2 F_H.piece1 :=
    mk_iso C1U_H C1W_H T.cut2 F_H rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun u hu ↦ (Finset.mem_filter.mp hu).2.1) (fun w hw ↦ (Finset.mem_filter.mp hw).2.1)
  have hiso3 : BipGraph.Iso T.piece3 F_H.swap.piece1 :=
    mk_iso C2U_H C2W_H T.cut3 F_H.swap rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hFH_U2_eq hFH_W2_eq
      (fun u hu ↦ (Finset.mem_filter.mp hu).2.1) (fun w hw ↦ (Finset.mem_filter.mp hw).2.1)
  -- Assemble all 3 HasMatchingMinor results!
  have hHG : HasMatchingMinor H G := hasMatchingMinor_bicBoth hGbr hadj hdegW hdegU
  have hm2 : HasMatchingMinor T.piece2 G :=
    HasMatchingMinor.trans (HasMatchingMinor.iso hiso2) (HasMatchingMinor.trans hm_FH1 hHG)
  have hm3 : HasMatchingMinor T.piece3 G :=
    HasMatchingMinor.trans (HasMatchingMinor.iso hiso3) (HasMatchingMinor.trans hm_FH2 hHG)
  have hbr2 : T.piece2.IsBrace := T.cut2.piece1_isBrace hGbr (by omega)
  have hbr3 : T.piece3.IsBrace := T.cut3.piece1_isBrace hGbr (by omega)
  have hpf2 : HasBipartitePfaffianSigning T.piece2 := hasBipartitePfaffianSigning_of_matchingMinor hm2 hpf
  have hpf3 : HasBipartitePfaffianSigning T.piece3 := hasBipartitePfaffianSigning_of_matchingMinor hm3 hpf
  have h3_2 : 3 ≤ Fintype.card {u : U // u ∈ T.cut2.U₁ ∪ T.cut2.S_U} := (T.cut2.piece1_card hGbr (by omega)).1
  have h3_3 : 3 ≤ Fintype.card {u : U // u ∈ T.cut3.U₁ ∪ T.cut3.S_U} := (T.cut3.piece1_card hGbr (by omega)).1
  have h4_2 : 4 ≤ Fintype.card {u : U // u ∈ T.cut2.U₁ ∪ T.cut2.S_U} :=
    four_le_card_of_isBrace_of_pfaffian h3_2 hbr2 hpf2
  have h4_3 : 4 ≤ Fintype.card {u : U // u ∈ T.cut3.U₁ ∪ T.cut3.S_U} :=
    four_le_card_of_isBrace_of_pfaffian h3_3 hbr3 hpf3
  have hm1 : HasMatchingMinor T.piece1 G :=
    trisector_piece1_hasMatchingMinor_of_pfaffian T hbr2 hpf2 h4_2 hbr3 hpf3 h4_3
  exact ⟨T, hm1, hm2, hm3⟩

end Case7Part5

end MathLean.Erdos151.D5.BicBoth
