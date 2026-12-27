module

public import MathLean.Erdos151.D5.BicWCaseB_Case3

@[expose] public section

-- === Merged from hbicw_case3_o2_final.lean ===
namespace MathLean.Erdos151.D5.BicWCaseB

section Case3O2Final

open MathLean.Erdos151.D1 MathLean.Erdos151.D2 MathLean.Erdos151.D3 MathLean.Erdos151.D5
open MathLean.Erdos151.D5.SphereMap
open MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.CaseB2
open MathLean.Erdos151.D5.BicW

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-! ### Chunk 1: K_{3,3} Bisubdivision Contradiction (handles matched-ends paths directly!) -/

/-- A matched-ends pm-alternating path from u : U to w : W in G with internal U-vertices L:
  u —[pm]— pm u — L[0] —[pm]— pm L[0] — ... — L[k-1] —[pm]— w (or pm u = w if L = []). -/
structure MatchedChain {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W) (pm : U → W) (u : U) (w : W) (L : List U) : Prop where
  nodup : L.Nodup
  empty_eq : L.length = 0 → pm u = w
  head_adj : ∀ h : 0 < L.length, G.adj (L[0]'h) (pm u)
  mid_adj : ∀ (k : ℕ) (hk : k + 1 < L.length), G.adj (L[k + 1]'hk) (pm (L[k]'(by omega)))
  last_eq : ∀ h : 0 < L.length, pm (L[L.length - 1]'(by omega)) = w

/-- **Unified K_{3,3} bisubdivision contradiction:**
Given a Pfaffian graph G, a PM pmG, 3 branch U-vertices fU, 3 branch W-vertices fW,
3 matched-ends chains M_int i from fU i to fW i, and 6 unmatched-ends AltChains Ls i j (i ≠ j),
all internally pairwise disjoint and avoiding Set.range fU, we derive False!
Proof: strong induction on ∑ i, (M_int i).length using degree-2 W-bicontraction! -/
theorem not_pfaffian_of_k33_bisubdivision :
    ∀ (N : ℕ) {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
      {G : BipGraph U W} (hpf : HasBipartitePfaffianSigning G)
      (pmG : U ≃ W) (hpmG : ∀ u, G.adj u (pmG u))
      (fU : Fin 3 → U) (fW : Fin 3 → W)
      (hfU_inj : Function.Injective fU) (hfW_inj : Function.Injective fW)
      (M_int : Fin 3 → List U)
      (hM : ∀ i : Fin 3, MatchedChain G pmG (fU i) (fW i) (M_int i))
      (Ls : Fin 3 → Fin 3 → List U)
      (hL : ∀ i j : Fin 3, i ≠ j → AltChain G pmG (fU i) (fW j) (Ls i j))
      (hM_av : ∀ (i : Fin 3) (u : U), u ∈ M_int i → u ∉ Set.range fU)
      (hL_av : ∀ (i j : Fin 3), i ≠ j → ∀ u ∈ Ls i j, u ∉ Set.range fU)
      (hMM : ∀ i₁ i₂ : Fin 3, i₁ ≠ i₂ → ∀ u ∈ M_int i₁, u ∉ M_int i₂)
      (hML : ∀ (i₁ i₂ j₂ : Fin 3), i₂ ≠ j₂ → ∀ u ∈ M_int i₁, u ∉ Ls i₂ j₂)
      (hLL : ∀ (i₁ j₁ i₂ j₂ : Fin 3), i₁ ≠ j₁ → i₂ ≠ j₂ → (i₁, j₁) ≠ (i₂, j₂) →
        ∀ u ∈ Ls i₁ j₁, u ∉ Ls i₂ j₂)
      (hN : (M_int 0).length + (M_int 1).length + (M_int 2).length = N),
    False := by
  intro N
  induction N with
  | zero =>
    intro U W _ _ _ _ G hpf pmG hpmG fU fW hfU_inj hfW_inj M_int hM Ls hL
      hM_av hL_av hMM hML hLL hN
    have hM0 : ∀ i : Fin 3, (M_int i).length = 0 := fun i ↦ by fin_cases i <;> dsimp <;> omega
    have hpm_eq : ∀ i : Fin 3, pmG (fU i) = fW i := fun i ↦ (hM i).empty_eq (hM0 i)
    let Ls' : Fin 3 → Fin 3 → List U := fun i j ↦ if i = j then [] else Ls i j
    exact not_pfaffian_of_nine_altChains hpf pmG hpmG fU fW hfU_inj hfW_inj
      (fun i ↦ ⟨i, (hpm_eq i).symm⟩) Ls'
      (fun i j ↦ by
        dsimp only [Ls']; split_ifs with hij
        · subst hij
          exact ⟨List.nodup_nil, fun _ ↦ hpm_eq i ▸ hpmG (fU i), fun h ↦ by simp at h,
            fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
        · exact hL i j hij)
      (fun i j u hu ↦ by
        dsimp only [Ls'] at hu; split_ifs at hu with hij
        · exact nomatch hu
        · exact hL_av i j hij u hu)
      (fun i₁ j₁ i₂ j₂ hne u hu1 hu2 ↦ by
        dsimp only [Ls'] at hu1 hu2
        split_ifs at hu1 with h1
        · exact nomatch hu1
        · split_ifs at hu2 with h2
          · exact nomatch hu2
          · exact hLL i₁ j₁ i₂ j₂ h1 h2 hne u hu1 hu2)
  | succ N ih =>
    intro U W _ _ _ _ G hpf pmG hpmG fU fW hfU_inj hfW_inj M_int hM Ls hL
      hM_av hL_av hMM hML hLL hN
    classical
    have hex : ∃ i₀ : Fin 3, 0 < (M_int i₀).length := by
      by_contra h; push Not at h
      have h0 := h 0; have h1 := h 1; have h2 := h 2; omega
    rcases hex with ⟨i₀, hi₀⟩
    let u₀ : U := fU i₀
    let a₀ : U := (M_int i₀)[0]'hi₀
    let w₁ : W := pmG u₀
    have ha₀_mem : a₀ ∈ M_int i₀ := List.getElem_mem hi₀
    have hu₀_ne_a₀ : u₀ ≠ a₀ := fun h ↦ hM_av i₀ a₀ ha₀_mem ⟨i₀, h⟩
    have ha₀_not_fU : ∀ i : Fin 3, fU i ≠ a₀ := fun i h ↦ hM_av i₀ a₀ ha₀_mem ⟨i, h⟩
    have ha₀_not_M : ∀ i : Fin 3, i ≠ i₀ → a₀ ∉ M_int i := fun i hi hm ↦ hMM i₀ i hi.symm a₀ ha₀_mem hm
    have ha₀_not_L : ∀ i j : Fin 3, i ≠ j → a₀ ∉ Ls i j := fun i j hij hm ↦ hML i₀ i j hij a₀ ha₀_mem hm
    have hw₁_not_fW : ∀ j : Fin 3, fW j ≠ w₁ := by
      intro j hj
      by_cases hlen : (M_int j).length = 0
      · have h1 := (hM j).empty_eq hlen
        have : fU j = u₀ := pmG.injective (h1.trans hj)
        have : j = i₀ := hfU_inj this
        subst this; omega
      · have hpos : 0 < (M_int j).length := Nat.pos_of_ne_zero hlen
        have h1 := (hM j).last_eq hpos
        have : (M_int j)[(M_int j).length - 1]'(by omega) = u₀ := pmG.injective (h1.trans hj)
        exact hM_av j _ (List.getElem_mem (by omega)) ⟨i₀, this.symm⟩
    let G_sub : BipGraph U W :=
      { adj := fun u w ↦ G.adj u w ∧ (w = w₁ → u = u₀ ∨ u = a₀)
        decAdj := inferInstance }
    have hGsub_pf : HasBipartitePfaffianSigning G_sub := by
      let cs : ConformalSubgraph G_sub G :=
        { ιU := Function.Embedding.refl U
          ιW := Function.Embedding.refl W
          map_adj := fun _ _ h ↦ h.1
          M_rest :=
            { toFun := fun x ↦ False.elim (x.2 ⟨x.1, rfl⟩)
              invFun := fun y ↦ False.elim (y.2 ⟨y.1, rfl⟩)
              left_inv := fun x ↦ False.elim (x.2 ⟨x.1, rfl⟩)
              right_inv := fun y ↦ False.elim (y.2 ⟨y.1, rfl⟩) }
          M_rest_adj := fun x ↦ False.elim (x.2 ⟨x.1, rfl⟩) }
      exact hasBipartitePfaffianSigning_of_conformalSubgraph cs hpf
    have hdeg_w₁ : HasDegTwoW G_sub w₁ u₀ a₀ := by
      refine ⟨hu₀_ne_a₀, fun u ↦ ⟨fun h ↦ h.2 rfl, ?_⟩⟩
      rintro (rfl | rfl)
      · exact ⟨hpmG u₀, fun _ ↦ Or.inl rfl⟩
      · exact ⟨(hM i₀).head_adj hi₀, fun _ ↦ Or.inr rfl⟩
    let G' := bicontractW G_sub w₁ u₀ a₀
    have hG'_pf : HasBipartitePfaffianSigning G' :=
      (hasBipartitePfaffianSigning_bicontractW_iff hdeg_w₁).mpr hGsub_pf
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
    let fU' : Fin 3 → {u : U // u ≠ a₀} := fun i ↦ ⟨fU i, ha₀_not_fU i⟩
    let fW' : Fin 3 → {w : W // w ≠ w₁} := fun j ↦ ⟨fW j, hw₁_not_fW j⟩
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
    let M_int' : Fin 3 → List {u : U // u ≠ a₀} := fun i ↦
      if h : i = i₀ then liftList (M_int i₀).tail htail_not_a0
      else liftList (M_int i) (fun u hu heq ↦ ha₀_not_M i h (heq ▸ hu))
    let Ls' : Fin 3 → Fin 3 → List {u : U // u ≠ a₀} := fun i j ↦
      if h : i ≠ j then liftList (Ls i j) (fun u hu heq ↦ ha₀_not_L i j h (heq ▸ hu))
      else []
    have hM' : ∀ i : Fin 3, MatchedChain G' pm' (fU' i) (fW' i) (M_int' i) := by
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
          have h0eq : (M_int i₀)[(M_int i₀).length - 1]'(by omega) = a₀ := by
            dsimp [a₀]; congr 1
          rw [← h0eq]; exact hlast
        · intro hpos
          rw [hlift_len, List.length_tail] at hpos
          have h2 : 1 < (M_int i₀).length := by omega
          apply hadj_G'
          rw [hlift_get _ _ 0 (by rw [List.length_tail]; omega), List.getElem_tail, hpm'_u0]
          exact (hM i₀).mid_adj 0 h2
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
    have hL' : ∀ i j : Fin 3, i ≠ j → AltChain G' pm' (fU' i) (fW' j) (Ls' i j) := by
      intro i j hij
      have hne_L : ∀ u ∈ Ls i j, u ≠ a₀ := fun u hu heq ↦ ha₀_not_L i j hij (heq ▸ hu)
      have hLeq : Ls' i j = liftList (Ls i j) hne_L := by simp [Ls', hij]
      rw [hLeq]
      refine ⟨hlift_nd (Ls i j) hne_L (hL i j hij).nodup, ?_, ?_, ?_, ?_⟩
      · intro hlen; rw [hlift_len] at hlen; apply hadj_G'; exact (hL i j hij).empty_adj hlen
      · intro hpos; rw [hlift_len] at hpos; apply hadj_G'
        have hne_u0 : ((liftList (Ls i j) hne_L)[0]'(by rw [hlift_len]; exact hpos)).1 ≠ u₀ := by
          rw [hlift_get _ _ 0 hpos]; intro heq; exact hL_av i j hij _ (List.getElem_mem _) ⟨i₀, heq.symm⟩
        rw [hpm'_val _ hne_u0, hlift_get _ _ 0 hpos]; exact (hL i j hij).head_adj hpos
      · intro k hk; rw [hlift_len] at hk; apply hadj_G'
        have hne_u0 : ((liftList (Ls i j) hne_L)[k + 1]'(by rw [hlift_len]; exact hk)).1 ≠ u₀ := by
          rw [hlift_get _ _ (k + 1) hk]; intro heq; exact hL_av i j hij _ (List.getElem_mem _) ⟨i₀, heq.symm⟩
        rw [hpm'_val _ hne_u0, hlift_get _ _ k (by omega), hlift_get _ _ (k + 1) hk]
        exact (hL i j hij).mid_adj k hk
      · intro hpos
        have hpos' : 0 < (Ls i j).length := by rwa [hlift_len] at hpos
        apply hadj_G'
        rw [hlift_get _ _ _ (by rw [hlift_len]; omega)]
        have hidx : (liftList (Ls i j) hne_L).length - 1 = (Ls i j).length - 1 := by rw [hlift_len]
        simpa [hidx] using (hL i j hij).last_adj hpos'
    have hM'_mem : ∀ i u, u ∈ M_int' i → u.1 ∈ M_int i := by
      intro i u hu; dsimp only [M_int'] at hu; split_ifs at hu with hi
      · subst hi; simp only [liftList, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hu
        rcases hu with ⟨x, hx, heq⟩; exact (congrArg Subtype.val heq) ▸ List.mem_of_mem_tail hx
      · simp only [liftList, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hu
        rcases hu with ⟨x, hx, heq⟩; exact (congrArg Subtype.val heq) ▸ hx
    have hL'_mem : ∀ i j (hij : i ≠ j) u, u ∈ Ls' i j → u.1 ∈ Ls i j := by
      intro i j hij u hu; dsimp only [Ls'] at hu; split_ifs at hu
      simp only [liftList, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hu
      rcases hu with ⟨x, hx, heq⟩; exact (congrArg Subtype.val heq) ▸ hx
    have hN' : (M_int' 0).length + (M_int' 1).length + (M_int' 2).length = N := by
      have hlen : ∀ i : Fin 3, (M_int' i).length = if i = i₀ then (M_int i₀).length - 1 else (M_int i).length := by
        intro i; by_cases hi : i = i₀
        · rw [hi]; simp only [M_int', ↓reduceDIte, ↓reduceIte, hlift_len, List.length_tail]
        · simp only [M_int', hi, ↓reduceDIte, ↓reduceIte, hlift_len]
      rw [hlen 0, hlen 1, hlen 2]
      fin_cases i₀ <;> simp at hi₀ ⊢ <;> omega
    exact ih hG'_pf pm' hpm'_adj fU' fW' hfU'_inj hfW'_inj M_int' hM' Ls' hL'
      (fun i u hu ⟨j, hj⟩ ↦ hM_av i u.1 (hM'_mem i u hu) ⟨j, congrArg Subtype.val hj⟩)
      (fun i j hij u hu ⟨k, hk⟩ ↦ hL_av i j hij u.1 (hL'_mem i j hij u hu) ⟨k, congrArg Subtype.val hk⟩)
      (fun i₁ i₂ hne u h1 h2 ↦ hMM i₁ i₂ hne u.1 (hM'_mem i₁ u h1) (hM'_mem i₂ u h2))
      (fun i₁ i₂ j₂ hne u h1 h2 ↦ hML i₁ i₂ j₂ hne u.1 (hM'_mem i₁ u h1) (hL'_mem i₂ j₂ hne u h2))
      (fun i₁ j₁ i₂ j₂ h1 h2 hne u hu1 hu2 ↦ hLL i₁ j₁ i₂ j₂ h1 h2 hne u.1 (hL'_mem i₁ j₁ h1 u hu1) (hL'_mem i₂ j₂ h2 u hu2))
      hN'


/-! ### Chunk 2: PM Lifting & Direct K_{3,3} Contradictions for H32a and H32d -/

def firstEdgeW {U W : Type*} (pm : U → W) (w : W) (L : List U) : W :=
  if h : 0 < L.length then pm (L[0]'h) else w

/-- Lift a PM pm of H = bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂ to G when G.adj u₁ (pm v₁).1. -/
private def liftPM1 {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (pm : {u : U // u ≠ u₂} ≃ {w : W // w ≠ w₀}) : U ≃ W where
  toFun u := if h : u = u₂ then w₀ else (pm ⟨u, h⟩).1
  invFun w := if h : w = w₀ then u₂ else (pm.symm ⟨w, h⟩).1
  left_inv u := by
    by_cases h : u = u₂
    · simp [h]
    · have hw : (pm ⟨u, h⟩).1 ≠ w₀ := (pm ⟨u, h⟩).2
      simp [h, hw]
  right_inv w := by
    by_cases h : w = w₀
    · simp [h]
    · have hu : (pm.symm ⟨w, h⟩).1 ≠ u₂ := (pm.symm ⟨w, h⟩).2
      simp [h, hu]

private lemma liftPM1_adj {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (pm : {u : U // u ≠ u₂} ≃ {w : W // w ≠ w₀})
    (hpm : ∀ u, (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj u (pm u))
    (hcol1 : G.adj u₁ (pm ⟨u₁, hdeg.1⟩).1) :
    ∀ u, G.adj u (liftPM1 hdeg pm u) := by
  intro u
  by_cases h2 : u = u₂
  · rw [h2]; simp only [liftPM1, Equiv.coe_fn_mk, ↓reduceDIte]
    exact ((hdeg.2 u₂).mpr (Or.inr rfl)).1
  · simp only [liftPM1, Equiv.coe_fn_mk, h2, ↓reduceDIte]
    by_cases h1 : u = u₁
    · subst h1; exact hcol1
    · have hadj := hpm ⟨u, h2⟩
      simp only [bicontractW, h1, ↓reduceIte, deleteEdge] at hadj
      exact hadj.1

/-- Lift a PM pm of H to G when G.adj u₂ (pm v₁).1. -/
private def liftPM2 {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (pm : {u : U // u ≠ u₂} ≃ {w : W // w ≠ w₀}) : U ≃ W where
  toFun u :=
    if h1 : u = u₁ then w₀
    else if h2 : u = u₂ then (pm ⟨u₁, hdeg.1⟩).1
    else (pm ⟨u, h2⟩).1
  invFun w :=
    if hw0 : w = w₀ then u₁
    else if hw1 : w = (pm ⟨u₁, hdeg.1⟩).1 then u₂
    else (pm.symm ⟨w, hw0⟩).1
  left_inv u := by
    by_cases h1 : u = u₁
    · simp [h1]
    · by_cases h2 : u = u₂
      · subst h2
        have hw0 : (pm ⟨u₁, hdeg.1⟩).1 ≠ w₀ := (pm ⟨u₁, hdeg.1⟩).2
        simp [h1, hw0]
      · have hw0 : (pm ⟨u, h2⟩).1 ≠ w₀ := (pm ⟨u, h2⟩).2
        have hw1 : (pm ⟨u, h2⟩).1 ≠ (pm ⟨u₁, hdeg.1⟩).1 := fun heq ↦
          h1 (congrArg Subtype.val (pm.injective (Subtype.ext heq)))
        simp [h1, h2, hw0, hw1]
  right_inv w := by
    by_cases hw0 : w = w₀
    · simp [hw0]
    · by_cases hw1 : w = (pm ⟨u₁, hdeg.1⟩).1
      · subst hw1; simp [hw0, hdeg.1.symm]
      · have hu1 : (pm.symm ⟨w, hw0⟩).1 ≠ u₁ := fun heq ↦
          hw1 (by have : pm.symm ⟨w, hw0⟩ = ⟨u₁, hdeg.1⟩ := Subtype.ext heq
                  exact (congrArg Subtype.val ((pm.apply_symm_apply ⟨w, hw0⟩).symm.trans (congrArg pm this))))
        have hu2 : (pm.symm ⟨w, hw0⟩).1 ≠ u₂ := (pm.symm ⟨w, hw0⟩).2
        simp [hw0, hw1, hu1, hu2]

private lemma liftPM2_adj {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (pm : {u : U // u ≠ u₂} ≃ {w : W // w ≠ w₀})
    (hpm : ∀ u, (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj u (pm u))
    (hcol2 : G.adj u₂ (pm ⟨u₁, hdeg.1⟩).1) :
    ∀ u, G.adj u (liftPM2 hdeg pm u) := by
  intro u
  by_cases h1 : u = u₁
  · rw [h1]; simp only [liftPM2, Equiv.coe_fn_mk, ↓reduceDIte]
    exact ((hdeg.2 u₁).mpr (Or.inl rfl)).1
  · by_cases h2 : u = u₂
    · subst h2; simp only [liftPM2, Equiv.coe_fn_mk, h1, ↓reduceDIte]; exact hcol2
    · simp only [liftPM2, Equiv.coe_fn_mk, h1, h2, ↓reduceDIte]
      have hadj := hpm ⟨u, h2⟩
      simp only [bicontractW, h1, ↓reduceIte, deleteEdge] at hadj
      exact hadj.1

private lemma lift_H_adj_non_v1 {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    {u : {u : U // u ≠ u₂}} {w : {w : W // w ≠ w₀}}
    (hu : u.1 ≠ u₁) (hadj : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj u w) :
    G.adj u.1 w.1 := by
  simp only [bicontractW, hu, ↓reduceIte, deleteEdge] at hadj
  exact hadj.1

private lemma liftAltChain_non_v1 {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (pm : {u : U // u ≠ u₂} ≃ {w : W // w ≠ w₀})
    (pmG : U ≃ W) (hagree : ∀ x : {u : U // u ≠ u₂}, x.1 ≠ u₁ → pmG x.1 = (pm x).1)
    (x : {u : U // u ≠ u₂}) (hx : x.1 ≠ u₁) (y : {w : W // w ≠ w₀})
    (L : List {u : U // u ≠ u₂})
    (hch : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm x y L)
    (hav : ∀ u ∈ L, u.1 ≠ u₁) :
    AltChain G pmG x.1 y.1 (L.map Subtype.val) := by
  refine ⟨List.Nodup.map Subtype.val_injective hch.nodup, ?_, ?_, ?_, ?_⟩
  · intro h0; rw [List.length_map] at h0; exact lift_H_adj_non_v1 hx (hch.empty_adj h0)
  · intro hpos; rw [List.length_map] at hpos
    rw [List.getElem_map, hagree _ (hav _ (List.getElem_mem hpos))]
    exact lift_H_adj_non_v1 hx (hch.head_adj hpos)
  · intro k hk; rw [List.length_map] at hk
    rw [List.getElem_map, List.getElem_map, hagree _ (hav _ (List.getElem_mem hk))]
    exact lift_H_adj_non_v1 (hav _ (List.getElem_mem (by omega))) (hch.mid_adj k hk)
  · intro hpos; rw [List.length_map] at hpos
    have hidx : (L.map Subtype.val).length - 1 = L.length - 1 := by rw [List.length_map]
    simp only [hidx, List.getElem_map]
    exact lift_H_adj_non_v1 (hav _ (List.getElem_mem (by omega))) (hch.last_adj hpos)

private lemma liftAltChain_from_v1 {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (pm : {u : U // u ≠ u₂} ≃ {w : W // w ≠ w₀})
    (pmG : U ≃ W) (hagree : ∀ x : {u : U // u ≠ u₂}, x.1 ≠ u₁ → pmG x.1 = (pm x).1)
    (u_end : U) (y : {w : W // w ≠ w₀})
    (L : List {u : U // u ≠ u₂})
    (hch : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ y L)
    (hav : ∀ u ∈ L, u.1 ≠ u₁)
    (hfirst : G.adj u_end (firstEdgeW pm y L).1) :
    AltChain G pmG u_end y.1 (L.map Subtype.val) := by
  refine ⟨List.Nodup.map Subtype.val_injective hch.nodup, ?_, ?_, ?_, ?_⟩
  · intro h0; rw [List.length_map] at h0
    simpa [firstEdgeW, h0] using hfirst
  · intro hpos; rw [List.length_map] at hpos
    rw [List.getElem_map, hagree _ (hav _ (List.getElem_mem hpos))]
    simpa [firstEdgeW, hpos] using hfirst
  · intro k hk; rw [List.length_map] at hk
    rw [List.getElem_map, List.getElem_map, hagree _ (hav _ (List.getElem_mem hk))]
    exact lift_H_adj_non_v1 (hav _ (List.getElem_mem (by omega))) (hch.mid_adj k hk)
  · intro hpos; rw [List.length_map] at hpos
    have hidx : (L.map Subtype.val).length - 1 = L.length - 1 := by rw [List.length_map]
    simp only [hidx, List.getElem_map]
    exact lift_H_adj_non_v1 (hav _ (List.getElem_mem (by omega))) (hch.last_adj hpos)

private lemma liftMatchedChain_gen {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (pm : {u : U // u ≠ u₂} ≃ {w : W // w ≠ w₀})
    (pmG : U ≃ W) (hagree : ∀ x : {u : U // u ≠ u₂}, x.1 ≠ u₁ → pmG x.1 = (pm x).1)
    (x : {u : U // u ≠ u₂}) (hx_pm : pmG x.1 = (pm x).1) (y : {w : W // w ≠ w₀})
    (L : List {u : U // u ≠ u₂})
    (hch : MatchedChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm x y L)
    (hav : ∀ u ∈ L, u.1 ≠ u₁) :
    MatchedChain G pmG x.1 y.1 (L.map Subtype.val) := by
  refine ⟨List.Nodup.map Subtype.val_injective hch.nodup, ?_, ?_, ?_, ?_⟩
  · intro h0; rw [List.length_map] at h0; rw [hx_pm]; exact congrArg Subtype.val (hch.empty_eq h0)
  · intro hpos; rw [List.length_map] at hpos
    rw [List.getElem_map, hx_pm]
    exact lift_H_adj_non_v1 (hav _ (List.getElem_mem hpos)) (hch.head_adj hpos)
  · intro k hk; rw [List.length_map] at hk
    rw [List.getElem_map, List.getElem_map, hagree _ (hav _ (List.getElem_mem (by omega)))]
    exact lift_H_adj_non_v1 (hav _ (List.getElem_mem hk)) (hch.mid_adj k hk)
  · intro hpos; rw [List.length_map] at hpos
    have hidx : (L.map Subtype.val).length - 1 = L.length - 1 := by rw [List.length_map]
    have hmem_last : L[L.length - 1]'(by omega) ∈ L := List.getElem_mem (by omega)
    simp only [hidx, List.getElem_map, hagree _ (hav _ hmem_last)]
    exact congrArg Subtype.val (hch.last_eq hpos)

/-- **H32a contradiction (Color 1 matched-ends):** -/
theorem not_pfaffian_of_H32a
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (hpf : HasBipartitePfaffianSigning G) (hadj : G.adj u₀ w₀)
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (pm : {u : U // u ≠ u₂} ≃ {w : W // w ≠ w₀})
    (hpm : ∀ u, (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj u (pm u))
    (z₁ z₂ : {w : W // w ≠ w₀}) (hz12 : z₁ ≠ z₂)
    (L02 L01 P11 P21 P12 P22 : List {u : U // u ≠ u₂})
    (h02 : MatchedChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ z₂ L02)
    (h01 : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ z₁ L01)
    (h11 : MatchedChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ z₁ P11)
    (h21 : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ z₁ P21)
    (h12 : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ z₂ P12)
    (h22 : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ z₂ P22)
    (hc11 : G.adj u₁ (pm ⟨u₁, hdeg.1⟩).1)
    (hc21 : G.adj u₂ (firstEdgeW pm z₁ P21).1)
    (hc12 : G.adj u₁ (firstEdgeW pm z₂ P12).1)
    (hc22 : G.adj u₂ (firstEdgeW pm z₂ P22).1)
    (hav : ∀ L ∈ [L02, L01, P11, P21, P12, P22], ∀ u ∈ L, u.1 ≠ u₀ ∧ u.1 ≠ u₁)
    (hdisj : ∀ (a b : Fin 6), a ≠ b →
      ∀ u ∈ ([L02, L01, P11, P21, P12, P22].get a), u ∉ ([L02, L01, P11, P21, P12, P22].get b)) :
    False := by
  have hu01 : u₀ ≠ u₁ := (u0_ne_u1_u2_of_hasDegTwoW hdeg).1
  have hu02 : u₀ ≠ u₂ := (u0_ne_u1_u2_of_hasDegTwoW hdeg).2
  let pmG := liftPM1 hdeg pm
  have hpmG := liftPM1_adj hdeg pm hpm hc11
  have hagree : ∀ x : {u : U // u ≠ u₂}, x.1 ≠ u₁ → pmG x.1 = (pm x).1 := fun ⟨x, hx⟩ _ ↦ by simp [pmG, liftPM1, hx]
  have hpmG_u1 : pmG u₁ = (pm ⟨u₁, hdeg.1⟩).1 := by simp [pmG, liftPM1, hdeg.1]
  have hpmG_u0 : pmG u₀ = (pm ⟨u₀, hu02⟩).1 := by simp [pmG, liftPM1, hu02]
  have hpmG_u2 : pmG u₂ = w₀ := by simp [pmG, liftPM1]
  let fU : Fin 3 → U := ![u₀, u₁, u₂]
  let fW : Fin 3 → W := ![z₂.1, z₁.1, w₀]
  have hfU_inj : Function.Injective fU := by
    intro a b h; fin_cases a <;> fin_cases b <;> simp [fU] at h ⊢
    · exact absurd h hu01
    · exact absurd h hu02
    · exact absurd h.symm hu01
    · exact absurd h hdeg.1
    · exact absurd h.symm hu02
    · exact absurd h.symm hdeg.1
  have hfW_inj : Function.Injective fW := by
    intro a b h; fin_cases a <;> fin_cases b <;> simp [fW] at h ⊢
    · exact absurd (Subtype.ext h.symm) hz12
    · exact absurd h z₂.2
    · exact absurd (Subtype.ext h) hz12
    · exact absurd h z₁.2
    · exact absurd h.symm z₂.2
    · exact absurd h.symm z₁.2
  have hav_L : ∀ L ∈ [L02, L01, P11, P21, P12, P22], ∀ u ∈ L.map Subtype.val, u ∉ Set.range fU := by
    intro L hL u hu ⟨i, hi⟩
    rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
    have h1 := hav L hL x hx
    fin_cases i <;> simp [fU] at hi
    · exact h1.1 hi.symm
    · exact h1.2 hi.symm
    · exact x.2 hi.symm
  let M_int : Fin 3 → List U := ![L02.map Subtype.val, P11.map Subtype.val, []]
  let Ls : Fin 3 → Fin 3 → List U := fun i j ↦
    match i.val, j.val with
    | 0, 1 => L01.map Subtype.val
    | 1, 0 => P12.map Subtype.val
    | 2, 0 => P22.map Subtype.val
    | 2, 1 => P21.map Subtype.val
    | _, _ => []
  have hM : ∀ i : Fin 3, MatchedChain G pmG (fU i) (fW i) (M_int i) := by
    intro i; fin_cases i <;> dsimp [fU, fW, M_int]
    · exact liftMatchedChain_gen pm pmG hagree ⟨u₀, hu02⟩ hpmG_u0 z₂ L02 h02 (fun u hu ↦ (hav L02 (by simp) u hu).2)
    · exact liftMatchedChain_gen pm pmG hagree ⟨u₁, hdeg.1⟩ hpmG_u1 z₁ P11 h11 (fun u hu ↦ (hav P11 (by simp) u hu).2)
    · exact ⟨List.nodup_nil, fun _ ↦ hpmG_u2, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
  have hL : ∀ i j : Fin 3, i ≠ j → AltChain G pmG (fU i) (fW j) (Ls i j) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> dsimp [fU, fW, Ls]
    · exact liftAltChain_non_v1 hdeg pm pmG hagree ⟨u₀, hu02⟩ hu01 z₁ L01 h01 (fun u hu ↦ (hav L01 (by simp) u hu).2)
    · exact ⟨List.nodup_nil, fun _ ↦ hadj, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
    · exact liftAltChain_from_v1 hdeg pm pmG hagree u₁ z₂ P12 h12 (fun u hu ↦ (hav P12 (by simp) u hu).2) hc12
    · exact ⟨List.nodup_nil, fun _ ↦ ((hdeg.2 u₁).mpr (Or.inl rfl)).1, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
    · exact liftAltChain_from_v1 hdeg pm pmG hagree u₂ z₂ P22 h22 (fun u hu ↦ (hav P22 (by simp) u hu).2) hc22
    · exact liftAltChain_from_v1 hdeg pm pmG hagree u₂ z₁ P21 h21 (fun u hu ↦ (hav P21 (by simp) u hu).2) hc21
  have hmap_disj : ∀ (a b : Fin 6), a ≠ b →
      ∀ u ∈ ([L02, L01, P11, P21, P12, P22].get a).map Subtype.val,
        u ∉ ([L02, L01, P11, P21, P12, P22].get b).map Subtype.val := by
    intro a b hab u h1 h2
    rcases List.mem_map.mp h1 with ⟨x, hx, rfl⟩
    rcases List.mem_map.mp h2 with ⟨y, hy, heq⟩
    exact hdisj a b hab x hx (Subtype.ext heq ▸ hy)
  exact not_pfaffian_of_k33_bisubdivision ((M_int 0).length + (M_int 1).length + (M_int 2).length)
    hpf pmG hpmG fU fW hfU_inj hfW_inj M_int hM Ls hL
    (fun i u hu ↦ by fin_cases i <;> simp [M_int] at hu; exact hav_L L02 (by simp) u (by simpa using hu); exact hav_L P11 (by simp) u (by simpa using hu))
    (fun i j hij u hu ↦ by
      fin_cases i <;> fin_cases j <;> simp [Ls] at hij hu
      · exact hav_L L01 (by simp) u (by simpa using hu)
      · exact hav_L P12 (by simp) u (by simpa using hu)
      · exact hav_L P22 (by simp) u (by simpa using hu)
      · exact hav_L P21 (by simp) u (by simpa using hu))
    (fun i₁ i₂ hne u h1 h2 ↦ by
      fin_cases i₁ <;> fin_cases i₂ <;> simp [M_int] at hne h1 h2
      · exact hmap_disj 0 2 (by decide) u (by simpa using h1) (by simpa using h2)
      · exact hmap_disj 2 0 (by decide) u (by simpa using h1) (by simpa using h2))
    (fun i₁ i₂ j₂ hne u h1 h2 ↦ by
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> simp [M_int, Ls] at hne h1 h2
      · exact hmap_disj 0 1 (by decide) u (by simpa using h1) (by simpa using h2)
      · exact hmap_disj 0 4 (by decide) u (by simpa using h1) (by simpa using h2)
      · exact hmap_disj 0 5 (by decide) u (by simpa using h1) (by simpa using h2)
      · exact hmap_disj 0 3 (by decide) u (by simpa using h1) (by simpa using h2)
      · exact hmap_disj 2 1 (by decide) u (by simpa using h1) (by simpa using h2)
      · exact hmap_disj 2 4 (by decide) u (by simpa using h1) (by simpa using h2)
      · exact hmap_disj 2 5 (by decide) u (by simpa using h1) (by simpa using h2)
      · exact hmap_disj 2 3 (by decide) u (by simpa using h1) (by simpa using h2))
    (fun i₁ j₁ i₂ j₂ h1 h2 hne u hu1 hu2 ↦ by
      fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> simp [Ls] at h1 h2 hne hu1 hu2
      · exact hmap_disj 1 4 (by decide) u (by simpa using hu1) (by simpa using hu2)
      · exact hmap_disj 1 5 (by decide) u (by simpa using hu1) (by simpa using hu2)
      · exact hmap_disj 1 3 (by decide) u (by simpa using hu1) (by simpa using hu2)
      · exact hmap_disj 4 1 (by decide) u (by simpa using hu1) (by simpa using hu2)
      · exact hmap_disj 4 5 (by decide) u (by simpa using hu1) (by simpa using hu2)
      · exact hmap_disj 4 3 (by decide) u (by simpa using hu1) (by simpa using hu2)
      · exact hmap_disj 5 1 (by decide) u (by simpa using hu1) (by simpa using hu2)
      · exact hmap_disj 5 4 (by decide) u (by simpa using hu1) (by simpa using hu2)
      · exact hmap_disj 5 3 (by decide) u (by simpa using hu1) (by simpa using hu2)
      · exact hmap_disj 3 1 (by decide) u (by simpa using hu1) (by simpa using hu2)
      · exact hmap_disj 3 4 (by decide) u (by simpa using hu1) (by simpa using hu2)
      · exact hmap_disj 3 5 (by decide) u (by simpa using hu1) (by simpa using hu2))
    rfl

set_option maxHeartbeats 800000 in
/-- **H32d contradiction (Direction A: v₁ → u has Color 2, v₁ — z₁ matched-ends Color 1, v₁ — z₂ Color 1):** -/
theorem not_pfaffian_of_H32d_dirA
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (hpf : HasBipartitePfaffianSigning G) (hadj : G.adj u₀ w₀)
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (pm : {u : U // u ≠ u₂} ≃ {w : W // w ≠ w₀})
    (hpm : ∀ u, (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj u (pm u))
    (u_b : {u : U // u ≠ u₂}) (hub0 : u_b.1 ≠ u₀) (hub1 : u_b.1 ≠ u₁)
    (z₁ z₂ : {w : W // w ≠ w₀}) (hz12 : z₁ ≠ z₂)
    (L02 L01 P1 P2 Lu1 Lu2 Pvu : List {u : U // u ≠ u₂})
    (h02 : MatchedChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ z₂ L02)
    (h01 : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ z₁ L01)
    (hP1 : MatchedChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ z₁ P1)
    (hP2 : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ z₂ P2)
    (hLu1 : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm u_b z₁ Lu1)
    (hLu2 : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm u_b z₂ Lu2)
    (hPvu : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ (pm u_b) Pvu)
    (hcP1 : G.adj u₁ (pm ⟨u₁, hdeg.1⟩).1)
    (hcP2 : G.adj u₁ (firstEdgeW pm z₂ P2).1)
    (hcPvu : G.adj u₂ (firstEdgeW pm (pm u_b) Pvu).1)
    (hav : ∀ L ∈ [L02, L01, P1, P2, Lu1, Lu2, Pvu], ∀ u ∈ L, u.1 ≠ u₀ ∧ u.1 ≠ u₁ ∧ u ≠ u_b)
    (hdisj : ∀ (a b : Fin 7), a ≠ b →
      ∀ u ∈ ([L02, L01, P1, P2, Lu1, Lu2, Pvu].get a), u ∉ ([L02, L01, P1, P2, Lu1, Lu2, Pvu].get b)) :
    False := by
  have hu01 : u₀ ≠ u₁ := (u0_ne_u1_u2_of_hasDegTwoW hdeg).1
  have hu02 : u₀ ≠ u₂ := (u0_ne_u1_u2_of_hasDegTwoW hdeg).2
  let pmG := liftPM1 hdeg pm
  have hpmG := liftPM1_adj hdeg pm hpm hcP1
  have hagree : ∀ x : {u : U // u ≠ u₂}, x.1 ≠ u₁ → pmG x.1 = (pm x).1 := fun ⟨x, hx⟩ _ ↦ by simp [pmG, liftPM1, hx]
  have hpmG_u1 : pmG u₁ = (pm ⟨u₁, hdeg.1⟩).1 := by simp [pmG, liftPM1, hdeg.1]
  have hpmG_u0 : pmG u₀ = (pm ⟨u₀, hu02⟩).1 := by simp [pmG, liftPM1, hu02]
  have hpmG_u2 : pmG u₂ = w₀ := by simp [pmG, liftPM1]
  let fU : Fin 3 → U := ![u₀, u₁, u_b.1]
  let fW : Fin 3 → W := ![z₂.1, z₁.1, w₀]
  have hfU_inj : Function.Injective fU := by
    intro a b h; fin_cases a <;> fin_cases b <;> simp [fU] at h ⊢
    · exact absurd h hu01
    · exact absurd h.symm hub0
    · exact absurd h.symm hu01
    · exact absurd h.symm hub1
    · exact absurd h hub0
    · exact absurd h hub1
  have hfW_inj : Function.Injective fW := by
    intro a b h; fin_cases a <;> fin_cases b <;> simp [fW] at h ⊢
    · exact absurd (Subtype.ext h.symm) hz12
    · exact absurd h z₂.2
    · exact absurd (Subtype.ext h) hz12
    · exact absurd h z₁.2
    · exact absurd h.symm z₂.2
    · exact absurd h.symm z₁.2
  -- Build MatchedChain G pmG u_b.1 w₀ ((Pvu.reverse.map Subtype.val) ++ [u₂])
  let M_ub : List U := (Pvu.reverse.map Subtype.val) ++ [u₂]
  have hM_ub : MatchedChain G pmG u_b.1 w₀ M_ub := by
    have hnd : M_ub.Nodup := by
      rw [List.nodup_append]
      refine ⟨List.Nodup.map Subtype.val_injective (List.nodup_reverse.mpr hPvu.nodup), List.nodup_singleton _,
        fun a ha b hb heq ↦ by
          rw [List.mem_singleton] at hb; subst hb; subst heq
          rcases List.mem_map.mp ha with ⟨x, _, hx⟩; exact x.2 hx⟩
    refine ⟨hnd, fun h ↦ by simp [M_ub] at h, ?_, ?_, ?_⟩
    · intro hpos
      by_cases hp0 : Pvu.length = 0
      · have hnil : Pvu = [] := List.eq_nil_of_length_eq_zero hp0
        simp only [M_ub, hnil, List.reverse_nil, List.map_nil, List.nil_append, List.getElem_cons_zero]
        rw [hagree u_b hub1]
        simpa [firstEdgeW, hp0] using hcPvu
      · have hppos : 0 < Pvu.length := Nat.pos_of_ne_zero hp0
        have h0 : M_ub[0]'hpos = (Pvu[Pvu.length - 1]'(by omega)).1 := by
          dsimp only [M_ub]
          rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_reverse]; simp
        rw [h0, hagree u_b hub1]
        exact lift_H_adj_non_v1 (hav Pvu (by simp) _ (List.getElem_mem (by omega))).2.1 (hPvu.last_adj hppos)
    · intro k hk
      simp only [M_ub, List.length_append, List.length_map, List.length_reverse, List.length_singleton] at hk
      by_cases hlast : k + 1 = Pvu.length
      · have hk_lt : k < (Pvu.reverse.map Subtype.val).length := by simp; omega
        have hgk : M_ub[k]'(by simp [M_ub]; omega) = (Pvu[0]'(by omega)).1 := by
          dsimp only [M_ub]; rw [List.getElem_append_left hk_lt, List.getElem_map, List.getElem_reverse]
          congr 1; congr 1; omega
        have hgk1 : M_ub[k + 1]'(by simp [M_ub]; omega) = u₂ := by
          dsimp only [M_ub]; rw [List.getElem_append_right (by simp; omega)]
          have : k + 1 - (Pvu.reverse.map Subtype.val).length = 0 := by simp; omega
          simp [this]
        rw [hgk, hgk1, hagree _ (hav Pvu (by simp) _ (List.getElem_mem (by omega))).2.1]
        simpa [firstEdgeW, show 0 < Pvu.length by omega] using hcPvu
      · have hk_lt : k < (Pvu.reverse.map Subtype.val).length := by simp; omega
        have hk1_lt : k + 1 < (Pvu.reverse.map Subtype.val).length := by simp; omega
        have hgk : M_ub[k]'(by simp [M_ub]; omega) = (Pvu[Pvu.length - 1 - k]'(by omega)).1 := by
          dsimp only [M_ub]; rw [List.getElem_append_left hk_lt, List.getElem_map, List.getElem_reverse]
        have hgk1 : M_ub[k + 1]'(by simp [M_ub]; omega) = (Pvu[Pvu.length - 2 - k]'(by omega)).1 := by
          dsimp only [M_ub]; rw [List.getElem_append_left hk1_lt, List.getElem_map, List.getElem_reverse]
          congr 1; congr 1; omega
        rw [hgk, hgk1, hagree _ (hav Pvu (by simp) _ (List.getElem_mem (by omega))).2.1]
        have hst := hPvu.mid_adj (Pvu.length - 2 - k) (by omega)
        have hidx : Pvu.length - 2 - k + 1 = Pvu.length - 1 - k := by omega
        exact lift_H_adj_non_v1 (hav Pvu (by simp) _ (List.getElem_mem (by omega))).2.1 (by simpa [hidx] using hst)
    · intro hpos
      have hlast : M_ub[M_ub.length - 1]'(by omega) = u₂ := by
        dsimp only [M_ub]; rw [List.getElem_append_right (by simp)]
        have : (Pvu.reverse.map Subtype.val ++ [u₂]).length - 1 - (Pvu.reverse.map Subtype.val).length = 0 := by simp
        simp [this]
      rw [hlast, hpmG_u2]
  have hav_L : ∀ L ∈ [L02, L01, P1, P2, Lu1, Lu2, Pvu], ∀ u ∈ L.map Subtype.val, u ∉ Set.range fU := by
    intro L hL u hu ⟨i, hi⟩
    rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
    have h1 := hav L hL x hx
    fin_cases i <;> simp [fU] at hi
    · exact h1.1 hi.symm
    · exact h1.2.1 hi.symm
    · exact h1.2.2 (Subtype.ext hi.symm)
  have hu2_not_fU : u₂ ∉ Set.range fU := by
    rintro ⟨i, hi⟩; fin_cases i <;> simp [fU] at hi
    · exact hu02 hi
    · exact hdeg.1 hi
    · exact u_b.2 hi
  let M_int : Fin 3 → List U := ![L02.map Subtype.val, P1.map Subtype.val, M_ub]
  let Ls : Fin 3 → Fin 3 → List U := fun i j ↦
    match i.val, j.val with
    | 0, 1 => L01.map Subtype.val
    | 1, 0 => P2.map Subtype.val
    | 2, 0 => Lu2.map Subtype.val
    | 2, 1 => Lu1.map Subtype.val
    | _, _ => []
  have hM : ∀ i : Fin 3, MatchedChain G pmG (fU i) (fW i) (M_int i) := by
    intro i; fin_cases i <;> dsimp [fU, fW, M_int]
    · exact liftMatchedChain_gen pm pmG hagree ⟨u₀, hu02⟩ hpmG_u0 z₂ L02 h02 (fun u hu ↦ (hav L02 (by simp) u hu).2.1)
    · exact liftMatchedChain_gen pm pmG hagree ⟨u₁, hdeg.1⟩ hpmG_u1 z₁ P1 hP1 (fun u hu ↦ (hav P1 (by simp) u hu).2.1)
    · exact hM_ub
  have hL : ∀ i j : Fin 3, i ≠ j → AltChain G pmG (fU i) (fW j) (Ls i j) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> dsimp [fU, fW, Ls]
    · exact liftAltChain_non_v1 hdeg pm pmG hagree ⟨u₀, hu02⟩ hu01 z₁ L01 h01 (fun u hu ↦ (hav L01 (by simp) u hu).2.1)
    · exact ⟨List.nodup_nil, fun _ ↦ hadj, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
    · exact liftAltChain_from_v1 hdeg pm pmG hagree u₁ z₂ P2 hP2 (fun u hu ↦ (hav P2 (by simp) u hu).2.1) hcP2
    · exact ⟨List.nodup_nil, fun _ ↦ ((hdeg.2 u₁).mpr (Or.inl rfl)).1, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
    · exact liftAltChain_non_v1 hdeg pm pmG hagree u_b hub1 z₂ Lu2 hLu2 (fun u hu ↦ (hav Lu2 (by simp) u hu).2.1)
    · exact liftAltChain_non_v1 hdeg pm pmG hagree u_b hub1 z₁ Lu1 hLu1 (fun u hu ↦ (hav Lu1 (by simp) u hu).2.1)
  have hmap_disj : ∀ (a b : Fin 7), a ≠ b →
      ∀ u ∈ ([L02, L01, P1, P2, Lu1, Lu2, Pvu].get a).map Subtype.val,
        u ∉ ([L02, L01, P1, P2, Lu1, Lu2, Pvu].get b).map Subtype.val := by
    intro a b hab u h1 h2
    rcases List.mem_map.mp h1 with ⟨x, hx, rfl⟩
    rcases List.mem_map.mp h2 with ⟨y, hy, heq⟩
    exact hdisj a b hab x hx (Subtype.ext heq ▸ hy)
  have hMub_mem : ∀ u ∈ M_ub, u = u₂ ∨ u ∈ Pvu.map Subtype.val := by
    intro u hu; dsimp only [M_ub] at hu
    rcases List.mem_append.mp hu with h1 | h2
    · right; rcases List.mem_map.mp h1 with ⟨x, hx, rfl⟩; exact List.mem_map.mpr ⟨x, List.mem_reverse.mp hx, rfl⟩
    · left; exact List.mem_singleton.mp h2
  have hu2_not_map : ∀ L : List {u : U // u ≠ u₂}, u₂ ∉ L.map Subtype.val := by
    intro L h; rcases List.mem_map.mp h with ⟨x, _, hx⟩; exact x.2 hx
  exact not_pfaffian_of_k33_bisubdivision ((M_int 0).length + (M_int 1).length + (M_int 2).length)
    hpf pmG hpmG fU fW hfU_inj hfW_inj M_int hM Ls hL
    (fun i u hu ↦ by
      fin_cases i <;> simp [M_int] at hu
      · exact hav_L L02 (by simp) u (by simpa using hu)
      · exact hav_L P1 (by simp) u (by simpa using hu)
      · rcases hMub_mem u hu with rfl | hu'
        · exact hu2_not_fU
        · exact hav_L Pvu (by simp) u hu')
    (fun i j hij u hu ↦ by
      fin_cases i <;> fin_cases j <;> simp [Ls] at hij hu
      · exact hav_L L01 (by simp) u (by simpa using hu)
      · exact hav_L P2 (by simp) u (by simpa using hu)
      · exact hav_L Lu2 (by simp) u (by simpa using hu)
      · exact hav_L Lu1 (by simp) u (by simpa using hu))
    (fun i₁ i₂ hne u h1 h2 ↦ by
      fin_cases i₁ <;> fin_cases i₂ <;> simp [M_int] at hne h1 h2
      · exact hmap_disj 0 2 (by decide) u (by simpa using h1) (by simpa using h2)
      · rcases hMub_mem u h2 with rfl | h2'; exact h1.1 rfl
        exact hmap_disj 0 6 (by decide) u (by simpa using h1) h2'
      · exact hmap_disj 2 0 (by decide) u (by simpa using h1) (by simpa using h2)
      · rcases hMub_mem u h2 with rfl | h2'; exact h1.1 rfl
        exact hmap_disj 2 6 (by decide) u (by simpa using h1) h2'
      · rcases hMub_mem u h1 with rfl | h1'; exact h2.1 rfl
        exact hmap_disj 6 0 (by decide) u h1' (by simpa using h2)
      · rcases hMub_mem u h1 with rfl | h1'; exact h2.1 rfl
        exact hmap_disj 6 2 (by decide) u h1' (by simpa using h2))
    (fun i₁ i₂ j₂ hne u h1 h2 ↦ by
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> simp [M_int, Ls] at hne h1 h2
      · exact hmap_disj 0 1 (by decide) u (by simpa using h1) (by simpa using h2)
      · exact hmap_disj 0 3 (by decide) u (by simpa using h1) (by simpa using h2)
      · exact hmap_disj 0 5 (by decide) u (by simpa using h1) (by simpa using h2)
      · exact hmap_disj 0 4 (by decide) u (by simpa using h1) (by simpa using h2)
      · exact hmap_disj 2 1 (by decide) u (by simpa using h1) (by simpa using h2)
      · exact hmap_disj 2 3 (by decide) u (by simpa using h1) (by simpa using h2)
      · exact hmap_disj 2 5 (by decide) u (by simpa using h1) (by simpa using h2)
      · exact hmap_disj 2 4 (by decide) u (by simpa using h1) (by simpa using h2)
      · rcases hMub_mem u h1 with rfl | h1'; exact h2.1 rfl
        exact hmap_disj 6 1 (by decide) u h1' (by simpa using h2)
      · rcases hMub_mem u h1 with rfl | h1'; exact h2.1 rfl
        exact hmap_disj 6 3 (by decide) u h1' (by simpa using h2)
      · rcases hMub_mem u h1 with rfl | h1'; exact h2.1 rfl
        exact hmap_disj 6 5 (by decide) u h1' (by simpa using h2)
      · rcases hMub_mem u h1 with rfl | h1'; exact h2.1 rfl
        exact hmap_disj 6 4 (by decide) u h1' (by simpa using h2))
    (fun i₁ j₁ i₂ j₂ h1 h2 hne u hu1 hu2 ↦ by
      fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> simp [Ls] at h1 h2 hne hu1 hu2
      · exact hmap_disj 1 3 (by decide) u (by simpa using hu1) (by simpa using hu2)
      · exact hmap_disj 1 5 (by decide) u (by simpa using hu1) (by simpa using hu2)
      · exact hmap_disj 1 4 (by decide) u (by simpa using hu1) (by simpa using hu2)
      · exact hmap_disj 3 1 (by decide) u (by simpa using hu1) (by simpa using hu2)
      · exact hmap_disj 3 5 (by decide) u (by simpa using hu1) (by simpa using hu2)
      · exact hmap_disj 3 4 (by decide) u (by simpa using hu1) (by simpa using hu2)
      · exact hmap_disj 5 1 (by decide) u (by simpa using hu1) (by simpa using hu2)
      · exact hmap_disj 5 3 (by decide) u (by simpa using hu1) (by simpa using hu2)
      · exact hmap_disj 5 4 (by decide) u (by simpa using hu1) (by simpa using hu2)
      · exact hmap_disj 4 1 (by decide) u (by simpa using hu1) (by simpa using hu2)
      · exact hmap_disj 4 3 (by decide) u (by simpa using hu1) (by simpa using hu2)
      · exact hmap_disj 4 5 (by decide) u (by simpa using hu1) (by simpa using hu2))
    rfl

set_option maxHeartbeats 800000 in
/-- **H32d contradiction (Direction B: u → v₁ with Color 2 at pm v₁, v₁ — z₁ and v₁ — z₂ Color 1):** -/
theorem not_pfaffian_of_H32d_dirB
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (hpf : HasBipartitePfaffianSigning G) (hadj : G.adj u₀ w₀)
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (pm : {u : U // u ≠ u₂} ≃ {w : W // w ≠ w₀})
    (hpm : ∀ u, (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj u (pm u))
    (u_b : {u : U // u ≠ u₂}) (hub0 : u_b.1 ≠ u₀) (hub1 : u_b.1 ≠ u₁)
    (z₁ z₂ : {w : W // w ≠ w₀}) (hz12 : z₁ ≠ z₂)
    (L02 L01 P1 P2 Lu1 Lu2 Puv : List {u : U // u ≠ u₂})
    (h02 : MatchedChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ z₂ L02)
    (h01 : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ z₁ L01)
    (hP1 : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ z₁ P1)
    (hP2 : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ z₂ P2)
    (hLu1 : MatchedChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm u_b z₁ Lu1)
    (hLu2 : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm u_b z₂ Lu2)
    (hPuv : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm u_b (pm ⟨u₁, hdeg.1⟩) Puv)
    (hcPuv : G.adj u₂ (pm ⟨u₁, hdeg.1⟩).1)
    (hcP1 : G.adj u₁ (firstEdgeW pm z₁ P1).1)
    (hcP2 : G.adj u₁ (firstEdgeW pm z₂ P2).1)
    (hav : ∀ L ∈ [L02, L01, P1, P2, Lu1, Lu2, Puv], ∀ u ∈ L, u.1 ≠ u₀ ∧ u.1 ≠ u₁ ∧ u ≠ u_b)
    (hdisj : ∀ (a b : Fin 7), a ≠ b →
      ∀ u ∈ ([L02, L01, P1, P2, Lu1, Lu2, Puv].get a), u ∉ ([L02, L01, P1, P2, Lu1, Lu2, Puv].get b)) :
    False := by
  have hu01 : u₀ ≠ u₁ := (u0_ne_u1_u2_of_hasDegTwoW hdeg).1
  have hu02 : u₀ ≠ u₂ := (u0_ne_u1_u2_of_hasDegTwoW hdeg).2
  let pmG := liftPM2 hdeg pm
  have hpmG := liftPM2_adj hdeg pm hpm hcPuv
  have hagree : ∀ x : {u : U // u ≠ u₂}, x.1 ≠ u₁ → pmG x.1 = (pm x).1 := fun ⟨x, hx⟩ h1 ↦ by
    simp [pmG, liftPM2, h1, hx]
  have hpmG_u1 : pmG u₁ = w₀ := by simp [pmG, liftPM2]
  have hpmG_u2 : pmG u₂ = (pm ⟨u₁, hdeg.1⟩).1 := by simp [pmG, liftPM2, hdeg.1.symm]
  have hpmG_u0 : pmG u₀ = (pm ⟨u₀, hu02⟩).1 := hagree ⟨u₀, hu02⟩ hu01
  have hpmG_ub : pmG u_b.1 = (pm u_b).1 := hagree u_b hub1
  let fU : Fin 3 → U := ![u₀, u_b.1, u₁]
  let fW : Fin 3 → W := ![z₂.1, z₁.1, w₀]
  have hfU_inj : Function.Injective fU := by
    intro a b h; fin_cases a <;> fin_cases b <;> simp [fU] at h ⊢
    · exact absurd h.symm hub0
    · exact absurd h hu01
    · exact absurd h hub0
    · exact absurd h hub1
    · exact absurd h.symm hu01
    · exact absurd h.symm hub1
  have hfW_inj : Function.Injective fW := by
    intro a b h; fin_cases a <;> fin_cases b <;> simp [fW] at h ⊢
    · exact absurd (Subtype.ext h.symm) hz12
    · exact absurd h z₂.2
    · exact absurd (Subtype.ext h) hz12
    · exact absurd h z₁.2
    · exact absurd h.symm z₂.2
    · exact absurd h.symm z₁.2
  -- Build AltChain G pmG u_b.1 w₀ ((Puv.map Subtype.val) ++ [u₂])
  let L_ub_w0 : List U := (Puv.map Subtype.val) ++ [u₂]
  have hL_ub_w0 : AltChain G pmG u_b.1 w₀ L_ub_w0 := by
    have hnd : L_ub_w0.Nodup := by
      rw [List.nodup_append]
      refine ⟨List.Nodup.map Subtype.val_injective hPuv.nodup, List.nodup_singleton _,
        fun a ha b hb heq ↦ by
          rw [List.mem_singleton] at hb; subst hb; subst heq
          rcases List.mem_map.mp ha with ⟨x, _, hx⟩; exact x.2 hx⟩
    refine ⟨hnd, fun h ↦ by simp [L_ub_w0] at h, ?_, ?_, ?_⟩
    · intro hpos
      by_cases hp0 : Puv.length = 0
      · have hnil : Puv = [] := List.eq_nil_of_length_eq_zero hp0
        simp only [L_ub_w0, hnil, List.map_nil, List.nil_append, List.getElem_cons_zero, hpmG_u2]
        exact lift_H_adj_non_v1 hub1 (hPuv.empty_adj hp0)
      · have hppos : 0 < Puv.length := Nat.pos_of_ne_zero hp0
        have h0 : L_ub_w0[0]'hpos = (Puv[0]'hppos).1 := by
          dsimp only [L_ub_w0]; rw [List.getElem_append_left (by simp; omega), List.getElem_map]
        rw [h0, hagree _ (hav Puv (by simp) _ (List.getElem_mem hppos)).2.1]
        exact lift_H_adj_non_v1 hub1 (hPuv.head_adj hppos)
    · intro k hk
      simp only [L_ub_w0, List.length_append, List.length_map, List.length_singleton] at hk
      by_cases hlast : k + 1 = Puv.length
      · have hgk : L_ub_w0[k]'(by simp [L_ub_w0]; omega) = (Puv[Puv.length - 1]'(by omega)).1 := by
          dsimp only [L_ub_w0]; rw [List.getElem_append_left (by simp; omega), List.getElem_map]
          congr 1; congr 1; omega
        have hgk1 : L_ub_w0[k + 1]'(by simp [L_ub_w0]; omega) = u₂ := by
          dsimp only [L_ub_w0]; rw [List.getElem_append_right (by simp; omega)]
          have : k + 1 - (Puv.map Subtype.val).length = 0 := by simp; omega
          simp [this]
        rw [hgk, hgk1, hpmG_u2]
        exact lift_H_adj_non_v1 (hav Puv (by simp) _ (List.getElem_mem (by omega))).2.1 (hPuv.last_adj (by omega))
      · have hgk : L_ub_w0[k]'(by simp [L_ub_w0]; omega) = (Puv[k]'(by omega)).1 := by
          dsimp only [L_ub_w0]; rw [List.getElem_append_left (by simp; omega), List.getElem_map]
        have hgk1 : L_ub_w0[k + 1]'(by simp [L_ub_w0]; omega) = (Puv[k + 1]'(by omega)).1 := by
          dsimp only [L_ub_w0]; rw [List.getElem_append_left (by simp; omega), List.getElem_map]
        rw [hgk, hgk1, hagree _ (hav Puv (by simp) _ (List.getElem_mem (by omega))).2.1]
        exact lift_H_adj_non_v1 (hav Puv (by simp) _ (List.getElem_mem (by omega))).2.1 (hPuv.mid_adj k (by omega))
    · intro hpos
      have hlast : L_ub_w0[L_ub_w0.length - 1]'(by omega) = u₂ := by
        dsimp only [L_ub_w0]; rw [List.getElem_append_right (by simp)]
        have : (Puv.map Subtype.val ++ [u₂]).length - 1 - (Puv.map Subtype.val).length = 0 := by simp
        simp [this]
      rw [hlast]; exact ((hdeg.2 u₂).mpr (Or.inr rfl)).1
  have hav_L : ∀ L ∈ [L02, L01, P1, P2, Lu1, Lu2, Puv], ∀ u ∈ L.map Subtype.val, u ∉ Set.range fU := by
    intro L hL u hu ⟨i, hi⟩
    rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
    have h1 := hav L hL x hx
    fin_cases i <;> simp [fU] at hi
    · exact h1.1 hi.symm
    · exact h1.2.2 (Subtype.ext hi.symm)
    · exact h1.2.1 hi.symm
  have hu2_not_fU : u₂ ∉ Set.range fU := by
    rintro ⟨i, hi⟩; fin_cases i <;> simp [fU] at hi
    · exact hu02 hi
    · exact u_b.2 hi
    · exact hdeg.1 hi
  let M_int : Fin 3 → List U := ![L02.map Subtype.val, Lu1.map Subtype.val, []]
  let Ls : Fin 3 → Fin 3 → List U := fun i j ↦
    match i.val, j.val with
    | 0, 1 => L01.map Subtype.val
    | 1, 0 => Lu2.map Subtype.val
    | 1, 2 => L_ub_w0
    | 2, 0 => P2.map Subtype.val
    | 2, 1 => P1.map Subtype.val
    | _, _ => []
  have hM : ∀ i : Fin 3, MatchedChain G pmG (fU i) (fW i) (M_int i) := by
    intro i; fin_cases i <;> dsimp [fU, fW, M_int]
    · exact liftMatchedChain_gen pm pmG hagree ⟨u₀, hu02⟩ hpmG_u0 z₂ L02 h02 (fun u hu ↦ (hav L02 (by simp) u hu).2.1)
    · exact liftMatchedChain_gen pm pmG hagree u_b hpmG_ub z₁ Lu1 hLu1 (fun u hu ↦ (hav Lu1 (by simp) u hu).2.1)
    · exact ⟨List.nodup_nil, fun _ ↦ hpmG_u1, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
  have hL : ∀ i j : Fin 3, i ≠ j → AltChain G pmG (fU i) (fW j) (Ls i j) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> dsimp [fU, fW, Ls]
    · exact liftAltChain_non_v1 hdeg pm pmG hagree ⟨u₀, hu02⟩ hu01 z₁ L01 h01 (fun u hu ↦ (hav L01 (by simp) u hu).2.1)
    · exact ⟨List.nodup_nil, fun _ ↦ hadj, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
    · exact liftAltChain_non_v1 hdeg pm pmG hagree u_b hub1 z₂ Lu2 hLu2 (fun u hu ↦ (hav Lu2 (by simp) u hu).2.1)
    · exact hL_ub_w0
    · exact liftAltChain_from_v1 hdeg pm pmG hagree u₁ z₂ P2 hP2 (fun u hu ↦ (hav P2 (by simp) u hu).2.1) hcP2
    · exact liftAltChain_from_v1 hdeg pm pmG hagree u₁ z₁ P1 hP1 (fun u hu ↦ (hav P1 (by simp) u hu).2.1) hcP1
  have hmap_disj : ∀ (a b : Fin 7), a ≠ b →
      ∀ u ∈ ([L02, L01, P1, P2, Lu1, Lu2, Puv].get a).map Subtype.val,
        u ∉ ([L02, L01, P1, P2, Lu1, Lu2, Puv].get b).map Subtype.val := by
    intro a b hab u h1 h2
    rcases List.mem_map.mp h1 with ⟨x, hx, rfl⟩
    rcases List.mem_map.mp h2 with ⟨y, hy, heq⟩
    exact hdisj a b hab x hx (Subtype.ext heq ▸ hy)
  have hLub_mem : ∀ u ∈ L_ub_w0, u = u₂ ∨ u ∈ Puv.map Subtype.val := by
    intro u hu; dsimp only [L_ub_w0] at hu
    rcases List.mem_append.mp hu with h1 | h2
    · exact Or.inr h1
    · exact Or.inl (List.mem_singleton.mp h2)
  have hu2_not_map : ∀ L : List {u : U // u ≠ u₂}, u₂ ∉ L.map Subtype.val := by
    intro L h; rcases List.mem_map.mp h with ⟨x, _, hx⟩; exact x.2 hx
  exact not_pfaffian_of_k33_bisubdivision ((M_int 0).length + (M_int 1).length + (M_int 2).length)
    hpf pmG hpmG fU fW hfU_inj hfW_inj M_int hM Ls hL
    (fun i u hu ↦ by
      fin_cases i <;> simp [M_int] at hu
      · exact hav_L L02 (by simp) u (by simpa using hu)
      · exact hav_L Lu1 (by simp) u (by simpa using hu))
    (fun i j hij u hu ↦ by
      fin_cases i <;> fin_cases j <;> simp [Ls] at hij hu
      · exact hav_L L01 (by simp) u (by simpa using hu)
      · exact hav_L Lu2 (by simp) u (by simpa using hu)
      · rcases hLub_mem u hu with rfl | hu'
        · exact hu2_not_fU
        · exact hav_L Puv (by simp) u hu'
      · exact hav_L P2 (by simp) u (by simpa using hu)
      · exact hav_L P1 (by simp) u (by simpa using hu))
    (fun i₁ i₂ hne u h1 h2 ↦ by
      fin_cases i₁ <;> fin_cases i₂ <;> simp [M_int] at hne h1 h2
      · exact hmap_disj 0 4 (by decide) u (by simpa using h1) (by simpa using h2)
      · exact hmap_disj 4 0 (by decide) u (by simpa using h1) (by simpa using h2))
    (fun i₁ i₂ j₂ hne u h1 h2 ↦ by
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> simp [M_int, Ls] at hne h1 h2
      · exact hmap_disj 0 1 (by decide) u (by simpa using h1) (by simpa using h2)
      · exact hmap_disj 0 5 (by decide) u (by simpa using h1) (by simpa using h2)
      · rcases hLub_mem u h2 with rfl | h2'; exact h1.1 rfl
        exact hmap_disj 0 6 (by decide) u (by simpa using h1) h2'
      · exact hmap_disj 0 3 (by decide) u (by simpa using h1) (by simpa using h2)
      · exact hmap_disj 0 2 (by decide) u (by simpa using h1) (by simpa using h2)
      · exact hmap_disj 4 1 (by decide) u (by simpa using h1) (by simpa using h2)
      · exact hmap_disj 4 5 (by decide) u (by simpa using h1) (by simpa using h2)
      · rcases hLub_mem u h2 with rfl | h2'; exact h1.1 rfl
        exact hmap_disj 4 6 (by decide) u (by simpa using h1) h2'
      · exact hmap_disj 4 3 (by decide) u (by simpa using h1) (by simpa using h2)
      · exact hmap_disj 4 2 (by decide) u (by simpa using h1) (by simpa using h2))
    (fun i₁ j₁ i₂ j₂ h1 h2 hne u hu1 hu2 ↦ by
      fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> simp [Ls] at h1 h2 hne hu1 hu2
      · exact hmap_disj 1 5 (by decide) u (by simpa using hu1) (by simpa using hu2)
      · rcases hLub_mem u hu2 with rfl | h2'; exact hu1.1 rfl
        exact hmap_disj 1 6 (by decide) u (by simpa using hu1) h2'
      · exact hmap_disj 1 3 (by decide) u (by simpa using hu1) (by simpa using hu2)
      · exact hmap_disj 1 2 (by decide) u (by simpa using hu1) (by simpa using hu2)
      · exact hmap_disj 5 1 (by decide) u (by simpa using hu1) (by simpa using hu2)
      · rcases hLub_mem u hu2 with rfl | h2'; exact hu1.1 rfl
        exact hmap_disj 5 6 (by decide) u (by simpa using hu1) h2'
      · exact hmap_disj 5 3 (by decide) u (by simpa using hu1) (by simpa using hu2)
      · exact hmap_disj 5 2 (by decide) u (by simpa using hu1) (by simpa using hu2)
      · rcases hLub_mem u hu1 with rfl | h1'; exact hu2.1 rfl
        exact hmap_disj 6 1 (by decide) u h1' (by simpa using hu2)
      · rcases hLub_mem u hu1 with rfl | h1'; exact hu2.1 rfl
        exact hmap_disj 6 5 (by decide) u h1' (by simpa using hu2)
      · rcases hLub_mem u hu1 with rfl | h1'; exact hu2.1 rfl
        exact hmap_disj 6 3 (by decide) u h1' (by simpa using hu2)
      · rcases hLub_mem u hu1 with rfl | h1'; exact hu2.1 rfl
        exact hmap_disj 6 2 (by decide) u h1' (by simpa using hu2)
      · exact hmap_disj 3 1 (by decide) u (by simpa using hu1) (by simpa using hu2)
      · exact hmap_disj 3 5 (by decide) u (by simpa using hu1) (by simpa using hu2)
      · rcases hLub_mem u hu2 with rfl | h2'; exact hu1.1 rfl
        exact hmap_disj 3 6 (by decide) u (by simpa using hu1) h2'
      · exact hmap_disj 3 2 (by decide) u (by simpa using hu1) (by simpa using hu2)
      · exact hmap_disj 2 1 (by decide) u (by simpa using hu1) (by simpa using hu2)
      · exact hmap_disj 2 5 (by decide) u (by simpa using hu1) (by simpa using hu2)
      · rcases hLub_mem u hu2 with rfl | h2'; exact hu1.1 rfl
        exact hmap_disj 2 6 (by decide) u (by simpa using hu1) h2'
      · exact hmap_disj 2 3 (by decide) u (by simpa using hu1) (by simpa using hu2))
    rfl


/-! ### Chunk 3: McCuaig Lemma 52 Step 2 (RawH32_DE from WellFittedThreeFan + 2-path Menger + Splicing) -/

/-- Raw H32d/H32e skeleton in H (before color assignment at v₁). -/
structure RawH32_DE (H : BipGraph U W) (v₁ v₀ : U) where
  pm : U ≃ W
  hpm : ∀ u, H.adj u (pm u)
  u_b : U
  hub0 : u_b ≠ v₀
  hub1 : u_b ≠ v₁
  z₁ : W
  z₂ : W
  hz12 : z₁ ≠ z₂
  L02 : List U
  L01 : List U
  h02 : MatchedChain H pm v₀ z₂ L02
  h01 : AltChain H pm v₀ z₁ L01
  hL02_nil : L02 = []
  hL01_nil : L01 = []
  P1 : List U
  P2 : List U
  Lu1 : List U
  Lu2 : List U
  Pmid : List U
  hP2 : AltChain H pm v₁ z₂ P2
  hLu2 : AltChain H pm u_b z₂ Lu2
  hdir :
    (MatchedChain H pm v₁ z₁ P1 ∧ AltChain H pm u_b z₁ Lu1 ∧ AltChain H pm v₁ (pm u_b) Pmid) ∨
    (AltChain H pm v₁ z₁ P1 ∧ MatchedChain H pm u_b z₁ Lu1 ∧ AltChain H pm u_b (pm v₁) Pmid)
  hav : ∀ L ∈ [L02, L01, P1, P2, Lu1, Lu2, Pmid], ∀ u ∈ L, u ≠ v₀ ∧ u ≠ v₁ ∧ u ≠ u_b
  hdisj : ∀ (a b : Fin 7), a ≠ b →
    ∀ u ∈ ([L02, L01, P1, P2, Lu1, Lu2, Pmid].get a), u ∉ ([L02, L01, P1, P2, Lu1, Lu2, Pmid].get b)

set_option maxHeartbeats 800000 in
/-- Helper: given a simple pm'-alternating cycle (Q_list, R_list) through v₁ and y avoiding v₀,
with H.adj v₀ y, and a DirPath P_v1 from v₁ to N_in(v₀) avoiding Q_list ∪ R_list ∪ {v₀},
apply 2-path Menger + splicing to produce a RawH32_DE H v₁ v₀! -/
private theorem exists_rawH32_DE_of_cycle_and_path {H : BipGraph U W} (hbr : H.IsBrace)
    (h4 : 4 ≤ Fintype.card U) (v₁ v₀ : U) (hv10 : v₁ ≠ v₀) (y : W) (hvy : H.adj v₀ y)
    (pm' : U ≃ W) (hpm' : ∀ u, H.adj u (pm' u))
    (hpm'0_ne_y : pm' v₀ ≠ y)
    (Q_list R_list : List U)
    (hQ_ne : 0 < Q_list.length)
    (hQ_ch : MatchedChain H pm' v₁ y Q_list)
    (hR_ch : AltChain H pm' v₁ y R_list)
    (hQ_av : ∀ u ∈ Q_list, u ≠ v₁ ∧ u ≠ v₀)
    (hR_av : ∀ u ∈ R_list, u ≠ v₁ ∧ u ≠ v₀)
    (hQR : ∀ u ∈ Q_list, u ∉ R_list)
    (Pv1 : List U) (hPv1_ne : Pv1 ≠ []) (hPv1_nd : Pv1.Nodup)
    (hPv1_hd : Pv1[0]'(List.length_pos_of_ne_nil hPv1_ne) = v₁)
    (hPv1_last : H.adj (Pv1[Pv1.length - 1]'(by have := List.length_pos_of_ne_nil hPv1_ne; omega)) (pm' v₀))
    (hPv1_st : ∀ i (hi : i + 1 < Pv1.length), H.adj (Pv1[i]'(by omega)) (pm' (Pv1[i + 1]'hi)))
    (hPv1_av : ∀ u ∈ Pv1, u ≠ v₀ ∧ u ∉ Q_list ∧ u ∉ R_list) :
    Nonempty (RawH32_DE H v₁ v₀) := by
  classical
  let V' := {u : U // u ≠ v₀}
  let E : V' → V' → Prop := fun a b ↦ H.adj a.1 (pm' b.1)
  let inC : U → Prop := fun u ↦ u = v₁ ∨ u ∈ Q_list ∨ u ∈ R_list
  let Src : V' → Prop := fun a ↦ inC a.1
  let Tgt : V' → Prop := fun a ↦ H.adj a.1 (pm' v₀)
  -- Helper: from two disjoint paths Pa, Pb in V' with Pa[0] = v₁, Pb[0] = u_b ∈ Q_list ∪ R_list,
  -- and Pa.tail, Pb.tail avoiding inC, build RawH32_DE!
  have hbuild : ∀ (Pa Pb : List U) (hPa_ne : Pa ≠ []) (hPb_ne : Pb ≠ []),
      Pa.Nodup → Pb.Nodup →
      Pa[0]'(List.length_pos_of_ne_nil hPa_ne) = v₁ →
      (Pb[0]'(List.length_pos_of_ne_nil hPb_ne) ∈ Q_list ∨ Pb[0]'(List.length_pos_of_ne_nil hPb_ne) ∈ R_list) →
      H.adj (Pa[Pa.length - 1]'(by have := List.length_pos_of_ne_nil hPa_ne; omega)) (pm' v₀) →
      H.adj (Pb[Pb.length - 1]'(by have := List.length_pos_of_ne_nil hPb_ne; omega)) (pm' v₀) →
      (∀ i (hi : i + 1 < Pa.length), H.adj (Pa[i]'(by omega)) (pm' (Pa[i + 1]'hi))) →
      (∀ i (hi : i + 1 < Pb.length), H.adj (Pb[i]'(by omega)) (pm' (Pb[i + 1]'hi))) →
      (∀ u ∈ Pa, u ≠ v₀) → (∀ u ∈ Pb, u ≠ v₀) →
      (∀ u ∈ Pa.tail, ¬ inC u) → (∀ u ∈ Pb.tail, ¬ inC u) →
      (∀ u ∈ Pa, u ∉ Pb) →
      Nonempty (RawH32_DE H v₁ v₀) := by
    intro Pa Pb hPa_ne hPb_ne hPa_nd hPb_nd hPa_hd hPb_hd hPa_lt hPb_lt hPa_st hPb_st
      hPa_v0 hPb_v0 hPa_tl hPb_tl hPaPb
    let u_b : U := Pb[0]'(List.length_pos_of_ne_nil hPb_ne)
    have hub_ne : u_b ≠ v₁ ∧ u_b ≠ v₀ := by
      rcases hPb_hd with hQ | hR
      · exact hQ_av u_b hQ
      · exact hR_av u_b hR
    have hP2_ch : AltChain H pm' v₁ (pm' v₀) Pa.tail := by
      refine ⟨hPa_nd.tail, ?_, ?_, ?_, ?_⟩
      · intro h0; rw [List.length_tail] at h0
        have h1 : Pa.length = 1 := by have := List.length_pos_of_ne_nil hPa_ne; omega
        rw [← hPa_hd]; convert hPa_lt using 2; omega
      · intro hpos; rw [List.length_tail] at hpos
        rw [List.getElem_tail, ← hPa_hd]; exact hPa_st 0 (by omega)
      · intro k hk; rw [List.length_tail] at hk
        rw [List.getElem_tail, List.getElem_tail]; simpa [Nat.add_assoc] using hPa_st (k + 1) (by omega)
      · intro hpos; rw [List.length_tail] at hpos
        rw [List.getElem_tail]; convert hPa_lt using 2; simp [List.length_tail]; omega
    have hLu2_ch : AltChain H pm' u_b (pm' v₀) Pb.tail := by
      refine ⟨hPb_nd.tail, ?_, ?_, ?_, ?_⟩
      · intro h0; rw [List.length_tail] at h0
        have h1 : Pb.length = 1 := by have := List.length_pos_of_ne_nil hPb_ne; omega
        dsimp only [u_b]; convert hPb_lt using 2; omega
      · intro hpos; rw [List.length_tail] at hpos
        rw [List.getElem_tail]; exact hPb_st 0 (by omega)
      · intro k hk; rw [List.length_tail] at hk
        rw [List.getElem_tail, List.getElem_tail]; simpa [Nat.add_assoc] using hPb_st (k + 1) (by omega)
      · intro hpos; rw [List.length_tail] at hpos
        rw [List.getElem_tail]; convert hPb_lt using 2; simp [List.length_tail]; omega
    have hL02 : MatchedChain H pm' v₀ (pm' v₀) [] :=
      ⟨List.nodup_nil, fun _ ↦ rfl, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
    have hL01 : AltChain H pm' v₀ y [] :=
      ⟨List.nodup_nil, fun _ ↦ hvy, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
    have hPa_tl_av : ∀ u ∈ Pa.tail, u ≠ v₀ ∧ u ≠ v₁ ∧ u ≠ u_b := fun u hu ↦
      ⟨hPa_v0 u (List.mem_of_mem_tail hu), fun h ↦ hPa_tl u hu (Or.inl h),
       fun h ↦ hPaPb u (List.mem_of_mem_tail hu) (h ▸ List.getElem_mem _)⟩
    have hPb_tl_av : ∀ u ∈ Pb.tail, u ≠ v₀ ∧ u ≠ v₁ ∧ u ≠ u_b := fun u hu ↦
      ⟨hPb_v0 u (List.mem_of_mem_tail hu), fun h ↦ hPb_tl u hu (Or.inl h),
       fun h ↦ by
         rcases hcons : Pb with _ | ⟨hd, tl⟩
         · exact hPb_ne hcons
         · rw [hcons] at hPb_nd hu
           have hhd : hd = u_b := by dsimp [u_b]; simp [hcons]
           rw [hhd] at hPb_nd; exact (List.nodup_cons.mp hPb_nd).1 (h ▸ hu)⟩
    have hPaPb_tl : ∀ u ∈ Pa.tail, u ∉ Pb.tail := fun u h1 h2 ↦
      hPaPb u (List.mem_of_mem_tail h1) (List.mem_of_mem_tail h2)
    rcases hPb_hd with hubQ | hubR
    · -- Case 2: u_b ∈ Q_list → DirB!
      let idx := Q_list.idxOf u_b
      have hidx : idx < Q_list.length := List.idxOf_lt_length_of_mem hubQ
      have hget : Q_list[idx]'hidx = u_b := List.getElem_idxOf hidx
      let Puv : List U := (Q_list.take idx).reverse
      let Lu1 : List U := Q_list.drop (idx + 1)
      have hPuv_ch : AltChain H pm' u_b (pm' v₁) Puv := by
        refine ⟨List.nodup_reverse.mpr hQ_ch.nodup.take, ?_, ?_, ?_, ?_⟩
        · intro h0
          have hidx0 : idx = 0 := by simp [Puv, List.length_take_of_le (by omega : idx ≤ Q_list.length)] at h0; exact h0
          have h0q : Q_list[0]'hQ_ne = u_b := by simpa [hidx0] using hget
          rw [← h0q]; exact hQ_ch.head_adj hQ_ne
        · intro hpos
          have hidx_pos : 0 < idx := by simp [Puv, List.length_take_of_le (by omega : idx ≤ Q_list.length)] at hpos; exact hpos
          have h0p : Puv[0]'hpos = Q_list[idx - 1]'(by omega) := by
            simp [Puv, List.getElem_reverse, List.getElem_take, List.length_take_of_le (by omega : idx ≤ Q_list.length)]
          rw [h0p, ← hget]
          have hst := hQ_ch.mid_adj (idx - 1) (by omega)
          simpa [Nat.sub_add_cancel hidx_pos] using hst
        · intro k hk
          have hk' : k + 1 < idx := by simp [Puv, List.length_take_of_le (by omega : idx ≤ Q_list.length)] at hk; exact hk
          have hgk : Puv[k]'(by omega) = Q_list[idx - 1 - k]'(by omega) := by
            simp [Puv, List.getElem_reverse, List.getElem_take, List.length_take_of_le (by omega : idx ≤ Q_list.length)]
          have hgk1 : Puv[k + 1]'hk = Q_list[idx - 2 - k]'(by omega) := by
            simp [Puv, List.getElem_reverse, List.getElem_take, List.length_take_of_le (by omega : idx ≤ Q_list.length)]
            congr 1; omega
          rw [hgk, hgk1]
          have hst := hQ_ch.mid_adj (idx - 2 - k) (by omega)
          have heq : idx - 2 - k + 1 = idx - 1 - k := by omega
          simpa [heq] using hst
        · intro hpos
          have hidx_pos : 0 < idx := by simp [Puv, List.length_take_of_le (by omega : idx ≤ Q_list.length)] at hpos; exact hpos
          have hgl : Puv[Puv.length - 1]'(by omega) = Q_list[0]'hQ_ne := by
            simp [Puv, List.getElem_reverse, List.getElem_take, List.length_take_of_le (by omega : idx ≤ Q_list.length)]
          rw [hgl]; exact hQ_ch.head_adj hQ_ne
      have hLu1_ch : MatchedChain H pm' u_b y Lu1 := by
        refine ⟨hQ_ch.nodup.drop, ?_, ?_, ?_, ?_⟩
        · intro h0; simp [Lu1] at h0
          have hlast_idx : idx = Q_list.length - 1 := by omega
          rw [← hget]; simpa [hlast_idx] using hQ_ch.last_eq hQ_ne
        · intro hpos; simp [Lu1] at hpos
          rw [List.getElem_drop, ← hget]
          simpa [Nat.add_zero] using hQ_ch.mid_adj idx (by omega)
        · intro k hk; simp [Lu1] at hk
          rw [List.getElem_drop, List.getElem_drop]
          simpa [Nat.add_assoc] using hQ_ch.mid_adj (idx + 1 + k) (by omega)
        · intro hpos; simp [Lu1] at hpos
          rw [List.getElem_drop]
          have heq : idx + 1 + (Lu1.length - 1) = Q_list.length - 1 := by simp [Lu1]; omega
          simpa [heq] using hQ_ch.last_eq hQ_ne
      have hPuv_sub : ∀ u ∈ Puv, u ∈ Q_list ∧ u ≠ u_b := fun u hu ↦ by
        have hmem := List.mem_reverse.mp hu
        rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, rfl⟩
        rw [List.length_take_of_le (by omega)] at hk
        rw [List.getElem_take]
        refine ⟨List.getElem_mem (by omega), fun heq ↦ ?_⟩
        rw [← hget] at heq
        have := (List.Nodup.getElem_inj_iff hQ_ch.nodup).mp heq; omega
      have hLu1_sub : ∀ u ∈ Lu1, u ∈ Q_list ∧ u ≠ u_b := fun u hu ↦ by
        rcases List.mem_iff_getElem.mp hu with ⟨k, hk, rfl⟩
        rw [List.length_drop] at hk; rw [List.getElem_drop]
        refine ⟨List.getElem_mem (by omega), fun heq ↦ ?_⟩
        rw [← hget] at heq
        have := (List.Nodup.getElem_inj_iff hQ_ch.nodup).mp heq; omega
      have hPuv_Lu1 : ∀ u ∈ Puv, u ∉ Lu1 := fun u h1 h2 ↦ by
        rcases List.mem_iff_getElem.mp (List.mem_reverse.mp h1) with ⟨k1, hk1, rfl⟩
        rcases List.mem_iff_getElem.mp h2 with ⟨k2, hk2, heq⟩
        rw [List.length_take_of_le (by omega)] at hk1; rw [List.length_drop] at hk2
        rw [List.getElem_take, List.getElem_drop] at heq
        have := (List.Nodup.getElem_inj_iff hQ_ch.nodup).mp heq; omega
      refine ⟨{
        pm := pm', hpm := hpm', u_b := u_b, hub0 := hub_ne.2, hub1 := hub_ne.1
        z₁ := y, z₂ := pm' v₀, hz12 := hpm'0_ne_y.symm
        L02 := [], L01 := [], h02 := hL02, h01 := hL01, hL02_nil := rfl, hL01_nil := rfl
        P1 := R_list, P2 := Pa.tail, Lu1 := Lu1, Lu2 := Pb.tail, Pmid := Puv
        hP2 := hP2_ch, hLu2 := hLu2_ch, hdir := Or.inr ⟨hR_ch, hLu1_ch, hPuv_ch⟩
        hav := fun L hL u hu ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
          rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact nomatch hu
          · exact nomatch hu
          · exact ⟨(hR_av u hu).2, (hR_av u hu).1, fun h ↦ hQR u_b hubQ (h ▸ hu)⟩
          · exact hPa_tl_av u hu
          · exact ⟨(hQ_av u (hLu1_sub u hu).1).2, (hQ_av u (hLu1_sub u hu).1).1, (hLu1_sub u hu).2⟩
          · exact hPb_tl_av u hu
          · exact ⟨(hQ_av u (hPuv_sub u hu).1).2, (hQ_av u (hPuv_sub u hu).1).1, (hPuv_sub u hu).2⟩
        hdisj := fun a b hab u h1 h2 ↦ by
          fin_cases a <;> fin_cases b <;> simp at hab h1 h2
          · exact hPa_tl u h2 (Or.inr (Or.inr h1))
          · exact hQR u (hLu1_sub u h2).1 h1
          · exact hPb_tl u h2 (Or.inr (Or.inr h1))
          · exact hQR u (hPuv_sub u h2).1 h1
          · exact hPa_tl u h1 (Or.inr (Or.inr h2))
          · exact hPa_tl u h1 (Or.inr (Or.inl (hLu1_sub u h2).1))
          · exact hPaPb_tl u h1 h2
          · exact hPa_tl u h1 (Or.inr (Or.inl (hPuv_sub u h2).1))
          · exact hQR u (hLu1_sub u h1).1 h2
          · exact hPa_tl u h2 (Or.inr (Or.inl (hLu1_sub u h1).1))
          · exact hPb_tl u h2 (Or.inr (Or.inl (hLu1_sub u h1).1))
          · exact hPuv_Lu1 u h2 h1
          · exact hPb_tl u h1 (Or.inr (Or.inr h2))
          · exact hPaPb_tl u h2 h1
          · exact hPb_tl u h1 (Or.inr (Or.inl (hLu1_sub u h2).1))
          · exact hPb_tl u h1 (Or.inr (Or.inl (hPuv_sub u h2).1))
          · exact hQR u (hPuv_sub u h1).1 h2
          · exact hPa_tl u h2 (Or.inr (Or.inl (hPuv_sub u h1).1))
          · exact hPuv_Lu1 u h1 h2
          · exact hPb_tl u h2 (Or.inr (Or.inl (hPuv_sub u h1).1)) }⟩
    · -- Case 1: u_b ∈ R_list → DirA!
      let idx := R_list.idxOf u_b
      have hidx : idx < R_list.length := List.idxOf_lt_length_of_mem hubR
      have hget : R_list[idx]'hidx = u_b := List.getElem_idxOf hidx
      let Pvu : List U := R_list.take idx
      let Lu1 : List U := R_list.drop (idx + 1)
      have hPvu_ch : AltChain H pm' v₁ (pm' u_b) Pvu := by
        refine ⟨hR_ch.nodup.take, ?_, ?_, ?_, ?_⟩
        · intro h0
          have hidx0 : idx = 0 := by simp [Pvu, List.length_take_of_le (by omega : idx ≤ R_list.length)] at h0; exact h0
          have h0r : R_list[0]'(by omega) = u_b := by simpa [hidx0] using hget
          rw [← h0r]; exact hR_ch.head_adj (by omega)
        · intro hpos; rw [List.length_take_of_le (by omega)] at hpos
          rw [List.getElem_take]; exact hR_ch.head_adj (by omega)
        · intro k hk; rw [List.length_take_of_le (by omega)] at hk
          rw [List.getElem_take, List.getElem_take]; exact hR_ch.mid_adj k (by omega)
        · intro hpos; rw [List.length_take_of_le (by omega)] at hpos
          rw [List.getElem_take, ← hget]
          have hst := hR_ch.mid_adj (idx - 1) (by omega)
          have heq : Pvu.length - 1 = idx - 1 := by simp [Pvu, List.length_take_of_le (by omega : idx ≤ R_list.length)]
          simpa [heq, Nat.sub_add_cancel hpos] using hst
      have hLu1_ch : AltChain H pm' u_b y Lu1 := by
        refine ⟨hR_ch.nodup.drop, ?_, ?_, ?_, ?_⟩
        · intro h0; simp [Lu1] at h0
          have hlast_idx : idx = R_list.length - 1 := by omega
          rw [← hget]; simpa [hlast_idx] using hR_ch.last_adj (by omega)
        · intro hpos; simp [Lu1] at hpos
          rw [List.getElem_drop, ← hget]
          simpa [Nat.add_zero] using hR_ch.mid_adj idx (by omega)
        · intro k hk; simp [Lu1] at hk
          rw [List.getElem_drop, List.getElem_drop]
          simpa [Nat.add_assoc] using hR_ch.mid_adj (idx + 1 + k) (by omega)
        · intro hpos; simp [Lu1] at hpos
          rw [List.getElem_drop]
          have heq : idx + 1 + (Lu1.length - 1) = R_list.length - 1 := by simp [Lu1]; omega
          simpa [heq] using hR_ch.last_adj (by omega)
      have hPvu_sub : ∀ u ∈ Pvu, u ∈ R_list ∧ u ≠ u_b := fun u hu ↦ by
        rcases List.mem_iff_getElem.mp hu with ⟨k, hk, rfl⟩
        rw [List.length_take_of_le (by omega)] at hk; rw [List.getElem_take]
        refine ⟨List.getElem_mem (by omega), fun heq ↦ ?_⟩
        rw [← hget] at heq; have := (List.Nodup.getElem_inj_iff hR_ch.nodup).mp heq; omega
      have hLu1_sub : ∀ u ∈ Lu1, u ∈ R_list ∧ u ≠ u_b := fun u hu ↦ by
        rcases List.mem_iff_getElem.mp hu with ⟨k, hk, rfl⟩
        rw [List.length_drop] at hk; rw [List.getElem_drop]
        refine ⟨List.getElem_mem (by omega), fun heq ↦ ?_⟩
        rw [← hget] at heq; have := (List.Nodup.getElem_inj_iff hR_ch.nodup).mp heq; omega
      have hPvu_Lu1 : ∀ u ∈ Pvu, u ∉ Lu1 := fun u h1 h2 ↦ by
        rcases List.mem_iff_getElem.mp h1 with ⟨k1, hk1, rfl⟩
        rcases List.mem_iff_getElem.mp h2 with ⟨k2, hk2, heq⟩
        rw [List.length_take_of_le (by omega)] at hk1; rw [List.length_drop] at hk2
        rw [List.getElem_take, List.getElem_drop] at heq
        have := (List.Nodup.getElem_inj_iff hR_ch.nodup).mp heq; omega
      refine ⟨{
        pm := pm', hpm := hpm', u_b := u_b, hub0 := hub_ne.2, hub1 := hub_ne.1
        z₁ := y, z₂ := pm' v₀, hz12 := hpm'0_ne_y.symm
        L02 := [], L01 := [], h02 := hL02, h01 := hL01, hL02_nil := rfl, hL01_nil := rfl
        P1 := Q_list, P2 := Pa.tail, Lu1 := Lu1, Lu2 := Pb.tail, Pmid := Pvu
        hP2 := hP2_ch, hLu2 := hLu2_ch, hdir := Or.inl ⟨hQ_ch, hLu1_ch, hPvu_ch⟩
        hav := fun L hL u hu ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
          rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact nomatch hu
          · exact nomatch hu
          · exact ⟨(hQ_av u hu).2, (hQ_av u hu).1, fun h ↦ hQR u hu (h ▸ hubR)⟩
          · exact hPa_tl_av u hu
          · exact ⟨(hR_av u (hLu1_sub u hu).1).2, (hR_av u (hLu1_sub u hu).1).1, (hLu1_sub u hu).2⟩
          · exact hPb_tl_av u hu
          · exact ⟨(hR_av u (hPvu_sub u hu).1).2, (hR_av u (hPvu_sub u hu).1).1, (hPvu_sub u hu).2⟩
        hdisj := fun a b hab u h1 h2 ↦ by
          fin_cases a <;> fin_cases b <;> simp at hab h1 h2
          · exact hPa_tl u h2 (Or.inr (Or.inl h1))
          · exact hQR u h1 (hLu1_sub u h2).1
          · exact hPb_tl u h2 (Or.inr (Or.inl h1))
          · exact hQR u h1 (hPvu_sub u h2).1
          · exact hPa_tl u h1 (Or.inr (Or.inl h2))
          · exact hPa_tl u h1 (Or.inr (Or.inr (hLu1_sub u h2).1))
          · exact hPaPb_tl u h1 h2
          · exact hPa_tl u h1 (Or.inr (Or.inr (hPvu_sub u h2).1))
          · exact hQR u h2 (hLu1_sub u h1).1
          · exact hPa_tl u h2 (Or.inr (Or.inr (hLu1_sub u h1).1))
          · exact hPb_tl u h2 (Or.inr (Or.inr (hLu1_sub u h1).1))
          · exact hPvu_Lu1 u h2 h1
          · exact hPb_tl u h1 (Or.inr (Or.inl h2))
          · exact hPaPb_tl u h2 h1
          · exact hPb_tl u h1 (Or.inr (Or.inr (hLu1_sub u h2).1))
          · exact hPb_tl u h1 (Or.inr (Or.inr (hPvu_sub u h2).1))
          · exact hQR u h2 (hPvu_sub u h1).1
          · exact hPa_tl u h2 (Or.inr (Or.inr (hPvu_sub u h1).1))
          · exact hPvu_Lu1 u h1 h2
          · exact hPb_tl u h2 (Or.inr (Or.inr (hPvu_sub u h1).1)) }⟩
  -- Now run 2-path Menger on (V', E, Src, Tgt, Tgt)
  have hno_0cut : ∀ S : Finset V', (∀ v, Src v → v ∈ S) → (∀ u ∈ S, ∀ v, E u v → v ∈ S) → (∀ v ∈ S, ¬ Tgt v) → False := by
    intro S hSrc hCl hAv
    let SU : Finset U := S.image Subtype.val
    have hv1_in : v₁ ∈ SU := Finset.mem_image.mpr ⟨⟨v₁, hv10⟩, hSrc _ (Or.inl rfl), rfl⟩
    have hv0_not : v₀ ∉ SU := fun h ↦ by rcases Finset.mem_image.mp h with ⟨x, _, hx⟩; exact x.2 hx
    have hnbr : nbrU H SU ⊆ SU.image pm' := by
      intro w hw
      rcases (Finset.mem_filter.mp hw).2 with ⟨u, huSU, huw⟩
      rcases Finset.mem_image.mp huSU with ⟨u', hu'S, rfl⟩
      by_cases h0 : pm'.symm w = v₀
      · have hw0 : w = pm' v₀ := by rw [← h0, Equiv.apply_symm_apply]
        exact False.elim (hAv u' hu'S (by dsimp [Tgt]; rwa [← hw0]))
      · refine Finset.mem_image.mpr ⟨pm'.symm w, Finset.mem_image.mpr ⟨⟨pm'.symm w, h0⟩, ?_, rfl⟩, Equiv.apply_symm_apply _ _⟩
        exact hCl u' hu'S ⟨pm'.symm w, h0⟩ (by simpa [E] using huw)
    have hcard_le : (nbrU H SU).card ≤ SU.card :=
      (Finset.card_le_card hnbr).trans (Finset.card_image_le)
    by_cases hsmall : SU.card + 2 ≤ Fintype.card U
    · have hbrS := hbr.2 SU ⟨v₁, hv1_in⟩ hsmall
      have hbrS' : SU.card + 2 ≤ (nbrU H SU).card := hbrS
      omega
    · have hSU_eq : SU = Finset.univ.erase v₀ := by
        apply Finset.eq_of_subset_of_card_le (fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ hv0_not (by rwa [← h]), Finset.mem_univ _⟩)
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        have hleU : SU.card ≤ Fintype.card U - 1 := by
          have := Finset.card_le_card (show SU ⊆ Finset.univ.erase v₀ from
            fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ hv0_not (by rwa [← h]), Finset.mem_univ _⟩)
          rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at this
        omega
      have hdeg_pm0 : ({pm' v₀} : Finset W).card + 2 ≤ (nbrU H.dual {pm' v₀}).card :=
        (isBrace_dual hbr).2 {pm' v₀} ⟨pm' v₀, Finset.mem_singleton_self _⟩ (by rw [← hbr.1]; simp; omega)
      have hsub1 : nbrU H.dual {pm' v₀} ⊆ {v₀} := by
        intro u hu
        rcases (Finset.mem_filter.mp hu).2 with ⟨w, hw, huw⟩
        rw [Finset.mem_singleton] at hw; subst hw
        by_contra hne
        have huSU : u ∈ SU := by rw [hSU_eq]; exact Finset.mem_erase.mpr ⟨fun h ↦ hne (Finset.mem_singleton.mpr h), Finset.mem_univ _⟩
        rcases Finset.mem_image.mp huSU with ⟨u', hu'S, rfl⟩
        exact hAv u' hu'S huw
      have := Finset.card_le_card hsub1; simp at hdeg_pm0 this; omega
  have hno_1cut : ∀ (z : V') (S : Finset V'), z ∉ S → (∀ v, Src v → v ≠ z → v ∈ S) →
      (∀ u ∈ S, ∀ v, E u v → v ∈ S ∨ v = z) → (∀ v ∈ S, ¬ Tgt v) → False := by
    intro z S hzS hSrc hCl hAv
    let SU : Finset U := S.image Subtype.val
    have hSne : SU.Nonempty := by
      let q0 : U := Q_list[0]'hQ_ne
      have hq0_av := hQ_av q0 (List.getElem_mem hQ_ne)
      by_cases hzv1 : z.1 = v₁
      · exact ⟨q0, Finset.mem_image.mpr ⟨⟨q0, hq0_av.2⟩,
          hSrc _ (Or.inr (Or.inl (List.getElem_mem hQ_ne))) (fun h ↦ hq0_av.1 (congrArg Subtype.val h |>.trans hzv1)), rfl⟩⟩
      · exact ⟨v₁, Finset.mem_image.mpr ⟨⟨v₁, hv10⟩, hSrc _ (Or.inl rfl) (fun h ↦ hzv1 (congrArg Subtype.val h).symm), rfl⟩⟩
    have hsub_compl : SU ⊆ (Finset.univ.erase v₀).erase z.1 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨x', hx'S, rfl⟩
      exact Finset.mem_erase.mpr ⟨fun h ↦ hzS (Subtype.ext h ▸ hx'S), Finset.mem_erase.mpr ⟨x'.2, Finset.mem_univ _⟩⟩
    have hSU_small : SU.card + 2 ≤ Fintype.card U := by
      have hc := Finset.card_le_card hsub_compl
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨z.2, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hc; omega
    have hnbr : nbrU H SU ⊆ (insert z.1 SU).image pm' := by
      intro w hw
      rcases (Finset.mem_filter.mp hw).2 with ⟨u, huSU, huw⟩
      rcases Finset.mem_image.mp huSU with ⟨u', hu'S, rfl⟩
      by_cases h0 : pm'.symm w = v₀
      · have hw0 : w = pm' v₀ := by rw [← h0, Equiv.apply_symm_apply]
        exact False.elim (hAv u' hu'S (by dsimp [Tgt]; rwa [← hw0]))
      · refine Finset.mem_image.mpr ⟨pm'.symm w, ?_, Equiv.apply_symm_apply _ _⟩
        rcases hCl u' hu'S ⟨pm'.symm w, h0⟩ (by simpa [E] using huw) with hS' | hz'
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨pm'.symm w, h0⟩, hS', rfl⟩)
        · exact Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val hz'))
    have hcard_le : (nbrU H SU).card ≤ SU.card + 1 :=
      (Finset.card_le_card hnbr).trans ((Finset.card_image_le).trans (Finset.card_insert_le _ _))
    have hbrS := hbr.2 SU hSne hSU_small
    have hbrS' : SU.card + 2 ≤ (nbrU H SU).card := hbrS
    omega
  rcases exists_two_disjoint_dpaths_or_cut E Src Tgt Tgt with
    ⟨Pa', Pb', hPa'_ne, hPa'_nd, hPa'_hd, hPa'_lt, hPa'_st, hPb'_ne, hPb'_nd, hPb'_hd, hPb'_lt, hPb'_st, hPaPb'⟩ |
    ⟨S, hS1, hS2, hS3⟩ | ⟨S, hS1, hS2, hS3⟩ | ⟨z, S, hzS, hS1, hS2, hS3⟩
  · -- Truncate Pa' and Pb' at their LAST vertex in inC!
    have htrunc : ∀ (P' : List V') (hP'_ne : P' ≠ []), P'.Nodup → Src (P'.head hP'_ne) → Tgt (P'.getLast hP'_ne) →
        (∀ i (hi : i + 1 < P'.length), E P'[i] P'[i + 1]) →
        ∃ (P : List U) (hP_ne : P ≠ []), P.Nodup ∧ (∀ u ∈ P, u ∈ P'.map Subtype.val) ∧
          inC (P[0]'(List.length_pos_of_ne_nil hP_ne)) ∧
          H.adj (P[P.length - 1]'(by have := List.length_pos_of_ne_nil hP_ne; omega)) (pm' v₀) ∧
          (∀ i (hi : i + 1 < P.length), H.adj (P[i]'(by omega)) (pm' (P[i + 1]'hi))) ∧
          (∀ u ∈ P, u ≠ v₀) ∧ (∀ u ∈ P.tail, ¬ inC u) := by
      intro P' hP'_ne hP'_nd hP'_hd hP'_lt hP'_st
      let idxs : Finset (Fin P'.length) := Finset.univ.filter (fun i ↦ inC (P'[i.val]'i.isLt).1)
      have h0_in : (⟨0, List.length_pos_of_ne_nil hP'_ne⟩ : Fin P'.length) ∈ idxs := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← List.head_eq_getElem_zero hP'_ne]; exact hP'_hd
      let imax : Fin P'.length := idxs.max' ⟨_, h0_in⟩
      have himax_in : inC (P'[imax.val]'imax.isLt).1 := (Finset.mem_filter.mp (Finset.max'_mem idxs _)).2
      have himax_max : ∀ j : Fin P'.length, imax.val < j.val → ¬ inC (P'[j.val]'j.isLt).1 := fun j hlt hin ↦ by
        have hle := Finset.le_max' idxs j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin⟩)
        exact absurd hlt (not_lt.mpr hle)
      let P : List U := (P'.drop imax.val).map Subtype.val
      have hP_len : P.length = P'.length - imax.val := by simp [P]
      have himax_lt : imax.val < P'.length := imax.isLt
      have hP_ne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
      refine ⟨P, hP_ne, List.Nodup.map Subtype.val_injective (hP'_nd.drop),
        fun u hu ↦ by
          rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
          exact List.mem_map.mpr ⟨x, List.mem_of_mem_drop hx, rfl⟩,
        by simp only [P, List.getElem_map, List.getElem_drop, Nat.add_zero]; exact himax_in,
        ?_, ?_,
        fun u hu ↦ by rcases List.mem_map.mp hu with ⟨x, _, rfl⟩; exact x.2,
        fun u hu ↦ by
          rcases List.mem_iff_getElem.mp hu with ⟨k, hk, rfl⟩
          rw [List.length_tail, hP_len] at hk
          rw [List.getElem_tail]; simp only [P, List.getElem_map, List.getElem_drop]
          exact himax_max ⟨imax.val + (k + 1), by have := imax.isLt; omega⟩ (by dsimp; omega)⟩
      · simp only [P, List.getElem_map, List.getElem_drop]
        have hidx : imax.val + (P.length - 1) = P'.length - 1 := by have := imax.isLt; omega
        have hlt' : Tgt (P'[P'.length - 1]'(by have := List.length_pos_of_ne_nil hP'_ne; omega)) := by
          rw [← List.getLast_eq_getElem hP'_ne]; exact hP'_lt
        dsimp only [Tgt] at hlt'
        have hge : (P'[imax.val + (P.length - 1)]'(by have := imax.isLt; omega)).1 = (P'[P'.length - 1]'(by have := List.length_pos_of_ne_nil hP'_ne; omega)).1 := by
          congr 1; simp [hidx]
        rw [hge]; exact hlt'
      · intro i hi; rw [hP_len] at hi
        simp only [P, List.getElem_map, List.getElem_drop]
        simpa [Nat.add_assoc] using hP'_st (imax.val + i) (by omega)
    obtain ⟨Pa, hPa_ne, hPa_nd, hPa_sub, hPa_hd, hPa_lt, hPa_st, hPa_v0, hPa_tl⟩ :=
      htrunc Pa' hPa'_ne hPa'_nd (hPa'_hd hPa'_ne) (hPa'_lt hPa'_ne) hPa'_st
    obtain ⟨Pb, hPb_ne, hPb_nd, hPb_sub, hPb_hd, hPb_lt, hPb_st, hPb_v0, hPb_tl⟩ :=
      htrunc Pb' hPb'_ne hPb'_nd (hPb'_hd hPb'_ne) (hPb'_lt hPb'_ne) hPb'_st
    have hPaPb : ∀ u ∈ Pa, u ∉ Pb := fun u h1 h2 ↦ by
      rcases List.mem_map.mp (hPa_sub u h1) with ⟨x, hx, rfl⟩
      rcases List.mem_map.mp (hPb_sub x.1 h2) with ⟨y, hy, heq⟩
      exact hPaPb' x hx (Subtype.ext heq ▸ hy)
    -- Now splice with Pv1 if neither Pa nor Pb starts at v₁!
    by_cases ha1 : Pa[0]'(List.length_pos_of_ne_nil hPa_ne) = v₁
    · have hb_not1 : Pb[0]'(List.length_pos_of_ne_nil hPb_ne) ≠ v₁ := fun h ↦
        hPaPb v₁ (ha1 ▸ List.getElem_mem _) (h ▸ List.getElem_mem _)
      exact hbuild Pa Pb hPa_ne hPb_ne hPa_nd hPb_nd ha1 (hPb_hd.resolve_left hb_not1)
        hPa_lt hPb_lt hPa_st hPb_st hPa_v0 hPb_v0 hPa_tl hPb_tl hPaPb
    · by_cases hb1 : Pb[0]'(List.length_pos_of_ne_nil hPb_ne) = v₁
      · exact hbuild Pb Pa hPb_ne hPa_ne hPb_nd hPa_nd hb1 (hPa_hd.resolve_left ha1)
          hPb_lt hPa_lt hPb_st hPa_st hPb_v0 hPa_v0 hPb_tl hPa_tl (fun u h1 h2 ↦ hPaPb u h2 h1)
      · -- Neither Pa nor Pb starts at v₁! Walk Pv1 until first hit on Pa ∪ Pb!
        by_cases hhit : ∃ i : Fin Pv1.length, Pv1[i.val]'i.isLt ∈ Pa ∨ Pv1[i.val]'i.isLt ∈ Pb
        · let hits : Finset (Fin Pv1.length) := Finset.univ.filter (fun i ↦ Pv1[i.val]'i.isLt ∈ Pa ∨ Pv1[i.val]'i.isLt ∈ Pb)
          have hhits_ne : hits.Nonempty := by
            rcases hhit with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
          let imin : Fin Pv1.length := hits.min' hhits_ne
          have himin_in : Pv1[imin.val]'imin.isLt ∈ Pa ∨ Pv1[imin.val]'imin.isLt ∈ Pb :=
            (Finset.mem_filter.mp (Finset.min'_mem hits hhits_ne)).2
          have himin_min : ∀ j : Fin Pv1.length, j.val < imin.val →
              Pv1[j.val]'j.isLt ∉ Pa ∧ Pv1[j.val]'j.isLt ∉ Pb := fun j hlt ↦ by
            by_contra h; push Not at h
            have hmem : j ∈ hits := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by tauto⟩
            have hle := Finset.min'_le hits j hmem
            exact absurd hlt (not_lt.mpr hle)
          -- Helper: splice Pv1[0..imin) ++ Ph[idx..] while keeping Po!
          have hsplice : ∀ (Ph Po : List U) (hPh_ne : Ph ≠ []) (hPo_ne : Po ≠ []),
              Ph.Nodup → Po.Nodup →
              inC (Ph[0]'(List.length_pos_of_ne_nil hPh_ne)) →
              (Po[0]'(List.length_pos_of_ne_nil hPo_ne) ∈ Q_list ∨ Po[0]'(List.length_pos_of_ne_nil hPo_ne) ∈ R_list) →
              H.adj (Ph[Ph.length - 1]'(by have := List.length_pos_of_ne_nil hPh_ne; omega)) (pm' v₀) →
              H.adj (Po[Po.length - 1]'(by have := List.length_pos_of_ne_nil hPo_ne; omega)) (pm' v₀) →
              (∀ i (hi : i + 1 < Ph.length), H.adj (Ph[i]'(by omega)) (pm' (Ph[i + 1]'hi))) →
              (∀ i (hi : i + 1 < Po.length), H.adj (Po[i]'(by omega)) (pm' (Po[i + 1]'hi))) →
              (∀ u ∈ Ph, u ≠ v₀) → (∀ u ∈ Po, u ≠ v₀) →
              (∀ u ∈ Ph.tail, ¬ inC u) → (∀ u ∈ Po.tail, ¬ inC u) →
              (∀ u ∈ Ph, u ∉ Po) →
              Pv1[imin.val]'imin.isLt ∈ Ph →
              (∀ j : Fin Pv1.length, j.val < imin.val → Pv1[j.val]'j.isLt ∉ Ph ∧ Pv1[j.val]'j.isLt ∉ Po) →
              (Ph[0]'(List.length_pos_of_ne_nil hPh_ne) ≠ v₁) →
              Nonempty (RawH32_DE H v₁ v₀) := by
            intro Ph Po hPh_ne hPo_ne hPh_nd hPo_nd hPh_hd hPo_hd hPh_lt hPo_lt hPh_st hPo_st
              hPh_v0 hPo_v0 hPh_tl hPo_tl hPhPo hq_in hmin_ho hPh_not1
            let q : U := Pv1[imin.val]'imin.isLt
            let idx := Ph.idxOf q
            have hidx : idx < Ph.length := List.idxOf_lt_length_of_mem hq_in
            have hget : Ph[idx]'hidx = q := List.getElem_idxOf hidx
            have himin_pos : 0 < imin.val := by
              by_contra h0; have h0' : imin.val = 0 := by omega
              have hq1 : q = v₁ := by dsimp [q]; simpa [h0'] using hPv1_hd
              have hidx0 : idx = 0 := by
                by_contra hne0
                have hmem_tl : q ∈ Ph.tail := by
                  have : q = Ph.tail[idx - 1]'(by rw [List.length_tail]; omega) := by
                    rw [List.getElem_tail, ← hget]; congr 1; omega
                  rw [this]; exact List.getElem_mem _
                exact hPh_tl q hmem_tl (Or.inl hq1)
              exact hPh_not1 (by rw [← hq1, ← hget]; congr 1; exact hidx0.symm)
            have hidx_pos : 0 < idx := by
              by_contra h0; have h0' : idx = 0 := by omega
              have hq_notC : ¬ inC q := by
                have hav := hPv1_av q (List.getElem_mem imin.isLt)
                rintro (h1 | h2 | h3)
                · have := (List.Nodup.getElem_inj_iff hPv1_nd).mp (h1.trans hPv1_hd.symm); omega
                · exact hav.2.1 h2
                · exact hav.2.2 h3
              have hq0 : q = Ph[0]'(List.length_pos_of_ne_nil hPh_ne) := by rw [← hget]; congr 1
              exact hq_notC (hq0 ▸ hPh_hd)
            let Pnew : List U := Pv1.take imin.val ++ Ph.drop idx
            have htake_len : (Pv1.take imin.val).length = imin.val := List.length_take_of_le (by omega)
            have hdrop_len : (Ph.drop idx).length = Ph.length - idx := List.length_drop
            have hPnew_len : Pnew.length = imin.val + (Ph.length - idx) := by simp [Pnew, htake_len, hdrop_len]
            have hPnew_ne : Pnew ≠ [] := List.ne_nil_of_length_pos (by omega)
            have hPnew_nd : Pnew.Nodup := by
              rw [List.nodup_append]
              refine ⟨hPv1_nd.take, hPh_nd.drop, fun a ha b hb heq ↦ ?_⟩
              subst heq
              rcases List.mem_iff_getElem.mp ha with ⟨j, hj, rfl⟩
              rw [htake_len] at hj
              have hmem_Ph : (Pv1.take imin.val)[j]'(by rw [htake_len]; exact hj) ∈ Ph := List.mem_of_mem_drop hb
              rw [List.getElem_take] at hmem_Ph
              exact (hmin_ho ⟨j, by have := imin.isLt; omega⟩ hj).1 hmem_Ph
            have hPnew_hd : Pnew[0]'(List.length_pos_of_ne_nil hPnew_ne) = v₁ := by
              dsimp only [Pnew]; rw [List.getElem_append_left (by rw [htake_len]; exact himin_pos), List.getElem_take]
              exact hPv1_hd
            have hPnew_lt : H.adj (Pnew[Pnew.length - 1]'(by omega)) (pm' v₀) := by
              dsimp only [Pnew]
              rw [List.getElem_append_right (by rw [htake_len, hPnew_len]; omega), List.getElem_drop]
              have hidx_eq : idx + (Pnew.length - 1 - (Pv1.take imin.val).length) = Ph.length - 1 := by omega
              convert hPh_lt using 2
            have hPnew_st : ∀ i (hi : i + 1 < Pnew.length), H.adj (Pnew[i]'(by omega)) (pm' (Pnew[i + 1]'hi)) := by
              intro i hi; rw [hPnew_len] at hi
              by_cases h1 : i + 1 < imin.val
              · dsimp only [Pnew]
                rw [List.getElem_append_left (by rw [htake_len]; omega), List.getElem_append_left (by rw [htake_len]; omega),
                    List.getElem_take, List.getElem_take]
                exact hPv1_st i (by omega)
              · by_cases h2 : i + 1 = imin.val
                · dsimp only [Pnew]
                  rw [List.getElem_append_left (by rw [htake_len]; omega), List.getElem_append_right (by rw [htake_len]; omega),
                      List.getElem_take, List.getElem_drop]
                  have hsub0 : i + 1 - (Pv1.take imin.val).length = 0 := by omega
                  simp only [hsub0, Nat.add_zero, hget]
                  have hst := hPv1_st i (by omega)
                  simpa [q, h2] using hst
                · dsimp only [Pnew]
                  rw [List.getElem_append_right (by rw [htake_len]; omega), List.getElem_append_right (by rw [htake_len]; omega),
                      List.getElem_drop, List.getElem_drop]
                  have hst := hPh_st (idx + (i - imin.val)) (by omega)
                  have h1' : Ph[idx + (i - (Pv1.take imin.val).length)]'(by rw [htake_len]; omega) =
                      Ph[idx + (i - imin.val)]'(by omega) := by congr 1; rw [htake_len]
                  have h2' : Ph[idx + (i + 1 - (Pv1.take imin.val).length)]'(by rw [htake_len]; omega) =
                      Ph[idx + (i - imin.val) + 1]'(by omega) := by congr 1; omega
                  rw [h1', h2']; exact hst
            have hPnew_v0 : ∀ u ∈ Pnew, u ≠ v₀ := fun u hu ↦ by
              rcases List.mem_append.mp hu with h1 | h2
              · exact (hPv1_av u (List.mem_of_mem_take h1)).1
              · exact hPh_v0 u (List.mem_of_mem_drop h2)
            have hPnew_tl : ∀ u ∈ Pnew.tail, ¬ inC u := fun u hu ↦ by
              rcases List.mem_iff_getElem.mp hu with ⟨k, hk, rfl⟩
              rw [List.length_tail, hPnew_len] at hk; rw [List.getElem_tail]
              have himin_lt : imin.val < Pv1.length := imin.isLt
              by_cases h1 : k + 1 < imin.val
              · dsimp only [Pnew]; rw [List.getElem_append_left (by rw [htake_len]; omega), List.getElem_take]
                have hav := hPv1_av (Pv1[k + 1]'(by omega)) (List.getElem_mem (by omega))
                rintro (h' | h' | h')
                · have := (List.Nodup.getElem_inj_iff hPv1_nd).mp (h'.trans hPv1_hd.symm); omega
                · exact hav.2.1 h'
                · exact hav.2.2 h'
              · dsimp only [Pnew]; rw [List.getElem_append_right (by rw [htake_len]; omega), List.getElem_drop]
                have hmem_tl : Ph[idx + (k + 1 - (Pv1.take imin.val).length)]'(by omega) ∈ Ph.tail := by
                  have hge : 1 ≤ idx + (k + 1 - (Pv1.take imin.val).length) := by omega
                  have : Ph[idx + (k + 1 - (Pv1.take imin.val).length)]'(by omega) =
                      Ph.tail[idx + (k + 1 - (Pv1.take imin.val).length) - 1]'(by rw [List.length_tail]; omega) := by
                    rw [List.getElem_tail]; congr 1; omega
                  rw [this]; exact List.getElem_mem _
                exact hPh_tl _ hmem_tl
            have hPnew_Po : ∀ u ∈ Pnew, u ∉ Po := fun u hu hPo_u ↦ by
              rcases List.mem_append.mp hu with h1 | h2
              · rcases List.mem_iff_getElem.mp h1 with ⟨j, hj, rfl⟩
                rw [htake_len] at hj; rw [List.getElem_take] at hPo_u
                exact (hmin_ho ⟨j, by omega⟩ hj).2 hPo_u
              · exact hPhPo u (List.mem_of_mem_drop h2) hPo_u
            exact hbuild Pnew Po hPnew_ne hPo_ne hPnew_nd hPo_nd hPnew_hd hPo_hd
              hPnew_lt hPo_lt hPnew_st hPo_st hPnew_v0 hPo_v0 hPnew_tl hPo_tl hPnew_Po
          rcases himin_in with hPa_in | hPb_in
          · exact hsplice Pa Pb hPa_ne hPb_ne hPa_nd hPb_nd hPa_hd (hPb_hd.resolve_left hb1)
              hPa_lt hPb_lt hPa_st hPb_st hPa_v0 hPb_v0 hPa_tl hPb_tl hPaPb hPa_in himin_min ha1
          · exact hsplice Pb Pa hPb_ne hPa_ne hPb_nd hPa_nd hPb_hd (hPa_hd.resolve_left ha1)
              hPb_lt hPa_lt hPb_st hPa_st hPb_v0 hPa_v0 hPb_tl hPa_tl (fun u h1 h2 ↦ hPaPb u h2 h1)
              hPb_in (fun j hj ↦ ⟨(himin_min j hj).2, (himin_min j hj).1⟩) hb1
        · -- Pv1 doesn't hit Pa or Pb at all! Use (Pv1, Pa)!
          exact hbuild Pv1 Pa hPv1_ne hPa_ne hPv1_nd hPa_nd hPv1_hd (hPa_hd.resolve_left ha1)
            hPv1_last hPa_lt hPv1_st hPa_st
            (fun u hu ↦ (hPv1_av u hu).1) hPa_v0
            (fun u hu ↦ by
              rcases List.mem_iff_getElem.mp hu with ⟨k, hk, rfl⟩
              rw [List.length_tail] at hk; rw [List.getElem_tail]
              have hav := hPv1_av (Pv1[k + 1]'(by omega)) (List.getElem_mem (by omega))
              rintro (h1 | h2 | h3)
              · have heq : k + 1 = 0 := (List.Nodup.getElem_inj_iff hPv1_nd).mp (h1.trans hPv1_hd.symm)
                omega
              · exact hav.2.1 h2
              · exact hav.2.2 h3)
            hPa_tl
            (fun u hu hPa_u ↦ by
              rcases List.mem_iff_getElem.mp hu with ⟨i, hi, rfl⟩
              exact hhit ⟨⟨i, hi⟩, Or.inl hPa_u⟩)
  · exact False.elim (hno_0cut S hS1 hS2 hS3)
  · exact False.elim (hno_0cut S hS1 hS2 hS3)
  · exact False.elim (hno_1cut z S hzS hS1 hS2 (fun v hv ↦ (hS3 v hv).1))


/-- Helper: extend any edge (v₀, z) of a brace H (4 ≤ |U|) to a perfect matching pm with pm v₀ = z. -/
private lemma exists_pm_with_edge {H : BipGraph U W} (hbr : H.IsBrace) (h4 : 4 ≤ Fintype.card U)
    (v₀ : U) (z : W) (hvz : H.adj v₀ z) :
    ∃ pm : U ≃ W, (∀ u, H.adj u (pm u)) ∧ pm v₀ = z := by
  classical
  let U' := {u : U // u ≠ v₀}
  let W' := {w : W // w ≠ z}
  let t : U' → Finset W' := fun u ↦ Finset.univ.filter (fun w : W' ↦ H.adj u.1 w.1)
  have hhall : ∀ S : Finset U', S.card ≤ (S.biUnion t).card := by
    intro S
    by_cases hSne : S.Nonempty
    · let SU : Finset U := S.image Subtype.val
      have hSU_card : SU.card = S.card := Finset.card_image_of_injective S Subtype.val_injective
      have hSU_ne : SU.Nonempty := hSne.image Subtype.val
      have hcard_U' : Fintype.card U' = Fintype.card U - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      by_cases hfull : SU.card + 2 ≤ Fintype.card U
      · have hbrS : SU.card + 2 ≤ (nbrU H SU).card := hbr.2 SU hSU_ne hfull
        have hsub : nbrU H SU ⊆ insert z ((S.biUnion t).image Subtype.val) := by
          intro w hw
          by_cases hwz : w = z
          · subst hwz; exact Finset.mem_insert_self _ _
          · apply Finset.mem_insert_of_mem
            rcases (Finset.mem_filter.mp hw).2 with ⟨u, huSU, huw⟩
            rcases Finset.mem_image.mp huSU with ⟨u', hu'S, rfl⟩
            exact Finset.mem_image.mpr ⟨⟨w, hwz⟩, Finset.mem_biUnion.mpr ⟨u', hu'S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩⟩, rfl⟩
        have hle : (nbrU H SU).card ≤ (S.biUnion t).card + 1 := by
          have h1 : (nbrU H SU).card ≤ (insert z ((S.biUnion t).image Subtype.val)).card := Finset.card_le_card hsub
          have h2 : (insert z ((S.biUnion t).image Subtype.val)).card ≤ ((S.biUnion t).image Subtype.val).card + 1 := Finset.card_insert_le _ _
          have h3 : ((S.biUnion t).image Subtype.val).card = (S.biUnion t).card := Finset.card_image_of_injective _ Subtype.val_injective
          omega
        omega
      · have hSU_eq : SU = Finset.univ.erase v₀ := by
          apply Finset.eq_of_subset_of_card_le (fun x hx ↦ by
            rcases Finset.mem_image.mp hx with ⟨x', _, rfl⟩
            exact Finset.mem_erase.mpr ⟨x'.2, Finset.mem_univ _⟩)
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
        have hbi_eq : S.biUnion t = Finset.univ := by
          ext ⟨w, hw⟩; simp only [Finset.mem_univ, iff_true, Finset.mem_biUnion, Finset.mem_filter, t, true_and]
          have hdeg : ({w} : Finset W).card + 2 ≤ (nbrU H.dual {w}).card :=
            (isBrace_dual hbr).2 {w} ⟨w, Finset.mem_singleton_self _⟩ (by rw [← hbr.1]; simp; omega)
          have hex : ∃ u ∈ nbrU H.dual {w}, u ≠ v₀ := by
            by_contra h; push Not at h
            have hsub : nbrU H.dual {w} ⊆ {v₀} := fun u hu ↦ Finset.mem_singleton.mpr (h u hu)
            have := Finset.card_le_card hsub; simp at hdeg this; omega
          rcases hex with ⟨u, hu, hune⟩
          rcases (Finset.mem_filter.mp hu).2 with ⟨w', hw', huw⟩
          rw [Finset.mem_singleton] at hw'; subst hw'
          have huSU : u ∈ SU := by rw [hSU_eq]; exact Finset.mem_erase.mpr ⟨hune, Finset.mem_univ _⟩
          rcases Finset.mem_image.mp huSU with ⟨u', hu'S, rfl⟩
          exact ⟨u', hu'S, huw⟩
        rw [hbi_eq, Finset.card_univ]
        have hcard_W' : Fintype.card W' = Fintype.card W - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        have hleS : S.card ≤ Fintype.card U' := Finset.card_le_univ S
        have hUW := hbr.1; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]; simp
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  have hcard_eq : Fintype.card U' = Fintype.card W' := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_subtype_compl, Fintype.card_subtype_eq, hbr.1]
  let e' : U' ≃ W' := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩)
  let pm : U ≃ W :=
    { toFun := fun u ↦ if h : u = v₀ then z else (e' ⟨u, h⟩).1
      invFun := fun w ↦ if h : w = z then v₀ else (e'.symm ⟨w, h⟩).1
      left_inv := fun u ↦ by
        by_cases h : u = v₀
        · simp [h]
        · have hw : (e' ⟨u, h⟩).1 ≠ z := (e' ⟨u, h⟩).2
          simp [h, hw]
      right_inv := fun w ↦ by
        by_cases h : w = z
        · simp [h]
        · have hu : (e'.symm ⟨w, h⟩).1 ≠ v₀ := (e'.symm ⟨w, h⟩).2
          simp [h, hu] }
  refine ⟨pm, fun u ↦ ?_, by simp [pm]⟩
  by_cases h : u = v₀
  · rw [h]; simp [pm, hvz]
  · simp only [pm, Equiv.coe_fn_mk, h, ↓reduceDIte]
    exact (Finset.mem_filter.mp (hf_mem ⟨u, h⟩)).2

set_option maxHeartbeats 800000 in
/-- **McCuaig Lemma 52 Step 2:** Every brace H (4 ≤ |U|) with v₁ ≠ v₀ has a RawH32_DE H v₁ v₀! -/
theorem exists_RawH32_DE {H : BipGraph U W} (hbr : H.IsBrace)
    (h4 : 4 ≤ Fintype.card U) (v₁ v₀ : U) (hv10 : v₁ ≠ v₀) :
    Nonempty (RawH32_DE H v₁ v₀) := by
  classical
  -- Helper: from K : WellFittedThreeFan H v₁ y with K.pm v₀ = y and 0 < K.Q_int.length, build RawH32_DE!
  have hfromK : ∀ (y : W) (hvy : H.adj v₀ y) (K : WellFittedThreeFan H v₁ y),
      K.pm v₀ = y → 0 < K.Q_int.length → Nonempty (RawH32_DE H v₁ v₀) := by
    intro y hvy K hKv0 hQpos
    have hKsymm : K.pm.symm y = v₀ := K.pm.injective (by rw [Equiv.apply_symm_apply, hKv0])
    have hKxy : K.pm v₁ ≠ y := fun h ↦ hv10 (K.pm.injective (h.trans hKv0.symm))
    let K' := K.swapPQ
    let pm' := K'.pm
    have hpm'_symm_y : pm'.symm y = K.Q_int[K.Q_int.length - 1]'(by omega) := K.swapPQ_symm_y hQpos
    have hpm'0_ne_y : pm' v₀ ≠ y := by
      intro h
      have h1 : v₀ = pm'.symm y := pm'.injective (by rw [h, Equiv.apply_symm_apply])
      rw [hpm'_symm_y] at h1
      exact (K.hQ_av _ (List.getElem_mem (by omega))).2 (h1.symm.trans hKsymm.symm)
    -- Unfold pm' explicitly as cycPermList C ∘ K.pm
    let C : List U := (v₀ :: K.P_int) ++ (v₁ :: K.Q_int)
    have hC_nd : C.Nodup := by
      rw [List.nodup_append]
      refine ⟨List.nodup_cons.mpr ⟨fun h ↦ (K.hP_av _ h).2 hKsymm.symm, K.hP_nd⟩,
        List.nodup_cons.mpr ⟨fun h ↦ (K.hQ_av _ h).1 rfl, K.hQ_nd⟩, ?_⟩
      intro a ha b hb heq; subst heq
      rcases List.mem_cons.mp ha with rfl | haP <;> rcases List.mem_cons.mp hb with h | hbQ
      · exact hv10 h.symm
      · exact (K.hQ_av _ hbQ).2 hKsymm.symm
      · exact (K.hP_av _ haP).1 h
      · exact K.hPQ _ haP hbQ
    have hC_ne : C ≠ [] := by simp [C]
    have hC_len : C.length = K.P_int.length + K.Q_int.length + 2 := by simp [C]; omega
    -- Relate pm' to K.swapPQ.pm
    have hpm'_eq : ∀ u : U, pm' u = K.pm (if u ∈ C then C[(C.idxOf u + 1) % C.length]'(Nat.mod_lt _ (by omega)) else u) := by
      intro u
      dsimp only [pm', K', WellFittedThreeFan.swapPQ]
      rw [dif_neg hKxy, dif_neg (by omega : K.Q_int.length ≠ 0)]
      have hC_eq : (K.pm.symm y :: K.P_int) ++ (v₁ :: K.Q_int) = C := by simp [C, hKsymm]
      change K.pm (if u ∈ (K.pm.symm y :: K.P_int) ++ (v₁ :: K.Q_int) then _ else u) = _
      simp only [hC_eq]
    have hC_get0 : C[0]'(by omega) = v₀ := by simp [C]
    have hC_getP : ∀ i (hi : i < K.P_int.length), C[i + 1]'(by omega) = K.P_int[i]'hi := fun i hi ↦ by
      dsimp only [C]; rw [List.getElem_append_left (by simp; omega)]; rfl
    have hC_getv1 : C[K.P_int.length + 1]'(by omega) = v₁ := by
      dsimp only [C]; rw [List.getElem_append_right (by simp)]; simp
    have hC_getQ : ∀ j (hj : j < K.Q_int.length), C[K.P_int.length + 2 + j]'(by omega) = K.Q_int[j]'hj := fun j hj ↦ by
      dsimp only [C]; rw [List.getElem_append_right (by simp; omega)]
      have hsub : K.P_int.length + 2 + j - (K.P_int.length + 1) = j + 1 := by omega
      simp [hsub]
    have hpm'_at : ∀ r (hr : r < C.length), pm' (C[r]'hr) = K.pm (C[(r + 1) % C.length]'(Nat.mod_lt _ (by omega))) := by
      intro r hr; rw [hpm'_eq, if_pos (List.getElem_mem hr)]
      congr 1; simp only [List.Nodup.idxOf_getElem hC_nd r hr]
    have hpm'_v1 : pm' v₁ = K.pm (K.Q_int[0]'hQpos) := by
      calc pm' v₁ = pm' (C[K.P_int.length + 1]'(by omega)) := congrArg pm' hC_getv1.symm
        _ = K.pm (C[(K.P_int.length + 1 + 1) % C.length]'(Nat.mod_lt _ (by omega))) := hpm'_at (K.P_int.length + 1) (by omega)
        _ = K.pm (C[K.P_int.length + 2 + 0]'(by omega)) := by congr 1; congr 1; rw [Nat.mod_eq_of_lt (by omega)]
        _ = K.pm (K.Q_int[0]'hQpos) := congrArg K.pm (hC_getQ 0 hQpos)
    have hpm'_Q : ∀ j (hj : j + 1 < K.Q_int.length), pm' (K.Q_int[j]'(by omega)) = K.pm (K.Q_int[j + 1]'hj) := by
      intro j hj; rw [← hC_getQ j (by omega), hpm'_at (K.P_int.length + 2 + j) (by omega)]
      congr 1; rw [← hC_getQ (j + 1) hj]; congr 1; rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hpm'_Qlast : pm' (K.Q_int[K.Q_int.length - 1]'(by omega)) = y := by
      rw [← hpm'_symm_y, Equiv.apply_symm_apply]
    have hpm'_R : ∀ u ∈ K.R_int, pm' u = K.pm u := by
      intro u hu; rw [hpm'_eq, if_neg]; simp only [C, List.mem_append, List.mem_cons, not_or]
      exact ⟨⟨fun h ↦ (K.hR_av u hu).2 (h.trans hKsymm.symm), fun h ↦ K.hPR u h hu⟩,
             ⟨(K.hR_av u hu).1, fun h ↦ K.hQR u h hu⟩⟩
    have hQ_ch : MatchedChain H pm' v₁ y K.Q_int := by
      refine ⟨K.hQ_nd, fun h ↦ by omega, ?_, ?_, ?_⟩
      · intro _; rw [hpm'_v1]; exact K.hpm _
      · intro k hk; rw [hpm'_Q k hk]; exact K.hpm _
      · intro _; exact hpm'_Qlast
    have hR_ch : AltChain H pm' v₁ y K.R_int := by
      refine ⟨K.hR_nd, fun h ↦ K.hR_spec.1 (List.eq_nil_of_length_eq_zero h), ?_, ?_, ?_⟩
      · intro hpos; rw [hpm'_R _ (List.getElem_mem hpos)]; exact K.hR_spec.2.1 hpos
      · intro k hk; rw [hpm'_R _ (List.getElem_mem hk)]; exact K.hR_spec.2.2.1 k hk
      · intro hpos; exact K.hR_spec.2.2.2 hpos
    -- Pv1 = v₁ :: K.P_int.reverse
    let Pv1 : List U := v₁ :: K.P_int.reverse
    have hPv1_ne : Pv1 ≠ [] := List.cons_ne_nil _ _
    have hPv1_nd : Pv1.Nodup := List.nodup_cons.mpr ⟨fun h ↦ (K.hP_av v₁ (List.mem_reverse.mp h)).1 rfl, List.nodup_reverse.mpr K.hP_nd⟩
    have hpm'_v0 : pm' v₀ = if h : 0 < K.P_int.length then K.pm (K.P_int[0]'h) else K.pm v₁ := by
      rw [← hC_get0, hpm'_at 0 (by omega)]
      split_ifs with hP
      · congr 1
        have h1 : C[(0 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = C[1]'(by omega) := by congr 1; exact Nat.mod_eq_of_lt (by omega)
        rw [h1]; exact hC_getP 0 hP
      · congr 1
        have h1 : C[(0 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = C[K.P_int.length + 1]'(by omega) := by
          congr 1; rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [h1]; exact hC_getv1
    have hpm'_P : ∀ i (hi : i < K.P_int.length), pm' (K.P_int[i]'hi) =
        if h : i + 1 < K.P_int.length then K.pm (K.P_int[i + 1]'h) else K.pm v₁ := by
      intro i hi; rw [← hC_getP i hi, hpm'_at (i + 1) (by omega)]
      split_ifs with h1
      · congr 1
        have h2 : C[(i + 1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = C[i + 2]'(by omega) := by congr 1; exact Nat.mod_eq_of_lt (by omega)
        rw [h2]; exact hC_getP (i + 1) h1
      · congr 1
        have h2 : C[(i + 1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = C[K.P_int.length + 1]'(by omega) := by
          congr 1; rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [h2]; exact hC_getv1
    have hPv1_last : H.adj (Pv1[Pv1.length - 1]'(by simp [Pv1])) (pm' v₀) := by
      by_cases hP : 0 < K.P_int.length
      · have hgl : Pv1[Pv1.length - 1]'(by simp [Pv1]) = K.P_int[0]'hP := by
          dsimp only [Pv1]; simp only [List.length_cons, List.length_reverse, Nat.add_sub_cancel]
          have hidx_eq : K.P_int.length = (K.P_int.length - 1) + 1 := by omega
          have hstep1 : (v₁ :: K.P_int.reverse)[K.P_int.length]'(by simp) =
              (v₁ :: K.P_int.reverse)[(K.P_int.length - 1) + 1]'(by simp; omega) := by congr 1
          rw [hstep1, List.getElem_cons_succ, List.getElem_reverse]; congr 1; omega
        rw [hgl, hpm'_v0, dif_pos hP]; exact K.hpm _
      · have hnil : K.P_int = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hgl : Pv1[Pv1.length - 1]'(by simp [Pv1]) = v₁ := by simp [Pv1, hnil]
        rw [hgl, hpm'_v0, dif_neg hP]; exact K.hpm v₁
    have hPv1_st : ∀ i (hi : i + 1 < Pv1.length), H.adj (Pv1[i]'(by omega)) (pm' (Pv1[i + 1]'hi)) := by
      intro i hi; simp only [Pv1, List.length_cons, List.length_reverse] at hi
      by_cases h0 : i = 0
      · subst h0
        have h1 : Pv1[1]'(by simp [Pv1]; omega) = K.P_int[K.P_int.length - 1]'(by omega) := by
          dsimp only [Pv1]; simp [List.getElem_reverse]
        rw [show Pv1[0]'(by simp [Pv1]) = v₁ from rfl, h1, hpm'_P (K.P_int.length - 1) (by omega), dif_neg (by omega)]
        exact K.hpm v₁
      · have hgi : Pv1[i]'(by simp [Pv1]; omega) = K.P_int[K.P_int.length - i]'(by omega) := by
          dsimp only [Pv1]
          have : (v₁ :: K.P_int.reverse)[i]'(by simp; omega) = K.P_int.reverse[i - 1]'(by simp; omega) := by
            cases i with | zero => omega | succ m => rfl
          rw [this, List.getElem_reverse]; congr 1; omega
        have hgi1 : Pv1[i + 1]'(by simp [Pv1]; omega) = K.P_int[K.P_int.length - i - 1]'(by omega) := by
          dsimp only [Pv1]; simp [List.getElem_reverse]; congr 1; omega
        rw [hgi, hgi1, hpm'_P (K.P_int.length - i - 1) (by omega), dif_pos (by omega)]
        have heq : K.P_int.length - i - 1 + 1 = K.P_int.length - i := by omega
        simpa [heq] using K.hpm (K.P_int[K.P_int.length - i]'(by omega))
    exact exists_rawH32_DE_of_cycle_and_path hbr h4 v₁ v₀ hv10 y hvy pm' K'.hpm hpm'0_ne_y
      K.Q_int K.R_int hQpos hQ_ch hR_ch
      (fun u hu ↦ ⟨(K.hQ_av u hu).1, fun h ↦ (K.hQ_av u hu).2 (h.trans hKsymm.symm)⟩)
      (fun u hu ↦ ⟨(K.hR_av u hu).1, fun h ↦ (K.hR_av u hu).2 (h.trans hKsymm.symm)⟩)
      K.hQR Pv1 hPv1_ne hPv1_nd rfl hPv1_last hPv1_st
      (fun u hu ↦ by
        rcases List.mem_cons.mp hu with hu1 | huP
        · rw [hu1]; exact ⟨hv10, fun h ↦ (K.hQ_av v₁ h).1 rfl, fun h ↦ (K.hR_av v₁ h).1 rfl⟩
        · have huP' := List.mem_reverse.mp huP
          exact ⟨fun h ↦ (K.hP_av u huP').2 (h.trans hKsymm.symm), K.hPQ u huP', K.hPR u huP'⟩)
  -- Split into Case A (∃ y, H.adj v₀ y ∧ ¬ H.adj v₁ y) and Case B (∀ y, H.adj v₀ y → H.adj v₁ y)!
  by_cases hA : ∃ y : W, H.adj v₀ y ∧ ¬ H.adj v₁ y
  · rcases hA with ⟨y, hvy, hn1y⟩
    obtain ⟨K, hKv0⟩ := exists_wellFitted_threeFan_with_v0 hbr h4 v₁ v₀ hv10 y hvy
    have hQpos : 0 < K.Q_int.length := by
      by_contra h0; exact hn1y (K.hQ_spec.1 (List.eq_nil_of_length_eq_zero (by omega)))
    exact hfromK y hvy K hKv0 hQpos
  · push Not at hA
    -- Case B: every neighbor of v₀ is also a neighbor of v₁!
    have hdeg0 : ({v₀} : Finset U).card + 2 ≤ (nbrU H {v₀}).card :=
      hbr.2 {v₀} ⟨v₀, Finset.mem_singleton_self _⟩ (by simp; omega)
    have h2nbr : ∃ y z : W, y ≠ z ∧ H.adj v₀ y ∧ H.adj v₀ z := by
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by simp at hdeg0; omega : 0 < (nbrU H {v₀}).card)
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hy]; simp at hdeg0; omega : 0 < ((nbrU H {v₀}).erase y).card)
      have hzy := (Finset.mem_erase.mp hz).1
      have hy' := (Finset.mem_filter.mp hy).2
      have hz' := (Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).2
      rcases hy' with ⟨u1, hu1, hadj1⟩; rw [Finset.mem_singleton] at hu1; subst hu1
      rcases hz' with ⟨u2, hu2, hadj2⟩; rw [Finset.mem_singleton] at hu2; subst hu2
      exact ⟨y, z, hzy.symm, hadj1, hadj2⟩
    rcases h2nbr with ⟨y, z, hyz, hvy, hvz⟩
    have hv1y : H.adj v₁ y := hA y hvy
    have hv1z : H.adj v₁ z := hA z hvz
    obtain ⟨pm₀, hpm₀, hpm₀0⟩ := exists_pm_with_edge hbr h4 v₀ z hvz
    -- Build strict Hall on H' = H - {v₀, z}
    let U' := {u : U // u ≠ v₀}
    let W' := {w : W // w ≠ z}
    let H' : BipGraph U' W' := { adj := fun u w ↦ H.adj u.1 w.1, decAdj := fun u w ↦ H.decAdj u.1 w.1 }
    let pm' : U' ≃ W' :=
      { toFun := fun u ↦ ⟨pm₀ u.1, fun h ↦ u.2 (pm₀.injective (h.trans hpm₀0.symm))⟩
        invFun := fun w ↦ ⟨pm₀.symm w.1, fun h ↦ w.2 (by calc w.1 = pm₀ (pm₀.symm w.1) := (pm₀.apply_symm_apply w.1).symm
          _ = pm₀ v₀ := congrArg pm₀ h
          _ = z := hpm₀0)⟩
        left_inv := fun ⟨u, _⟩ ↦ Subtype.ext (pm₀.symm_apply_apply u)
        right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (pm₀.apply_symm_apply w) }
    have hpm' : ∀ u : U', H'.adj u (pm' u) := fun u ↦ hpm₀ u.1
    have hSH' : ∀ S : Finset U', S.Nonempty → S.card < Fintype.card U' → S.card < (nbrU H' S).card := by
      intro S hSne hSlt
      have hcardU' : Fintype.card U' = Fintype.card U - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      let SU : Finset U := S.image Subtype.val
      have hSU_card : SU.card = S.card := Finset.card_image_of_injective S Subtype.val_injective
      have hbrS : SU.card + 2 ≤ (nbrU H SU).card := hbr.2 SU (hSne.image _) (by omega)
      have hsub : nbrU H SU ⊆ insert z ((nbrU H' S).image Subtype.val) := by
        intro w hw
        by_cases hwz : w = z
        · subst hwz; exact Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem
          rcases (Finset.mem_filter.mp hw).2 with ⟨u, huSU, huw⟩
          rcases Finset.mem_image.mp huSU with ⟨u', hu'S, rfl⟩
          exact Finset.mem_image.mpr ⟨⟨w, hwz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u', hu'S, huw⟩, rfl⟩
      have hle : (nbrU H SU).card ≤ (nbrU H' S).card + 1 := by
        calc (nbrU H SU).card ≤ (insert z ((nbrU H' S).image Subtype.val)).card := Finset.card_le_card hsub
          _ ≤ ((nbrU H' S).image Subtype.val).card + 1 := Finset.card_insert_le _ _
          _ = (nbrU H' S).card + 1 := by rw [Finset.card_image_of_injective _ Subtype.val_injective]
      omega
    have hSH'_W : ∀ T : Finset W', T.Nonempty → T.card < Fintype.card W' → T.card < (nbrU H'.dual T).card := by
      intro T hTne hTlt
      have hcardW' : Fintype.card W' = Fintype.card W - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      let TW : Finset W := T.image Subtype.val
      have hTW_card : TW.card = T.card := Finset.card_image_of_injective T Subtype.val_injective
      have hbrT : TW.card + 2 ≤ (nbrU H.dual TW).card := (isBrace_dual hbr).2 TW (hTne.image _) (by omega)
      have hsub : nbrU H.dual TW ⊆ insert v₀ ((nbrU H'.dual T).image Subtype.val) := by
        intro u hu
        by_cases huv : u = v₀
        · subst huv; exact Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem
          rcases (Finset.mem_filter.mp hu).2 with ⟨w, hwTW, hwu⟩
          rcases Finset.mem_image.mp hwTW with ⟨w', hw'T, rfl⟩
          exact Finset.mem_image.mpr ⟨⟨u, huv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w', hw'T, hwu⟩, rfl⟩
      have hle : (nbrU H.dual TW).card ≤ (nbrU H'.dual T).card + 1 := by
        calc (nbrU H.dual TW).card ≤ (insert v₀ ((nbrU H'.dual T).image Subtype.val)).card := Finset.card_le_card hsub
          _ ≤ ((nbrU H'.dual T).image Subtype.val).card + 1 := Finset.card_insert_le _ _
          _ = (nbrU H'.dual T).card + 1 := by rw [Finset.card_image_of_injective _ Subtype.val_injective]
      omega
    have hSH'_str : StrictHall H' := ⟨by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq,
          Fintype.card_subtype_compl, Fintype.card_subtype_eq, hbr.1], hSH', hSH'_W⟩
    -- Pick u_y = pm'.symm ⟨y, hyz⟩; if u_y = v₁, switch pm₀ along a cycle in H' so pm₁ v₁ ≠ y!
    have hgot : ∃ (pm₁ : U ≃ W), (∀ u, H.adj u (pm₁ u)) ∧ pm₁ v₀ = z ∧ pm₁ v₁ ≠ y := by
      by_cases h1y : pm₀ v₁ = y
      · have hdeg1 : ({v₁} : Finset U).card + 2 ≤ (nbrU H {v₁}).card :=
          hbr.2 {v₁} ⟨v₁, Finset.mem_singleton_self _⟩ (by simp; omega)
        have hexw : ∃ w' : W, H.adj v₁ w' ∧ w' ≠ y ∧ w' ≠ z := by
          by_contra h; push Not at h
          have hsub : nbrU H {v₁} ⊆ {y, z} := fun w hw ↦ by
            rcases (Finset.mem_filter.mp hw).2 with ⟨u, hu, huw⟩
            rw [Finset.mem_singleton] at hu; subst hu
            by_cases hy' : w = y
            · simp [hy']
            · simp [h w huw hy']
          have hle : (nbrU H {v₁}).card ≤ 2 := by
            calc (nbrU H {v₁}).card ≤ ({y, z} : Finset W).card := Finset.card_le_card hsub
              _ ≤ ({z} : Finset W).card + 1 := Finset.card_insert_le _ _
              _ = 2 := by simp
          simp at hdeg1; omega
        rcases hexw with ⟨w', hv1w', hw'y, hw'z⟩
        let u' : U' := pm'.symm ⟨w', hw'z⟩
        have hu'_ne : u' ≠ ⟨v₁, hv10⟩ := fun h ↦ hw'y (by
          have : pm' u' = pm' ⟨v₁, hv10⟩ := congrArg pm' h
          have h2 : w' = (pm' ⟨v₁, hv10⟩).1 := by simpa [u'] using congrArg Subtype.val this
          exact h2.trans h1y)
        obtain ⟨D, hDh, hDl⟩ := exists_dirPath_of_strictHall (K := H') hSH'_str pm' hpm' u' ⟨v₁, hv10⟩
        let Clist : List U := D.verts.map Subtype.val
        have hC_nd : Clist.Nodup := List.Nodup.map Subtype.val_injective D.hnodup
        have hC_ne : Clist ≠ [] := fun h ↦ D.hne (List.map_eq_nil_iff.mp h)
        have hC_len : 2 ≤ Clist.length := by
          by_contra hlt; have hpos := List.length_pos_of_ne_nil D.hne
          have h1 : D.verts.length = 1 := by simp [Clist] at hlt; omega
          have h0 : D.verts[0]'(by omega) = u' := by rw [← List.head_eq_getElem_zero D.hne]; exact hDh
          have hl : D.verts[0]'(by omega) = ⟨v₁, hv10⟩ := by
            have hlast_eq : D.verts[D.verts.length - 1]'(by omega) = ⟨v₁, hv10⟩ := by
              rw [← List.getLast_eq_getElem D.hne]; exact hDl
            rw [← hlast_eq]; congr 1; omega
          exact hu'_ne (h0.symm.trans hl)
        let σ : Equiv.Perm U :=
          { toFun := fun a ↦ if a ∈ Clist then Clist[(Clist.idxOf a + 1) % Clist.length]'(Nat.mod_lt _ (by omega)) else a
            invFun := fun a ↦ if a ∈ Clist then Clist[(Clist.idxOf a + Clist.length - 1) % Clist.length]'(Nat.mod_lt _ (by omega)) else a
            left_inv := fun a ↦ by
              by_cases ha : a ∈ Clist
              · have hi : Clist.idxOf a < Clist.length := List.idxOf_lt_length_of_mem ha
                have hmem : Clist[(Clist.idxOf a + 1) % Clist.length]'(Nat.mod_lt _ (by omega)) ∈ Clist := List.getElem_mem _
                simp only [ha, hmem, ↓reduceIte, List.Nodup.idxOf_getElem hC_nd _ (Nat.mod_lt _ (by omega))]
                have hmod : ((Clist.idxOf a + 1) % Clist.length + Clist.length - 1) % Clist.length = Clist.idxOf a := by
                  by_cases hlt : Clist.idxOf a + 1 < Clist.length
                  · rw [Nat.mod_eq_of_lt hlt, show Clist.idxOf a + 1 + Clist.length - 1 = Clist.idxOf a + Clist.length by omega,
                        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
                  · have heq : Clist.idxOf a + 1 = Clist.length := by omega
                    rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
                simp only [hmod, List.getElem_idxOf]
              · simp [ha]
            right_inv := fun a ↦ by
              by_cases ha : a ∈ Clist
              · have hi : Clist.idxOf a < Clist.length := List.idxOf_lt_length_of_mem ha
                have hmem : Clist[(Clist.idxOf a + Clist.length - 1) % Clist.length]'(Nat.mod_lt _ (by omega)) ∈ Clist := List.getElem_mem _
                simp only [ha, hmem, ↓reduceIte, List.Nodup.idxOf_getElem hC_nd _ (Nat.mod_lt _ (by omega))]
                have hmod : ((Clist.idxOf a + Clist.length - 1) % Clist.length + 1) % Clist.length = Clist.idxOf a := by
                  by_cases h0 : Clist.idxOf a = 0
                  · have h1 : (0 + Clist.length - 1) % Clist.length = Clist.length - 1 := by
                      rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
                    rw [h0, h1, show Clist.length - 1 + 1 = Clist.length by omega, Nat.mod_self]
                  · have h1 : (Clist.idxOf a + Clist.length - 1) % Clist.length = Clist.idxOf a - 1 := by
                      rw [show Clist.idxOf a + Clist.length - 1 = (Clist.idxOf a - 1) + Clist.length by omega,
                          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                    rw [h1, show Clist.idxOf a - 1 + 1 = Clist.idxOf a by omega, Nat.mod_eq_of_lt hi]
                simp only [hmod, List.getElem_idxOf]
              · simp [ha] }
        let pm₁ : U ≃ W := σ.trans pm₀
        have hv0_notC : v₀ ∉ Clist := fun h ↦ by rcases List.mem_map.mp h with ⟨x, _, hx⟩; exact x.2 hx
        have hC_0 : Clist[0]'(by omega) = u'.1 := by
          simp only [Clist, List.getElem_map]; rw [← List.head_eq_getElem_zero D.hne]; exact congrArg Subtype.val hDh
        have hC_last : Clist[Clist.length - 1]'(by omega) = v₁ := by
          have hlen_eq : Clist.length = D.verts.length := List.length_map _
          have h1 : Clist[Clist.length - 1]'(by omega) = (D.verts[D.verts.length - 1]'(by omega)).1 := by
            dsimp only [Clist]; rw [List.getElem_map]; congr 1; simp [hlen_eq]
          rw [h1]; have := hDl; rw [DirPath.last, List.getLast_eq_getElem D.hne] at this; exact congrArg Subtype.val this
        have hpm₁_v1 : pm₁ v₁ = w' := by
          rw [← hC_last]; change pm₀ (σ (Clist[Clist.length - 1]'(by omega))) = w'
          simp only [σ, Equiv.coe_fn_mk, List.getElem_mem, ↓reduceIte, List.Nodup.idxOf_getElem hC_nd]
          have hmod : Clist[(Clist.length - 1 + 1) % Clist.length]'(Nat.mod_lt _ (by omega)) = Clist[0]'(by omega) := by
            congr 1; rw [show Clist.length - 1 + 1 = Clist.length by omega, Nat.mod_self]
          rw [hmod, hC_0]
          have : pm' u' = ⟨w', hw'z⟩ := Equiv.apply_symm_apply pm' _
          exact congrArg Subtype.val this
        refine ⟨pm₁, fun a ↦ ?_, by change pm₀ (σ v₀) = z; simp [σ, hv0_notC, hpm₀0], by rw [hpm₁_v1]; exact hw'y⟩
        by_cases ha : a ∈ Clist
        · rcases List.mem_iff_getElem.mp ha with ⟨r, hr, rfl⟩
          change H.adj Clist[r] (pm₀ (σ Clist[r]))
          simp only [σ, Equiv.coe_fn_mk, List.getElem_mem hr, ↓reduceIte, List.Nodup.idxOf_getElem hC_nd r hr]
          by_cases hlast : r + 1 = Clist.length
          · have hmod : Clist[(r + 1) % Clist.length]'(Nat.mod_lt _ (by omega)) = Clist[0]'(by omega) := by
              congr 1; rw [hlast, Nat.mod_self]
            have hgr : Clist[r]'hr = v₁ := by rw [← hC_last]; congr 1; omega
            rw [hmod, hgr, hC_0]
            have : pm₀ u'.1 = w' := congrArg Subtype.val (Equiv.apply_symm_apply pm' ⟨w', hw'z⟩)
            rw [this]; exact hv1w'
          · have hlt : r + 1 < Clist.length := by omega
            have hmod : Clist[(r + 1) % Clist.length]'(Nat.mod_lt _ (by omega)) = Clist[r + 1]'hlt := by
              congr 1; exact Nat.mod_eq_of_lt hlt
            rw [hmod]; simp only [Clist, List.getElem_map]
            exact D.hstep r (by simpa [Clist] using hlt)
        · change H.adj a (pm₀ (σ a)); simp [σ, ha, hpm₀ a]
      · exact ⟨pm₀, hpm₀, hpm₀0, h1y⟩
    rcases hgot with ⟨pm₁, hpm₁, hpm₁0, hpm₁1y⟩
    -- Now pm₁ v₀ = z ≠ y and pm₁ v₁ ≠ y! Take DirPath in H' = H - {v₀, z} from pm₁.symm y to v₁!
    let pm₁' : U' ≃ W' :=
      { toFun := fun u ↦ ⟨pm₁ u.1, fun h ↦ u.2 (pm₁.injective (h.trans hpm₁0.symm))⟩
        invFun := fun w ↦ ⟨pm₁.symm w.1, fun h ↦ w.2 (by calc w.1 = pm₁ (pm₁.symm w.1) := (pm₁.apply_symm_apply w.1).symm
          _ = pm₁ v₀ := congrArg pm₁ h
          _ = z := hpm₁0)⟩
        left_inv := fun ⟨u, _⟩ ↦ Subtype.ext (pm₁.symm_apply_apply u)
        right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (pm₁.apply_symm_apply w) }
    have hpm₁' : ∀ u : U', H'.adj u (pm₁' u) := fun u ↦ hpm₁ u.1
    let uy' : U' := pm₁'.symm ⟨y, hyz⟩
    have huy'_ne : uy' ≠ ⟨v₁, hv10⟩ := fun h ↦ hpm₁1y (by
      have := congrArg (fun x ↦ (pm₁' x).1) h
      dsimp only [uy', pm₁'] at this
      simpa [uy'] using this.symm)
    obtain ⟨D, hDh, hDl⟩ := exists_dirPath_of_strictHall (K := H') hSH'_str pm₁' hpm₁' uy' ⟨v₁, hv10⟩
    have hD_len : 2 ≤ D.verts.length := by
      by_contra hlt; have hpos := List.length_pos_of_ne_nil D.hne
      have h1 : D.verts.length = 1 := by omega
      have h0 : D.verts[0]'(by omega) = uy' := by rw [← List.head_eq_getElem_zero D.hne]; exact hDh
      have hl : D.verts[0]'(by omega) = ⟨v₁, hv10⟩ := by
        have hlast_eq : D.verts[D.verts.length - 1]'(by omega) = ⟨v₁, hv10⟩ := by
          rw [← List.getLast_eq_getElem D.hne]; exact hDl
        rw [← hlast_eq]; congr 1; omega
      exact huy'_ne (h0.symm.trans hl)
    let Q_list : List U := (D.verts.dropLast.map Subtype.val).reverse
    have hQ_len : Q_list.length = D.verts.length - 1 := by simp [Q_list]
    have hQ_pos : 0 < Q_list.length := by omega
    have hQ_get : ∀ i (hi : i < Q_list.length), Q_list[i]'hi = (D.verts[D.verts.length - 2 - i]'(by omega)).1 := by
      intro i hi; simp only [Q_list, List.getElem_reverse, List.length_map, List.length_dropLast, List.getElem_map, List.getElem_dropLast]
      congr 1
    have hD_last : D.verts[D.verts.length - 1]'(by omega) = ⟨v₁, hv10⟩ := by
      have := hDl; rw [DirPath.last, List.getLast_eq_getElem D.hne] at this; exact this
    have hD_head : D.verts[0]'(by omega) = uy' := by
      rw [← List.head_eq_getElem_zero D.hne]; exact hDh
    have hQ_ch : MatchedChain H pm₁ v₁ y Q_list := by
      refine ⟨List.nodup_reverse.mpr (List.Nodup.map Subtype.val_injective (List.Nodup.sublist (List.dropLast_sublist _) D.hnodup)), fun h ↦ by omega, ?_, ?_, ?_⟩
      · intro _; rw [hQ_get 0 hQ_pos]
        have hst := D.hstep (D.verts.length - 2) (by omega)
        have h1 : D.verts[D.verts.length - 2 + 1]'(by omega) = ⟨v₁, hv10⟩ := by
          rw [← hD_last]; congr 1; omega
        rw [h1] at hst; exact hst
      · intro k hk; rw [hQ_get k (by omega), hQ_get (k + 1) hk]
        have hst := D.hstep (D.verts.length - 2 - (k + 1)) (by omega)
        have h1 : D.verts[D.verts.length - 2 - (k + 1) + 1]'(by omega) = D.verts[D.verts.length - 2 - k]'(by omega) := by
          congr 1; omega
        rw [h1] at hst; exact hst
      · intro _; rw [hQ_get (Q_list.length - 1) (by omega)]
        have heq : D.verts.length - 2 - (Q_list.length - 1) = 0 := by omega
        simp only [heq, hD_head]
        exact congrArg Subtype.val (Equiv.apply_symm_apply pm₁' ⟨y, hyz⟩)
    have hQ_av : ∀ u ∈ Q_list, u ≠ v₁ ∧ u ≠ v₀ := by
      intro u hu
      rcases List.mem_iff_getElem.mp hu with ⟨i, hi, rfl⟩
      rw [hQ_get i hi]
      refine ⟨fun h ↦ ?_, (D.verts[D.verts.length - 2 - i]'(by omega)).2⟩
      have hsub : D.verts[D.verts.length - 2 - i]'(by omega) = D.verts[D.verts.length - 1]'(by omega) := by
        rw [hD_last]; exact Subtype.ext h
      have := (List.Nodup.getElem_inj_iff D.hnodup).mp hsub; omega
    have hR_ch : AltChain H pm₁ v₁ y [] :=
      ⟨List.nodup_nil, fun _ ↦ hv1y, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
    exact exists_rawH32_DE_of_cycle_and_path hbr h4 v₁ v₀ hv10 y hvy pm₁ hpm₁ (by rw [hpm₁0]; exact hyz.symm)
      Q_list [] hQ_pos hQ_ch hR_ch hQ_av (fun _ h ↦ nomatch h) (fun _ _ h ↦ nomatch h)
      [v₁] (List.cons_ne_nil _ _) (List.nodup_singleton _) rfl (by simpa [hpm₁0] using hv1z)
      (fun _ hi ↦ by simp at hi)
      (fun u hu ↦ by rw [List.mem_singleton] at hu; rw [hu]; exact ⟨hv10, fun h ↦ (hQ_av v₁ h).1 rfl, fun h ↦ nomatch h⟩)

end Case3O2Final

end MathLean.Erdos151.D5.BicWCaseB

-- === Merged from hbicw_case3_o2_wire.lean ===
namespace MathLean.Erdos151.D5.BicWCaseB

section Case3O2Wire

open MathLean.Erdos151.D1 MathLean.Erdos151.D2 MathLean.Erdos151.D3 MathLean.Erdos151.D5
open MathLean.Erdos151.D5.SphereMap
open MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.CaseB2
open MathLean.Erdos151.D5.BicW

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-! ### Chunk 1: Core Cycle-Flipping, Chain Helpers, and Lemma 32a -/

/-- First W-vertex after u along an AltChain from u to w with internal list L. -/
def feW (pm : U ≃ W) (w : W) (L : List U) : W :=
  match L with
  | [] => w
  | x :: _ => pm x

lemma feW_eq_of_pos (pm : U ≃ W) (w : W) (L : List U) (h : 0 < L.length) :
    feW pm w L = pm (L[0]'h) := by
  cases L with
  | nil => simp at h
  | cons x xs => rfl

lemma feW_eq_of_nil (pm : U ≃ W) (w : W) : feW pm w [] = w := rfl

lemma feW_append_left (pm : U ≃ W) (w : W) (L₁ L₂ : List U) (h : L₁ ≠ []) :
    feW pm w (L₁ ++ L₂) = feW pm w L₁ := by
  cases L₁ with
  | nil => exact absurd rfl h
  | cons x xs => rfl

lemma getElem_eq_of_idx_eq {α : Type*} (L : List α) {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (h : i = j) :
    L[i]'hi = L[j]'hj := by subst h; rfl

/-- Cyclic shift permutation along a Nodup nonempty list C. -/
noncomputable def cycPerm (C : List U) (hnd : C.Nodup) (hne : C ≠ []) : U ≃ U where
  toFun u := if u ∈ C then C[(C.idxOf u + 1) % C.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne)) else u
  invFun u := if u ∈ C then C[(C.idxOf u + C.length - 1) % C.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne)) else u
  left_inv u := by
    have hpos : 0 < C.length := List.length_pos_of_ne_nil hne
    by_cases hu : u ∈ C
    · simp only [hu, ↓reduceIte]
      have hlt : (C.idxOf u + 1) % C.length < C.length := Nat.mod_lt _ hpos
      have hmem : C[(C.idxOf u + 1) % C.length]'hlt ∈ C := List.getElem_mem hlt
      simp only [hmem, ↓reduceIte, List.Nodup.idxOf_getElem hnd _ hlt]
      have hidx : C.idxOf u < C.length := List.idxOf_lt_length_of_mem hu
      have hmod : ((C.idxOf u + 1) % C.length + C.length - 1) % C.length = C.idxOf u := by
        by_cases hlast : C.idxOf u + 1 = C.length
        · rw [hlast, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        · have h1 : (C.idxOf u + 1) % C.length = C.idxOf u + 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1, show C.idxOf u + 1 + C.length - 1 = C.idxOf u + C.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hidx]
      rw [getElem_eq_of_idx_eq C _ hidx hmod, List.getElem_idxOf hidx]
    · simp [hu]
  right_inv u := by
    have hpos : 0 < C.length := List.length_pos_of_ne_nil hne
    by_cases hu : u ∈ C
    · simp only [hu, ↓reduceIte]
      have hlt : (C.idxOf u + C.length - 1) % C.length < C.length := Nat.mod_lt _ hpos
      have hmem : C[(C.idxOf u + C.length - 1) % C.length]'hlt ∈ C := List.getElem_mem hlt
      simp only [hmem, ↓reduceIte, List.Nodup.idxOf_getElem hnd _ hlt]
      have hidx : C.idxOf u < C.length := List.idxOf_lt_length_of_mem hu
      have hmod : ((C.idxOf u + C.length - 1) % C.length + 1) % C.length = C.idxOf u := by
        by_cases h0 : C.idxOf u = 0
        · have h1 : (C.length - 1) % C.length = C.length - 1 := Nat.mod_eq_of_lt (by omega)
          rw [h0, Nat.zero_add, h1, show C.length - 1 + 1 = C.length by omega, Nat.mod_self]
        · have h1 : (C.idxOf u + C.length - 1) % C.length = C.idxOf u - 1 := by
            rw [show C.idxOf u + C.length - 1 = (C.idxOf u - 1) + C.length by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
          rw [h1, show C.idxOf u - 1 + 1 = C.idxOf u by omega, Nat.mod_eq_of_lt hidx]
      rw [getElem_eq_of_idx_eq C _ hidx hmod, List.getElem_idxOf hidx]
    · simp [hu]

lemma cycPerm_getElem (C : List U) (hnd : C.Nodup) (hne : C ≠ []) (i : ℕ) (hi : i < C.length) :
    cycPerm C hnd hne (C[i]'hi) = C[(i + 1) % C.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne)) := by
  simp only [cycPerm, Equiv.coe_fn_mk, List.getElem_mem hi, ↓reduceIte, List.Nodup.idxOf_getElem hnd i hi]

lemma cycPerm_not_mem (C : List U) (hnd : C.Nodup) (hne : C ≠ []) (u : U) (hu : u ∉ C) :
    cycPerm C hnd hne u = u := by
  simp [cycPerm, hu]

lemma pm_flip_cycle_adj {H : BipGraph U W} (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    (C : List U) (hnd : C.Nodup) (hne : C ≠ [])
    (hcyc : ∀ i (hi : i < C.length), H.adj (C[i]'hi) (pm (C[(i + 1) % C.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne))))) :
    ∀ u, H.adj u (((cycPerm C hnd hne).trans pm) u) := by
  intro u
  by_cases hu : u ∈ C
  · rcases List.mem_iff_getElem.mp hu with ⟨i, hi, rfl⟩
    simp only [Equiv.trans_apply, cycPerm_getElem C hnd hne i hi]
    exact hcyc i hi
  · simp only [Equiv.trans_apply, cycPerm_not_mem C hnd hne u hu]
    exact hpm u

lemma altChain_of_pm_eq {H : BipGraph U W} {pm pm' : U ≃ W} {a : U} {b : W} {L : List U}
    (h : AltChain H pm a b L) (heq : ∀ u ∈ L, pm' u = pm u) : AltChain H pm' a b L :=
  ⟨h.nodup, h.empty_adj,
   fun hpos ↦ by rw [heq _ (List.getElem_mem hpos)]; exact h.head_adj hpos,
   fun k hk ↦ by rw [heq _ (List.getElem_mem hk)]; exact h.mid_adj k hk,
   h.last_adj⟩

lemma matchedChain_of_pm_eq {H : BipGraph U W} {pm pm' : U ≃ W} {a : U} {b : W} {L : List U}
    (h : MatchedChain H pm a b L) (ha : pm' a = pm a) (heq : ∀ u ∈ L, pm' u = pm u) :
    MatchedChain H pm' a b L :=
  ⟨h.nodup,
   fun h0 ↦ by rw [ha]; exact h.empty_eq h0,
   fun hpos ↦ by rw [ha]; exact h.head_adj hpos,
   fun k hk ↦ by rw [heq _ (List.getElem_mem (by omega))]; exact h.mid_adj k hk,
   fun hpos ↦ by rw [heq _ (List.getElem_mem (by omega))]; exact h.last_eq hpos⟩

/-- Concatenate two AltChains: a ⇝ pm x (via L₁) and x ⇝ w (via L₂), giving a ⇝ w via L₁ ++ x :: L₂. -/
lemma altChain_concat {H : BipGraph U W} {pm : U ≃ W} {a x : U} {w : W} {L₁ L₂ : List U}
    (h1 : AltChain H pm a (pm x) L₁) (h2 : AltChain H pm x w L₂)
    (hx1 : x ∉ L₁) (hx2 : x ∉ L₂) (h12 : ∀ u ∈ L₁, u ∉ L₂) :
    AltChain H pm a w (L₁ ++ x :: L₂) := by
  refine ⟨List.nodup_append.mpr ⟨h1.nodup, List.nodup_cons.mpr ⟨hx2, h2.nodup⟩,
    fun u hu v hv heq ↦ by
      subst heq; rcases List.mem_cons.mp hv with rfl | hv2
      · exact hx1 hu
      · exact h12 u hu hv2⟩, ?_, ?_, ?_, ?_⟩
  · intro h0; simp at h0
  · intro hpos
    by_cases h1e : L₁.length = 0
    · have hnil : L₁ = [] := List.eq_nil_of_length_eq_zero h1e
      subst hnil; simpa using h1.empty_adj rfl
    · rw [List.getElem_append_left (by omega)]; exact h1.head_adj (by omega)
  · intro k hk
    simp only [List.length_append, List.length_cons] at hk
    by_cases h1k : k + 1 < L₁.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left h1k]; exact h1.mid_adj k h1k
    · by_cases h2k : k + 1 = L₁.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hsub : k + 1 - L₁.length = 0 := by omega
        simp only [hsub, List.getElem_cons_zero]
        have hk_last : k = L₁.length - 1 := by omega
        rw [getElem_eq_of_idx_eq L₁ (by omega) (by omega) hk_last]
        exact h1.last_adj (by omega)
      · by_cases h3k : k = L₁.length
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          have hs1 : k - L₁.length = 0 := by omega
          have hs2 : k + 1 - L₁.length = 1 := by omega
          simp only [hs1, hs2, List.getElem_cons_zero, List.getElem_cons_succ]
          exact h2.head_adj (by omega)
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          have hsub1 : k - L₁.length = (k - L₁.length - 1) + 1 := by omega
          have hsub2 : k + 1 - L₁.length = ((k - L₁.length - 1) + 1) + 1 := by omega
          rw [getElem_eq_of_idx_eq (x :: L₂) (by simp; omega) (by simp; omega) hsub1,
              getElem_eq_of_idx_eq (x :: L₂) (by simp; omega) (by simp; omega) hsub2]
          simp only [List.getElem_cons_succ]
          exact h2.mid_adj (k - L₁.length - 1) (by omega)
  · intro hpos
    by_cases h2e : L₂.length = 0
    · have hnil : L₂ = [] := List.eq_nil_of_length_eq_zero h2e
      subst hnil
      rw [List.getElem_append_right (by simp)]
      have hsub : (L₁ ++ [x]).length - 1 - L₁.length = 0 := by simp
      rw [getElem_eq_of_idx_eq [x] (by simp) (by simp) hsub]
      exact h2.empty_adj rfl
    · rw [List.getElem_append_right (by simp)]
      have hsub : (L₁ ++ x :: L₂).length - 1 - L₁.length = (L₂.length - 1) + 1 := by simp; omega
      rw [getElem_eq_of_idx_eq (x :: L₂) (by simp) (by simp; omega) hsub]
      simp only [List.getElem_cons_succ]
      exact h2.last_adj (by omega)

/-- A DirPath with P[0] = a and H.adj P[last] w gives an AltChain H pm a w P.tail. -/
lemma altChain_of_dirPath {H : BipGraph U W} {pm : U ≃ W} {a : U} {w : W} {P : List U}
    (hne : P ≠ []) (hnd : P.Nodup) (h0 : P[0]'(List.length_pos_of_ne_nil hne) = a)
    (hlast : H.adj (P[P.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega)) w)
    (hst : ∀ i (hi : i + 1 < P.length), H.adj (P[i]'(by omega)) (pm (P[i + 1]'hi))) :
    AltChain H pm a w P.tail := by
  refine ⟨hnd.tail, ?_, ?_, ?_, ?_⟩
  · intro h0'; rw [List.length_tail] at h0'
    have h1 : P.length = 1 := by have := List.length_pos_of_ne_nil hne; omega
    rw [← h0]; convert hlast using 2; omega
  · intro hpos; rw [List.length_tail] at hpos
    rw [List.getElem_tail, ← h0]; exact hst 0 (by omega)
  · intro k hk; rw [List.length_tail] at hk
    rw [List.getElem_tail, List.getElem_tail]; simpa [Nat.add_assoc] using hst (k + 1) (by omega)
  · intro hpos; rw [List.length_tail] at hpos
    rw [List.getElem_tail]; convert hlast using 2; simp [List.length_tail]; omega

/-- Split an AltChain H pm a w L at an element x ∈ L. -/
lemma altChain_split {H : BipGraph U W} {pm : U ≃ W} {a : U} {w : W} {L : List U}
    (h : AltChain H pm a w L) {x : U} (hx : x ∈ L) :
    let idx := L.idxOf x
    AltChain H pm a (pm x) (L.take idx) ∧ AltChain H pm x w (L.drop (idx + 1)) := by
  intro idx
  have hidx : idx < L.length := List.idxOf_lt_length_of_mem hx
  have hget : L[idx]'hidx = x := List.getElem_idxOf hidx
  have htake_len : (L.take idx).length = idx := List.length_take_of_le (by omega)
  have hdrop_len : (L.drop (idx + 1)).length = L.length - (idx + 1) := List.length_drop
  constructor
  · refine ⟨h.nodup.take, ?_, ?_, ?_, ?_⟩
    · intro h0; rw [htake_len] at h0
      have h0' : L[0]'(by omega) = x := by simpa [h0] using hget
      rw [← h0']; exact h.head_adj (by omega)
    · intro hpos; rw [htake_len] at hpos
      rw [List.getElem_take]; exact h.head_adj (by omega)
    · intro k hk; rw [htake_len] at hk
      rw [List.getElem_take, List.getElem_take]; exact h.mid_adj k (by omega)
    · intro hpos; rw [htake_len] at hpos
      rw [List.getElem_take, ← hget]
      have hst := h.mid_adj (idx - 1) (by omega)
      have heq : (L.take idx).length - 1 = idx - 1 := by omega
      rw [getElem_eq_of_idx_eq L (by omega) (by omega) heq]
      simpa [Nat.sub_add_cancel hpos] using hst
  · refine ⟨h.nodup.drop, ?_, ?_, ?_, ?_⟩
    · intro h0; rw [hdrop_len] at h0
      have hlast_idx : idx = L.length - 1 := by omega
      rw [← hget, getElem_eq_of_idx_eq L hidx (by omega) hlast_idx]
      exact h.last_adj (by omega)
    · intro hpos; rw [hdrop_len] at hpos
      rw [List.getElem_drop, ← hget]
      simpa [Nat.add_zero] using h.mid_adj idx (by omega)
    · intro k hk; rw [hdrop_len] at hk
      rw [List.getElem_drop, List.getElem_drop]
      simpa [Nat.add_assoc] using h.mid_adj (idx + 1 + k) (by omega)
    · intro hpos; rw [hdrop_len] at hpos
      rw [List.getElem_drop]
      have heq : idx + 1 + ((L.drop (idx + 1)).length - 1) = L.length - 1 := by rw [hdrop_len]; omega
      rw [getElem_eq_of_idx_eq L (by omega) (by omega) heq]
      exact h.last_adj (by omega)

/-- Split a MatchedChain H pm a w L at x ∈ L. -/
lemma matchedChain_split {H : BipGraph U W} {pm : U ≃ W} {a : U} {w : W} {L : List U}
    (h : MatchedChain H pm a w L) {x : U} (hx : x ∈ L) :
    let idx := L.idxOf x
    MatchedChain H pm a (pm x) (L.take (idx + 1)) ∧ MatchedChain H pm x w (L.drop (idx + 1)) := by
  intro idx
  have hidx : idx < L.length := List.idxOf_lt_length_of_mem hx
  have hget : L[idx]'hidx = x := List.getElem_idxOf hidx
  have htake_len : (L.take (idx + 1)).length = idx + 1 := List.length_take_of_le (by omega)
  have hdrop_len : (L.drop (idx + 1)).length = L.length - (idx + 1) := List.length_drop
  constructor
  · refine ⟨h.nodup.take, ?_, ?_, ?_, ?_⟩
    · intro h0; omega
    · intro hpos; rw [List.getElem_take]; exact h.head_adj (by omega)
    · intro k hk; rw [htake_len] at hk
      rw [List.getElem_take, List.getElem_take]; exact h.mid_adj k (by omega)
    · intro hpos; rw [List.getElem_take]
      have heq : (L.take (idx + 1)).length - 1 = idx := by omega
      rw [getElem_eq_of_idx_eq L (by omega) hidx heq, hget]
  · refine ⟨h.nodup.drop, ?_, ?_, ?_, ?_⟩
    · intro h0; rw [hdrop_len] at h0
      have hlast_idx : idx = L.length - 1 := by omega
      rw [← hget, getElem_eq_of_idx_eq L hidx (by omega) hlast_idx]
      exact h.last_eq (by omega)
    · intro hpos; rw [hdrop_len] at hpos
      rw [List.getElem_drop, ← hget]
      simpa [Nat.add_zero] using h.mid_adj idx (by omega)
    · intro k hk; rw [hdrop_len] at hk
      rw [List.getElem_drop, List.getElem_drop]
      simpa [Nat.add_assoc] using h.mid_adj (idx + 1 + k) (by omega)
    · intro hpos; rw [hdrop_len] at hpos
      rw [List.getElem_drop]
      have heq : idx + 1 + ((L.drop (idx + 1)).length - 1) = L.length - 1 := by rw [hdrop_len]; omega
      rw [getElem_eq_of_idx_eq L (by omega) (by omega) heq]
      exact h.last_eq (by omega)

/-- Shortest DirPath from a ∈ U to a nonempty target set T in a brace H (4 ≤ |U|). -/
lemma exists_dirPath_to_set {H : BipGraph U W} (hbr : H.IsBrace) (h4 : 4 ≤ Fintype.card U)
    (pm : U ≃ W) (T : U → Prop) [DecidablePred T] (hT : ∃ t, T t) (a : U) :
    ∃ (P : List U) (hne : P ≠ []), P.Nodup ∧ P[0]'(List.length_pos_of_ne_nil hne) = a ∧
      T (P[P.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega)) ∧
      (∀ i (hi : i + 1 < P.length), H.adj (P[i]'(by omega)) (pm (P[i + 1]'hi))) ∧
      (∀ i (hi : i + 1 < P.length), ¬ T (P[i]'(by omega))) := by
  classical
  let E : U → U → Prop := fun u v ↦ H.adj u (pm v)
  let Reach : U → Prop := fun b ↦ ∃ (P : List U) (hne : P ≠ []), P.Nodup ∧
    P[0]'(List.length_pos_of_ne_nil hne) = a ∧
    P[P.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega) = b ∧
    ∀ i (hi : i + 1 < P.length), E (P[i]'(by omega)) (P[i + 1]'hi)
  have hReach_a : Reach a := ⟨[a], List.cons_ne_nil _ _, List.nodup_singleton _, rfl, rfl, fun i hi ↦ by simp at hi⟩
  have hReach_step : ∀ {b c}, Reach b → E b c → Reach c := by
    intro b c ⟨P, hne, hnd, h0, hlast, hst⟩ hbc
    by_cases hc : c ∈ P
    · let idx := P.idxOf c
      have hidx : idx < P.length := List.idxOf_lt_length_of_mem hc
      refine ⟨P.take (idx + 1), by intro h; have := congrArg List.length h; simp [List.length_take_of_le (by omega : idx + 1 ≤ P.length)] at this,
        hnd.take, by rw [List.getElem_take]; exact h0, ?_, ?_⟩
      · rw [List.getElem_take, getElem_eq_of_idx_eq P (by rw [List.length_take_of_le (by omega)]; omega) hidx
            (by rw [List.length_take_of_le (by omega)]; omega)]
        exact List.getElem_idxOf hidx
      · intro i hi; rw [List.length_take_of_le (by omega)] at hi
        rw [List.getElem_take, List.getElem_take]; exact hst i (by omega)
    · refine ⟨P ++ [c], by simp, List.nodup_append.mpr ⟨hnd, List.nodup_singleton _,
          fun x hx y hy h ↦ by rw [List.mem_singleton] at hy; subst hy; subst h; exact hc hx⟩,
        by rw [List.getElem_append_left (List.length_pos_of_ne_nil hne)]; exact h0,
        by rw [List.getElem_append_right (by simp)]; simp, ?_⟩
      intro i hi; simp only [List.length_append, List.length_singleton] at hi
      by_cases h1 : i + 1 < P.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]; exact hst i h1
      · have hi_eq : i = P.length - 1 := by omega
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
            getElem_eq_of_idx_eq P (by omega) (by have := List.length_pos_of_ne_nil hne; omega) hi_eq, hlast]
        have hsub : i + 1 - P.length = 0 := by omega
        simp [hsub, hbc]
  have hEx : ∃ t, T t ∧ Reach t := by
    by_contra hno; push Not at hno
    let R : Finset U := Finset.univ.filter (fun x ↦ Reach x)
    have haR : a ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hReach_a⟩
    rcases hT with ⟨t, ht⟩
    have ht_notR : t ∉ R := fun h ↦ hno t ht (Finset.mem_filter.mp h).2
    have hR_lt : R.card < Fintype.card U := by
      have hsub : R ⊆ Finset.univ.erase t := fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ ht_notR (h ▸ hx), Finset.mem_univ _⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hc
      omega
    have hsub : nbrU H R ⊆ R.image pm := by
      intro w hw; rcases (Finset.mem_filter.mp hw).2 with ⟨x, hxR, hxw⟩
      have hx_reach := (Finset.mem_filter.mp hxR).2
      have hmem : pm.symm w ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hReach_step hx_reach (by simpa [E] using hxw)⟩
      exact Finset.mem_image.mpr ⟨pm.symm w, hmem, Equiv.apply_symm_apply pm w⟩
    have hcard_le : (nbrU H R).card ≤ R.card := (Finset.card_le_card hsub).trans Finset.card_image_le
    by_cases hle2 : R.card + 2 ≤ Fintype.card U
    · have hbrR : R.card + 2 ≤ (nbrU H R).card := hbr.2 R ⟨a, haR⟩ hle2; omega
    · have hcard_eq : R.card + 1 = Fintype.card U := by omega
      have hW4 : 4 ≤ Fintype.card W := by rw [← hbr.1]; exact h4
      have hdual : ({pm t} : Finset W).card + 2 ≤ (nbrU H.dual {pm t}).card :=
        (isBrace_dual hbr).2 {pm t} ⟨pm t, Finset.mem_singleton_self _⟩ (by rw [Finset.card_singleton]; omega)
      rw [Finset.card_singleton] at hdual
      have hsub2 : nbrU H.dual {pm t} ⊆ {t} := by
        intro x hx; rcases (Finset.mem_filter.mp hx).2 with ⟨w, hw, hwx⟩
        rw [Finset.mem_singleton] at hw; subst hw
        change H.adj x (pm t) at hwx
        by_contra hxt; rw [Finset.mem_singleton] at hxt
        have hxR : x ∈ R := by
          by_contra hxnot
          have hsub3 : R ⊆ (Finset.univ.erase t).erase x := fun y hy ↦
            Finset.mem_erase.mpr ⟨fun h ↦ hxnot (h ▸ hy), Finset.mem_erase.mpr ⟨fun h ↦ ht_notR (h ▸ hy), Finset.mem_univ _⟩⟩
          have hc := Finset.card_le_card hsub3
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxt, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hc
          omega
        exact ht_notR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hReach_step (Finset.mem_filter.mp hxR).2 hwx⟩)
      have hle := Finset.card_le_card hsub2
      rw [Finset.card_singleton] at hle; omega
  rcases hEx with ⟨t, ht, P, hne, hnd, h0, hlast, hst⟩
  -- Truncate P at its first vertex in T
  have hex_i : ∃ i : Fin P.length, T (P[i.val]'i.isLt) :=
    ⟨⟨P.length - 1, by have := List.length_pos_of_ne_nil hne; omega⟩, by simpa [hlast] using ht⟩
  let imin : Fin P.length := Fin.find (fun i : Fin P.length ↦ T (P[i.val]'i.isLt)) hex_i
  have himin_T : T (P[imin.val]'imin.isLt) := Fin.find_spec (p := fun i : Fin P.length ↦ T (P[i.val]'i.isLt)) hex_i
  have himin_min : ∀ j : Fin P.length, j.val < imin.val → ¬ T (P[j.val]'j.isLt) := fun j hj ↦
    Fin.find_min (p := fun i : Fin P.length ↦ T (P[i.val]'i.isLt)) hex_i hj
  let Q : List U := P.take (imin.val + 1)
  have hQ_len : Q.length = imin.val + 1 := List.length_take_of_le (by omega)
  have hQ_ne : Q ≠ [] := by intro h; have := congrArg List.length h; rw [hQ_len] at this; simp at this
  refine ⟨Q, hQ_ne, hnd.take, ?_, ?_, ?_, ?_⟩
  · dsimp only [Q]; rw [List.getElem_take]; exact h0
  · dsimp only [Q]; rw [List.getElem_take]
    rw [getElem_eq_of_idx_eq P (by rw [hQ_len]; omega) imin.isLt (by rw [hQ_len]; omega)]
    exact himin_T
  · intro i hi; rw [hQ_len] at hi
    dsimp only [Q]; rw [List.getElem_take, List.getElem_take]; exact hst i (by omega)
  · intro i hi; rw [hQ_len] at hi
    dsimp only [Q]; rw [List.getElem_take]
    exact himin_min ⟨i, by have := imin.isLt; omega⟩ (by dsimp; omega)

set_option maxHeartbeats 600000 in
/-- **McCuaig Lemma 30a / 32a in D(H, pm):**
Given a brace H (4 ≤ |U|), a PM pm, a target set T : U → Prop with at least 2 elements,
two distinct vertices u_a ≠ u_b outside T, and a DirPath Pa from u_a to some t_a ∈ T
(internally disjoint from T), there exist two vertex-disjoint DirPaths P' and Q from {u_a, u_b}
to T (internally disjoint from T) such that {P'[0], Q[0]} = {u_a, u_b} and P' ends at t_a! -/
lemma lemma32a_dirPaths {H : BipGraph U W} (hbr : H.IsBrace) (h4 : 4 ≤ Fintype.card U)
    (pm : U ≃ W) (T : U → Prop) [DecidablePred T]
    (hT2 : ∃ t₁ t₂, t₁ ≠ t₂ ∧ T t₁ ∧ T t₂)
    (u_a u_b : U) (huab : u_a ≠ u_b) (hua : ¬ T u_a) (hub : ¬ T u_b)
    (Pa : List U) (hPa_ne : Pa ≠ []) (hPa_nd : Pa.Nodup)
    (hPa_0 : Pa[0]'(List.length_pos_of_ne_nil hPa_ne) = u_a)
    (hPa_last : T (Pa[Pa.length - 1]'(by have := List.length_pos_of_ne_nil hPa_ne; omega)))
    (hPa_st : ∀ i (hi : i + 1 < Pa.length), H.adj (Pa[i]'(by omega)) (pm (Pa[i + 1]'hi)))
    (hPa_int : ∀ i (hi : i + 1 < Pa.length), ¬ T (Pa[i]'(by omega))) :
    ∃ (P' Q : List U) (hP'_ne : P' ≠ []) (hQ_ne : Q ≠ []),
      P'.Nodup ∧ Q.Nodup ∧
      ((P'[0]'(List.length_pos_of_ne_nil hP'_ne) = u_a ∧ Q[0]'(List.length_pos_of_ne_nil hQ_ne) = u_b) ∨
       (P'[0]'(List.length_pos_of_ne_nil hP'_ne) = u_b ∧ Q[0]'(List.length_pos_of_ne_nil hQ_ne) = u_a)) ∧
      P'[P'.length - 1]'(by have := List.length_pos_of_ne_nil hP'_ne; omega) =
        Pa[Pa.length - 1]'(by have := List.length_pos_of_ne_nil hPa_ne; omega) ∧
      T (Q[Q.length - 1]'(by have := List.length_pos_of_ne_nil hQ_ne; omega)) ∧
      (∀ i (hi : i + 1 < P'.length), H.adj (P'[i]'(by omega)) (pm (P'[i + 1]'hi))) ∧
      (∀ i (hi : i + 1 < Q.length), H.adj (Q[i]'(by omega)) (pm (Q[i + 1]'hi))) ∧
      (∀ i (hi : i + 1 < P'.length), ¬ T (P'[i]'(by omega))) ∧
      (∀ i (hi : i + 1 < Q.length), ¬ T (Q[i]'(by omega))) ∧
      (∀ i (hi : i + 1 < P'.length), ∀ j (hj : j + 1 < Q.length), P'[i]'(by omega) ≠ Q[j]'(by omega)) := by
  classical
  -- Apply exists_two_disjoint_dpaths_or_cut in reverse: from T_set to {u_a, u_b}?
  -- Wait: exists_two_disjoint_dpaths_or_cut takes Src, T_a, T_b!
  -- Here Src = T, E_rev u v := H.adj v (pm u), T_a := (· = u_a), T_b := (· = u_b)!
  -- A path from T to u_a in E_rev is a path from u_a to T in E!
  -- And vertex-disjointness of the two paths in E_rev gives vertex-disjoint paths Q₀ (u_a ⇝ T) and R₀ (u_b ⇝ T)!
  let E_rev : U → U → Prop := fun u v ↦ H.adj v (pm u)
  have hno_0cut : ∀ S : Finset U, (∀ v, T v → v ∈ S) → (∀ u ∈ S, ∀ v, E_rev u v → v ∈ S) →
      (∀ v ∈ S, v ≠ u_a) → False := by
    intro S hST hScl hSna
    rcases hT2 with ⟨t₁, t₂, ht12, ht1, ht2⟩
    have hS_ne : S.Nonempty := ⟨t₁, hST t₁ ht1⟩
    have hS_lt : S.card < Fintype.card U := by
      have hsub : S ⊆ Finset.univ.erase u_a := fun x hx ↦ Finset.mem_erase.mpr ⟨hSna x hx, Finset.mem_univ _⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hc; omega
    have hsub : nbrU H.dual (S.image pm) ⊆ S := by
      intro x hx; rcases (Finset.mem_filter.mp hx).2 with ⟨w, hw, hwx⟩
      rcases Finset.mem_image.mp hw with ⟨y, hyS, rfl⟩
      exact hScl y hyS x hwx
    have hcard_le : (nbrU H.dual (S.image pm)).card ≤ S.card := Finset.card_le_card hsub
    have hW_card : (S.image pm).card = S.card := Finset.card_image_of_injective S pm.injective
    by_cases hle2 : S.card + 2 ≤ Fintype.card W
    · have hbrS : (S.image pm).card + 2 ≤ (nbrU H.dual (S.image pm)).card :=
        (isBrace_dual hbr).2 (S.image pm) ⟨pm t₁, Finset.mem_image_of_mem pm (hST t₁ ht1)⟩ (by omega)
      omega
    · rw [← hbr.1] at hle2
      have hcard_eq : S.card + 1 = Fintype.card U := by omega
      have hbr_ua : ({u_a} : Finset U).card + 2 ≤ (nbrU H {u_a}).card :=
        hbr.2 {u_a} ⟨u_a, Finset.mem_singleton_self _⟩ (by rw [Finset.card_singleton]; omega)
      rw [Finset.card_singleton] at hbr_ua
      have hsub_ua : nbrU H {u_a} ⊆ {pm u_a} := by
        intro w hw; rcases (Finset.mem_filter.mp hw).2 with ⟨x, hx, hxw⟩
        rw [Finset.mem_singleton] at hx; rw [hx] at hxw
        by_contra hne; rw [Finset.mem_singleton] at hne
        have hy_ne : pm.symm w ≠ u_a := fun h ↦ hne (by rw [← h, Equiv.apply_symm_apply])
        have hyS : pm.symm w ∈ S := by
          by_contra hynot
          have hsub3 : S ⊆ (Finset.univ.erase u_a).erase (pm.symm w) := fun y hy ↦
            Finset.mem_erase.mpr ⟨fun h ↦ hynot (h ▸ hy), Finset.mem_erase.mpr ⟨hSna y hy, Finset.mem_univ _⟩⟩
          have hc := Finset.card_le_card hsub3
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hy_ne, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hc; omega
        exact hSna u_a (hScl (pm.symm w) hyS u_a (by simpa [E_rev] using hxw)) rfl
      have hle := Finset.card_le_card hsub_ua; rw [Finset.card_singleton] at hle; omega
  have hno_0cut_b : ∀ S : Finset U, (∀ v, T v → v ∈ S) → (∀ u ∈ S, ∀ v, E_rev u v → v ∈ S) →
      (∀ v ∈ S, v ≠ u_b) → False := by
    intro S hST hScl hSnb
    rcases hT2 with ⟨t₁, t₂, ht12, ht1, ht2⟩
    have hS_lt : S.card < Fintype.card U := by
      have hsub : S ⊆ Finset.univ.erase u_b := fun x hx ↦ Finset.mem_erase.mpr ⟨hSnb x hx, Finset.mem_univ _⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hc; omega
    have hsub : nbrU H.dual (S.image pm) ⊆ S := by
      intro x hx; rcases (Finset.mem_filter.mp hx).2 with ⟨w, hw, hwx⟩
      rcases Finset.mem_image.mp hw with ⟨y, hyS, rfl⟩
      exact hScl y hyS x hwx
    have hcard_le : (nbrU H.dual (S.image pm)).card ≤ S.card := Finset.card_le_card hsub
    have hW_card : (S.image pm).card = S.card := Finset.card_image_of_injective S pm.injective
    by_cases hle2 : S.card + 2 ≤ Fintype.card W
    · have hbrS : (S.image pm).card + 2 ≤ (nbrU H.dual (S.image pm)).card :=
        (isBrace_dual hbr).2 (S.image pm) ⟨pm t₁, Finset.mem_image_of_mem pm (hST t₁ ht1)⟩ (by omega)
      omega
    · rw [← hbr.1] at hle2
      have hcard_eq : S.card + 1 = Fintype.card U := by omega
      have hbr_ub : ({u_b} : Finset U).card + 2 ≤ (nbrU H {u_b}).card :=
        hbr.2 {u_b} ⟨u_b, Finset.mem_singleton_self _⟩ (by rw [Finset.card_singleton]; omega)
      rw [Finset.card_singleton] at hbr_ub
      have hsub_ub : nbrU H {u_b} ⊆ {pm u_b} := by
        intro w hw; rcases (Finset.mem_filter.mp hw).2 with ⟨x, hx, hxw⟩
        rw [Finset.mem_singleton] at hx; rw [hx] at hxw
        by_contra hne; rw [Finset.mem_singleton] at hne
        have hy_ne : pm.symm w ≠ u_b := fun h ↦ hne (by rw [← h, Equiv.apply_symm_apply])
        have hyS : pm.symm w ∈ S := by
          by_contra hynot
          have hsub3 : S ⊆ (Finset.univ.erase u_b).erase (pm.symm w) := fun y hy ↦
            Finset.mem_erase.mpr ⟨fun h ↦ hynot (h ▸ hy), Finset.mem_erase.mpr ⟨hSnb y hy, Finset.mem_univ _⟩⟩
          have hc := Finset.card_le_card hsub3
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hy_ne, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hc; omega
        exact hSnb u_b (hScl (pm.symm w) hyS u_b (by simpa [E_rev] using hxw)) rfl
      have hle := Finset.card_le_card hsub_ub; rw [Finset.card_singleton] at hle; omega
  have hno_1cut : ∀ (z : U) (S : Finset U), z ∉ S →
      (∀ v, T v → v ≠ z → v ∈ S) → (∀ u ∈ S, ∀ v, E_rev u v → v ∈ S ∨ v = z) →
      (∀ v ∈ S, v ≠ u_a ∧ v ≠ u_b) → False := by
    intro z S hzS hST hScl hSnab
    rcases hT2 with ⟨t₁, t₂, ht12, ht1, ht2⟩
    have hS_ne : S.Nonempty := by
      by_cases h1 : t₁ = z
      · exact ⟨t₂, hST t₂ ht2 (fun h ↦ ht12 (h1.trans h.symm))⟩
      · exact ⟨t₁, hST t₁ ht1 h1⟩
    have hS_le : S.card + 2 ≤ Fintype.card U := by
      have hsub : S ⊆ (Finset.univ.erase u_a).erase u_b := fun x hx ↦
        Finset.mem_erase.mpr ⟨(hSnab x hx).2, Finset.mem_erase.mpr ⟨(hSnab x hx).1, Finset.mem_univ _⟩⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huab.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hc; omega
    have hsub : nbrU H.dual (S.image pm) ⊆ insert z S := by
      intro x hx; rcases (Finset.mem_filter.mp hx).2 with ⟨w, hw, hwx⟩
      rcases Finset.mem_image.mp hw with ⟨y, hyS, rfl⟩
      rcases hScl y hyS x hwx with h1 | h2
      · exact Finset.mem_insert_of_mem h1
      · subst h2; exact Finset.mem_insert_self _ _
    have hcard_le : (nbrU H.dual (S.image pm)).card ≤ S.card + 1 :=
      (Finset.card_le_card hsub).trans (by rw [Finset.card_insert_of_notMem hzS])
    have hW_card : (S.image pm).card = S.card := Finset.card_image_of_injective S pm.injective
    have hbrS : (S.image pm).card + 2 ≤ (nbrU H.dual (S.image pm)).card :=
      (isBrace_dual hbr).2 (S.image pm) ⟨pm hS_ne.choose, Finset.mem_image_of_mem pm hS_ne.choose_spec⟩
        (by rw [hW_card, ← hbr.1]; exact hS_le)
    omega
  rcases exists_two_disjoint_dpaths_or_cut E_rev T (· = u_a) (· = u_b) with
    ⟨Ra, Rb, hRa_ne, hRa_nd, hRa_hd, hRa_lt, hRa_st, hRb_ne, hRb_nd, hRb_hd, hRb_lt, hRb_st, hRaRb⟩ |
    ⟨S, h1, h2, h3⟩ | ⟨S, h1, h2, h3⟩ | ⟨z, S, h0, h1, h2, h3⟩
  · -- Reverse Ra, Rb to get vertex-disjoint paths Q₀ (u_a ⇝ T) and R₀ (u_b ⇝ T), then truncate at first T!
    have hrev_trunc : ∀ (R : List U) (u : U), R ≠ [] → R.Nodup → (∀ h : R ≠ [], T (R.head h)) →
        (∀ h : R ≠ [], R.getLast h = u) → (∀ i (hi : i + 1 < R.length), E_rev (R[i]'(by omega)) (R[i + 1]'hi)) →
        ∃ (Q : List U) (hQ_ne : Q ≠ []), Q.Nodup ∧ Q[0]'(List.length_pos_of_ne_nil hQ_ne) = u ∧
          T (Q[Q.length - 1]'(by have := List.length_pos_of_ne_nil hQ_ne; omega)) ∧
          (∀ i (hi : i + 1 < Q.length), H.adj (Q[i]'(by omega)) (pm (Q[i + 1]'hi))) ∧
          (∀ i (hi : i + 1 < Q.length), ¬ T (Q[i]'(by omega))) ∧
          (∀ x ∈ Q, x ∈ R) := by
      intro R u hR_ne hR_nd hR_hd hR_lt hR_st
      let R' := R.reverse
      have hR'_ne : R' ≠ [] := by simp [R', hR_ne]
      have hR'_nd : R'.Nodup := List.nodup_reverse.mpr hR_nd
      have hR'_len : R'.length = R.length := List.length_reverse
      have hR'_0 : R'[0]'(List.length_pos_of_ne_nil hR'_ne) = u := by
        dsimp only [R']; rw [List.getElem_reverse]; simpa [List.getLast_eq_getElem] using hR_lt hR_ne
      have hR'_last : T (R'[R'.length - 1]'(by have := List.length_pos_of_ne_nil hR'_ne; omega)) := by
        dsimp only [R']; rw [List.getElem_reverse]
        have heq : R.length - 1 - (R.reverse.length - 1) = 0 := by rw [List.length_reverse]; omega
        rw [getElem_eq_of_idx_eq R (by have := List.length_pos_of_ne_nil hR_ne; rw [List.length_reverse]; omega) (List.length_pos_of_ne_nil hR_ne) heq]
        simpa [List.head_eq_getElem_zero] using hR_hd hR_ne
      have hR'_st : ∀ i (hi : i + 1 < R'.length), H.adj (R'[i]'(by omega)) (pm (R'[i + 1]'hi)) := by
        intro i hi; dsimp only [R']; rw [List.getElem_reverse, List.getElem_reverse]
        have hidx : R.length - 1 - (i + 1) + 1 = R.length - 1 - i := by rw [List.length_reverse] at hi; omega
        have hst' := hR_st (R.length - 1 - (i + 1)) (by rw [List.length_reverse] at hi; omega)
        simpa [E_rev, hidx] using hst'
      have hex_i : ∃ i : Fin R'.length, T (R'[i.val]'i.isLt) :=
        ⟨⟨R'.length - 1, by have := List.length_pos_of_ne_nil hR'_ne; omega⟩, hR'_last⟩
      let imin : Fin R'.length := Fin.find (fun i : Fin R'.length ↦ T (R'[i.val]'i.isLt)) hex_i
      have himin_T : T (R'[imin.val]'imin.isLt) := Fin.find_spec (p := fun i : Fin R'.length ↦ T (R'[i.val]'i.isLt)) hex_i
      have himin_min : ∀ j : Fin R'.length, j.val < imin.val → ¬ T (R'[j.val]'j.isLt) := fun j hj ↦
        Fin.find_min (p := fun i : Fin R'.length ↦ T (R'[i.val]'i.isLt)) hex_i hj
      let Q := R'.take (imin.val + 1)
      have hQ_len : Q.length = imin.val + 1 := List.length_take_of_le (by omega)
      have hQ_ne : Q ≠ [] := by intro h; have := congrArg List.length h; rw [hQ_len] at this; simp at this
      refine ⟨Q, hQ_ne, hR'_nd.take, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [Q]; rw [List.getElem_take]; exact hR'_0
      · dsimp only [Q]; rw [List.getElem_take]
        rw [getElem_eq_of_idx_eq R' (by rw [hQ_len]; omega) imin.isLt (by rw [hQ_len]; omega)]; exact himin_T
      · intro i hi; rw [hQ_len] at hi; dsimp only [Q]; rw [List.getElem_take, List.getElem_take]; exact hR'_st i (by omega)
      · intro i hi; rw [hQ_len] at hi; dsimp only [Q]; rw [List.getElem_take]; exact himin_min ⟨i, by have := imin.isLt; omega⟩ (by dsimp; omega)
      · intro x hx; exact List.mem_reverse.mp (List.mem_of_mem_take hx)
    obtain ⟨Q₀, hQ0_ne, hQ0_nd, hQ0_0, hQ0_last, hQ0_st, hQ0_int, hQ0_sub⟩ :=
      hrev_trunc Ra u_a hRa_ne hRa_nd hRa_hd hRa_lt hRa_st
    obtain ⟨R₀, hR0_ne, hR0_nd, hR0_0, hR0_last, hR0_st, hR0_int, hR0_sub⟩ :=
      hrev_trunc Rb u_b hRb_ne hRb_nd hRb_hd hRb_lt hRb_st
    have hQ0R0 : ∀ x ∈ Q₀, x ∉ R₀ := fun x h1 h2 ↦ hRaRb x (hQ0_sub x h1) (hR0_sub x h2)
    -- Lemma 30a splicing: find the LAST index imax of Pa (with imax < Pa.length - 1) such that Pa[imax] ∈ Q₀ ∪ R₀!
    have hPa_len2 : 2 ≤ Pa.length := by
      have hpos : 0 < Pa.length := List.length_pos_of_ne_nil hPa_ne
      by_contra hlt; have h1 : Pa.length = 1 := by omega
      have : Pa[Pa.length - 1]'(by omega) = u_a := by simpa [h1] using hPa_0
      exact hua (this ▸ hPa_last)
    let hit : Fin (Pa.length - 1) → Prop := fun i ↦
      Pa[i.val]'(by omega) ∈ Q₀ ∨ Pa[i.val]'(by omega) ∈ R₀
    have hhit0 : hit ⟨0, by omega⟩ := Or.inl (by rw [hPa_0, ← hQ0_0]; exact List.getElem_mem _)
    let S_hit : Finset (Fin (Pa.length - 1)) := Finset.univ.filter hit
    have hShit_ne : S_hit.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhit0⟩⟩
    let imax : Fin (Pa.length - 1) := S_hit.max' hShit_ne
    have himax_hit : hit imax := (Finset.mem_filter.mp (Finset.max'_mem S_hit hShit_ne)).2
    have himax_max : ∀ j : Fin (Pa.length - 1), imax.val < j.val → ¬ hit j := fun j hj hhitj ↦ by
      have hle := Finset.le_max' S_hit j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhitj⟩)
      exact absurd hle (not_le.mpr hj)
    -- Helper to splice whichever of (Q₀, R₀) contains Pa[imax] with Pa.drop (imax + 1)!
    have hsplice : ∀ (Ph Po : List U) (hPh_ne : Ph ≠ []) (hPo_ne : Po ≠ []),
        Ph.Nodup → Po.Nodup →
        ((Ph[0]'(List.length_pos_of_ne_nil hPh_ne) = u_a ∧ Po[0]'(List.length_pos_of_ne_nil hPo_ne) = u_b) ∨
         (Ph[0]'(List.length_pos_of_ne_nil hPh_ne) = u_b ∧ Po[0]'(List.length_pos_of_ne_nil hPo_ne) = u_a)) →
        T (Ph[Ph.length - 1]'(by have := List.length_pos_of_ne_nil hPh_ne; omega)) →
        T (Po[Po.length - 1]'(by have := List.length_pos_of_ne_nil hPo_ne; omega)) →
        (∀ i (hi : i + 1 < Ph.length), H.adj (Ph[i]'(by omega)) (pm (Ph[i + 1]'hi))) →
        (∀ i (hi : i + 1 < Po.length), H.adj (Po[i]'(by omega)) (pm (Po[i + 1]'hi))) →
        (∀ i (hi : i + 1 < Ph.length), ¬ T (Ph[i]'(by omega))) →
        (∀ i (hi : i + 1 < Po.length), ¬ T (Po[i]'(by omega))) →
        (∀ x ∈ Ph, x ∉ Po) →
        Pa[imax.val]'(by omega) ∈ Ph →
        (∀ j (hj : j + 1 < Pa.length), imax.val < j → Pa[j]'(by omega) ∉ Ph ∧ Pa[j]'(by omega) ∉ Po) →
        ∃ (P' Q : List U) (hP'_ne : P' ≠ []) (hQ_ne : Q ≠ []),
          P'.Nodup ∧ Q.Nodup ∧
          ((P'[0]'(List.length_pos_of_ne_nil hP'_ne) = u_a ∧ Q[0]'(List.length_pos_of_ne_nil hQ_ne) = u_b) ∨
           (P'[0]'(List.length_pos_of_ne_nil hP'_ne) = u_b ∧ Q[0]'(List.length_pos_of_ne_nil hQ_ne) = u_a)) ∧
          P'[P'.length - 1]'(by have := List.length_pos_of_ne_nil hP'_ne; omega) =
            Pa[Pa.length - 1]'(by have := List.length_pos_of_ne_nil hPa_ne; omega) ∧
          T (Q[Q.length - 1]'(by have := List.length_pos_of_ne_nil hQ_ne; omega)) ∧
          (∀ i (hi : i + 1 < P'.length), H.adj (P'[i]'(by omega)) (pm (P'[i + 1]'hi))) ∧
          (∀ i (hi : i + 1 < Q.length), H.adj (Q[i]'(by omega)) (pm (Q[i + 1]'hi))) ∧
          (∀ i (hi : i + 1 < P'.length), ¬ T (P'[i]'(by omega))) ∧
          (∀ i (hi : i + 1 < Q.length), ¬ T (Q[i]'(by omega))) ∧
          (∀ i (hi : i + 1 < P'.length), ∀ j (hj : j + 1 < Q.length), P'[i]'(by omega) ≠ Q[j]'(by omega)) := by
      intro Ph Po hPh_ne hPo_ne hPh_nd hPo_nd h0s hPh_last hPo_last hPh_st hPo_st hPh_int hPo_int hPhPo hmem hgt
      let q := Pa[imax.val]'(by omega)
      let idx := Ph.idxOf q
      have hidx : idx < Ph.length := List.idxOf_lt_length_of_mem hmem
      have hget : Ph[idx]'hidx = q := List.getElem_idxOf hidx
      have hidx_lt : idx + 1 < Ph.length := by
        by_contra hge
        have hlast_eq : idx = Ph.length - 1 := by omega
        have hTq : T q := by rw [← hget, getElem_eq_of_idx_eq Ph hidx (by omega) hlast_eq]; exact hPh_last
        exact hPa_int imax.val (by omega) hTq
      let P' := Ph.take (idx + 1) ++ Pa.drop (imax.val + 1)
      have htake_len : (Ph.take (idx + 1)).length = idx + 1 := List.length_take_of_le (by omega)
      have hdrop_len : (Pa.drop (imax.val + 1)).length = Pa.length - (imax.val + 1) := List.length_drop
      have hdrop_pos : 0 < (Pa.drop (imax.val + 1)).length := by rw [hdrop_len]; omega
      have hP'_len : P'.length = idx + 1 + (Pa.length - (imax.val + 1)) := by
        simp [P', htake_len, hdrop_len]
      have hP'_ne : P' ≠ [] := by intro h; have h0 := congrArg List.length h; simp only [List.length_nil] at h0; rw [hP'_len] at h0; omega
      have hP'_nd : P'.Nodup := by
        rw [List.nodup_append]
        refine ⟨hPh_nd.take, hPa_nd.drop, ?_⟩
        intro a ha b hb heq; subst heq
        rcases List.mem_iff_getElem.mp hb with ⟨k, hk, rfl⟩
        rw [hdrop_len] at hk; rw [List.getElem_drop] at ha
        by_cases hk_last : imax.val + 1 + k < Pa.length - 1
        · exact (hgt (imax.val + 1 + k) (by omega) (by omega)).1 (List.mem_of_mem_take ha)
        · have hk_eq : imax.val + 1 + k = Pa.length - 1 := by omega
          have hTb : T (Pa[imax.val + 1 + k]'(by omega)) := by
            rw [getElem_eq_of_idx_eq Pa (by omega) (by omega) hk_eq]; exact hPa_last
          rcases List.mem_iff_getElem.mp ha with ⟨m, hm, hmeq⟩
          rw [htake_len] at hm; rw [List.getElem_take] at hmeq
          by_cases hm_lt : m < idx
          · exact hPh_int m (by omega) (hmeq ▸ hTb)
          · have hm_eq : m = idx := by omega
            have hq : Ph[m]'(by omega) = q := by rw [getElem_eq_of_idx_eq Ph (by omega) hidx hm_eq, hget]
            exact hPa_int imax.val (by omega) (hq ▸ hmeq ▸ hTb)
      refine ⟨P', Po, hP'_ne, hPo_ne, hP'_nd, hPo_nd, ?_, ?_, hPo_last, ?_, hPo_st, ?_, hPo_int, ?_⟩
      · have hP'_0 : P'[0]'(List.length_pos_of_ne_nil hP'_ne) = Ph[0]'(List.length_pos_of_ne_nil hPh_ne) := by
          dsimp only [P']; rw [List.getElem_append_left (by rw [htake_len]; omega), List.getElem_take]
        rw [hP'_0]; exact h0s
      · dsimp only [P']
        rw [List.getElem_append_right (by rw [htake_len, hP'_len]; omega), List.getElem_drop]
        exact getElem_eq_of_idx_eq Pa (by rw [htake_len, hP'_len]; omega) (by omega) (by rw [htake_len, hP'_len]; omega)
      · intro i hi; rw [hP'_len] at hi
        by_cases h1 : i + 1 < idx + 1
        · dsimp only [P']
          rw [List.getElem_append_left (by rw [htake_len]; omega), List.getElem_append_left (by rw [htake_len]; omega),
              List.getElem_take, List.getElem_take]
          exact hPh_st i (by omega)
        · by_cases h2 : i = idx
          · dsimp only [P']
            rw [List.getElem_append_left (by rw [htake_len]; omega), List.getElem_append_right (by rw [htake_len]; omega),
                List.getElem_take, List.getElem_drop]
            have hs : i + 1 - (Ph.take (idx + 1)).length = 0 := by rw [htake_len]; omega
            simp only [hs, Nat.add_zero]
            rw [getElem_eq_of_idx_eq Ph (by omega) hidx h2, hget]
            exact hPa_st imax.val (by omega)
          · dsimp only [P']
            rw [List.getElem_append_right (by rw [htake_len]; omega), List.getElem_append_right (by rw [htake_len]; omega),
                List.getElem_drop, List.getElem_drop]
            have himax_lt : imax.val < Pa.length - 1 := imax.isLt
            have hst := hPa_st (imax.val + 1 + (i - (idx + 1))) (by omega)
            have heq1 : imax.val + 1 + (i - (Ph.take (idx + 1)).length) = imax.val + 1 + (i - (idx + 1)) := by rw [htake_len]
            have heq2 : imax.val + 1 + (i + 1 - (Ph.take (idx + 1)).length) = imax.val + 1 + (i - (idx + 1)) + 1 := by rw [htake_len]; omega
            rw [getElem_eq_of_idx_eq Pa (by rw [heq1]; omega) (by omega) heq1,
                getElem_eq_of_idx_eq Pa (by rw [heq2]; omega) (by omega) heq2]
            exact hst
      · intro i hi; rw [hP'_len] at hi
        by_cases h1 : i < idx + 1
        · dsimp only [P']; rw [List.getElem_append_left (by rw [htake_len]; omega), List.getElem_take]
          by_cases hlt : i < idx
          · exact hPh_int i (by omega)
          · have heq : i = idx := by omega
            rw [getElem_eq_of_idx_eq Ph (by omega) hidx heq, hget]
            exact hPa_int imax.val (by omega)
        · dsimp only [P']; rw [List.getElem_append_right (by rw [htake_len]; omega), List.getElem_drop]
          exact hPa_int (imax.val + 1 + (i - (Ph.take (idx + 1)).length)) (by rw [htake_len]; omega)
      · intro i hi j hj heq
        rw [hP'_len] at hi
        by_cases h1 : i < idx + 1
        · dsimp only [P'] at heq
          rw [List.getElem_append_left (by rw [htake_len]; omega), List.getElem_take] at heq
          exact hPhPo (Ph[i]'(by omega)) (List.getElem_mem (by omega)) (by rw [heq]; exact List.getElem_mem (by omega))
        · dsimp only [P'] at heq
          rw [List.getElem_append_right (by rw [htake_len]; omega), List.getElem_drop] at heq
          exact (hgt (imax.val + 1 + (i - (Ph.take (idx + 1)).length)) (by rw [htake_len]; omega) (by omega)).2
            (by rw [heq]; exact List.getElem_mem (by omega))
    -- Wait: hsplice needed hidx_lt : idx + 1 < Ph.length, which holds because T Ph[Ph.length-1] and ¬ T q!
    -- Let's make sure hsplice gets hPh_last as well!
    rcases himax_hit with hQ_in | hR_in
    · exact hsplice Q₀ R₀ hQ0_ne hR0_ne hQ0_nd hR0_nd (Or.inl ⟨hQ0_0, hR0_0⟩) hQ0_last hR0_last hQ0_st hR0_st hQ0_int hR0_int hQ0R0 hQ_in
        (fun j hj hlt ↦ ⟨fun h ↦ himax_max ⟨j, by omega⟩ hlt (Or.inl h), fun h ↦ himax_max ⟨j, by omega⟩ hlt (Or.inr h)⟩)
    · exact hsplice R₀ Q₀ hR0_ne hQ0_ne hR0_nd hQ0_nd (Or.inr ⟨hR0_0, hQ0_0⟩) hR0_last hQ0_last hR0_st hQ0_st hR0_int hQ0_int
        (fun x h1 h2 ↦ hQ0R0 x h2 h1) hR_in
        (fun j hj hlt ↦ ⟨fun h ↦ himax_max ⟨j, by omega⟩ hlt (Or.inr h), fun h ↦ himax_max ⟨j, by omega⟩ hlt (Or.inl h)⟩)
  · exact False.elim (hno_0cut S h1 h2 h3)
  · exact False.elim (hno_0cut_b S h1 h2 h3)
  · exact False.elim (hno_1cut z S h0 h1 h2 h3)

/-! ### Chunk 2: Directed-Cycle Flipping for RawH32_DE (dirB → dirA, C_top flip) -/

/-- Forward segment of a flipped directed cycle C gives a MatchedChain H pm' C[a] (pm C[b]). -/
lemma matchedChain_of_cycPerm_seg {H : BipGraph U W} (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    (C : List U) (hnd : C.Nodup) (hne : C ≠ [])
    {a b : ℕ} (hab : a < b) (hb : b < C.length) :
    MatchedChain H ((cycPerm C hnd hne).trans pm) (C[a]'(by omega)) (pm (C[b]'hb))
      ((C.drop (a + 1)).take (b - a - 1)) := by
  have hCpos : 0 < C.length := List.length_pos_of_ne_nil hne
  let pm' := (cycPerm C hnd hne).trans pm
  let L := (C.drop (a + 1)).take (b - a - 1)
  have hL_len : L.length = b - a - 1 := by simp only [L, List.length_take, List.length_drop]; omega
  have hL_get : ∀ i (hi : i < L.length), L[i]'hi = C[a + 1 + i]'(by rw [hL_len] at hi; omega) := by
    intro i hi; dsimp only [L]; rw [List.getElem_take, List.getElem_drop]
  have hpm'_at : ∀ k (hk : k < C.length), pm' (C[k]'hk) = pm (C[(k + 1) % C.length]'(Nat.mod_lt _ hCpos)) := by
    intro k hk; simp [pm', cycPerm_getElem C hnd hne k hk]
  refine ⟨hnd.drop.take, ?_, ?_, ?_, ?_⟩
  · intro h0; rw [hL_len] at h0; rw [hpm'_at a (by omega)]
    congr 1; exact getElem_eq_of_idx_eq C _ hb (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  · intro hpos; rw [hL_get 0 hpos, hpm'_at a (by omega)]; rw [hL_len] at hpos
    convert hpm (C[a + 1 + 0]'(by omega)) using 2
    exact getElem_eq_of_idx_eq C _ _ (by rw [Nat.mod_eq_of_lt (by omega)])
  · intro k hk; have hk' : k + 1 < b - a - 1 := by rwa [hL_len] at hk
    rw [hL_get (k + 1) hk, hL_get k (by omega), hpm'_at (a + 1 + k) (by omega)]
    convert hpm (C[a + 1 + (k + 1)]'(by omega)) using 2
    exact getElem_eq_of_idx_eq C _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  · intro hpos; have hpos' : 0 < b - a - 1 := by rwa [hL_len] at hpos
    rw [hL_get (L.length - 1) (by omega), hpm'_at (a + 1 + (L.length - 1)) (by rw [hL_len]; omega)]
    congr 1; exact getElem_eq_of_idx_eq C _ hb (by rw [hL_len, Nat.mod_eq_of_lt (by omega)]; omega)

/-- Wrap-around forward segment of a flipped directed cycle C gives MatchedChain H pm' C[a] (pm C[0]). -/
lemma matchedChain_of_cycPerm_wrap {H : BipGraph U W} (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    (C : List U) (hnd : C.Nodup) (hne : C ≠ [])
    {a : ℕ} (ha : a < C.length) :
    MatchedChain H ((cycPerm C hnd hne).trans pm) (C[a]'ha) (pm (C[0]'(List.length_pos_of_ne_nil hne)))
      (C.drop (a + 1)) := by
  have hCpos : 0 < C.length := List.length_pos_of_ne_nil hne
  let pm' := (cycPerm C hnd hne).trans pm
  let L := C.drop (a + 1)
  have hL_len : L.length = C.length - (a + 1) := List.length_drop
  have hL_get : ∀ i (hi : i < L.length), L[i]'hi = C[a + 1 + i]'(by rw [hL_len] at hi; omega) := by
    intro i hi; dsimp only [L]; rw [List.getElem_drop]
  have hpm'_at : ∀ k (hk : k < C.length), pm' (C[k]'hk) = pm (C[(k + 1) % C.length]'(Nat.mod_lt _ hCpos)) := by
    intro k hk; simp [pm', cycPerm_getElem C hnd hne k hk]
  refine ⟨hnd.drop, ?_, ?_, ?_, ?_⟩
  · intro h0; rw [hL_len] at h0; rw [hpm'_at a ha]
    congr 1; exact getElem_eq_of_idx_eq C _ hCpos (by rw [show a + 1 = C.length by omega, Nat.mod_self])
  · intro hpos; rw [hL_get 0 hpos, hpm'_at a ha]; rw [hL_len] at hpos
    convert hpm (C[a + 1 + 0]'(by omega)) using 2
    exact getElem_eq_of_idx_eq C _ _ (by rw [Nat.mod_eq_of_lt (by omega)])
  · intro k hk; have hk' : k + 1 < C.length - (a + 1) := by rwa [hL_len] at hk
    rw [hL_get (k + 1) hk, hL_get k (by omega), hpm'_at (a + 1 + k) (by omega)]
    convert hpm (C[a + 1 + (k + 1)]'(by omega)) using 2
    exact getElem_eq_of_idx_eq C _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  · intro hpos; have hpos' : 0 < C.length - (a + 1) := by rwa [hL_len] at hpos
    rw [hL_get (L.length - 1) (by omega), hpm'_at (a + 1 + (L.length - 1)) (by rw [hL_len]; omega)]
    congr 1; exact getElem_eq_of_idx_eq C _ hCpos
      (by rw [hL_len, show a + 1 + (C.length - (a + 1) - 1) + 1 = C.length by omega, Nat.mod_self])

/-- Backward segment of a flipped directed cycle C gives an AltChain H pm' C[b] (pm' C[a]). -/
lemma altChain_of_cycPerm_seg {H : BipGraph U W} (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    (C : List U) (hnd : C.Nodup) (hne : C ≠ [])
    {a b : ℕ} (hab : a < b) (hb : b < C.length) :
    AltChain H ((cycPerm C hnd hne).trans pm) (C[b]'hb) (((cycPerm C hnd hne).trans pm) (C[a]'(by omega)))
      (((C.drop (a + 1)).take (b - a - 1)).reverse) := by
  have hCpos : 0 < C.length := List.length_pos_of_ne_nil hne
  let pm' := (cycPerm C hnd hne).trans pm
  let L := ((C.drop (a + 1)).take (b - a - 1)).reverse
  have hL_len : L.length = b - a - 1 := by simp only [L, List.length_reverse, List.length_take, List.length_drop]; omega
  have hL_get : ∀ i (hi : i < L.length), L[i]'hi = C[b - 1 - i]'(by rw [hL_len] at hi; omega) := by
    intro i hi; dsimp only [L]; rw [List.getElem_reverse, List.getElem_take, List.getElem_drop]
    have hhi : i < b - a - 1 := by rwa [hL_len] at hi
    exact getElem_eq_of_idx_eq C (by simp [List.length_take, List.length_drop]; omega) (by omega)
      (by simp [List.length_take, List.length_drop]; omega)
  have hpm'_at : ∀ k (hk : k < C.length), pm' (C[k]'hk) = pm (C[(k + 1) % C.length]'(Nat.mod_lt _ hCpos)) := by
    intro k hk; simp [pm', cycPerm_getElem C hnd hne k hk]
  refine ⟨List.nodup_reverse.mpr hnd.drop.take, ?_, ?_, ?_, ?_⟩
  · intro h0; rw [hL_len] at h0; rw [hpm'_at a (by omega)]
    convert hpm (C[b]'hb) using 2
    exact getElem_eq_of_idx_eq C _ hb (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  · intro hpos; rw [hL_get 0 hpos, hpm'_at (b - 1 - 0) (by rw [hL_len] at hpos; omega)]; rw [hL_len] at hpos
    convert hpm (C[b]'hb) using 2
    exact getElem_eq_of_idx_eq C _ hb (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  · intro k hk; have hk' : k + 1 < b - a - 1 := by rwa [hL_len] at hk
    rw [hL_get k (by omega), hL_get (k + 1) hk, hpm'_at (b - 1 - (k + 1)) (by omega)]
    convert hpm (C[b - 1 - k]'(by omega)) using 2
    exact getElem_eq_of_idx_eq C _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  · intro hpos; have hLpos : 0 < b - a - 1 := by rwa [hL_len] at hpos
    rw [hL_get (L.length - 1) (by omega), hpm'_at a (by omega)]
    convert hpm (C[b - 1 - (L.length - 1)]'(by rw [hL_len]; omega)) using 2
    exact getElem_eq_of_idx_eq C _ _ (by rw [hL_len, Nat.mod_eq_of_lt (by omega)]; omega)

/-- Wrap-around backward segment of a flipped directed cycle C gives AltChain H pm' C[0] (pm' C[a]). -/
lemma altChain_of_cycPerm_wrap {H : BipGraph U W} (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    (C : List U) (hnd : C.Nodup) (hne : C ≠ [])
    {a : ℕ} (ha : a < C.length) :
    AltChain H ((cycPerm C hnd hne).trans pm) (C[0]'(List.length_pos_of_ne_nil hne)) (((cycPerm C hnd hne).trans pm) (C[a]'ha))
      ((C.drop (a + 1)).reverse) := by
  have hCpos : 0 < C.length := List.length_pos_of_ne_nil hne
  let pm' := (cycPerm C hnd hne).trans pm
  let L := (C.drop (a + 1)).reverse
  have hL_len : L.length = C.length - (a + 1) := by simp [L]
  have hL_get : ∀ i (hi : i < L.length), L[i]'hi = C[C.length - 1 - i]'(by rw [hL_len] at hi; omega) := by
    intro i hi; dsimp only [L]; rw [List.getElem_reverse, List.getElem_drop]
    have hhi : i < C.length - (a + 1) := by rwa [hL_len] at hi
    exact getElem_eq_of_idx_eq C (by simp [List.length_drop]; omega) (by omega)
      (by simp [List.length_drop]; omega)
  have hpm'_at : ∀ k (hk : k < C.length), pm' (C[k]'hk) = pm (C[(k + 1) % C.length]'(Nat.mod_lt _ hCpos)) := by
    intro k hk; simp [pm', cycPerm_getElem C hnd hne k hk]
  refine ⟨List.nodup_reverse.mpr hnd.drop, ?_, ?_, ?_, ?_⟩
  · intro h0; rw [hL_len] at h0; rw [hpm'_at a ha]
    convert hpm (C[0]'hCpos) using 2
    exact getElem_eq_of_idx_eq C _ hCpos (by rw [show a + 1 = C.length by omega, Nat.mod_self])
  · intro hpos; rw [hL_get 0 hpos, hpm'_at (C.length - 1 - 0) (by rw [hL_len] at hpos; omega)]; rw [hL_len] at hpos
    convert hpm (C[0]'hCpos) using 2
    exact getElem_eq_of_idx_eq C _ hCpos (by rw [show C.length - 1 - 0 + 1 = C.length by omega, Nat.mod_self])
  · intro k hk; have hk' : k + 1 < C.length - (a + 1) := by rwa [hL_len] at hk
    rw [hL_get k (by omega), hL_get (k + 1) hk, hpm'_at (C.length - 1 - (k + 1)) (by omega)]
    convert hpm (C[C.length - 1 - k]'(by omega)) using 2
    exact getElem_eq_of_idx_eq C _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  · intro hpos; have hLpos : 0 < C.length - (a + 1) := by rwa [hL_len] at hpos
    rw [hL_get (L.length - 1) (by omega), hpm'_at a ha]
    convert hpm (C[C.length - 1 - (L.length - 1)]'(by rw [hL_len]; omega)) using 2
    exact getElem_eq_of_idx_eq C _ _ (by rw [hL_len, Nat.mod_eq_of_lt (by omega)]; omega)

/-- Clean dirA-only RawH32_DE with L02 = [] and L01 = [] (so pm v₀ = z₂ and H.adj v₀ z₁). -/
structure RawH32A (H : BipGraph U W) (v₁ v₀ : U) where
  pm : U ≃ W
  hpm : ∀ u, H.adj u (pm u)
  u_b : U
  hub0 : u_b ≠ v₀
  hub1 : u_b ≠ v₁
  z₁ : W
  z₂ : W
  hz12 : z₁ ≠ z₂
  h02 : pm v₀ = z₂
  h01 : H.adj v₀ z₁
  P1 : List U
  P2 : List U
  Lu1 : List U
  Lu2 : List U
  Pmid : List U
  hP1 : MatchedChain H pm v₁ z₁ P1
  hP2 : AltChain H pm v₁ z₂ P2
  hLu1 : AltChain H pm u_b z₁ Lu1
  hLu2 : AltChain H pm u_b z₂ Lu2
  hPmid : AltChain H pm v₁ (pm u_b) Pmid
  hav : ∀ L ∈ [P1, P2, Lu1, Lu2, Pmid], ∀ u ∈ L, u ≠ v₀ ∧ u ≠ v₁ ∧ u ≠ u_b
  hdisj : ∀ (a b : Fin 5), a ≠ b →
    ∀ u ∈ ([P1, P2, Lu1, Lu2, Pmid].get a), u ∉ ([P1, P2, Lu1, Lu2, Pmid].get b)

set_option maxHeartbeats 800000 in
/-- Convert any RawH32_DE (dirA or dirB) to a RawH32A! -/
noncomputable def rawH32_to_dirA {H : BipGraph U W} {v₁ v₀ : U} (hv10 : v₁ ≠ v₀)
    (R : RawH32_DE H v₁ v₀) : RawH32A H v₁ v₀ := by
  classical
  have h02' : R.pm v₀ = R.z₂ := R.h02.empty_eq (by rw [R.hL02_nil]; rfl)
  have h01' : H.adj v₀ R.z₁ := R.h01.empty_adj (by rw [R.hL01_nil]; rfl)
  have hav5 : ∀ L ∈ [R.P1, R.P2, R.Lu1, R.Lu2, R.Pmid], ∀ u ∈ L, u ≠ v₀ ∧ u ≠ v₁ ∧ u ≠ R.u_b := fun L hL u hu ↦
    R.hav L (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hL ⊢; tauto) u hu
  have hdisj5 : ∀ (a b : Fin 5), a ≠ b →
      ∀ u ∈ ([R.P1, R.P2, R.Lu1, R.Lu2, R.Pmid].get a), u ∉ ([R.P1, R.P2, R.Lu1, R.Lu2, R.Pmid].get b) := by
    intro a b hab u hu
    have hab7 : (⟨a.val + 2, by omega⟩ : Fin 7) ≠ ⟨b.val + 2, by omega⟩ := fun h ↦ hab (Fin.ext (by simpa using congrArg Fin.val h))
    have h7 := R.hdisj ⟨a.val + 2, by omega⟩ ⟨b.val + 2, by omega⟩ hab7 u
    fin_cases a <;> fin_cases b <;> exact h7 hu
  exact if hA : MatchedChain H R.pm v₁ R.z₁ R.P1 ∧ AltChain H R.pm R.u_b R.z₁ R.Lu1 ∧ AltChain H R.pm v₁ (R.pm R.u_b) R.Pmid then
    { pm := R.pm, hpm := R.hpm, u_b := R.u_b, hub0 := R.hub0, hub1 := R.hub1
      z₁ := R.z₁, z₂ := R.z₂, hz12 := R.hz12, h02 := h02', h01 := h01'
      P1 := R.P1, P2 := R.P2, Lu1 := R.Lu1, Lu2 := R.Lu2, Pmid := R.Pmid
      hP1 := hA.1, hP2 := R.hP2, hLu1 := hA.2.1, hLu2 := R.hLu2, hPmid := hA.2.2
      hav := hav5, hdisj := hdisj5 }
  else by
    have hB : AltChain H R.pm v₁ R.z₁ R.P1 ∧ MatchedChain H R.pm R.u_b R.z₁ R.Lu1 ∧ AltChain H R.pm R.u_b (R.pm v₁) R.Pmid :=
      R.hdir.resolve_left hA
    rcases hB with ⟨hP1, hLu1, hPmid⟩
    let C : List U := (R.u_b :: R.Pmid) ++ (v₁ :: R.P1) ++ R.Lu1.reverse
    have hC_ne : C ≠ [] := by simp [C]
    have hC_len : C.length = 1 + R.Pmid.length + 1 + R.P1.length + R.Lu1.length := by simp [C]; omega
    have hCpos : 0 < C.length := by omega
    have hC_nd : C.Nodup := by
      simp only [C, List.nodup_append, List.nodup_cons, List.nodup_reverse]
      refine ⟨⟨⟨fun h ↦ (hav5 R.Pmid (by simp) R.u_b h).2.2 rfl, hPmid.nodup⟩,
              ⟨fun h ↦ (hav5 R.P1 (by simp) v₁ h).2.1 rfl, hP1.nodup⟩, ?_⟩, hLu1.nodup, ?_⟩
      · intro x hx y hy heq; subst heq
        rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with h | hy'
        · exact R.hub1 h
        · exact (hav5 R.P1 (by simp) R.u_b hy').2.2 rfl
        · exact (hav5 R.Pmid (by simp) x hx').2.1 h
        · exact hdisj5 4 0 (by decide) x hx' hy'
      · intro x hx y hy heq; subst heq
        have hy' := List.mem_reverse.mp hy
        rcases List.mem_append.mp hx with h1 | h2
        · rcases List.mem_cons.mp h1 with rfl | hx'
          · exact (hav5 R.Lu1 (by simp) R.u_b hy').2.2 rfl
          · exact hdisj5 4 2 (by decide) x hx' hy'
        · rcases List.mem_cons.mp h2 with h | hx'
          · exact (hav5 R.Lu1 (by simp) x hy').2.1 h
          · exact hdisj5 0 2 (by decide) x hx' hy'
    have hC_0 : C[0]'hCpos = R.u_b := by simp [C]
    have hC_Pmid : ∀ i (hi : i < R.Pmid.length), C[1 + i]'(by omega) = R.Pmid[i]'hi := by
      intro i hi; dsimp only [C]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
      simp [Nat.add_comm]
    have hC_v1 : C[1 + R.Pmid.length]'(by omega) = v₁ := by
      dsimp only [C]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
      have hsub : 1 + R.Pmid.length - (R.u_b :: R.Pmid).length = 0 := by simp; omega
      simp only [hsub, List.getElem_cons_zero]
    have hC_P1 : ∀ i (hi : i < R.P1.length), C[1 + R.Pmid.length + 1 + i]'(by omega) = R.P1[i]'hi := by
      intro i hi; dsimp only [C]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
      have hsub : 1 + R.Pmid.length + 1 + i - (R.u_b :: R.Pmid).length = i + 1 := by simp; omega
      simp only [hsub, List.getElem_cons_succ]
    have hC_Lu1 : ∀ i (hi : i < R.Lu1.length), C[1 + R.Pmid.length + 1 + R.P1.length + i]'(by omega) =
        R.Lu1[R.Lu1.length - 1 - i]'(by omega) := by
      intro i hi; dsimp only [C]
      rw [List.getElem_append_right (by simp; omega)]
      have hsub : 1 + R.Pmid.length + 1 + R.P1.length + i - ((R.u_b :: R.Pmid) ++ v₁ :: R.P1).length = i := by simp; omega
      simp only [hsub, List.getElem_reverse]
    have hC_cyc : ∀ i (hi : i < C.length),
        H.adj (C[i]'hi) (R.pm (C[(i + 1) % C.length]'(Nat.mod_lt _ hCpos))) := by
      intro i hi
      by_cases h0 : i = 0
      · subst h0; rw [hC_0]
        by_cases hp : R.Pmid.length = 0
        · convert hPmid.empty_adj hp using 2
          rw [← hC_v1]; exact getElem_eq_of_idx_eq C _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
        · convert hPmid.head_adj (by omega) using 2
          rw [← hC_Pmid 0 (by omega)]; exact getElem_eq_of_idx_eq C _ _ (by rw [Nat.mod_eq_of_lt (by omega)])
      · by_cases h1 : i < 1 + R.Pmid.length
        · have hi1 : i - 1 < R.Pmid.length := by omega
          rw [getElem_eq_of_idx_eq C hi (by omega) (by omega : i = 1 + (i - 1)), hC_Pmid (i - 1) hi1]
          by_cases hlast : i + 1 = 1 + R.Pmid.length
          · convert hPmid.last_adj (by omega) using 2
            · omega
            · rw [← hC_v1]; exact getElem_eq_of_idx_eq C _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; exact hlast)
          · have hst := hPmid.mid_adj (i - 1) (by omega)
            rw [getElem_eq_of_idx_eq C (Nat.mod_lt _ hCpos) (by omega : 1 + i < C.length)
                (by rw [Nat.mod_eq_of_lt (by omega)]; omega), hC_Pmid i (by omega)]
            simpa [Nat.sub_add_cancel (by omega : 1 ≤ i)] using hst
        · by_cases h2 : i = 1 + R.Pmid.length
          · rw [getElem_eq_of_idx_eq C hi (by omega) h2, hC_v1]
            by_cases hp1 : R.P1.length = 0
            · by_cases hlu : R.Lu1.length = 0
              · convert hP1.empty_adj hp1 using 1
                rw [← hLu1.empty_eq hlu, ← hC_0]; congr 1
                exact getElem_eq_of_idx_eq C _ hCpos (by rw [show i + 1 = C.length by omega, Nat.mod_self])
              · convert hP1.empty_adj hp1 using 1
                rw [← hLu1.last_eq (by omega)]; congr 1
                rw [getElem_eq_of_idx_eq C _ (by omega : 1 + R.Pmid.length + 1 + R.P1.length + 0 < C.length)
                    (by rw [Nat.mod_eq_of_lt (by omega)]; omega), hC_Lu1 0 (by omega)]
                exact getElem_eq_of_idx_eq R.Lu1 _ _ (by omega)
            · convert hP1.head_adj (by omega) using 2
              rw [← hC_P1 0 (by omega)]; exact getElem_eq_of_idx_eq C _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
          · by_cases h3 : i < 1 + R.Pmid.length + 1 + R.P1.length
            · let j := i - (1 + R.Pmid.length + 1)
              have hj : j < R.P1.length := by omega
              rw [getElem_eq_of_idx_eq C hi (by omega) (by omega : i = 1 + R.Pmid.length + 1 + j), hC_P1 j hj]
              by_cases hlast : j + 1 = R.P1.length
              · by_cases hlu : R.Lu1.length = 0
                · rw [getElem_eq_of_idx_eq R.P1 (j := R.P1.length - 1) hj (by omega) (by omega),
                      getElem_eq_of_idx_eq C (Nat.mod_lt _ hCpos) hCpos (by rw [show i + 1 = C.length by omega, Nat.mod_self]),
                      hC_0, hLu1.empty_eq hlu]
                  exact hP1.last_adj (by omega)
                · rw [getElem_eq_of_idx_eq R.P1 (j := R.P1.length - 1) hj (by omega) (by omega),
                      getElem_eq_of_idx_eq C (Nat.mod_lt _ hCpos) (by omega : 1 + R.Pmid.length + 1 + R.P1.length + 0 < C.length)
                        (by rw [Nat.mod_eq_of_lt (by omega)]; omega), hC_Lu1 0 (by omega),
                      getElem_eq_of_idx_eq R.Lu1 (by omega) (by omega) (by omega : R.Lu1.length - 1 - 0 = R.Lu1.length - 1),
                      hLu1.last_eq (by omega)]
                  exact hP1.last_adj (by omega)
              · convert hP1.mid_adj j (by omega) using 2
                rw [← hC_P1 (j + 1) (by omega)]
                exact getElem_eq_of_idx_eq C _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
            · let j := i - (1 + R.Pmid.length + 1 + R.P1.length)
              have hj : j < R.Lu1.length := by omega
              rw [getElem_eq_of_idx_eq C hi (by omega) (by omega : i = 1 + R.Pmid.length + 1 + R.P1.length + j), hC_Lu1 j hj]
              by_cases hlast : j + 1 = R.Lu1.length
              · rw [getElem_eq_of_idx_eq R.Lu1 (by omega) (by omega) (by omega : R.Lu1.length - 1 - j = 0),
                    getElem_eq_of_idx_eq C (Nat.mod_lt _ hCpos) hCpos (by rw [show i + 1 = C.length by omega, Nat.mod_self]), hC_0]
                exact hLu1.head_adj (by omega)
              · rw [getElem_eq_of_idx_eq C (Nat.mod_lt _ hCpos) (by omega : 1 + R.Pmid.length + 1 + R.P1.length + (j + 1) < C.length)
                    (by rw [Nat.mod_eq_of_lt (by omega)]; omega), hC_Lu1 (j + 1) (by omega),
                    getElem_eq_of_idx_eq R.Lu1 (by omega) (by omega) (by omega : R.Lu1.length - 1 - j = R.Lu1.length - 1 - (j + 1) + 1)]
                exact hLu1.mid_adj (R.Lu1.length - 1 - (j + 1)) (by omega)
    let pm' := (cycPerm C hC_nd hC_ne).trans R.pm
    have hpm' : ∀ u, H.adj u (pm' u) := pm_flip_cycle_adj R.pm R.hpm C hC_nd hC_ne hC_cyc
    have hnotC : ∀ u : U, u ∉ C → pm' u = R.pm u := fun u hu ↦ by simp [pm', cycPerm_not_mem C hC_nd hC_ne u hu]
    have hv0_notC : v₀ ∉ C := by
      simp only [C, List.mem_append, List.mem_cons, List.mem_reverse]; rintro (((h | h) | (h | h)) | h)
      · exact R.hub0 h.symm
      · exact (hav5 R.Pmid (by simp) v₀ h).1 rfl
      · exact hv10 h.symm
      · exact (hav5 R.P1 (by simp) v₀ h).1 rfl
      · exact (hav5 R.Lu1 (by simp) v₀ h).1 rfl
    have hP2_notC : ∀ u ∈ R.P2, u ∉ C := by
      intro u hu; simp only [C, List.mem_append, List.mem_cons, List.mem_reverse]; rintro (((h | h) | (h | h)) | h)
      · exact (hav5 R.P2 (by simp) u hu).2.2 h
      · exact hdisj5 1 4 (by decide) u hu h
      · exact (hav5 R.P2 (by simp) u hu).2.1 h
      · exact hdisj5 1 0 (by decide) u hu h
      · exact hdisj5 1 2 (by decide) u hu h
    have hLu2_notC : ∀ u ∈ R.Lu2, u ∉ C := by
      intro u hu; simp only [C, List.mem_append, List.mem_cons, List.mem_reverse]; rintro (((h | h) | (h | h)) | h)
      · exact (hav5 R.Lu2 (by simp) u hu).2.2 h
      · exact hdisj5 3 4 (by decide) u hu h
      · exact (hav5 R.Lu2 (by simp) u hu).2.1 h
      · exact hdisj5 3 0 (by decide) u hu h
      · exact hdisj5 3 2 (by decide) u hu h
    have hPmid_slice : ((C.drop 1).take R.Pmid.length).reverse = R.Pmid.reverse := by
      congr 1; simp [C, List.take_append_of_le_length]
    have hPmid' : AltChain H pm' v₁ (pm' R.u_b) R.Pmid.reverse := by
      have h := altChain_of_cycPerm_seg R.pm R.hpm C hC_nd hC_ne (a := 0) (b := 1 + R.Pmid.length) (by omega) (by omega)
      rw [hC_0, hC_v1, show 1 + R.Pmid.length - 0 - 1 = R.Pmid.length by omega, hPmid_slice] at h
      exact h
    have hLu1' : AltChain H pm' R.u_b R.z₁ R.Lu1 := by
      let b := 1 + R.Pmid.length + 1 + R.P1.length
      have h := altChain_of_cycPerm_wrap R.pm R.hpm C hC_nd hC_ne (a := b - 1) (by omega)
      have hdrop : (C.drop b).reverse = R.Lu1 := by
        have h1 : C.drop b = R.Lu1.reverse := by
          have hb_eq : b = ((R.u_b :: R.Pmid) ++ v₁ :: R.P1).length := by simp [b]; omega
          dsimp only [C]; rw [hb_eq, List.drop_left]
        rw [h1, List.reverse_reverse]
      have hpm'_z1 : pm' (C[b - 1]'(by omega)) = R.z₁ := by
        simp only [pm', Equiv.trans_apply, cycPerm_getElem C hC_nd hC_ne (b - 1) (by omega)]
        by_cases hlu : R.Lu1.length = 0
        · rw [getElem_eq_of_idx_eq C (Nat.mod_lt _ hCpos) hCpos (by rw [show b - 1 + 1 = C.length by omega, Nat.mod_self]),
              hC_0, hLu1.empty_eq hlu]
        · rw [getElem_eq_of_idx_eq C (Nat.mod_lt _ hCpos) (by omega : 1 + R.Pmid.length + 1 + R.P1.length + 0 < C.length)
              (by rw [Nat.mod_eq_of_lt (by omega)]; omega),
              hC_Lu1 0 (by omega), getElem_eq_of_idx_eq R.Lu1 (by omega) (by omega) (by omega : R.Lu1.length - 1 - 0 = R.Lu1.length - 1),
              hLu1.last_eq (by omega)]
      rw [hC_0, hpm'_z1, show b - 1 + 1 = b by omega, hdrop] at h
      exact h
    have hP1' : MatchedChain H pm' v₁ R.z₁ R.P1 := by
      by_cases hlu : R.Lu1.length = 0
      · have h := matchedChain_of_cycPerm_wrap R.pm R.hpm C hC_nd hC_ne (a := 1 + R.Pmid.length) (by omega)
        have hdrop : C.drop (1 + R.Pmid.length + 1) = R.P1 := by
          have hnil : R.Lu1 = [] := List.eq_nil_of_length_eq_zero hlu
          have hlen1 : ((R.u_b :: R.Pmid) ++ [v₁]).length = 1 + R.Pmid.length + 1 := by simp; omega
          have hC_eq : C = ((R.u_b :: R.Pmid) ++ [v₁]) ++ R.P1 := by simp [C, hnil]
          rw [hC_eq, ← hlen1, List.drop_left]
        rw [hC_v1, hC_0, hLu1.empty_eq hlu, hdrop] at h; exact h
      · let b := 1 + R.Pmid.length + 1 + R.P1.length
        have h := matchedChain_of_cycPerm_seg R.pm R.hpm C hC_nd hC_ne (a := 1 + R.Pmid.length) (b := b) (by omega) (by omega)
        have hseg : (C.drop (1 + R.Pmid.length + 1)).take (b - (1 + R.Pmid.length) - 1) = R.P1 := by
          have hlen1 : ((R.u_b :: R.Pmid) ++ [v₁]).length = 1 + R.Pmid.length + 1 := by simp; omega
          have hC_eq : C = ((R.u_b :: R.Pmid) ++ [v₁]) ++ (R.P1 ++ R.Lu1.reverse) := by simp [C]
          rw [hC_eq, ← hlen1, List.drop_left, show b - (1 + R.Pmid.length) - 1 = R.P1.length by omega, List.take_left]
        have hCb : R.pm (C[b]'(by omega)) = R.z₁ := by
          rw [getElem_eq_of_idx_eq C (by omega) (by omega : 1 + R.Pmid.length + 1 + R.P1.length + 0 < C.length) (by omega),
              hC_Lu1 0 (by omega), getElem_eq_of_idx_eq R.Lu1 (by omega) (by omega) (by omega : R.Lu1.length - 1 - 0 = R.Lu1.length - 1),
              hLu1.last_eq (by omega)]
        rw [hC_v1, hCb, hseg] at h; exact h
    exact
      { pm := pm', hpm := hpm', u_b := R.u_b, hub0 := R.hub0, hub1 := R.hub1
        z₁ := R.z₁, z₂ := R.z₂, hz12 := R.hz12
        h02 := by rw [hnotC v₀ hv0_notC, h02'], h01 := h01'
        P1 := R.P1, P2 := R.P2, Lu1 := R.Lu1, Lu2 := R.Lu2, Pmid := R.Pmid.reverse
        hP1 := hP1', hP2 := altChain_of_pm_eq R.hP2 (fun u hu ↦ hnotC u (hP2_notC u hu))
        hLu1 := hLu1', hLu2 := altChain_of_pm_eq R.hLu2 (fun u hu ↦ hnotC u (hLu2_notC u hu))
        hPmid := hPmid'
        hav := fun L hL u hu ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
          rcases hL with rfl | rfl | rfl | rfl | rfl
          · exact hav5 _ (by simp) u hu
          · exact hav5 _ (by simp) u hu
          · exact hav5 _ (by simp) u hu
          · exact hav5 _ (by simp) u hu
          · exact hav5 _ (by simp) u (List.mem_reverse.mp hu)
        hdisj := fun a b hab u hu ↦ by
          fin_cases a <;> fin_cases b <;> dsimp at hu ⊢
          all_goals first
            | exact absurd rfl hab
            | exact hdisj5 0 1 (by decide) u hu | exact hdisj5 0 2 (by decide) u hu | exact hdisj5 0 3 (by decide) u hu
            | exact hdisj5 1 0 (by decide) u hu | exact hdisj5 1 2 (by decide) u hu | exact hdisj5 1 3 (by decide) u hu
            | exact hdisj5 2 0 (by decide) u hu | exact hdisj5 2 1 (by decide) u hu | exact hdisj5 2 3 (by decide) u hu
            | exact hdisj5 3 0 (by decide) u hu | exact hdisj5 3 1 (by decide) u hu | exact hdisj5 3 2 (by decide) u hu
            | exact fun h ↦ hdisj5 0 4 (by decide) u hu (List.mem_reverse.mp h)
            | exact fun h ↦ hdisj5 1 4 (by decide) u hu (List.mem_reverse.mp h)
            | exact fun h ↦ hdisj5 2 4 (by decide) u hu (List.mem_reverse.mp h)
            | exact fun h ↦ hdisj5 3 4 (by decide) u hu (List.mem_reverse.mp h)
            | exact hdisj5 4 0 (by decide) u (List.mem_reverse.mp hu)
            | exact hdisj5 4 1 (by decide) u (List.mem_reverse.mp hu)
            | exact hdisj5 4 2 (by decide) u (List.mem_reverse.mp hu)
            | exact hdisj5 4 3 (by decide) u (List.mem_reverse.mp hu) }

set_option maxHeartbeats 800000 in
/-- Flip C_top = (v₀ :: P1.reverse) ++ (v₁ :: P2) on a RawH32A: swaps (z₁, P1, Lu1) ↔ (z₂, P2, Lu2),
keeping e_mid (first edge of Pmid at v₁) unchanged, and swapping e₁ ↔ e₂! -/
lemma rawH32A_flip_top {H : BipGraph U W} {v₁ v₀ : U} (hv10 : v₁ ≠ v₀)
    (R : RawH32A H v₁ v₀) :
    ∃ R' : RawH32A H v₁ v₀,
      R'.pm v₁ = feW R.pm R.z₂ R.P2 ∧
      feW R'.pm R'.z₂ R'.P2 = R.pm v₁ ∧
      feW R'.pm (R'.pm R'.u_b) R'.Pmid = feW R.pm (R.pm R.u_b) R.Pmid := by
  let C : List U := (v₀ :: R.P1.reverse) ++ (v₁ :: R.P2)
  have hC_ne : C ≠ [] := by simp [C]
  have hC_len : C.length = 1 + R.P1.length + 1 + R.P2.length := by simp [C]; omega
  have hCpos : 0 < C.length := by omega
  have hC_nd : C.Nodup := by
    simp only [C, List.nodup_append, List.nodup_cons, List.nodup_reverse]
    refine ⟨⟨fun h ↦ (R.hav R.P1 (by simp) v₀ (List.mem_reverse.mp h)).1 rfl, R.hP1.nodup⟩,
            ⟨fun h ↦ (R.hav R.P2 (by simp) v₁ h).2.1 rfl, R.hP2.nodup⟩, ?_⟩
    intro x hx y hy heq; subst heq
    rcases List.mem_cons.mp hx with h1 | hx' <;> rcases List.mem_cons.mp hy with h2 | hy'
    · exact hv10 (h2.symm.trans h1)
    · exact (R.hav R.P2 (by simp) x hy').1 h1
    · exact (R.hav R.P1 (by simp) x (List.mem_reverse.mp hx')).2.1 h2
    · exact R.hdisj 0 1 (by decide) x (List.mem_reverse.mp hx') hy'
  have hC_0 : C[0]'hCpos = v₀ := by simp [C]
  have hC_P1 : ∀ i (hi : i < R.P1.length), C[1 + i]'(by omega) = R.P1[R.P1.length - 1 - i]'(by omega) := by
    intro i hi; dsimp only [C]; rw [List.getElem_append_left (by simp; omega)]; simp [Nat.add_comm, List.getElem_reverse]
  have hC_v1 : C[1 + R.P1.length]'(by omega) = v₁ := by
    dsimp only [C]; rw [List.getElem_append_right (by simp)]
    have hsub : 1 + R.P1.length - (v₀ :: R.P1.reverse).length = 0 := by simp; omega
    simp only [hsub, List.getElem_cons_zero]
  have hC_P2 : ∀ i (hi : i < R.P2.length), C[1 + R.P1.length + 1 + i]'(by omega) = R.P2[i]'hi := by
    intro i hi; dsimp only [C]; rw [List.getElem_append_right (by simp; omega)]
    have hsub : 1 + R.P1.length + 1 + i - (v₀ :: R.P1.reverse).length = i + 1 := by simp; omega
    simp only [hsub, List.getElem_cons_succ]
  have hC_cyc : ∀ i (hi : i < C.length),
      H.adj (C[i]'hi) (R.pm (C[(i + 1) % C.length]'(Nat.mod_lt _ hCpos))) := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0; rw [hC_0]
      by_cases hp1 : R.P1.length = 0
      · have heq : C[(0 + 1) % C.length]'(Nat.mod_lt _ hCpos) = v₁ := by
          rw [getElem_eq_of_idx_eq C (Nat.mod_lt _ hCpos) (by omega : 1 + R.P1.length < C.length)
              (by rw [Nat.mod_eq_of_lt (by omega)]; omega), hC_v1]
        rw [heq, R.hP1.empty_eq hp1]; exact R.h01
      · convert R.h01 using 1
        rw [← R.hP1.last_eq (by omega)]; congr 1
        rw [getElem_eq_of_idx_eq C _ (by omega : 1 + 0 < C.length) (by rw [Nat.mod_eq_of_lt (by omega)]), hC_P1 0 (by omega)]
        exact getElem_eq_of_idx_eq R.P1 _ _ (by omega)
    · by_cases h1 : i < 1 + R.P1.length
      · have hi1 : i - 1 < R.P1.length := by omega
        rw [getElem_eq_of_idx_eq C hi (by omega) (by omega : i = 1 + (i - 1)), hC_P1 (i - 1) hi1]
        by_cases hlast : i + 1 = 1 + R.P1.length
        · rw [getElem_eq_of_idx_eq R.P1 (by omega) (by omega) (by omega : R.P1.length - 1 - (i - 1) = 0),
              getElem_eq_of_idx_eq C (Nat.mod_lt _ hCpos) (by omega : 1 + R.P1.length < C.length)
                (by rw [Nat.mod_eq_of_lt (by omega)]; exact hlast), hC_v1]
          exact R.hP1.head_adj (by omega)
        · rw [getElem_eq_of_idx_eq C (Nat.mod_lt _ hCpos) (by omega : 1 + i < C.length)
              (by rw [Nat.mod_eq_of_lt (by omega)]; omega), hC_P1 i (by omega),
              getElem_eq_of_idx_eq R.P1 (by omega) (by omega) (by omega : R.P1.length - 1 - (i - 1) = R.P1.length - 1 - i + 1)]
          exact R.hP1.mid_adj (R.P1.length - 1 - i) (by omega)
      · by_cases h2 : i = 1 + R.P1.length
        · rw [getElem_eq_of_idx_eq C hi (by omega) h2, hC_v1]
          by_cases hp2 : R.P2.length = 0
          · have heq : C[(i + 1) % C.length]'(Nat.mod_lt _ hCpos) = v₀ := by
              rw [getElem_eq_of_idx_eq C (Nat.mod_lt _ hCpos) hCpos (by rw [show i + 1 = C.length by omega, Nat.mod_self]), hC_0]
            rw [heq, R.h02]; exact R.hP2.empty_adj hp2
          · convert R.hP2.head_adj (by omega) using 2
            rw [← hC_P2 0 (by omega)]; exact getElem_eq_of_idx_eq C _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
        · let j := i - (1 + R.P1.length + 1)
          have hj : j < R.P2.length := by omega
          rw [getElem_eq_of_idx_eq C hi (by omega) (by omega : i = 1 + R.P1.length + 1 + j), hC_P2 j hj]
          by_cases hlast : j + 1 = R.P2.length
          · rw [getElem_eq_of_idx_eq R.P2 (j := R.P2.length - 1) hj (by omega) (by omega),
                getElem_eq_of_idx_eq C (Nat.mod_lt _ hCpos) hCpos (by rw [show i + 1 = C.length by omega, Nat.mod_self]),
                hC_0, R.h02]
            exact R.hP2.last_adj (by omega)
          · convert R.hP2.mid_adj j (by omega) using 2
            rw [← hC_P2 (j + 1) (by omega)]; exact getElem_eq_of_idx_eq C _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  let pm' := (cycPerm C hC_nd hC_ne).trans R.pm
  have hpm' : ∀ u, H.adj u (pm' u) := pm_flip_cycle_adj R.pm R.hpm C hC_nd hC_ne hC_cyc
  have hnotC : ∀ u : U, u ∉ C → pm' u = R.pm u := fun u hu ↦ by simp [pm', cycPerm_not_mem C hC_nd hC_ne u hu]
  have hub_notC : R.u_b ∉ C := by
    simp only [C, List.mem_append, List.mem_cons, List.mem_reverse]; rintro ((h | h) | (h | h))
    · exact R.hub0 h
    · exact (R.hav R.P1 (by simp) _ h).2.2 rfl
    · exact R.hub1 h
    · exact (R.hav R.P2 (by simp) _ h).2.2 rfl
  have hLu1_notC : ∀ u ∈ R.Lu1, u ∉ C := by
    intro u hu; simp only [C, List.mem_append, List.mem_cons, List.mem_reverse]; rintro ((h | h) | (h | h))
    · exact (R.hav R.Lu1 (by simp) u hu).1 h
    · exact R.hdisj 2 0 (by decide) u hu h
    · exact (R.hav R.Lu1 (by simp) u hu).2.1 h
    · exact R.hdisj 2 1 (by decide) u hu h
  have hLu2_notC : ∀ u ∈ R.Lu2, u ∉ C := by
    intro u hu; simp only [C, List.mem_append, List.mem_cons, List.mem_reverse]; rintro ((h | h) | (h | h))
    · exact (R.hav R.Lu2 (by simp) u hu).1 h
    · exact R.hdisj 3 0 (by decide) u hu h
    · exact (R.hav R.Lu2 (by simp) u hu).2.1 h
    · exact R.hdisj 3 1 (by decide) u hu h
  have hPmid_notC : ∀ u ∈ R.Pmid, u ∉ C := by
    intro u hu; simp only [C, List.mem_append, List.mem_cons, List.mem_reverse]; rintro ((h | h) | (h | h))
    · exact (R.hav R.Pmid (by simp) u hu).1 h
    · exact R.hdisj 4 0 (by decide) u hu h
    · exact (R.hav R.Pmid (by simp) u hu).2.1 h
    · exact R.hdisj 4 1 (by decide) u hu h
  have hpm'_v0 : pm' v₀ = R.z₁ := by
    have h1 : pm' v₀ = pm' (C[0]'hCpos) := congrArg pm' hC_0.symm
    rw [h1]; simp only [pm', Equiv.trans_apply, cycPerm_getElem C hC_nd hC_ne 0 hCpos]
    by_cases hp1 : R.P1.length = 0
    · rw [getElem_eq_of_idx_eq C (Nat.mod_lt _ hCpos) (by omega : 1 + R.P1.length < C.length)
          (by rw [Nat.mod_eq_of_lt (by omega)]; omega), hC_v1, R.hP1.empty_eq hp1]
    · rw [getElem_eq_of_idx_eq C (Nat.mod_lt _ hCpos) (by omega : 1 + 0 < C.length) (by rw [Nat.mod_eq_of_lt (by omega)]),
          hC_P1 0 (by omega), getElem_eq_of_idx_eq R.P1 (by omega) (by omega) (by omega : R.P1.length - 1 - 0 = R.P1.length - 1),
          R.hP1.last_eq (by omega)]
  have hpm'_v1 : pm' v₁ = feW R.pm R.z₂ R.P2 := by
    have h1 : pm' v₁ = pm' (C[1 + R.P1.length]'(by omega)) := congrArg pm' hC_v1.symm
    rw [h1]; simp only [pm', Equiv.trans_apply, cycPerm_getElem C hC_nd hC_ne (1 + R.P1.length) (by omega)]
    by_cases hp2 : R.P2.length = 0
    · have hnil : R.P2 = [] := List.eq_nil_of_length_eq_zero hp2
      rw [getElem_eq_of_idx_eq C (Nat.mod_lt _ hCpos) hCpos (by rw [show 1 + R.P1.length + 1 = C.length by omega, Nat.mod_self]),
          hC_0, R.h02, hnil]; rfl
    · rw [getElem_eq_of_idx_eq C (Nat.mod_lt _ hCpos) (by omega : 1 + R.P1.length + 1 + 0 < C.length)
          (by rw [Nat.mod_eq_of_lt (by omega)]), hC_P2 0 (by omega), feW_eq_of_pos R.pm R.z₂ R.P2 (by omega)]
  have hP1'_new : MatchedChain H pm' v₁ R.z₂ R.P2 := by
    have h := matchedChain_of_cycPerm_wrap R.pm R.hpm C hC_nd hC_ne (a := 1 + R.P1.length) (by omega)
    have hdrop : C.drop (1 + R.P1.length + 1) = R.P2 := by
      have hlen1 : ((v₀ :: R.P1.reverse) ++ [v₁]).length = 1 + R.P1.length + 1 := by simp; omega
      have hC_eq : C = ((v₀ :: R.P1.reverse) ++ [v₁]) ++ R.P2 := by
        simp only [C, List.append_assoc, List.singleton_append]
      rw [hC_eq, ← hlen1, List.drop_left]
    rw [hC_v1, hC_0, R.h02, hdrop] at h; exact h
  have hP2'_new : AltChain H pm' v₁ R.z₁ R.P1 := by
    have h := altChain_of_cycPerm_seg R.pm R.hpm C hC_nd hC_ne (a := 0) (b := 1 + R.P1.length) (by omega) (by omega)
    have hseg : ((C.drop 1).take (1 + R.P1.length - 0 - 1)).reverse = R.P1 := by
      have h1 : (C.drop 1).take R.P1.length = R.P1.reverse := by simp [C, List.take_append_of_le_length]
      rw [show 1 + R.P1.length - 0 - 1 = R.P1.length by omega, h1, List.reverse_reverse]
    rw [hC_0, hC_v1, hpm'_v0, hseg] at h; exact h
  have hfeW_P2' : feW pm' R.z₁ R.P1 = R.pm v₁ := by
    by_cases hp1 : R.P1.length = 0
    · have hnil : R.P1 = [] := List.eq_nil_of_length_eq_zero hp1
      rw [hnil, feW_eq_of_nil, ← R.hP1.empty_eq hp1]
    · rw [feW_eq_of_pos pm' R.z₁ R.P1 (by omega)]
      have heq : R.P1[0]'(by omega) = C[1 + (R.P1.length - 1)]'(by omega) := by
        rw [hC_P1 (R.P1.length - 1) (by omega)]; exact getElem_eq_of_idx_eq R.P1 _ _ (by omega)
      rw [heq]; simp only [pm', Equiv.trans_apply, cycPerm_getElem C hC_nd hC_ne (1 + (R.P1.length - 1)) (by omega)]
      rw [getElem_eq_of_idx_eq C (Nat.mod_lt _ hCpos) (by omega : 1 + R.P1.length < C.length)
          (by rw [Nat.mod_eq_of_lt (by omega)]; omega), hC_v1]
  have hfeW_Pmid' : feW pm' (pm' R.u_b) R.Pmid = feW R.pm (R.pm R.u_b) R.Pmid := by
    cases hpm_c : R.Pmid with
    | nil => simp [feW, hnotC R.u_b hub_notC]
    | cons x xs => simp [feW, hnotC x (hPmid_notC x (by simp [hpm_c]))]
  refine ⟨{
    pm := pm', hpm := hpm', u_b := R.u_b, hub0 := R.hub0, hub1 := R.hub1
    z₁ := R.z₂, z₂ := R.z₁, hz12 := R.hz12.symm
    h02 := hpm'_v0, h01 := by rw [← R.h02]; exact R.hpm v₀
    P1 := R.P2, P2 := R.P1, Lu1 := R.Lu2, Lu2 := R.Lu1, Pmid := R.Pmid
    hP1 := hP1'_new, hP2 := hP2'_new
    hLu1 := altChain_of_pm_eq R.hLu2 (fun u hu ↦ hnotC u (hLu2_notC u hu))
    hLu2 := altChain_of_pm_eq R.hLu1 (fun u hu ↦ hnotC u (hLu1_notC u hu))
    hPmid := by rw [hnotC R.u_b hub_notC]; exact altChain_of_pm_eq R.hPmid (fun u hu ↦ hnotC u (hPmid_notC u hu))
    hav := fun L hL u hu ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl | rfl | rfl | rfl <;> exact R.hav _ (by simp) u hu
    hdisj := fun a b hab u hu ↦ by
      fin_cases a <;> fin_cases b <;> dsimp at hu ⊢
      all_goals first
        | exact absurd rfl hab
        | exact R.hdisj 0 1 (by decide) u hu | exact R.hdisj 0 2 (by decide) u hu | exact R.hdisj 0 3 (by decide) u hu | exact R.hdisj 0 4 (by decide) u hu
        | exact R.hdisj 1 0 (by decide) u hu | exact R.hdisj 1 2 (by decide) u hu | exact R.hdisj 1 3 (by decide) u hu | exact R.hdisj 1 4 (by decide) u hu
        | exact R.hdisj 2 0 (by decide) u hu | exact R.hdisj 2 1 (by decide) u hu | exact R.hdisj 2 3 (by decide) u hu | exact R.hdisj 2 4 (by decide) u hu
        | exact R.hdisj 3 0 (by decide) u hu | exact R.hdisj 3 1 (by decide) u hu | exact R.hdisj 3 2 (by decide) u hu | exact R.hdisj 3 4 (by decide) u hu
        | exact R.hdisj 4 0 (by decide) u hu | exact R.hdisj 4 1 (by decide) u hu | exact R.hdisj 4 2 (by decide) u hu | exact R.hdisj 4 3 (by decide) u hu
  }, hpm'_v1, hfeW_P2', hfeW_Pmid'⟩

/-! ### Chunk 3A: MatchedChain Splicing, H32d/H32a Wrappers, and H32g → H32a Contradiction -/

/-- Append a MatchedChain H pm' v₁ (pm x) L₁ with a MatchedChain H pm x z₁ L₂
when pm' agrees with pm on L₂ and L₁, L₂ are disjoint. -/
lemma matchedChain_append_pm {H : BipGraph U W} {pm pm' : U ≃ W} {v₁ x : U} {z₁ : W} {L₁ L₂ : List U}
    (h1 : MatchedChain H pm' v₁ (pm x) L₁) (h2 : MatchedChain H pm x z₁ L₂)
    (heq : ∀ u ∈ L₂, pm' u = pm u) (hdisj : ∀ u ∈ L₁, u ∉ L₂) :
    MatchedChain H pm' v₁ z₁ (L₁ ++ L₂) := by
  refine ⟨List.nodup_append.mpr ⟨h1.nodup, h2.nodup, fun a ha b hb h ↦ hdisj a ha (h ▸ hb)⟩, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h0' : L₁.length + L₂.length = 0 := by simpa [List.length_append] using h0
    have h10 : L₁.length = 0 := by omega
    have h20 : L₂.length = 0 := by omega
    rw [h1.empty_eq h10, h2.empty_eq h20]
  · intro hpos
    by_cases h10 : L₁.length = 0
    · have hnil : L₁ = [] := List.eq_nil_of_length_eq_zero h10
      subst hnil; simp only [List.nil_append]
      rw [h1.empty_eq rfl]; exact h2.head_adj (by simpa using hpos)
    · rw [List.getElem_append_left (by omega)]; exact h1.head_adj (by omega)
  · intro k hk; simp only [List.length_append] at hk
    by_cases h1k : k + 1 < L₁.length
    · rw [List.getElem_append_left h1k, List.getElem_append_left (by omega)]; exact h1.mid_adj k h1k
    · by_cases h2k : k + 1 = L₁.length
      · rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
        have hsub : k + 1 - L₁.length = 0 := by omega
        simp only [hsub]
        rw [getElem_eq_of_idx_eq L₁ (j := L₁.length - 1) (by omega) (by omega) (by omega), h1.last_eq (by omega)]
        exact h2.head_adj (by omega)
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hsub : k + 1 - L₁.length = (k - L₁.length) + 1 := by omega
        rw [getElem_eq_of_idx_eq L₂ (j := (k - L₁.length) + 1) (by omega) (by omega) hsub,
            heq _ (List.getElem_mem (by omega))]
        exact h2.mid_adj (k - L₁.length) (by omega)
  · intro hpos
    by_cases h20 : L₂.length = 0
    · have hnil : L₂ = [] := List.eq_nil_of_length_eq_zero h20
      subst hnil; simp only [List.append_nil]
      rw [h1.last_eq (by simpa using hpos), h2.empty_eq rfl]
    · rw [List.getElem_append_right (by simp; omega)]
      have hsub : (L₁ ++ L₂).length - 1 - L₁.length = L₂.length - 1 := by simp; omega
      rw [getElem_eq_of_idx_eq L₂ (by simp; omega) (by omega) hsub, heq _ (List.getElem_mem (by omega))]
      exact h2.last_eq (by omega)

set_option maxHeartbeats 600000 in
/-- Replace P1 in a MatchedChain H pm v₁ z₁ P1 using an AltChain H pm v₁ (pm x_end) Q
where x_end = v₁ or x_end ∈ P1, and Q avoids P1 and {v₁}: flips the cycle v₁ ⇝ x_end ⇝ v₁! -/
lemma matchedChain_replace_by_altChain {H : BipGraph U W}
    (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u)) (v₁ : U) (z₁ : W)
    (P1 Q : List U) (hP1 : MatchedChain H pm v₁ z₁ P1) (hv1_P1 : v₁ ∉ P1)
    (x_end : U) (hx_end : x_end = v₁ ∨ x_end ∈ P1)
    (hQ : AltChain H pm v₁ (pm x_end) Q) (hv1_Q : v₁ ∉ Q) (hQP1 : ∀ u ∈ Q, u ∉ P1) :
    ∃ (pm' : U ≃ W) (P1' : List U),
      (∀ u, H.adj u (pm' u)) ∧
      (∀ u, u ≠ v₁ → u ∉ Q → u ∉ P1 → pm' u = pm u) ∧
      pm' v₁ = feW pm (pm x_end) Q ∧
      MatchedChain H pm' v₁ z₁ P1' ∧
      (∀ u ∈ P1', u ∈ Q ∨ u ∈ P1) := by
  rcases hx_end with hxv | hxP1
  · rw [hxv] at hQ ⊢
    -- x_end = v₁: flip cycle C = v₁ :: Q!
    let C : List U := v₁ :: Q
    have hC_ne : C ≠ [] := List.cons_ne_nil _ _
    have hC_nd : C.Nodup := List.nodup_cons.mpr ⟨hv1_Q, hQ.nodup⟩
    have hC_len : C.length = 1 + Q.length := by simp [C]; omega
    have hCpos : 0 < C.length := by omega
    have hC_0 : C[0]'hCpos = v₁ := rfl
    have hC_Q : ∀ i (hi : i < Q.length), C[1 + i]'(by omega) = Q[i]'hi := fun i hi ↦ by simp [C, Nat.add_comm]
    have hC_cyc : ∀ i (hi : i < C.length), H.adj (C[i]'hi) (pm (C[(i + 1) % C.length]'(Nat.mod_lt _ hCpos))) := by
      intro i hi
      by_cases h0 : i = 0
      · subst h0; rw [hC_0]
        by_cases hq : Q.length = 0
        · rw [getElem_eq_of_idx_eq C (Nat.mod_lt _ hCpos) hCpos (by rw [show 0 + 1 = C.length by omega, Nat.mod_self]), hC_0]
          exact hQ.empty_adj hq
        · rw [getElem_eq_of_idx_eq C (Nat.mod_lt _ hCpos) (by omega : 1 + 0 < C.length) (by rw [Nat.mod_eq_of_lt (by omega)]), hC_Q 0 (by omega)]
          exact hQ.head_adj (by omega)
      · have hi1 : i - 1 < Q.length := by omega
        rw [getElem_eq_of_idx_eq C hi (by omega) (by omega : i = 1 + (i - 1)), hC_Q (i - 1) hi1]
        by_cases hlast : i + 1 = C.length
        · rw [getElem_eq_of_idx_eq C (Nat.mod_lt _ hCpos) hCpos (by rw [hlast, Nat.mod_self]), hC_0,
              getElem_eq_of_idx_eq Q hi1 (by omega) (by omega : i - 1 = Q.length - 1)]
          exact hQ.last_adj (by omega)
        · rw [getElem_eq_of_idx_eq C (Nat.mod_lt _ hCpos) (by omega : 1 + i < C.length) (by rw [Nat.mod_eq_of_lt (by omega)]; omega),
              hC_Q i (by omega)]
          have hst := hQ.mid_adj (i - 1) (by omega)
          simpa [Nat.sub_add_cancel (by omega : 1 ≤ i)] using hst
    let pm' := (cycPerm C hC_nd hC_ne).trans pm
    have hpm' := pm_flip_cycle_adj pm hpm C hC_nd hC_ne hC_cyc
    have hnotC : ∀ u, u ≠ v₁ → u ∉ Q → pm' u = pm u := fun u h1 h2 ↦ by
      simp [pm', cycPerm_not_mem C hC_nd hC_ne u (by simp [C, h1, h2])]
    have hpm'_v1 : pm' v₁ = feW pm (pm v₁) Q := by
      have h1 : pm' v₁ = pm' (C[0]'hCpos) := rfl
      rw [h1]; simp only [pm', Equiv.trans_apply, cycPerm_getElem C hC_nd hC_ne 0 hCpos]
      by_cases hq : Q.length = 0
      · have hnil : Q = [] := List.eq_nil_of_length_eq_zero hq
        rw [getElem_eq_of_idx_eq C (Nat.mod_lt _ hCpos) hCpos (by rw [show 0 + 1 = C.length by omega, Nat.mod_self]), hC_0, hnil]; rfl
      · rw [getElem_eq_of_idx_eq C (Nat.mod_lt _ hCpos) (by omega : 1 + 0 < C.length) (by rw [Nat.mod_eq_of_lt (by omega)]),
            hC_Q 0 (by omega), feW_eq_of_pos pm (pm v₁) Q (by omega)]
    have hQ_mc : MatchedChain H pm' v₁ (pm v₁) Q := by
      have h := matchedChain_of_cycPerm_wrap pm hpm C hC_nd hC_ne (a := 0) hCpos
      simpa [C, pm'] using h
    refine ⟨pm', Q ++ P1, hpm', fun u h1 h2 _ ↦ hnotC u h1 h2, hpm'_v1,
      matchedChain_append_pm hQ_mc hP1 (fun u hu ↦ hnotC u (fun h ↦ hv1_P1 (h ▸ hu)) (fun h ↦ hQP1 u h hu)) hQP1,
      fun u hu ↦ List.mem_append.mp hu⟩
  · -- x_end ∈ P1: flip cycle C = (v₁ :: Q) ++ (P1.take (idx + 1)).reverse!
    let idx := P1.idxOf x_end
    have hidx : idx < P1.length := List.idxOf_lt_length_of_mem hxP1
    have hget : P1[idx]'hidx = x_end := List.getElem_idxOf hidx
    let P_pref := P1.take (idx + 1)
    let P_suff := P1.drop (idx + 1)
    have hpref_len : P_pref.length = idx + 1 := List.length_take_of_le (by omega)
    have hsplit := matchedChain_split hP1 hxP1
    have hpref_mc : MatchedChain H pm v₁ (pm x_end) P_pref := hsplit.1
    have hsuff_mc : MatchedChain H pm x_end z₁ P_suff := hsplit.2
    let C : List U := (v₁ :: Q) ++ P_pref.reverse
    have hC_ne : C ≠ [] := by simp [C]
    have hC_len : C.length = 1 + Q.length + P_pref.length := by simp [C]; omega
    have hCpos : 0 < C.length := by omega
    have hC_nd : C.Nodup := by
      simp only [C, List.nodup_append, List.nodup_cons, List.nodup_reverse]
      refine ⟨⟨hv1_Q, hQ.nodup⟩, hpref_mc.nodup, ?_⟩
      intro a ha b hb heq; subst heq
      have hb' := List.mem_of_mem_take (List.mem_reverse.mp hb)
      rcases List.mem_cons.mp ha with rfl | haQ
      · exact hv1_P1 hb'
      · exact hQP1 a haQ hb'
    have hC_0 : C[0]'hCpos = v₁ := by simp [C]
    have hC_Q : ∀ i (hi : i < Q.length), C[1 + i]'(by omega) = Q[i]'hi := fun i hi ↦ by
      dsimp only [C]; rw [List.getElem_append_left (by simp; omega)]; simp [Nat.add_comm]
    have hC_P : ∀ i (hi : i < P_pref.length), C[1 + Q.length + i]'(by omega) = P_pref[P_pref.length - 1 - i]'(by omega) := fun i hi ↦ by
      dsimp only [C]; rw [List.getElem_append_right (by simp; omega)]
      have hsub : 1 + Q.length + i - (v₁ :: Q).length = i := by simp; omega
      simp only [hsub, List.getElem_reverse]
    have hC_xend : C[1 + Q.length]'(by omega) = x_end := by
      rw [getElem_eq_of_idx_eq C (by omega) (by omega : 1 + Q.length + 0 < C.length) (by omega), hC_P 0 (by omega)]
      dsimp only [P_pref]; rw [List.getElem_take]
      rw [getElem_eq_of_idx_eq P1 (by rw [hpref_len]; omega) hidx (by rw [hpref_len]; omega), hget]
    have hC_cyc : ∀ i (hi : i < C.length), H.adj (C[i]'hi) (pm (C[(i + 1) % C.length]'(Nat.mod_lt _ hCpos))) := by
      intro i hi
      by_cases h0 : i = 0
      · subst h0; rw [hC_0]
        by_cases hq : Q.length = 0
        · rw [getElem_eq_of_idx_eq C (Nat.mod_lt _ hCpos) (by omega : 1 + Q.length < C.length)
              (by rw [Nat.mod_eq_of_lt (by omega)]; omega), hC_xend]
          exact hQ.empty_adj hq
        · rw [getElem_eq_of_idx_eq C (Nat.mod_lt _ hCpos) (by omega : 1 + 0 < C.length)
              (by rw [Nat.mod_eq_of_lt (by omega)]), hC_Q 0 (by omega)]
          exact hQ.head_adj (by omega)
      · by_cases h1 : i < 1 + Q.length
        · have hi1 : i - 1 < Q.length := by omega
          rw [getElem_eq_of_idx_eq C hi (by omega) (by omega : i = 1 + (i - 1)), hC_Q (i - 1) hi1]
          by_cases hlast : i + 1 = 1 + Q.length
          · rw [getElem_eq_of_idx_eq C (Nat.mod_lt _ hCpos) (by omega : 1 + Q.length < C.length)
                (by rw [Nat.mod_eq_of_lt (by omega)]; exact hlast), hC_xend,
                getElem_eq_of_idx_eq Q hi1 (by omega) (by omega : i - 1 = Q.length - 1)]
            exact hQ.last_adj (by omega)
          · rw [getElem_eq_of_idx_eq C (Nat.mod_lt _ hCpos) (by omega : 1 + i < C.length)
                (by rw [Nat.mod_eq_of_lt (by omega)]; omega), hC_Q i (by omega)]
            have hst := hQ.mid_adj (i - 1) (by omega)
            simpa [Nat.sub_add_cancel (by omega : 1 ≤ i)] using hst
        · let j := i - (1 + Q.length)
          have hj : j < P_pref.length := by omega
          rw [getElem_eq_of_idx_eq C hi (by omega) (by omega : i = 1 + Q.length + j), hC_P j hj]
          by_cases hlast : j + 1 = P_pref.length
          · rw [getElem_eq_of_idx_eq C (Nat.mod_lt _ hCpos) hCpos (by rw [show i + 1 = C.length by omega, Nat.mod_self]), hC_0,
                getElem_eq_of_idx_eq P_pref (by omega) (by omega) (by omega : P_pref.length - 1 - j = 0)]
            exact hpref_mc.head_adj (by omega)
          · rw [getElem_eq_of_idx_eq C (Nat.mod_lt _ hCpos) (by omega : 1 + Q.length + (j + 1) < C.length)
                (by rw [Nat.mod_eq_of_lt (by omega)]; omega), hC_P (j + 1) (by omega),
                getElem_eq_of_idx_eq P_pref (by omega) (by omega) (by omega : P_pref.length - 1 - j = P_pref.length - 1 - (j + 1) + 1)]
            exact hpref_mc.mid_adj (P_pref.length - 1 - (j + 1)) (by omega)
    let pm' := (cycPerm C hC_nd hC_ne).trans pm
    have hpm' := pm_flip_cycle_adj pm hpm C hC_nd hC_ne hC_cyc
    have hnotC : ∀ u, u ∉ C → pm' u = pm u := fun u hu ↦ by simp [pm', cycPerm_not_mem C hC_nd hC_ne u hu]
    have hpm'_v1 : pm' v₁ = feW pm (pm x_end) Q := by
      have h1 : pm' v₁ = pm' (C[0]'hCpos) := rfl
      rw [h1]; simp only [pm', Equiv.trans_apply, cycPerm_getElem C hC_nd hC_ne 0 hCpos]
      by_cases hq : Q.length = 0
      · have hnil : Q = [] := List.eq_nil_of_length_eq_zero hq
        rw [getElem_eq_of_idx_eq C (Nat.mod_lt _ hCpos) (by omega : 1 + Q.length < C.length)
            (by rw [Nat.mod_eq_of_lt (by omega)]; omega), hC_xend, hnil]; rfl
      · rw [getElem_eq_of_idx_eq C (Nat.mod_lt _ hCpos) (by omega : 1 + 0 < C.length)
            (by rw [Nat.mod_eq_of_lt (by omega)]), hC_Q 0 (by omega), feW_eq_of_pos pm (pm x_end) Q (by omega)]
    have hQ_mc : MatchedChain H pm' v₁ (pm x_end) Q := by
      have h := matchedChain_of_cycPerm_seg pm hpm C hC_nd hC_ne (a := 0) (b := 1 + Q.length) (by omega) (by omega)
      have hseg : (C.drop 1).take (1 + Q.length - 0 - 1) = Q := by
        simp [C, List.take_append_of_le_length]
      rw [hC_0, hC_xend, hseg] at h; exact h
    have hsuff_notC : ∀ u ∈ P_suff, u ∉ C := by
      intro u hu; simp only [C, List.mem_append, List.mem_cons, List.mem_reverse]
      rintro ((rfl | hQ_u) | hP_u)
      · exact hv1_P1 (List.mem_of_mem_drop hu)
      · exact hQP1 u hQ_u (List.mem_of_mem_drop hu)
      · rcases List.mem_iff_getElem.mp hu with ⟨k, hk, rfl⟩
        rcases List.mem_iff_getElem.mp hP_u with ⟨m, hm, hmeq⟩
        rw [List.length_drop] at hk; rw [hpref_len] at hm
        rw [List.getElem_drop, List.getElem_take] at hmeq
        have := (List.Nodup.getElem_inj_iff hP1.nodup).mp hmeq; omega
    refine ⟨pm', Q ++ P_suff, hpm',
      fun u h1 h2 h3 ↦ hnotC u (by
        simp only [C, List.mem_append, List.mem_cons, List.mem_reverse]
        rintro ((h | h) | h)
        · exact h1 h
        · exact h2 h
        · exact h3 (List.mem_of_mem_take h)),
      hpm'_v1,
      matchedChain_append_pm hQ_mc hsuff_mc (fun u hu ↦ hnotC u (hsuff_notC u hu))
        (fun u h1 h2 ↦ hQP1 u h1 (List.mem_of_mem_drop h2)),
      fun u hu ↦ by
        rcases List.mem_append.mp hu with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (List.mem_of_mem_drop h2)⟩

/-- Helper: apply not_pfaffian_of_H32d_dirA to a RawH32A with (1, 1, 2) colors. -/
theorem not_pfaffian_of_RawH32A_112
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (hpf : HasBipartitePfaffianSigning G) (hadj : G.adj u₀ w₀)
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (R : RawH32A (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₁, hdeg.1⟩ ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩)
    (hc1 : G.adj u₁ (R.pm ⟨u₁, hdeg.1⟩).1)
    (hc2 : G.adj u₁ (feW R.pm R.z₂ R.P2).1)
    (hcM : G.adj u₂ (feW R.pm (R.pm R.u_b) R.Pmid).1) : False := by
  have h02 : MatchedChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) R.pm
      ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ R.z₂ [] :=
    ⟨List.nodup_nil, fun _ ↦ R.h02, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
  have h01 : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) R.pm
      ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ R.z₁ [] :=
    ⟨List.nodup_nil, fun _ ↦ R.h01, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
  exact not_pfaffian_of_H32d_dirA hpf hadj hdeg R.pm R.hpm R.u_b
    (fun h ↦ R.hub0 (Subtype.ext h)) (fun h ↦ R.hub1 (Subtype.ext h))
    R.z₁ R.z₂ R.hz12 [] [] R.P1 R.P2 R.Lu1 R.Lu2 R.Pmid
    h02 h01 R.hP1 R.hP2 R.hLu1 R.hLu2 R.hPmid
    hc1 (by cases h : R.P2 with | nil => rw [h] at hc2; exact hc2 | cons x xs => rw [h] at hc2; exact hc2)
    (by cases h : R.Pmid with | nil => rw [h] at hcM; exact hcM | cons x xs => rw [h] at hcM; exact hcM)
    (fun L hL u hu ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp at hu
      · simp at hu
      all_goals
        have h := R.hav _ (by simp) u hu
        exact ⟨fun h1 ↦ h.1 (Subtype.ext h1), fun h1 ↦ h.2.1 (Subtype.ext h1), h.2.2⟩)
    (fun a b hab u hu ↦ by
      fin_cases a <;> fin_cases b <;> dsimp at hu ⊢
      all_goals first
        | exact absurd rfl hab
        | simp at hu
        | exact fun h ↦ by simp at h
        | exact R.hdisj 0 1 (by decide) u hu | exact R.hdisj 0 2 (by decide) u hu | exact R.hdisj 0 3 (by decide) u hu | exact R.hdisj 0 4 (by decide) u hu
        | exact R.hdisj 1 0 (by decide) u hu | exact R.hdisj 1 2 (by decide) u hu | exact R.hdisj 1 3 (by decide) u hu | exact R.hdisj 1 4 (by decide) u hu
        | exact R.hdisj 2 0 (by decide) u hu | exact R.hdisj 2 1 (by decide) u hu | exact R.hdisj 2 3 (by decide) u hu | exact R.hdisj 2 4 (by decide) u hu
        | exact R.hdisj 3 0 (by decide) u hu | exact R.hdisj 3 1 (by decide) u hu | exact R.hdisj 3 2 (by decide) u hu | exact R.hdisj 3 4 (by decide) u hu
        | exact R.hdisj 4 0 (by decide) u hu | exact R.hdisj 4 1 (by decide) u hu | exact R.hdisj 4 2 (by decide) u hu | exact R.hdisj 4 3 (by decide) u hu)

/-- Helper: apply not_pfaffian_of_H32a when L02 = [] and L01 = []. -/
theorem not_pfaffian_of_H32a_nil
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (hpf : HasBipartitePfaffianSigning G) (hadj : G.adj u₀ w₀)
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (pm : {u : U // u ≠ u₂} ≃ {w : W // w ≠ w₀})
    (hpm : ∀ u, (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj u (pm u))
    (z₁ z₂ : {w : W // w ≠ w₀}) (hz12 : z₁ ≠ z₂)
    (h02 : pm ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ = z₂)
    (h01 : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ z₁)
    (P11 P21 P12 P22 : List {u : U // u ≠ u₂})
    (h11 : MatchedChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ z₁ P11)
    (h21 : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ z₁ P21)
    (h12 : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ z₂ P12)
    (h22 : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ z₂ P22)
    (hc11 : G.adj u₁ (pm ⟨u₁, hdeg.1⟩).1)
    (hc21 : G.adj u₂ (feW pm z₁ P21).1)
    (hc12 : G.adj u₁ (feW pm z₂ P12).1)
    (hc22 : G.adj u₂ (feW pm z₂ P22).1)
    (hav : ∀ L ∈ [P11, P21, P12, P22], ∀ u ∈ L, u.1 ≠ u₀ ∧ u.1 ≠ u₁)
    (hdisj : ∀ (a b : Fin 4), a ≠ b →
      ∀ u ∈ ([P11, P21, P12, P22].get a), u ∉ ([P11, P21, P12, P22].get b)) : False := by
  exact not_pfaffian_of_H32a hpf hadj hdeg pm hpm z₁ z₂ hz12 [] [] P11 P21 P12 P22
    ⟨List.nodup_nil, fun _ ↦ h02, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
    ⟨List.nodup_nil, fun _ ↦ h01, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
    h11 h21 h12 h22 hc11
    (by cases h : P21 with | nil => rw [h] at hc21; exact hc21 | cons x xs => rw [h] at hc21; exact hc21)
    (by cases h : P12 with | nil => rw [h] at hc12; exact hc12 | cons x xs => rw [h] at hc12; exact hc12)
    (by cases h : P22 with | nil => rw [h] at hc22; exact hc22 | cons x xs => rw [h] at hc22; exact hc22)
    (fun L hL u hu ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl | rfl | rfl | rfl | rfl
      · simp at hu
      · simp at hu
      all_goals exact hav _ (by simp) u hu)
    (fun a b hab u hu ↦ by
      fin_cases a <;> fin_cases b <;> dsimp at hu ⊢
      all_goals first
        | exact absurd rfl hab
        | simp at hu
        | exact fun h ↦ by simp at h
        | exact hdisj 0 1 (by decide) u hu | exact hdisj 0 2 (by decide) u hu | exact hdisj 0 3 (by decide) u hu
        | exact hdisj 1 0 (by decide) u hu | exact hdisj 1 2 (by decide) u hu | exact hdisj 1 3 (by decide) u hu
        | exact hdisj 2 0 (by decide) u hu | exact hdisj 2 1 (by decide) u hu | exact hdisj 2 3 (by decide) u hu
        | exact hdisj 3 0 (by decide) u hu | exact hdisj 3 1 (by decide) u hu | exact hdisj 3 2 (by decide) u hu)

/-! ### Chunk 3B: H32hData, H32bData, and (1,1,1,2) Reduction -/

/-- Package for McCuaig's H32h configuration (Case E + color-c2 ear Q to Pmid ∪ {u_b}). -/
structure H32hData {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W) (u₀ u₁ u₂ : U) (w₀ : W)
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂) (c₁ c₂ : U) where
  hc_pair : (c₁ = u₁ ∧ c₂ = u₂) ∨ (c₁ = u₂ ∧ c₂ = u₁)
  R : RawH32A (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    ⟨u₁, hdeg.1⟩ ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩
  hc1 : G.adj c₁ (R.pm ⟨u₁, hdeg.1⟩).1
  hc2 : G.adj c₂ (feW R.pm R.z₂ R.P2).1
  hcM : G.adj c₁ (feW R.pm (R.pm R.u_b) R.Pmid).1
  x_q : {u : U // u ≠ u₂}
  hx_q : x_q ∈ R.Pmid ∨ x_q = R.u_b
  Q : List {u : U // u ≠ u₂}
  hQ : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) R.pm ⟨u₁, hdeg.1⟩ (R.pm x_q) Q
  hcQ : G.adj c₂ (feW R.pm (R.pm x_q) Q).1
  hQ_ne2 : feW R.pm (R.pm x_q) Q ≠ feW R.pm R.z₂ R.P2
  hQ_av : ∀ u ∈ Q, u ≠ ⟨u₁, hdeg.1⟩ ∧ u ≠ ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ ∧ u ≠ R.u_b
  hQP1 : ∀ u ∈ Q, u ∉ R.P1
  hQP2 : ∀ u ∈ Q, u ∉ R.P2
  hQPm : ∀ u ∈ Q, u ∉ R.Pmid
  hQLu1 : ∀ u ∈ Q, u ∉ R.Lu1
  hQLu2 : ∀ u ∈ Q, u ∉ R.Lu2

/-- Package for McCuaig's H32b configuration (two color-c1 paths to z₁, two color-c2 paths to z₂). -/
structure H32bData {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (G : BipGraph U W) (u₀ u₁ u₂ : U) (w₀ : W)
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂) (c₁ c₂ : U) where
  hc_pair : (c₁ = u₁ ∧ c₂ = u₂) ∨ (c₁ = u₂ ∧ c₂ = u₁)
  pm : {u : U // u ≠ u₂} ≃ {w : W // w ≠ w₀}
  hpm : ∀ u, (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj u (pm u)
  z₁ : {w : W // w ≠ w₀}
  z₂ : {w : W // w ≠ w₀}
  hz12 : z₁ ≠ z₂
  hv0_pm : pm ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ = z₂
  hv0_z1 : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ z₁
  P11 : List {u : U // u ≠ u₂}
  P12 : List {u : U // u ≠ u₂}
  P21 : List {u : U // u ≠ u₂}
  P22 : List {u : U // u ≠ u₂}
  hP11 : MatchedChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ z₁ P11
  hP12 : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ z₁ P12
  hP21 : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ z₂ P21
  hP22 : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ z₂ P22
  hc11 : G.adj c₁ (pm ⟨u₁, hdeg.1⟩).1
  hc12 : G.adj c₁ (feW pm z₁ P12).1
  hc21 : G.adj c₂ (feW pm z₂ P21).1
  hc22 : G.adj c₂ (feW pm z₂ P22).1
  he1 : pm ⟨u₁, hdeg.1⟩ ≠ feW pm z₁ P12
  he2 : feW pm z₂ P21 ≠ feW pm z₂ P22
  hP11_av : ∀ u ∈ P11, u ≠ ⟨u₁, hdeg.1⟩ ∧ u ≠ ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩
  hP12_av : ∀ u ∈ P12, u ≠ ⟨u₁, hdeg.1⟩ ∧ u ≠ ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩
  hP21_av : ∀ u ∈ P21, u ≠ ⟨u₁, hdeg.1⟩ ∧ u ≠ ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩
  hP22_av : ∀ u ∈ P22, u ≠ ⟨u₁, hdeg.1⟩ ∧ u ≠ ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩
  h11_12 : ∀ u ∈ P11, u ∉ P12
  h11_21 : ∀ u ∈ P11, u ∉ P21
  h11_22 : ∀ u ∈ P11, u ∉ P22
  h12_21 : ∀ u ∈ P12, u ∉ P21
  h12_22 : ∀ u ∈ P12, u ∉ P22
  h21_22 : ∀ u ∈ P21, u ∉ P22


end Case3O2Wire
end MathLean.Erdos151.D5.BicWCaseB

-- === Merged from hbicw_case3_o2_close2.lean ===
namespace MathLean.Erdos151.D5.BicWCaseB

open MathLean.Erdos151.D1 MathLean.Erdos151.D2 MathLean.Erdos151.D3 MathLean.Erdos151.D5
open MathLean.Erdos151.D5.SphereMap
open MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.CaseB2
open MathLean.Erdos151.D5.BicW

section Case3O2Close2

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-! ### Helper 1: Transporting across the u₁ ↔ u₂ swap isomorphism -/

/-- Swap u₁ ↔ u₂ in HasDegTwoW. -/
lemma hasDegTwoW_swap {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂) :
    HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₂ u₁ :=
  ⟨hdeg.1.symm, fun u ↦ (hdeg.2 u).trans or_comm⟩

/-- The canonical isomorphism between bicontractW(..., u₂, u₁) and bicontractW(..., u₁, u₂). -/
noncomputable def bicontractW_swapIso {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂) :
    BipGraph.Iso (bicontractW (deleteEdge G u₀ w₀) w₀ u₂ u₁)
                 (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) :=
  { eU :=
      { toFun := fun u ↦ if h : u.1 = u₂ then ⟨u₁, hdeg.1⟩ else ⟨u.1, h⟩
        invFun := fun u ↦ if h : u.1 = u₁ then ⟨u₂, hdeg.1.symm⟩ else ⟨u.1, h⟩
        left_inv := fun ⟨u, hu⟩ ↦ by
          by_cases h : u = u₂
          · subst h; simp
          · simp [h, hu]
        right_inv := fun ⟨u, hu⟩ ↦ by
          by_cases h : u = u₁
          · subst h; simp
          · simp [h, hu] }
    eW := Equiv.refl _
    map_adj := fun ⟨u, hu⟩ w ↦ by
      by_cases h : u = u₂
      · subst h
        simp [bicontractW, deleteEdge, or_comm]
      · simp only [Equiv.coe_fn_mk, dif_neg h, Equiv.refl_apply, bicontractW, deleteEdge]
        have hu1 : u ≠ u₁ := hu
        simp [h, hu1] }

/-- Transport AltChain along a BipGraph.Iso. -/
lemma altChain_mapIso {U₁ W₁ U₂ W₂ : Type} [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁] [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H₁ : BipGraph U₁ W₁} {H₂ : BipGraph U₂ W₂} (e : BipGraph.Iso H₁ H₂)
    {pm : U₁ ≃ W₁} {a : U₁} {b : W₁} {L : List U₁}
    (hL : AltChain H₁ pm a b L) :
    AltChain H₂ (e.eU.symm.trans (pm.trans e.eW)) (e.eU a) (e.eW b) (L.map e.eU) := by
  refine ⟨hL.nodup.map e.eU.injective, fun hnil ↦ ?_, fun hpos ↦ ?_, fun r hr ↦ ?_, fun hpos ↦ ?_⟩
  · have hnil' : L.length = 0 := by simpa using hnil
    exact (e.map_adj a b).mpr (hL.empty_adj hnil')
  · simp only [List.length_map] at hpos
    rw [List.getElem_map]
    simpa [Equiv.trans_apply] using (e.map_adj a (pm (L[0]'hpos))).mpr (hL.head_adj hpos)
  · simp only [List.length_map] at hr
    rw [List.getElem_map, List.getElem_map]
    simpa [Equiv.trans_apply] using (e.map_adj (L[r]'(by omega)) (pm (L[r + 1]'hr))).mpr (hL.mid_adj r hr)
  · simp only [List.length_map] at hpos
    simp only [List.length_map, List.getElem_map]
    exact (e.map_adj (L[L.length - 1]'(by omega)) b).mpr (hL.last_adj hpos)

/-- Transport MatchedChain along a BipGraph.Iso. -/
lemma matchedChain_mapIso {U₁ W₁ U₂ W₂ : Type} [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁] [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H₁ : BipGraph U₁ W₁} {H₂ : BipGraph U₂ W₂} (e : BipGraph.Iso H₁ H₂)
    {pm : U₁ ≃ W₁} {a : U₁} {b : W₁} {L : List U₁}
    (hL : MatchedChain H₁ pm a b L) :
    MatchedChain H₂ (e.eU.symm.trans (pm.trans e.eW)) (e.eU a) (e.eW b) (L.map e.eU) := by
  refine ⟨hL.nodup.map e.eU.injective, fun hnil ↦ ?_, fun hpos ↦ ?_, fun r hr ↦ ?_, fun hpos ↦ ?_⟩
  · have hnil' : L.length = 0 := by simpa using hnil
    simpa [Equiv.trans_apply] using congrArg e.eW (hL.empty_eq hnil')
  · simp only [List.length_map] at hpos
    rw [List.getElem_map]
    simpa [Equiv.trans_apply] using (e.map_adj (L[0]'hpos) (pm a)).mpr (hL.head_adj hpos)
  · simp only [List.length_map] at hr
    rw [List.getElem_map, List.getElem_map]
    simpa [Equiv.trans_apply] using (e.map_adj (L[r + 1]'hr) (pm (L[r]'(by omega)))).mpr (hL.mid_adj r hr)
  · simp only [List.length_map] at hpos
    simp only [List.length_map, List.getElem_map]
    simpa [Equiv.trans_apply] using congrArg e.eW (hL.last_eq hpos)

/-- Transport feW along a BipGraph.Iso. -/
lemma feW_mapIso {U₁ W₁ U₂ W₂ : Type} [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁] [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H₁ : BipGraph U₁ W₁} {H₂ : BipGraph U₂ W₂} (e : BipGraph.Iso H₁ H₂)
    (pm : U₁ ≃ W₁) (w : W₁) (L : List U₁) :
    feW (e.eU.symm.trans (pm.trans e.eW)) (e.eW w) (L.map e.eU) = e.eW (feW pm w L) := by
  cases L with
  | nil => rfl
  | cons x xs => simp [feW]

/-- Transport RawH32A along a BipGraph.Iso. -/
noncomputable def rawH32A_mapIso {U₁ W₁ U₂ W₂ : Type} [Fintype U₁] [Fintype W₁] [DecidableEq U₁] [DecidableEq W₁]
    [Fintype U₂] [Fintype W₂] [DecidableEq U₂] [DecidableEq W₂]
    {H₁ : BipGraph U₁ W₁} {H₂ : BipGraph U₂ W₂} (e : BipGraph.Iso H₁ H₂)
    {v₁ v₀ : U₁} (R : RawH32A H₁ v₁ v₀) : RawH32A H₂ (e.eU v₁) (e.eU v₀) where
  pm := e.eU.symm.trans (R.pm.trans e.eW)
  hpm := fun u ↦ by
    have h := (e.map_adj (e.eU.symm u) (R.pm (e.eU.symm u))).mpr (R.hpm (e.eU.symm u))
    simpa [Equiv.trans_apply] using h
  u_b := e.eU R.u_b
  hub0 := fun h ↦ R.hub0 (e.eU.injective h)
  hub1 := fun h ↦ R.hub1 (e.eU.injective h)
  z₁ := e.eW R.z₁
  z₂ := e.eW R.z₂
  hz12 := fun h ↦ R.hz12 (e.eW.injective h)
  h02 := by simpa [Equiv.trans_apply] using congrArg e.eW R.h02
  h01 := (e.map_adj v₀ R.z₁).mpr R.h01
  P1 := R.P1.map e.eU
  P2 := R.P2.map e.eU
  Lu1 := R.Lu1.map e.eU
  Lu2 := R.Lu2.map e.eU
  Pmid := R.Pmid.map e.eU
  hP1 := matchedChain_mapIso e R.hP1
  hP2 := altChain_mapIso e R.hP2
  hLu1 := altChain_mapIso e R.hLu1
  hLu2 := altChain_mapIso e R.hLu2
  hPmid := by simpa [Equiv.trans_apply] using altChain_mapIso e R.hPmid
  hav := fun L hL u hu ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl <;>
    · rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
      have h := R.hav _ (by simp) x hx
      exact ⟨fun he ↦ h.1 (e.eU.injective he), fun he ↦ h.2.1 (e.eU.injective he), fun he ↦ h.2.2 (e.eU.injective he)⟩
  hdisj := fun a b hab u hu hv ↦ by
    have hmap : ∀ i : Fin 5, ([R.P1.map e.eU, R.P2.map e.eU, R.Lu1.map e.eU, R.Lu2.map e.eU, R.Pmid.map e.eU].get i) =
        ([R.P1, R.P2, R.Lu1, R.Lu2, R.Pmid].get i).map e.eU := fun i ↦ by fin_cases i <;> rfl
    rw [hmap a] at hu; rw [hmap b] at hv
    rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
    rcases List.mem_map.mp hv with ⟨y, hy, hxy⟩
    exact R.hdisj a b hab x hx (e.eU.injective hxy ▸ hy)

/-- Symmetric version of not_pfaffian_of_RawH32A_112 for any (c₁, c₁, c₂) with {c₁, c₂} = {u₁, u₂}. -/
theorem not_pfaffian_of_RawH32A_c112
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (hpf : HasBipartitePfaffianSigning G) (hadj : G.adj u₀ w₀)
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    {c₁ c₂ : U} (hc_pair : (c₁ = u₁ ∧ c₂ = u₂) ∨ (c₁ = u₂ ∧ c₂ = u₁))
    (R : RawH32A (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₁, hdeg.1⟩ ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩)
    (hc1 : G.adj c₁ (R.pm ⟨u₁, hdeg.1⟩).1)
    (hc2 : G.adj c₁ (feW R.pm R.z₂ R.P2).1)
    (hcM : G.adj c₂ (feW R.pm (R.pm R.u_b) R.Pmid).1) : False := by
  rcases hc_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact not_pfaffian_of_RawH32A_112 hpf hadj hdeg R hc1 hc2 hcM
  · let hdeg_sw := hasDegTwoW_swap hdeg
    let e := bicontractW_swapIso hdeg_sw
    have hev1 : e.eU ⟨c₂, hdeg.1⟩ = ⟨c₁, hdeg_sw.1⟩ := by simp [e, bicontractW_swapIso]
    have hev0 : e.eU ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ =
        ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg_sw).2⟩ := by
      have hu01 := (u0_ne_u1_u2_of_hasDegTwoW hdeg).1
      simp [e, bicontractW_swapIso, hu01]
    let R' := rawH32A_mapIso e R
    let hR' : RawH32A (bicontractW (deleteEdge G u₀ w₀) w₀ c₁ c₂)
        ⟨c₁, hdeg_sw.1⟩ ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg_sw).2⟩ :=
      { pm := R'.pm, hpm := R'.hpm, u_b := R'.u_b
        hub0 := hev0 ▸ R'.hub0, hub1 := hev1 ▸ R'.hub1
        z₁ := R'.z₁, z₂ := R'.z₂, hz12 := R'.hz12
        h02 := hev0 ▸ R'.h02, h01 := hev0 ▸ R'.h01
        P1 := R'.P1, P2 := R'.P2, Lu1 := R'.Lu1, Lu2 := R'.Lu2, Pmid := R'.Pmid
        hP1 := hev1 ▸ R'.hP1, hP2 := hev1 ▸ R'.hP2
        hLu1 := R'.hLu1, hLu2 := R'.hLu2, hPmid := hev1 ▸ R'.hPmid
        hav := hev1 ▸ hev0 ▸ R'.hav, hdisj := R'.hdisj }
    apply not_pfaffian_of_RawH32A_112 hpf hadj hdeg_sw hR'
    · convert hc1 using 2
      change R'.pm ⟨c₁, hdeg_sw.1⟩ = R.pm ⟨c₂, hdeg.1⟩
      rw [← hev1]; simp [R', rawH32A_mapIso, e, bicontractW_swapIso]
    · convert hc2 using 2
      exact feW_mapIso e R.pm R.z₂ R.P2
    · convert hcM using 2
      have hpmub : R'.pm R'.u_b = e.eW (R.pm R.u_b) := by simp [R', rawH32A_mapIso]
      change feW R'.pm (R'.pm R'.u_b) R'.Pmid = feW R.pm (R.pm R.u_b) R.Pmid
      rw [hpmub]; exact feW_mapIso e R.pm (R.pm R.u_b) R.Pmid

/-- Symmetric version of not_pfaffian_of_H32a_nil for any {c₁, c₂} = {u₁, u₂}. -/
theorem not_pfaffian_of_H32a_nil_c
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (hpf : HasBipartitePfaffianSigning G) (hadj : G.adj u₀ w₀)
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    {c₁ c₂ : U} (hc_pair : (c₁ = u₁ ∧ c₂ = u₂) ∨ (c₁ = u₂ ∧ c₂ = u₁))
    (pm : {u : U // u ≠ u₂} ≃ {w : W // w ≠ w₀})
    (hpm : ∀ u, (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj u (pm u))
    (z₁ z₂ : {w : W // w ≠ w₀}) (hz12 : z₁ ≠ z₂)
    (h02 : pm ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ = z₂)
    (h01 : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ z₁)
    (P11 P21 P12 P22 : List {u : U // u ≠ u₂})
    (h11 : MatchedChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ z₁ P11)
    (h21 : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ z₁ P21)
    (h12 : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ z₂ P12)
    (h22 : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ z₂ P22)
    (hc11 : G.adj c₁ (pm ⟨u₁, hdeg.1⟩).1)
    (hc21 : G.adj c₂ (feW pm z₁ P21).1)
    (hc12 : G.adj c₁ (feW pm z₂ P12).1)
    (hc22 : G.adj c₂ (feW pm z₂ P22).1)
    (hav : ∀ L ∈ [P11, P21, P12, P22], ∀ u ∈ L, u.1 ≠ u₀ ∧ u.1 ≠ u₁)
    (hdisj : ∀ (a b : Fin 4), a ≠ b →
      ∀ u ∈ ([P11, P21, P12, P22].get a), u ∉ ([P11, P21, P12, P22].get b)) : False := by
  rcases hc_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact not_pfaffian_of_H32a_nil hpf hadj hdeg pm hpm z₁ z₂ hz12 h02 h01 P11 P21 P12 P22
      h11 h21 h12 h22 hc11 hc21 hc12 hc22 hav hdisj
  · let hdeg_sw := hasDegTwoW_swap hdeg
    let e := bicontractW_swapIso hdeg_sw
    let pm' := e.eU.symm.trans (pm.trans e.eW)
    have hev1 : e.eU ⟨c₂, hdeg.1⟩ = ⟨c₁, hdeg_sw.1⟩ := by simp [e, bicontractW_swapIso]
    have hev0 : e.eU ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ =
        ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg_sw).2⟩ := by
      have hu01 := (u0_ne_u1_u2_of_hasDegTwoW hdeg).1
      simp [e, bicontractW_swapIso, hu01]
    exact not_pfaffian_of_H32a_nil hpf hadj hdeg_sw pm'
      (fun u ↦ by
        have h := (e.map_adj (e.eU.symm u) (pm (e.eU.symm u))).mpr (hpm (e.eU.symm u))
        simpa [pm', Equiv.trans_apply] using h)
      (e.eW z₁) (e.eW z₂) (fun h ↦ hz12 (e.eW.injective h))
      (by rw [← hev0]; simpa [pm', Equiv.trans_apply] using congrArg e.eW h02)
      (by rw [← hev0]; exact (e.map_adj _ _).mpr h01)
      (P11.map e.eU) (P21.map e.eU) (P12.map e.eU) (P22.map e.eU)
      (hev1 ▸ matchedChain_mapIso e h11) (hev1 ▸ altChain_mapIso e h21)
      (hev1 ▸ altChain_mapIso e h12) (hev1 ▸ altChain_mapIso e h22)
      (by rw [← hev1]; simpa [pm', e, bicontractW_swapIso] using hc11)
      (by rw [feW_mapIso e pm z₁ P21]; exact hc21)
      (by rw [feW_mapIso e pm z₂ P12]; exact hc12)
      (by rw [feW_mapIso e pm z₂ P22]; exact hc22)
      (fun L hL u hu ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl | rfl | rfl <;>
        · rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
          have h := hav _ (by simp) x hx
          refine ⟨fun h0 ↦ h.1 ?_, fun h2 ↦ ?_⟩
          · have : e.eU x = e.eU ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ := Subtype.ext (by rw [hev0]; exact h0)
            exact congrArg Subtype.val (e.eU.injective this)
          · have : e.eU x = e.eU ⟨c₂, hdeg.1⟩ := Subtype.ext (by rw [hev1]; exact h2)
            exact h.2 (congrArg Subtype.val (e.eU.injective this)))
      (fun a b hab u hu hv ↦ by
        have hmap : ∀ i : Fin 4, ([P11.map e.eU, P21.map e.eU, P12.map e.eU, P22.map e.eU].get i) =
            ([P11, P21, P12, P22].get i).map e.eU := fun i ↦ by fin_cases i <;> rfl
        rw [hmap a] at hu; rw [hmap b] at hv
        rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
        rcases List.mem_map.mp hv with ⟨y, hy, hxy⟩
        exact hdisj a b hab x hx (e.eU.injective hxy ▸ hy))

/-! ### Helper 2: lemma32a_altChain -/

/-- Convert a directed path P (from u_0 to t with H.adj v₁ (pm u_0)) to AltChain H pm v₁ (pm t) P.dropLast. -/
lemma altChain_of_dirPath_dropLast {H : BipGraph U W} {pm : U ≃ W} {v₁ : U} {P : List U}
    (hP_ne : P ≠ []) (hP_nd : P.Nodup)
    (hfirst : H.adj v₁ (pm (P[0]'(List.length_pos_of_ne_nil hP_ne))))
    (hst : ∀ i (hi : i + 1 < P.length), H.adj (P[i]'(by omega)) (pm (P[i + 1]'hi))) :
    AltChain H pm v₁ (pm (P[P.length - 1]'(by have := List.length_pos_of_ne_nil hP_ne; omega))) P.dropLast := by
  have hpos := List.length_pos_of_ne_nil hP_ne
  refine ⟨hP_nd.sublist (List.dropLast_sublist _), ?_, ?_, ?_, ?_⟩
  · intro h0; rw [List.length_dropLast] at h0
    have h1 : P.length = 1 := by omega
    have hidx : P.length - 1 = 0 := by omega
    simp only [hidx]; exact hfirst
  · intro hp; rw [List.length_dropLast] at hp
    rw [List.getElem_dropLast]; exact hfirst
  · intro k hk; rw [List.length_dropLast] at hk
    rw [List.getElem_dropLast, List.getElem_dropLast]; exact hst k (by omega)
  · intro hp; rw [List.length_dropLast] at hp
    rw [List.getElem_dropLast]
    have hst' := hst (P.length - 2) (by omega)
    have h1 : P.dropLast.length - 1 = P.length - 2 := by rw [List.length_dropLast]; omega
    have h2 : P.length - 2 + 1 = P.length - 1 := by omega
    simpa only [h1, h2] using hst'

/-- Wrapper around lemma32a_dirPaths: given an AltChain P2 from v₁ to pm x_end (with T x_end)
avoiding T, and a new edge (v₁, w_e) with w_e ≠ feW pm (pm x_end) P2, produces disjoint AltChains
P2' (v₁ → pm x_end) and Q' (v₁ → pm t, for some t with T t) avoiding T, whose first edges are
{feW pm (pm x_end) P2, w_e}. -/
lemma lemma32a_altChain {H : BipGraph U W} (hbr : H.IsBrace) (h4 : 4 ≤ Fintype.card U)
    (pm : U ≃ W) (T : U → Prop) [DecidablePred T]
    (hT2 : ∃ t₁ t₂, t₁ ≠ t₂ ∧ T t₁ ∧ T t₂)
    (v₁ x_end : U) (hTx : T x_end)
    (P2 : List U) (hP2 : AltChain H pm v₁ (pm x_end) P2)
    (hP2_av : ∀ u ∈ P2, ¬ T u)
    (w_e : W) (hw_e : H.adj v₁ w_e) (hw_ne : w_e ≠ feW pm (pm x_end) P2) :
    ∃ (P2' : List U) (t : U) (Q' : List U),
      T t ∧
      AltChain H pm v₁ (pm x_end) P2' ∧
      AltChain H pm v₁ (pm t) Q' ∧
      (∀ u ∈ P2', ¬ T u) ∧
      (∀ u ∈ Q', ¬ T u) ∧
      (∀ u ∈ P2', u ∉ Q') ∧
      ((feW pm (pm x_end) P2' = feW pm (pm x_end) P2 ∧ feW pm (pm t) Q' = w_e) ∨
       (feW pm (pm x_end) P2' = w_e ∧ feW pm (pm t) Q' = feW pm (pm x_end) P2)) := by
  classical
  let u_e : U := pm.symm w_e
  have hpm_ue : pm u_e = w_e := Equiv.apply_symm_apply pm w_e
  by_cases hTue : T u_e
  · exact ⟨P2, u_e, [], hTue, hP2,
      ⟨List.nodup_nil, fun _ ↦ hpm_ue ▸ hw_e, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩,
      hP2_av, (fun _ h ↦ nomatch h), (fun _ _ h ↦ nomatch h), Or.inl ⟨rfl, hpm_ue⟩⟩
  · cases hP2_eq : P2 with
    | nil =>
      obtain ⟨Q, hQ_ne, hQ_nd, hQ0, hQl, hQst, hQint⟩ :=
        exists_dirPath_to_set hbr h4 pm T ⟨x_end, hTx⟩ u_e
      let t := Q[Q.length - 1]'(by have := List.length_pos_of_ne_nil hQ_ne; omega)
      have hQ_len : 1 < Q.length := by
        have hpos := List.length_pos_of_ne_nil hQ_ne
        by_contra hle
        have h1 : Q.length = 1 := by omega
        have : t = u_e := by dsimp only [t]; rw [← hQ0]; congr 1; omega
        exact hTue (this ▸ hQl)
      have hQ' : AltChain H pm v₁ (pm t) Q.dropLast :=
        altChain_of_dirPath_dropLast hQ_ne hQ_nd (by rw [hQ0, hpm_ue]; exact hw_e) hQst
      have hQ'_av : ∀ u ∈ Q.dropLast, ¬ T u := by
        intro u hu
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
        rw [List.length_dropLast] at hi
        rw [List.getElem_dropLast]
        exact hQint i (by omega)
      have hfeQ : feW pm (pm t) Q.dropLast = w_e := by
        have hpos : 0 < Q.dropLast.length := by rw [List.length_dropLast]; omega
        rw [feW_eq_of_pos pm (pm t) Q.dropLast hpos, List.getElem_dropLast, hQ0, hpm_ue]
      exact ⟨[], t, Q.dropLast, hQl, hP2_eq ▸ hP2, hQ',
        (fun _ h ↦ nomatch h), hQ'_av, (fun _ h ↦ nomatch h), Or.inl ⟨rfl, hfeQ⟩⟩
    | cons u_a rest =>
      have hP2' : AltChain H pm v₁ (pm x_end) (u_a :: rest) := hP2_eq ▸ hP2
      have hP2'_av : ∀ u ∈ (u_a :: rest), ¬ T u := hP2_eq ▸ hP2_av
      have hua_notT : ¬ T u_a := hP2'_av u_a List.mem_cons_self
      have hua_ne : u_a ≠ u_e := by
        intro heq; apply hw_ne
        rw [hP2_eq, feW, heq, hpm_ue]
      let Pa : List U := (u_a :: rest) ++ [x_end]
      have hPa_ne : Pa ≠ [] := by simp [Pa]
      have hPa_nd : Pa.Nodup := by
        rw [List.nodup_append]
        refine ⟨hP2'.nodup, List.nodup_singleton _, fun x hx y hy hxy ↦ ?_⟩
        rw [List.mem_singleton] at hy; subst hy; subst hxy
        exact hP2'_av x hx hTx
      have hPa_0 : Pa[0]'(List.length_pos_of_ne_nil hPa_ne) = u_a := rfl
      have hPa_len : Pa.length = (u_a :: rest).length + 1 := by simp [Pa]
      have hPa_last_eq : Pa[Pa.length - 1]'(by omega) = x_end := by
        dsimp only [Pa]; rw [List.getElem_append_right (by simp)]; simp
      have hPa_st : ∀ i (hi : i + 1 < Pa.length), H.adj (Pa[i]'(by omega)) (pm (Pa[i + 1]'hi)) := by
        intro i hi
        by_cases hlt : i + 1 < (u_a :: rest).length
        · have h1 : Pa[i]'(by omega) = (u_a :: rest)[i]'(by omega) := List.getElem_append_left (by omega)
          have h2 : Pa[i + 1]'hi = (u_a :: rest)[i + 1]'hlt := List.getElem_append_left hlt
          rw [h1, h2]; exact hP2'.mid_adj i hlt
        · have hi_eq : i = (u_a :: rest).length - 1 := by omega
          have h1 : Pa[i]'(by omega) = (u_a :: rest)[(u_a :: rest).length - 1]'(by simp) := by
            dsimp only [Pa]; rw [List.getElem_append_left (by omega)]; congr 1
          have h2 : Pa[i + 1]'hi = x_end := by
            dsimp only [Pa]; rw [List.getElem_append_right (by omega)]; simp [hi_eq]
          rw [h1, h2]; exact hP2'.last_adj (by simp)
      have hPa_int : ∀ i (hi : i + 1 < Pa.length), ¬ T (Pa[i]'(by omega)) := by
        intro i hi
        have h1 : Pa[i]'(by omega) = (u_a :: rest)[i]'(by omega) := List.getElem_append_left (by omega)
        rw [h1]; exact hP2'_av _ (List.getElem_mem _)
      obtain ⟨P', Q, hP'_ne, hQ_ne, hP'_nd, hQ_nd, h0_or, hP'_last, hQ_last, hP'_st, hQ_st, hP'_int, hQ_int, hPQ_disj⟩ :=
        lemma32a_dirPaths hbr h4 pm T hT2 u_a u_e hua_ne hua_notT hTue Pa hPa_ne hPa_nd hPa_0
          (hPa_last_eq ▸ hTx) hPa_st hPa_int
      have hP'_last' : P'[P'.length - 1]'(by have := List.length_pos_of_ne_nil hP'_ne; omega) = x_end :=
        hP'_last.trans hPa_last_eq
      let t := Q[Q.length - 1]'(by have := List.length_pos_of_ne_nil hQ_ne; omega)
      have hP'_len : 1 < P'.length := by
        have hpos := List.length_pos_of_ne_nil hP'_ne
        by_contra hle; have h1 : P'.length = 1 := by omega
        have h0_eq : P'[0]'hpos = x_end := by rw [← hP'_last']; congr 1; omega
        rcases h0_or with ⟨ha, _⟩ | ⟨hb, _⟩
        · exact hua_notT ((ha.symm.trans h0_eq) ▸ hTx)
        · exact hTue ((hb.symm.trans h0_eq) ▸ hTx)
      have hQ_len : 1 < Q.length := by
        have hpos := List.length_pos_of_ne_nil hQ_ne
        by_contra hle; have h1 : Q.length = 1 := by omega
        have h0_eq : Q[0]'hpos = t := by dsimp only [t]; congr 1; omega
        rcases h0_or with ⟨_, hb⟩ | ⟨_, ha⟩
        · exact hTue ((hb.symm.trans h0_eq) ▸ hQ_last)
        · exact hua_notT ((ha.symm.trans h0_eq) ▸ hQ_last)
      have hv1_ua : H.adj v₁ (pm u_a) := hP2'.head_adj (by simp)
      have hv1_ue : H.adj v₁ (pm u_e) := hpm_ue ▸ hw_e
      have hP'_first : H.adj v₁ (pm (P'[0]'(List.length_pos_of_ne_nil hP'_ne))) := by
        rcases h0_or with ⟨ha, _⟩ | ⟨hb, _⟩ <;> [rw [ha]; rw [hb]] <;> assumption
      have hQ_first : H.adj v₁ (pm (Q[0]'(List.length_pos_of_ne_nil hQ_ne))) := by
        rcases h0_or with ⟨_, hb⟩ | ⟨_, ha⟩ <;> [rw [hb]; rw [ha]] <;> assumption
      refine ⟨P'.dropLast, t, Q.dropLast, hQ_last,
        hP'_last' ▸ altChain_of_dirPath_dropLast hP'_ne hP'_nd hP'_first hP'_st,
        altChain_of_dirPath_dropLast hQ_ne hQ_nd hQ_first hQ_st,
        fun u hu ↦ by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
          rw [List.length_dropLast] at hi; rw [List.getElem_dropLast]; exact hP'_int i (by omega),
        fun u hu ↦ by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
          rw [List.length_dropLast] at hi; rw [List.getElem_dropLast]; exact hQ_int i (by omega),
        fun u huP huQ ↦ by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem huP
          obtain ⟨j, hj, hju⟩ := List.getElem_of_mem huQ
          rw [List.length_dropLast] at hi hj
          rw [List.getElem_dropLast] at hju
          have h1 : P'.dropLast[i]'(by rw [List.length_dropLast]; exact hi) = P'[i]'(by omega) := List.getElem_dropLast _
          exact hPQ_disj i (by omega) j (by omega) (h1.symm.trans hju.symm),
        ?_⟩
      have hfeP : feW pm (pm x_end) P'.dropLast = pm (P'[0]'(List.length_pos_of_ne_nil hP'_ne)) := by
        have hp : 0 < P'.dropLast.length := by rw [List.length_dropLast]; omega
        rw [feW_eq_of_pos pm _ _ hp, List.getElem_dropLast]
      have hfeQ : feW pm (pm t) Q.dropLast = pm (Q[0]'(List.length_pos_of_ne_nil hQ_ne)) := by
        have hp : 0 < Q.dropLast.length := by rw [List.length_dropLast]; omega
        rw [feW_eq_of_pos pm _ _ hp, List.getElem_dropLast]
      rw [hfeP, hfeQ, feW]
      rcases h0_or with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · left; rw [ha, hb, hpm_ue]; exact ⟨rfl, rfl⟩
      · right; rw [ha, hb, hpm_ue]; exact ⟨rfl, rfl⟩

/-! ### Helper 3: not_pfaffian_of_H32_1112 (Case E reduction to H32b / H32h) -/

/-- Given RawH32A with colors (c₁, c₂, c₁) and a second c₂-edge w_e ≠ feW P2,
reduces completely to H32bData or H32hData (or direct False via H32d/H32a)! -/
theorem not_pfaffian_of_H32_1112
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (h5 : 5 ≤ Fintype.card U) (hpf : HasBipartitePfaffianSigning G) (hadj : G.adj u₀ w₀)
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hHbr : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).IsBrace)
    {c₁ c₂ : U} (hc_pair : (c₁ = u₁ ∧ c₂ = u₂) ∨ (c₁ = u₂ ∧ c₂ = u₁))
    (R : RawH32A (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₁, hdeg.1⟩ ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩)
    (hc1 : G.adj c₁ (R.pm ⟨u₁, hdeg.1⟩).1)
    (hc2 : G.adj c₂ (feW R.pm R.z₂ R.P2).1)
    (hcM : G.adj c₁ (feW R.pm (R.pm R.u_b) R.Pmid).1)
    (w_e : {w : W // w ≠ w₀})
    (hw_e : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj ⟨u₁, hdeg.1⟩ w_e)
    (hc_e : G.adj c₂ w_e.1)
    (hw_ne : w_e ≠ feW R.pm R.z₂ R.P2)
    (hH32b : ∀ c₁' c₂', H32bData G u₀ u₁ u₂ w₀ hdeg c₁' c₂' → False)
    (hH32h : ∀ c₁' c₂', H32hData G u₀ u₁ u₂ w₀ hdeg c₁' c₂' → False) : False := by
  classical
  let H := bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂
  let v₁ : {u : U // u ≠ u₂} := ⟨u₁, hdeg.1⟩
  let v₀ : {u : U // u ≠ u₂} := ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩
  have hv10 : v₁ ≠ v₀ := fun h ↦ (u0_ne_u1_u2_of_hasDegTwoW hdeg).1 (congrArg Subtype.val h).symm
  have h4 : 4 ≤ Fintype.card {u : U // u ≠ u₂} := by
    rw [Fintype.card_subtype_compl]; simp; omega
  let T : {u : U // u ≠ u₂} → Prop := fun u ↦
    u = v₀ ∨ u = v₁ ∨ u = R.u_b ∨ u ∈ R.P1 ∨ u ∈ R.Lu1 ∨ u ∈ R.Lu2 ∨ u ∈ R.Pmid
  have hT2 : ∃ t₁ t₂, t₁ ≠ t₂ ∧ T t₁ ∧ T t₂ := ⟨v₁, v₀, hv10, Or.inr (Or.inl rfl), Or.inl rfl⟩
  have hP2_av : ∀ u ∈ R.P2, ¬ T u := by
    intro u hu hTu
    have hav := R.hav R.P2 (by simp) u hu
    rcases hTu with rfl | rfl | rfl | h | h | h | h
    · exact hav.1 rfl
    · exact hav.2.1 rfl
    · exact hav.2.2 rfl
    · exact R.hdisj 1 0 (by decide) u hu h
    · exact R.hdisj 1 2 (by decide) u hu h
    · exact R.hdisj 1 3 (by decide) u hu h
    · exact R.hdisj 1 4 (by decide) u hu h
  obtain ⟨P2', t, Q', hTt, hP2', hQ', hP2'_av, hQ'_av, hP2'Q', hfe_or⟩ :=
    lemma32a_altChain hHbr h4 R.pm T hT2 v₁ v₀ (Or.inl rfl) R.P2 (R.h02.symm ▸ R.hP2) hP2_av w_e hw_e (R.h02.symm ▸ hw_ne)
  have hP2'_z2 : AltChain H R.pm v₁ R.z₂ P2' := R.h02 ▸ hP2'
  have hcP2' : G.adj c₂ (feW R.pm R.z₂ P2').1 := by
    rw [← R.h02]; rcases hfe_or with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
    · exact R.h02 ▸ hc2
    · exact hc_e
  have hcQ' : G.adj c₂ (feW R.pm (R.pm t) Q').1 := by
    rcases hfe_or with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]
    · exact hc_e
    · exact R.h02 ▸ hc2
  have hfe_ne : feW R.pm R.z₂ P2' ≠ feW R.pm (R.pm t) Q' := by
    rw [← R.h02]; rcases hfe_or with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact (R.h02.symm ▸ hw_ne).symm
    · exact R.h02.symm ▸ hw_ne
  have hPmLu1 : AltChain H R.pm v₁ R.z₁ (R.Pmid ++ R.u_b :: R.Lu1) :=
    altChain_concat R.hPmid R.hLu1 (fun h ↦ (R.hav R.Pmid (by simp) R.u_b h).2.2 rfl)
      (fun h ↦ (R.hav R.Lu1 (by simp) R.u_b h).2.2 rfl) (fun u hu h ↦ R.hdisj 4 2 (by decide) u hu h)
  have hPmLu2 : AltChain H R.pm v₁ R.z₂ (R.Pmid ++ R.u_b :: R.Lu2) :=
    altChain_concat R.hPmid R.hLu2 (fun h ↦ (R.hav R.Pmid (by simp) R.u_b h).2.2 rfl)
      (fun h ↦ (R.hav R.Lu2 (by simp) R.u_b h).2.2 rfl) (fun u hu h ↦ R.hdisj 4 3 (by decide) u hu h)
  have hfe_PmLu1 : feW R.pm R.z₁ (R.Pmid ++ R.u_b :: R.Lu1) = feW R.pm (R.pm R.u_b) R.Pmid := by
    cases h : R.Pmid with
    | nil => simp [feW]
    | cons x xs => simp [feW]
  have hfe_PmLu2 : feW R.pm R.z₂ (R.Pmid ++ R.u_b :: R.Lu2) = feW R.pm (R.pm R.u_b) R.Pmid := by
    cases h : R.Pmid with
    | nil => simp [feW]
    | cons x xs => simp [feW]
  have hfe_v1_ne_Pm : R.pm v₁ ≠ feW R.pm (R.pm R.u_b) R.Pmid := by
    cases h : R.Pmid with
    | nil => simp [feW]; exact fun heq ↦ R.hub1 heq.symm
    | cons x xs =>
      simp [feW]; exact fun heq ↦ (R.hav R.Pmid (by simp) x (by rw [h]; simp)).2.1 heq.symm
  let R_new : RawH32A H v₁ v₀ :=
    { pm := R.pm, hpm := R.hpm, u_b := R.u_b, hub0 := R.hub0, hub1 := R.hub1
      z₁ := R.z₁, z₂ := R.z₂, hz12 := R.hz12, h02 := R.h02, h01 := R.h01
      P1 := R.P1, P2 := P2', Lu1 := R.Lu1, Lu2 := R.Lu2, Pmid := R.Pmid
      hP1 := R.hP1, hP2 := hP2'_z2, hLu1 := R.hLu1, hLu2 := R.hLu2, hPmid := R.hPmid
      hav := fun L hL u hu ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl | rfl | rfl | rfl
        · exact R.hav R.P1 (by simp) u hu
        · have hn := hP2'_av u hu
          exact ⟨fun h ↦ hn (Or.inl h), fun h ↦ hn (Or.inr (Or.inl h)), fun h ↦ hn (Or.inr (Or.inr (Or.inl h)))⟩
        · exact R.hav R.Lu1 (by simp) u hu
        · exact R.hav R.Lu2 (by simp) u hu
        · exact R.hav R.Pmid (by simp) u hu
      hdisj := fun a b hab u hu hv ↦ by
        fin_cases a <;> fin_cases b <;> dsimp at hu hv ⊢
        all_goals first
          | exact absurd rfl hab
          | exact hP2'_av u hu (Or.inr (Or.inr (Or.inr (Or.inl hv))))
          | exact hP2'_av u hu (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv)))))
          | exact hP2'_av u hu (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv))))))
          | exact hP2'_av u hu (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hv))))))
          | exact hP2'_av u hv (Or.inr (Or.inr (Or.inr (Or.inl hu))))
          | exact hP2'_av u hv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu)))))
          | exact hP2'_av u hv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu))))))
          | exact hP2'_av u hv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hu))))))
          | exact R.hdisj 0 2 (by decide) u hu hv | exact R.hdisj 0 3 (by decide) u hu hv | exact R.hdisj 0 4 (by decide) u hu hv
          | exact R.hdisj 2 0 (by decide) u hu hv | exact R.hdisj 2 3 (by decide) u hu hv | exact R.hdisj 2 4 (by decide) u hu hv
          | exact R.hdisj 3 0 (by decide) u hu hv | exact R.hdisj 3 2 (by decide) u hu hv | exact R.hdisj 3 4 (by decide) u hu hv
          | exact R.hdisj 4 0 (by decide) u hu hv | exact R.hdisj 4 2 (by decide) u hu hv | exact R.hdisj 4 3 (by decide) u hu hv }
  have hcase_P1 : t = v₁ ∨ t ∈ R.P1 → False := fun ht_or ↦ by
    obtain ⟨pm', P1', hpm', hpm'_eq, hpm'_v1, hP1', hP1'_sub⟩ :=
      matchedChain_replace_by_altChain R.pm R.hpm v₁ R.z₁ R.P1 Q' R.hP1
        (fun h ↦ (R.hav R.P1 (by simp) v₁ h).2.1 rfl) t ht_or hQ'
        (fun h ↦ hQ'_av v₁ h (Or.inr (Or.inl rfl)))
        (fun u hu h ↦ hQ'_av u hu (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have heq_v0 : pm' v₀ = R.pm v₀ := hpm'_eq v₀ hv10.symm (fun h ↦ hQ'_av v₀ h (Or.inl rfl))
      (fun h ↦ (R.hav R.P1 (by simp) v₀ h).1 rfl)
    have heq_ub : pm' R.u_b = R.pm R.u_b := hpm'_eq R.u_b R.hub1 (fun h ↦ hQ'_av R.u_b h (Or.inr (Or.inr (Or.inl rfl))))
      (fun h ↦ (R.hav R.P1 (by simp) R.u_b h).2.2 rfl)
    have heq_P2 : ∀ u ∈ P2', pm' u = R.pm u := fun u hu ↦
      hpm'_eq u (fun h ↦ hP2'_av u hu (Or.inr (Or.inl h))) (hP2'Q' u hu)
        (fun h ↦ hP2'_av u hu (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have heq_Lu1 : ∀ u ∈ R.Lu1, pm' u = R.pm u := fun u hu ↦
      hpm'_eq u (R.hav R.Lu1 (by simp) u hu).2.1 (fun h ↦ hQ'_av u h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu))))))
        (fun h ↦ R.hdisj 2 0 (by decide) u hu h)
    have heq_Lu2 : ∀ u ∈ R.Lu2, pm' u = R.pm u := fun u hu ↦
      hpm'_eq u (R.hav R.Lu2 (by simp) u hu).2.1 (fun h ↦ hQ'_av u h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu)))))))
        (fun h ↦ R.hdisj 3 0 (by decide) u hu h)
    have heq_Pm : ∀ u ∈ R.Pmid, pm' u = R.pm u := fun u hu ↦
      hpm'_eq u (R.hav R.Pmid (by simp) u hu).2.1 (fun h ↦ hQ'_av u h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hu)))))))
        (fun h ↦ R.hdisj 4 0 (by decide) u hu h)
    let R2 : RawH32A H v₁ v₀ :=
      { pm := pm', hpm := hpm', u_b := R.u_b, hub0 := R.hub0, hub1 := R.hub1
        z₁ := R.z₁, z₂ := R.z₂, hz12 := R.hz12, h02 := heq_v0.trans R.h02, h01 := R.h01
        P1 := P1', P2 := P2', Lu1 := R.Lu1, Lu2 := R.Lu2, Pmid := R.Pmid
        hP1 := hP1', hP2 := altChain_of_pm_eq hP2'_z2 heq_P2
        hLu1 := altChain_of_pm_eq R.hLu1 heq_Lu1, hLu2 := altChain_of_pm_eq R.hLu2 heq_Lu2
        hPmid := heq_ub.symm ▸ altChain_of_pm_eq R.hPmid heq_Pm
        hav := fun L hL u hu ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
          rcases hL with rfl | rfl | rfl | rfl | rfl
          · rcases hP1'_sub u hu with hQ | hP
            · exact ⟨fun h ↦ hQ'_av u hQ (Or.inl h), fun h ↦ hQ'_av u hQ (Or.inr (Or.inl h)),
                fun h ↦ hQ'_av u hQ (Or.inr (Or.inr (Or.inl h)))⟩
            · exact R.hav R.P1 (by simp) u hP
          · exact R_new.hav _ (by simp [R_new]) u hu
          · exact R.hav R.Lu1 (by simp) u hu
          · exact R.hav R.Lu2 (by simp) u hu
          · exact R.hav R.Pmid (by simp) u hu
        hdisj := fun a b hab u hu hv ↦ by
          have hP1'_no : ∀ (u : {u : U // u ≠ u₂}), u ∈ P1' →
              u ∉ P2' ∧ u ∉ R.Lu1 ∧ u ∉ R.Lu2 ∧ u ∉ R.Pmid := fun u hu ↦ by
            rcases hP1'_sub u hu with hQ | hP
            · exact ⟨fun h ↦ hP2'Q' u h hQ,
                fun h ↦ hQ'_av u hQ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))),
                fun h ↦ hQ'_av u hQ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
                fun h ↦ hQ'_av u hQ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))⟩
            · exact ⟨fun h ↦ hP2'_av u h (Or.inr (Or.inr (Or.inr (Or.inl hP)))),
                fun h ↦ R.hdisj 0 2 (by decide) u hP h,
                fun h ↦ R.hdisj 0 3 (by decide) u hP h,
                fun h ↦ R.hdisj 0 4 (by decide) u hP h⟩
          fin_cases a <;> fin_cases b <;> dsimp at hu hv ⊢
          all_goals first
            | exact absurd rfl hab
            | exact (hP1'_no u hu).1 hv | exact (hP1'_no u hu).2.1 hv | exact (hP1'_no u hu).2.2.1 hv | exact (hP1'_no u hu).2.2.2 hv
            | exact (hP1'_no u hv).1 hu | exact (hP1'_no u hv).2.1 hu | exact (hP1'_no u hv).2.2.1 hu | exact (hP1'_no u hv).2.2.2 hu
            | exact R_new.hdisj 1 2 (by decide) u hu hv | exact R_new.hdisj 1 3 (by decide) u hu hv | exact R_new.hdisj 1 4 (by decide) u hu hv
            | exact R_new.hdisj 2 1 (by decide) u hu hv | exact R_new.hdisj 2 3 (by decide) u hu hv | exact R_new.hdisj 2 4 (by decide) u hu hv
            | exact R_new.hdisj 3 1 (by decide) u hu hv | exact R_new.hdisj 3 2 (by decide) u hu hv | exact R_new.hdisj 3 4 (by decide) u hu hv
            | exact R_new.hdisj 4 1 (by decide) u hu hv | exact R_new.hdisj 4 2 (by decide) u hu hv | exact R_new.hdisj 4 3 (by decide) u hu hv }
    have hfe2 : feW pm' R.z₂ P2' = feW R.pm R.z₂ P2' := by
      rcases h : P2' with _ | ⟨x, xs⟩
      · rfl
      · simp [feW, heq_P2 x (by rw [h]; simp)]
    have hfeM : feW pm' (pm' R.u_b) R.Pmid = feW R.pm (R.pm R.u_b) R.Pmid := by
      cases h : R.Pmid with
      | nil => simp [feW, heq_ub]
      | cons x xs => simp [feW, heq_Pm x (by rw [h]; simp)]
    exact not_pfaffian_of_RawH32A_c112 hpf hadj hdeg (hc_pair.symm.imp (fun h ↦ ⟨h.2, h.1⟩) (fun h ↦ ⟨h.2, h.1⟩))
      R2 (hpm'_v1 ▸ hcQ') (hfe2 ▸ hcP2') (hfeM ▸ hcM)
  rcases hTt with rfl | rfl | rfl | htP1 | htLu1 | htLu2 | htPm
  · -- Case 1: t = v₀ → H32bData!
    exact hH32b c₁ c₂
      { hc_pair := hc_pair, pm := R.pm, hpm := R.hpm, z₁ := R.z₁, z₂ := R.z₂, hz12 := R.hz12
        hv0_pm := R.h02, hv0_z1 := R.h01
        P11 := R.P1, P12 := R.Pmid ++ R.u_b :: R.Lu1, P21 := P2', P22 := Q'
        hP11 := R.hP1, hP12 := hPmLu1, hP21 := hP2'_z2, hP22 := R.h02 ▸ hQ'
        hc11 := hc1, hc12 := hfe_PmLu1 ▸ hcM, hc21 := hcP2', hc22 := R.h02 ▸ hcQ'
        he1 := hfe_PmLu1 ▸ hfe_v1_ne_Pm, he2 := R.h02 ▸ hfe_ne
        hP11_av := fun u hu ↦ ⟨(R.hav R.P1 (by simp) u hu).2.1, (R.hav R.P1 (by simp) u hu).1⟩
        hP12_av := fun u hu ↦ by
          rcases List.mem_append.mp hu with h | h
          · exact ⟨(R.hav R.Pmid (by simp) u h).2.1, (R.hav R.Pmid (by simp) u h).1⟩
          · rcases List.mem_cons.mp h with rfl | h'
            · exact ⟨R.hub1, R.hub0⟩
            · exact ⟨(R.hav R.Lu1 (by simp) u h').2.1, (R.hav R.Lu1 (by simp) u h').1⟩
        hP21_av := fun u hu ↦ ⟨fun h ↦ hP2'_av u hu (Or.inr (Or.inl h)), fun h ↦ hP2'_av u hu (Or.inl h)⟩
        hP22_av := fun u hu ↦ ⟨fun h ↦ hQ'_av u hu (Or.inr (Or.inl h)), fun h ↦ hQ'_av u hu (Or.inl h)⟩
        h11_12 := fun u hu h ↦ by
          rcases List.mem_append.mp h with h1 | h2
          · exact R.hdisj 0 4 (by decide) u hu h1
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact (R.hav R.P1 (by simp) R.u_b hu).2.2 rfl
            · exact R.hdisj 0 2 (by decide) u hu h3
        h11_21 := fun u hu h ↦ hP2'_av u h (Or.inr (Or.inr (Or.inr (Or.inl hu))))
        h11_22 := fun u hu h ↦ hQ'_av u h (Or.inr (Or.inr (Or.inr (Or.inl hu))))
        h12_21 := fun u hu h ↦ by
          rcases List.mem_append.mp hu with h1 | h2
          · exact hP2'_av u h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1))))))
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact hP2'_av R.u_b h (Or.inr (Or.inr (Or.inl rfl)))
            · exact hP2'_av u h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3)))))
        h12_22 := fun u hu h ↦ by
          rcases List.mem_append.mp hu with h1 | h2
          · exact hQ'_av u h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1))))))
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact hQ'_av R.u_b h (Or.inr (Or.inr (Or.inl rfl)))
            · exact hQ'_av u h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3)))))
        h21_22 := hP2'Q' }
  · exact hcase_P1 (Or.inl rfl)
  · -- Case 5a: t = u_b → H32hData!
    exact hH32h c₁ c₂
      { hc_pair := hc_pair, R := R_new, hc1 := hc1, hc2 := hcP2', hcM := hcM
        x_q := R.u_b, hx_q := Or.inr rfl, Q := Q', hQ := hQ', hcQ := hcQ', hQ_ne2 := hfe_ne.symm
        hQ_av := fun u hu ↦ ⟨fun h ↦ hQ'_av u hu (Or.inr (Or.inl h)),
          fun h ↦ hQ'_av u hu (Or.inl h), fun h ↦ hQ'_av u hu (Or.inr (Or.inr (Or.inl h)))⟩
        hQP1 := fun u hu h ↦ hQ'_av u hu (Or.inr (Or.inr (Or.inr (Or.inl h))))
        hQP2 := fun u hu h ↦ hP2'Q' u h hu
        hQPm := fun u hu h ↦ hQ'_av u hu (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
        hQLu1 := fun u hu h ↦ hQ'_av u hu (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        hQLu2 := fun u hu h ↦ hQ'_av u hu (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))) }
  · exact hcase_P1 (Or.inr htP1)
  · -- Case 3: t ∈ R.Lu1 → not_pfaffian_of_H32a_nil_c!
    let idx := R.Lu1.idxOf t
    have hidx : idx < R.Lu1.length := List.idxOf_lt_length_of_mem htLu1
    let L_suf := R.Lu1.drop (idx + 1)
    have hLsuf : AltChain H R.pm t R.z₁ L_suf := by convert (altChain_split R.hLu1 htLu1).2
    have hLsuf_sub : ∀ u ∈ L_suf, u ∈ R.Lu1 := fun u hu ↦ List.mem_of_mem_drop hu
    have ht_suf : t ∉ L_suf := fun h ↦ by
      obtain ⟨j, hj, hjt⟩ := List.getElem_of_mem h
      rw [List.getElem_drop] at hjt
      have := (List.Nodup.getElem_inj_iff R.hLu1.nodup).mp (hjt.trans (List.getElem_idxOf hidx).symm)
      omega
    have hQL : AltChain H R.pm v₁ R.z₁ (Q' ++ t :: L_suf) :=
      altChain_concat hQ' hLsuf (fun h ↦ hQ'_av t h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl htLu1))))))
        ht_suf (fun u hu h ↦ hQ'_av u hu (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hLsuf_sub u h)))))))
    have hfe_QL : feW R.pm R.z₁ (Q' ++ t :: L_suf) = feW R.pm (R.pm t) Q' := by
      cases h : Q' with
      | nil => simp [feW]
      | cons x xs => simp [feW]
    exact not_pfaffian_of_H32a_nil_c hpf hadj hdeg hc_pair R.pm R.hpm R.z₁ R.z₂ R.hz12 R.h02 R.h01
      R.P1 (Q' ++ t :: L_suf) (R.Pmid ++ R.u_b :: R.Lu2) P2'
      R.hP1 hQL hPmLu2 hP2'_z2 hc1 (hfe_QL ▸ hcQ') (hfe_PmLu2 ▸ hcM) hcP2'
      (fun L hL u hu ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl | rfl | rfl
        · have h := R.hav R.P1 (by simp) u hu
          exact ⟨fun he ↦ h.1 (Subtype.ext he), fun he ↦ h.2.1 (Subtype.ext he)⟩
        · rcases List.mem_append.mp hu with h1 | h2
          · exact ⟨fun he ↦ hQ'_av u h1 (Or.inl (Subtype.ext he)), fun he ↦ hQ'_av u h1 (Or.inr (Or.inl (Subtype.ext he)))⟩
          · have hmem : u ∈ R.Lu1 := by rcases List.mem_cons.mp h2 with rfl | h3; exact htLu1; exact hLsuf_sub u h3
            have h := R.hav R.Lu1 (by simp) u hmem
            exact ⟨fun he ↦ h.1 (Subtype.ext he), fun he ↦ h.2.1 (Subtype.ext he)⟩
        · rcases List.mem_append.mp hu with h1 | h2
          · have h := R.hav R.Pmid (by simp) u h1
            exact ⟨fun he ↦ h.1 (Subtype.ext he), fun he ↦ h.2.1 (Subtype.ext he)⟩
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact ⟨fun he ↦ R.hub0 (Subtype.ext he), fun he ↦ R.hub1 (Subtype.ext he)⟩
            · have h := R.hav R.Lu2 (by simp) u h3
              exact ⟨fun he ↦ h.1 (Subtype.ext he), fun he ↦ h.2.1 (Subtype.ext he)⟩
        · exact ⟨fun he ↦ hP2'_av u hu (Or.inl (Subtype.ext he)), fun he ↦ hP2'_av u hu (Or.inr (Or.inl (Subtype.ext he)))⟩)
      (fun a b hab u hu hv ↦ by
        have hQL_sub : ∀ x ∈ Q' ++ t :: L_suf, x ∈ Q' ∨ x ∈ R.Lu1 := fun x hx ↦ by
          rcases List.mem_append.mp hx with h1 | h2
          · exact Or.inl h1
          · rcases List.mem_cons.mp h2 with rfl | h3; exact Or.inr htLu1; exact Or.inr (hLsuf_sub x h3)
        have hPm2_sub : ∀ x ∈ R.Pmid ++ R.u_b :: R.Lu2, x ∈ R.Pmid ∨ x = R.u_b ∨ x ∈ R.Lu2 := fun x hx ↦ by
          rcases List.mem_append.mp hx with h1 | h2
          · exact Or.inl h1
          · rcases List.mem_cons.mp h2 with rfl | h3; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr h3)
        have h01 : ∀ x ∈ R.P1, x ∉ Q' ++ t :: L_suf := fun x hx h ↦ by
          rcases hQL_sub x h with hQ | hL
          · exact hQ'_av x hQ (Or.inr (Or.inr (Or.inr (Or.inl hx))))
          · exact R.hdisj 0 2 (by decide) x hx hL
        have h02 : ∀ x ∈ R.P1, x ∉ R.Pmid ++ R.u_b :: R.Lu2 := fun x hx h ↦ by
          rcases hPm2_sub x h with hP | rfl | hL
          · exact R.hdisj 0 4 (by decide) x hx hP
          · exact (R.hav R.P1 (by simp) R.u_b hx).2.2 rfl
          · exact R.hdisj 0 3 (by decide) x hx hL
        have h03 : ∀ x ∈ R.P1, x ∉ P2' := fun x hx h ↦ hP2'_av x h (Or.inr (Or.inr (Or.inr (Or.inl hx))))
        have h12 : ∀ x ∈ Q' ++ t :: L_suf, x ∉ R.Pmid ++ R.u_b :: R.Lu2 := fun x hx h ↦ by
          rcases hQL_sub x hx with hQ | hL <;> rcases hPm2_sub x h with hP | rfl | hL2
          · exact hQ'_av x hQ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hP))))))
          · exact hQ'_av R.u_b hQ (Or.inr (Or.inr (Or.inl rfl)))
          · exact hQ'_av x hQ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hL2))))))
          · exact R.hdisj 2 4 (by decide) x hL hP
          · exact (R.hav R.Lu1 (by simp) R.u_b hL).2.2 rfl
          · exact R.hdisj 2 3 (by decide) x hL hL2
        have h13 : ∀ x ∈ Q' ++ t :: L_suf, x ∉ P2' := fun x hx h ↦ by
          rcases hQL_sub x hx with hQ | hL
          · exact hP2'Q' x h hQ
          · exact hP2'_av x h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hL)))))
        have h23 : ∀ x ∈ R.Pmid ++ R.u_b :: R.Lu2, x ∉ P2' := fun x hx h ↦ by
          rcases hPm2_sub x hx with hP | rfl | hL2
          · exact hP2'_av x h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hP))))))
          · exact hP2'_av R.u_b h (Or.inr (Or.inr (Or.inl rfl)))
          · exact hP2'_av x h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hL2))))))
        fin_cases a <;> fin_cases b <;> dsimp at hu hv ⊢
        all_goals first
          | exact absurd rfl hab
          | exact h01 u hu hv | exact h02 u hu hv | exact h03 u hu hv
          | exact h12 u hu hv | exact h13 u hu hv | exact h23 u hu hv
          | exact h01 u hv hu | exact h02 u hv hu | exact h03 u hv hu
          | exact h12 u hv hu | exact h13 u hv hu | exact h23 u hv hu)
  · -- Case 4: t ∈ R.Lu2 → H32bData!
    let idx := R.Lu2.idxOf t
    have hidx : idx < R.Lu2.length := List.idxOf_lt_length_of_mem htLu2
    let L_suf := R.Lu2.drop (idx + 1)
    have hLsuf : AltChain H R.pm t R.z₂ L_suf := by convert (altChain_split R.hLu2 htLu2).2
    have hLsuf_sub : ∀ u ∈ L_suf, u ∈ R.Lu2 := fun u hu ↦ List.mem_of_mem_drop hu
    have ht_suf : t ∉ L_suf := fun h ↦ by
      obtain ⟨j, hj, hjt⟩ := List.getElem_of_mem h
      rw [List.getElem_drop] at hjt
      have := (List.Nodup.getElem_inj_iff R.hLu2.nodup).mp (hjt.trans (List.getElem_idxOf hidx).symm)
      omega
    have hQL : AltChain H R.pm v₁ R.z₂ (Q' ++ t :: L_suf) :=
      altChain_concat hQ' hLsuf (fun h ↦ hQ'_av t h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl htLu2)))))))
        ht_suf (fun u hu h ↦ hQ'_av u hu (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hLsuf_sub u h))))))))
    have hfe_QL : feW R.pm R.z₂ (Q' ++ t :: L_suf) = feW R.pm (R.pm t) Q' := by
      cases h : Q' with
      | nil => simp [feW]
      | cons x xs => simp [feW]
    have hQL_sub : ∀ x ∈ Q' ++ t :: L_suf, x ∈ Q' ∨ x ∈ R.Lu2 := fun x hx ↦ by
      rcases List.mem_append.mp hx with h1 | h2
      · exact Or.inl h1
      · rcases List.mem_cons.mp h2 with rfl | h3; exact Or.inr htLu2; exact Or.inr (hLsuf_sub x h3)
    exact hH32b c₁ c₂
      { hc_pair := hc_pair, pm := R.pm, hpm := R.hpm, z₁ := R.z₁, z₂ := R.z₂, hz12 := R.hz12
        hv0_pm := R.h02, hv0_z1 := R.h01
        P11 := R.P1, P12 := R.Pmid ++ R.u_b :: R.Lu1, P21 := P2', P22 := Q' ++ t :: L_suf
        hP11 := R.hP1, hP12 := hPmLu1, hP21 := hP2'_z2, hP22 := hQL
        hc11 := hc1, hc12 := hfe_PmLu1 ▸ hcM, hc21 := hcP2', hc22 := hfe_QL ▸ hcQ'
        he1 := hfe_PmLu1 ▸ hfe_v1_ne_Pm, he2 := hfe_QL ▸ hfe_ne
        hP11_av := fun u hu ↦ ⟨(R.hav R.P1 (by simp) u hu).2.1, (R.hav R.P1 (by simp) u hu).1⟩
        hP12_av := fun u hu ↦ by
          rcases List.mem_append.mp hu with h | h
          · exact ⟨(R.hav R.Pmid (by simp) u h).2.1, (R.hav R.Pmid (by simp) u h).1⟩
          · rcases List.mem_cons.mp h with rfl | h'
            · exact ⟨R.hub1, R.hub0⟩
            · exact ⟨(R.hav R.Lu1 (by simp) u h').2.1, (R.hav R.Lu1 (by simp) u h').1⟩
        hP21_av := fun u hu ↦ ⟨fun h ↦ hP2'_av u hu (Or.inr (Or.inl h)), fun h ↦ hP2'_av u hu (Or.inl h)⟩
        hP22_av := fun u hu ↦ by
          rcases hQL_sub u hu with hQ | hL
          · exact ⟨fun h ↦ hQ'_av u hQ (Or.inr (Or.inl h)), fun h ↦ hQ'_av u hQ (Or.inl h)⟩
          · exact ⟨(R.hav R.Lu2 (by simp) u hL).2.1, (R.hav R.Lu2 (by simp) u hL).1⟩
        h11_12 := fun u hu h ↦ by
          rcases List.mem_append.mp h with h1 | h2
          · exact R.hdisj 0 4 (by decide) u hu h1
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact (R.hav R.P1 (by simp) R.u_b hu).2.2 rfl
            · exact R.hdisj 0 2 (by decide) u hu h3
        h11_21 := fun u hu h ↦ hP2'_av u h (Or.inr (Or.inr (Or.inr (Or.inl hu))))
        h11_22 := fun u hu h ↦ by
          rcases hQL_sub u h with hQ | hL
          · exact hQ'_av u hQ (Or.inr (Or.inr (Or.inr (Or.inl hu))))
          · exact R.hdisj 0 3 (by decide) u hu hL
        h12_21 := fun u hu h ↦ by
          rcases List.mem_append.mp hu with h1 | h2
          · exact hP2'_av u h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1))))))
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact hP2'_av R.u_b h (Or.inr (Or.inr (Or.inl rfl)))
            · exact hP2'_av u h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3)))))
        h12_22 := fun u hu h ↦ by
          rcases hQL_sub u h with hQ | hL
          · rcases List.mem_append.mp hu with h1 | h2
            · exact hQ'_av u hQ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1))))))
            · rcases List.mem_cons.mp h2 with rfl | h3
              · exact hQ'_av R.u_b hQ (Or.inr (Or.inr (Or.inl rfl)))
              · exact hQ'_av u hQ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3)))))
          · rcases List.mem_append.mp hu with h1 | h2
            · exact R.hdisj 4 3 (by decide) u h1 hL
            · rcases List.mem_cons.mp h2 with rfl | h3
              · exact (R.hav R.Lu2 (by simp) R.u_b hL).2.2 rfl
              · exact R.hdisj 2 3 (by decide) u h3 hL
        h21_22 := fun u hu h ↦ by
          rcases hQL_sub u h with hQ | hL
          · exact hP2'Q' u hu hQ
          · exact hP2'_av u hu (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hL)))))) }
  · -- Case 5b: t ∈ R.Pmid → H32hData!
    exact hH32h c₁ c₂
      { hc_pair := hc_pair, R := R_new, hc1 := hc1, hc2 := hcP2', hcM := hcM
        x_q := t, hx_q := Or.inl htPm, Q := Q', hQ := hQ', hcQ := hcQ', hQ_ne2 := hfe_ne.symm
        hQ_av := fun u hu ↦ ⟨fun h ↦ hQ'_av u hu (Or.inr (Or.inl h)),
          fun h ↦ hQ'_av u hu (Or.inl h), fun h ↦ hQ'_av u hu (Or.inr (Or.inr (Or.inl h)))⟩
        hQP1 := fun u hu h ↦ hQ'_av u hu (Or.inr (Or.inr (Or.inr (Or.inl h))))
        hQP2 := fun u hu h ↦ hP2'Q' u h hu
        hQPm := fun u hu h ↦ hQ'_av u hu (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
        hQLu1 := fun u hu h ↦ hQ'_av u hu (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        hQLu2 := fun u hu h ↦ hQ'_av u hu (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))) }


/-! ### Helper 4: Complete reduction of hO2 to H32bData and H32hData -/

/-- Helper: given 4 disjoint chains A1 (MatchedChain v₁→z₁), A2 (AltChain v₁→z₁),
B1 (AltChain v₁→z₂), B2 (AltChain v₁→z₂) with colors (c₁, c₁, c₁, c₂) [i.e. B2 has color c₂]
and a second c₂-edge w_e ≠ feW B2, closes via H32a or H32b! -/
theorem not_pfaffian_of_four_paths_1112_z2
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (h5 : 5 ≤ Fintype.card U) (hpf : HasBipartitePfaffianSigning G) (hadj : G.adj u₀ w₀)
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hHbr : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).IsBrace)
    {c₁ c₂ : U} (hc_pair : (c₁ = u₁ ∧ c₂ = u₂) ∨ (c₁ = u₂ ∧ c₂ = u₁))
    (pm : {u : U // u ≠ u₂} ≃ {w : W // w ≠ w₀})
    (hpm : ∀ u, (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj u (pm u))
    (z₁ z₂ : {w : W // w ≠ w₀}) (hz12 : z₁ ≠ z₂)
    (h02 : pm ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ = z₂)
    (h01 : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ z₁)
    (A1 A2 B1 B2 : List {u : U // u ≠ u₂})
    (hA1 : MatchedChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ z₁ A1)
    (hA2 : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ z₁ A2)
    (hB1 : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ z₂ B1)
    (hB2 : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ z₂ B2)
    (hcA1 : G.adj c₁ (pm ⟨u₁, hdeg.1⟩).1)
    (hcA2 : G.adj c₁ (feW pm z₁ A2).1)
    (hcB1 : G.adj c₁ (feW pm z₂ B1).1)
    (hcB2 : G.adj c₂ (feW pm z₂ B2).1)
    (heA : pm ⟨u₁, hdeg.1⟩ ≠ feW pm z₁ A2)
    (hav : ∀ L ∈ [A1, A2, B1, B2], ∀ u ∈ L, u ≠ ⟨u₁, hdeg.1⟩ ∧ u ≠ ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩)
    (hdisj : ∀ (a b : Fin 4), a ≠ b →
      ∀ u ∈ ([A1, A2, B1, B2].get a), u ∉ ([A1, A2, B1, B2].get b))
    (w_e : {w : W // w ≠ w₀})
    (hw_e : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj ⟨u₁, hdeg.1⟩ w_e)
    (hc_e : G.adj c₂ w_e.1)
    (hw_ne : w_e ≠ feW pm z₂ B2)
    (hH32b : ∀ c₁' c₂', H32bData G u₀ u₁ u₂ w₀ hdeg c₁' c₂' → False) : False := by
  classical
  let H := bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂
  let v₁ : {u : U // u ≠ u₂} := ⟨u₁, hdeg.1⟩
  let v₀ : {u : U // u ≠ u₂} := ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩
  have hv10 : v₁ ≠ v₀ := fun h ↦ (u0_ne_u1_u2_of_hasDegTwoW hdeg).1 (congrArg Subtype.val h).symm
  have h4 : 4 ≤ Fintype.card {u : U // u ≠ u₂} := by
    rw [Fintype.card_subtype_compl]; simp; omega
  let T : {u : U // u ≠ u₂} → Prop := fun u ↦ u = v₀ ∨ u = v₁ ∨ u ∈ A1 ∨ u ∈ A2 ∨ u ∈ B1
  have hT2 : ∃ t₁ t₂, t₁ ≠ t₂ ∧ T t₁ ∧ T t₂ := ⟨v₁, v₀, hv10, Or.inr (Or.inl rfl), Or.inl rfl⟩
  have hB2_av : ∀ u ∈ B2, ¬ T u := fun u hu hTu ↦ by
    have h := hav _ (by simp) u hu
    rcases hTu with rfl | rfl | h1 | h2 | h3
    · exact h.2 rfl
    · exact h.1 rfl
    · exact hdisj 3 0 (by decide) u hu h1
    · exact hdisj 3 1 (by decide) u hu h2
    · exact hdisj 3 2 (by decide) u hu h3
  obtain ⟨B2', s, Q2, hTs, hB2', hQ2, hB2'_av, hQ2_av, hB2'Q2, hfe_or⟩ :=
    lemma32a_altChain hHbr h4 pm T hT2 v₁ v₀ (Or.inl rfl) B2 (h02.symm ▸ hB2) hB2_av w_e hw_e (h02.symm ▸ hw_ne)
  have hB2'_z2 : AltChain H pm v₁ z₂ B2' := h02 ▸ hB2'
  have hcB2' : G.adj c₂ (feW pm z₂ B2').1 := by
    rw [← h02]; rcases hfe_or with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]; exact h02 ▸ hcB2; exact hc_e
  have hcQ2 : G.adj c₂ (feW pm (pm s) Q2).1 := by
    rcases hfe_or with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]; exact hc_e; exact h02 ▸ hcB2
  have hfe_ne : feW pm z₂ B2' ≠ feW pm (pm s) Q2 := by
    rw [← h02]; rcases hfe_or with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact (h02.symm ▸ hw_ne).symm
    · exact h02.symm ▸ hw_ne
  have hcase_A1 : s = v₁ ∨ s ∈ A1 → False := fun hs_or ↦ by
    obtain ⟨pm', A1', hpm', hpm'_eq, hpm'_v1, hA1', hA1'_sub⟩ :=
      matchedChain_replace_by_altChain pm hpm v₁ z₁ A1 Q2 hA1
        (fun h ↦ (hav _ (by simp) v₁ h).1 rfl) s hs_or hQ2
        (fun h ↦ hQ2_av v₁ h (Or.inr (Or.inl rfl)))
        (fun u hu h ↦ hQ2_av u hu (Or.inr (Or.inr (Or.inl h))))
    have heq_v0 : pm' v₀ = pm v₀ := hpm'_eq v₀ hv10.symm (fun h ↦ hQ2_av v₀ h (Or.inl rfl))
      (fun h ↦ (hav _ (by simp) v₀ h).2 rfl)
    have heq_A2 : ∀ u ∈ A2, pm' u = pm u := fun u hu ↦
      hpm'_eq u (hav _ (by simp) u hu).1 (fun h ↦ hQ2_av u h (Or.inr (Or.inr (Or.inr (Or.inl hu)))))
        (fun h ↦ hdisj 1 0 (by decide) u hu h)
    have heq_B1 : ∀ u ∈ B1, pm' u = pm u := fun u hu ↦
      hpm'_eq u (hav _ (by simp) u hu).1 (fun h ↦ hQ2_av u h (Or.inr (Or.inr (Or.inr (Or.inr hu)))))
        (fun h ↦ hdisj 2 0 (by decide) u hu h)
    have heq_B2' : ∀ u ∈ B2', pm' u = pm u := fun u hu ↦
      hpm'_eq u (fun h ↦ hB2'_av u hu (Or.inr (Or.inl h))) (hB2'Q2 u hu)
        (fun h ↦ hB2'_av u hu (Or.inr (Or.inr (Or.inl h))))
    have hfeA2 : feW pm' z₁ A2 = feW pm z₁ A2 := by
      rcases h : A2 with _ | ⟨x, xs⟩; rfl; simp [feW, heq_A2 x (by rw [h]; simp)]
    have hfeB1 : feW pm' z₂ B1 = feW pm z₂ B1 := by
      rcases h : B1 with _ | ⟨x, xs⟩; rfl; simp [feW, heq_B1 x (by rw [h]; simp)]
    have hfeB2' : feW pm' z₂ B2' = feW pm z₂ B2' := by
      rcases h : B2' with _ | ⟨x, xs⟩; rfl; simp [feW, heq_B2' x (by rw [h]; simp)]
    exact not_pfaffian_of_H32a_nil_c hpf hadj hdeg (hc_pair.symm.imp (fun h ↦ ⟨h.2, h.1⟩) (fun h ↦ ⟨h.2, h.1⟩))
      pm' hpm' z₁ z₂ hz12 (heq_v0.trans h02) h01 A1' A2 B2' B1
      hA1' (altChain_of_pm_eq hA2 heq_A2) (altChain_of_pm_eq hB2'_z2 heq_B2') (altChain_of_pm_eq hB1 heq_B1)
      (hpm'_v1 ▸ hcQ2) (hfeA2 ▸ hcA2) (hfeB2' ▸ hcB2') (hfeB1 ▸ hcB1)
      (fun L hL u hu ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl | rfl | rfl
        · rcases hA1'_sub u hu with hQ | hA
          · exact ⟨fun h ↦ hQ2_av u hQ (Or.inl (Subtype.ext h)), fun h ↦ hQ2_av u hQ (Or.inr (Or.inl (Subtype.ext h)))⟩
          · exact ⟨fun h ↦ (hav _ (by simp) u hA).2 (Subtype.ext h), fun h ↦ (hav _ (by simp) u hA).1 (Subtype.ext h)⟩
        · exact ⟨fun h ↦ (hav _ (by simp) u hu).2 (Subtype.ext h), fun h ↦ (hav _ (by simp) u hu).1 (Subtype.ext h)⟩
        · exact ⟨fun h ↦ hB2'_av u hu (Or.inl (Subtype.ext h)), fun h ↦ hB2'_av u hu (Or.inr (Or.inl (Subtype.ext h)))⟩
        · exact ⟨fun h ↦ (hav _ (by simp) u hu).2 (Subtype.ext h), fun h ↦ (hav _ (by simp) u hu).1 (Subtype.ext h)⟩)
      (fun a b hab u hu hv ↦ by
        have h01' : ∀ x ∈ A1', x ∉ A2 := fun x hx h ↦ by
          rcases hA1'_sub x hx with hQ | hA
          · exact hQ2_av x hQ (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact hdisj 0 1 (by decide) x hA h
        have h02' : ∀ x ∈ A1', x ∉ B2' := fun x hx h ↦ by
          rcases hA1'_sub x hx with hQ | hA
          · exact hB2'Q2 x h hQ
          · exact hB2'_av x h (Or.inr (Or.inr (Or.inl hA)))
        have h03' : ∀ x ∈ A1', x ∉ B1 := fun x hx h ↦ by
          rcases hA1'_sub x hx with hQ | hA
          · exact hQ2_av x hQ (Or.inr (Or.inr (Or.inr (Or.inr h))))
          · exact hdisj 0 2 (by decide) x hA h
        have h12' : ∀ x ∈ A2, x ∉ B2' := fun x hx h ↦ hB2'_av x h (Or.inr (Or.inr (Or.inr (Or.inl hx))))
        have h13' : ∀ x ∈ A2, x ∉ B1 := fun x hx h ↦ hdisj 1 2 (by decide) x hx h
        have h23' : ∀ x ∈ B2', x ∉ B1 := fun x hx h ↦ hB2'_av x hx (Or.inr (Or.inr (Or.inr (Or.inr h))))
        fin_cases a <;> fin_cases b <;> dsimp at hu hv ⊢
        all_goals first
          | exact absurd rfl hab
          | exact h01' u hu hv | exact h02' u hu hv | exact h03' u hu hv
          | exact h12' u hu hv | exact h13' u hu hv | exact h23' u hu hv
          | exact h01' u hv hu | exact h02' u hv hu | exact h03' u hv hu
          | exact h12' u hv hu | exact h13' u hv hu | exact h23' u hv hu)
  rcases hTs with rfl | rfl | hsA1 | hsA2 | hsB1
  · -- s = v₀ → H32bData!
    exact hH32b c₁ c₂
      { hc_pair := hc_pair, pm := pm, hpm := hpm, z₁ := z₁, z₂ := z₂, hz12 := hz12
        hv0_pm := h02, hv0_z1 := h01, P11 := A1, P12 := A2, P21 := B2', P22 := Q2
        hP11 := hA1, hP12 := hA2, hP21 := hB2'_z2, hP22 := h02 ▸ hQ2
        hc11 := hcA1, hc12 := hcA2, hc21 := hcB2', hc22 := h02 ▸ hcQ2
        he1 := heA, he2 := h02 ▸ hfe_ne
        hP11_av := hav _ (by simp), hP12_av := hav _ (by simp)
        hP21_av := fun u hu ↦ ⟨fun h ↦ hB2'_av u hu (Or.inr (Or.inl h)), fun h ↦ hB2'_av u hu (Or.inl h)⟩
        hP22_av := fun u hu ↦ ⟨fun h ↦ hQ2_av u hu (Or.inr (Or.inl h)), fun h ↦ hQ2_av u hu (Or.inl h)⟩
        h11_12 := hdisj 0 1 (by decide)
        h11_21 := fun u hu h ↦ hB2'_av u h (Or.inr (Or.inr (Or.inl hu)))
        h11_22 := fun u hu h ↦ hQ2_av u h (Or.inr (Or.inr (Or.inl hu)))
        h12_21 := fun u hu h ↦ hB2'_av u h (Or.inr (Or.inr (Or.inr (Or.inl hu))))
        h12_22 := fun u hu h ↦ hQ2_av u h (Or.inr (Or.inr (Or.inr (Or.inl hu))))
        h21_22 := hB2'Q2 }
  · exact hcase_A1 (Or.inl rfl)
  · exact hcase_A1 (Or.inr hsA1)
  · -- s ∈ A2 → H32a!
    let idx := A2.idxOf s
    have hidx : idx < A2.length := List.idxOf_lt_length_of_mem hsA2
    let L_suf := A2.drop (idx + 1)
    have hLsuf : AltChain H pm s z₁ L_suf := by convert (altChain_split hA2 hsA2).2
    have hLsuf_sub : ∀ u ∈ L_suf, u ∈ A2 := fun _ hu ↦ List.mem_of_mem_drop hu
    have hs_suf : s ∉ L_suf := fun h ↦ by
      obtain ⟨j, hj, hjs⟩ := List.getElem_of_mem h; rw [List.getElem_drop] at hjs
      have := (List.Nodup.getElem_inj_iff hA2.nodup).mp (hjs.trans (List.getElem_idxOf hidx).symm); omega
    have hQL : AltChain H pm v₁ z₁ (Q2 ++ s :: L_suf) :=
      altChain_concat hQ2 hLsuf (fun h ↦ hQ2_av s h (Or.inr (Or.inr (Or.inr (Or.inl hsA2)))))
        hs_suf (fun u hu h ↦ hQ2_av u hu (Or.inr (Or.inr (Or.inr (Or.inl (hLsuf_sub u h))))))
    have hfe_QL : feW pm z₁ (Q2 ++ s :: L_suf) = feW pm (pm s) Q2 := by
      rcases h : Q2 with _ | ⟨x, xs⟩ <;> simp [feW]
    have hQL_sub : ∀ x ∈ Q2 ++ s :: L_suf, x ∈ Q2 ∨ x ∈ A2 := fun x hx ↦ by
      rcases List.mem_append.mp hx with h1 | h2
      · exact Or.inl h1
      · rcases List.mem_cons.mp h2 with rfl | h3; exact Or.inr hsA2; exact Or.inr (hLsuf_sub x h3)
    exact not_pfaffian_of_H32a_nil_c hpf hadj hdeg hc_pair pm hpm z₁ z₂ hz12 h02 h01
      A1 (Q2 ++ s :: L_suf) B1 B2' hA1 hQL hB1 hB2'_z2 hcA1 (hfe_QL ▸ hcQ2) hcB1 hcB2'
      (fun L hL u hu ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl | rfl | rfl
        · exact ⟨fun h ↦ (hav _ (by simp) u hu).2 (Subtype.ext h), fun h ↦ (hav _ (by simp) u hu).1 (Subtype.ext h)⟩
        · rcases hQL_sub u hu with hQ | hA
          · exact ⟨fun h ↦ hQ2_av u hQ (Or.inl (Subtype.ext h)), fun h ↦ hQ2_av u hQ (Or.inr (Or.inl (Subtype.ext h)))⟩
          · exact ⟨fun h ↦ (hav _ (by simp) u hA).2 (Subtype.ext h), fun h ↦ (hav _ (by simp) u hA).1 (Subtype.ext h)⟩
        · exact ⟨fun h ↦ (hav _ (by simp) u hu).2 (Subtype.ext h), fun h ↦ (hav _ (by simp) u hu).1 (Subtype.ext h)⟩
        · exact ⟨fun h ↦ hB2'_av u hu (Or.inl (Subtype.ext h)), fun h ↦ hB2'_av u hu (Or.inr (Or.inl (Subtype.ext h)))⟩)
      (fun a b hab u hu hv ↦ by
        have h01' : ∀ x ∈ A1, x ∉ Q2 ++ s :: L_suf := fun x hx h ↦ by
          rcases hQL_sub x h with hQ | hA
          · exact hQ2_av x hQ (Or.inr (Or.inr (Or.inl hx)))
          · exact hdisj 0 1 (by decide) x hx hA
        have h02' : ∀ x ∈ A1, x ∉ B1 := hdisj 0 2 (by decide)
        have h03' : ∀ x ∈ A1, x ∉ B2' := fun x hx h ↦ hB2'_av x h (Or.inr (Or.inr (Or.inl hx)))
        have h12' : ∀ x ∈ Q2 ++ s :: L_suf, x ∉ B1 := fun x hx h ↦ by
          rcases hQL_sub x hx with hQ | hA
          · exact hQ2_av x hQ (Or.inr (Or.inr (Or.inr (Or.inr h))))
          · exact hdisj 1 2 (by decide) x hA h
        have h13' : ∀ x ∈ Q2 ++ s :: L_suf, x ∉ B2' := fun x hx h ↦ by
          rcases hQL_sub x hx with hQ | hA
          · exact hB2'Q2 x h hQ
          · exact hB2'_av x h (Or.inr (Or.inr (Or.inr (Or.inl hA))))
        have h23' : ∀ x ∈ B1, x ∉ B2' := fun x hx h ↦ hB2'_av x h (Or.inr (Or.inr (Or.inr (Or.inr hx))))
        fin_cases a <;> fin_cases b <;> dsimp at hu hv ⊢
        all_goals first
          | exact absurd rfl hab
          | exact h01' u hu hv | exact h02' u hu hv | exact h03' u hu hv
          | exact h12' u hu hv | exact h13' u hu hv | exact h23' u hu hv
          | exact h01' u hv hu | exact h02' u hv hu | exact h03' u hv hu
          | exact h12' u hv hu | exact h13' u hv hu | exact h23' u hv hu)
  · -- s ∈ B1 → H32bData!
    let idx := B1.idxOf s
    have hidx : idx < B1.length := List.idxOf_lt_length_of_mem hsB1
    let L_suf := B1.drop (idx + 1)
    have hLsuf : AltChain H pm s z₂ L_suf := by convert (altChain_split hB1 hsB1).2
    have hLsuf_sub : ∀ u ∈ L_suf, u ∈ B1 := fun _ hu ↦ List.mem_of_mem_drop hu
    have hs_suf : s ∉ L_suf := fun h ↦ by
      obtain ⟨j, hj, hjs⟩ := List.getElem_of_mem h; rw [List.getElem_drop] at hjs
      have := (List.Nodup.getElem_inj_iff hB1.nodup).mp (hjs.trans (List.getElem_idxOf hidx).symm); omega
    have hQL : AltChain H pm v₁ z₂ (Q2 ++ s :: L_suf) :=
      altChain_concat hQ2 hLsuf (fun h ↦ hQ2_av s h (Or.inr (Or.inr (Or.inr (Or.inr hsB1)))))
        hs_suf (fun u hu h ↦ hQ2_av u hu (Or.inr (Or.inr (Or.inr (Or.inr (hLsuf_sub u h))))))
    have hfe_QL : feW pm z₂ (Q2 ++ s :: L_suf) = feW pm (pm s) Q2 := by
      rcases h : Q2 with _ | ⟨x, xs⟩ <;> simp [feW]
    have hQL_sub : ∀ x ∈ Q2 ++ s :: L_suf, x ∈ Q2 ∨ x ∈ B1 := fun x hx ↦ by
      rcases List.mem_append.mp hx with h1 | h2
      · exact Or.inl h1
      · rcases List.mem_cons.mp h2 with rfl | h3; exact Or.inr hsB1; exact Or.inr (hLsuf_sub x h3)
    exact hH32b c₁ c₂
      { hc_pair := hc_pair, pm := pm, hpm := hpm, z₁ := z₁, z₂ := z₂, hz12 := hz12
        hv0_pm := h02, hv0_z1 := h01, P11 := A1, P12 := A2, P21 := B2', P22 := Q2 ++ s :: L_suf
        hP11 := hA1, hP12 := hA2, hP21 := hB2'_z2, hP22 := hQL
        hc11 := hcA1, hc12 := hcA2, hc21 := hcB2', hc22 := hfe_QL ▸ hcQ2
        he1 := heA, he2 := hfe_QL ▸ hfe_ne
        hP11_av := hav _ (by simp), hP12_av := hav _ (by simp)
        hP21_av := fun u hu ↦ ⟨fun h ↦ hB2'_av u hu (Or.inr (Or.inl h)), fun h ↦ hB2'_av u hu (Or.inl h)⟩
        hP22_av := fun u hu ↦ by
          rcases hQL_sub u hu with hQ | hB
          · exact ⟨fun h ↦ hQ2_av u hQ (Or.inr (Or.inl h)), fun h ↦ hQ2_av u hQ (Or.inl h)⟩
          · exact hav _ (by simp) u hB
        h11_12 := hdisj 0 1 (by decide)
        h11_21 := fun u hu h ↦ hB2'_av u h (Or.inr (Or.inr (Or.inl hu)))
        h11_22 := fun u hu h ↦ by
          rcases hQL_sub u h with hQ | hB
          · exact hQ2_av u hQ (Or.inr (Or.inr (Or.inl hu)))
          · exact hdisj 0 2 (by decide) u hu hB
        h12_21 := fun u hu h ↦ hB2'_av u h (Or.inr (Or.inr (Or.inr (Or.inl hu))))
        h12_22 := fun u hu h ↦ by
          rcases hQL_sub u h with hQ | hB
          · exact hQ2_av u hQ (Or.inr (Or.inr (Or.inr (Or.inl hu))))
          · exact hdisj 1 2 (by decide) u hu hB
        h21_22 := fun u hu h ↦ by
          rcases hQL_sub u h with hQ | hB
          · exact hB2'Q2 u hu hQ
          · exact hB2'_av u hu (Or.inr (Or.inr (Or.inr (Or.inr hB)))) }

/-- Helper: given 4 disjoint chains A1 (MatchedChain v₁→z₁), A2 (AltChain v₁→z₁),
B1 (AltChain v₁→z₂), B2 (AltChain v₁→z₂) with colors (c₁, c₂, c₁, c₁) [i.e. A2 has color c₂]
and a second c₂-edge w_e ≠ feW A2, closes via H32a or H32b! -/
theorem not_pfaffian_of_four_paths_1211_z1
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (h5 : 5 ≤ Fintype.card U) (hpf : HasBipartitePfaffianSigning G) (hadj : G.adj u₀ w₀)
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hHbr : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).IsBrace)
    {c₁ c₂ : U} (hc_pair : (c₁ = u₁ ∧ c₂ = u₂) ∨ (c₁ = u₂ ∧ c₂ = u₁))
    (pm : {u : U // u ≠ u₂} ≃ {w : W // w ≠ w₀})
    (hpm : ∀ u, (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj u (pm u))
    (z₁ z₂ : {w : W // w ≠ w₀}) (hz12 : z₁ ≠ z₂)
    (h02 : pm ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ = z₂)
    (h01 : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ z₁)
    (A1 A2 B1 B2 : List {u : U // u ≠ u₂})
    (hA1 : MatchedChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ z₁ A1)
    (hA2 : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ z₁ A2)
    (hB1 : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ z₂ B1)
    (hB2 : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ z₂ B2)
    (hcA1 : G.adj c₁ (pm ⟨u₁, hdeg.1⟩).1)
    (hcA2 : G.adj c₂ (feW pm z₁ A2).1)
    (hcB1 : G.adj c₁ (feW pm z₂ B1).1)
    (hcB2 : G.adj c₁ (feW pm z₂ B2).1)
    (heB : feW pm z₂ B1 ≠ feW pm z₂ B2)
    (hav : ∀ L ∈ [A1, A2, B1, B2], ∀ u ∈ L, u ≠ ⟨u₁, hdeg.1⟩ ∧ u ≠ ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩)
    (hdisj : ∀ (a b : Fin 4), a ≠ b →
      ∀ u ∈ ([A1, A2, B1, B2].get a), u ∉ ([A1, A2, B1, B2].get b))
    (w_e : {w : W // w ≠ w₀})
    (hw_e : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj ⟨u₁, hdeg.1⟩ w_e)
    (hc_e : G.adj c₂ w_e.1)
    (hw_ne : w_e ≠ feW pm z₁ A2)
    (hH32b : ∀ c₁' c₂', H32bData G u₀ u₁ u₂ w₀ hdeg c₁' c₂' → False) : False := by
  classical
  let H := bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂
  let v₁ : {u : U // u ≠ u₂} := ⟨u₁, hdeg.1⟩
  let v₀ : {u : U // u ≠ u₂} := ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩
  have hv10 : v₁ ≠ v₀ := fun h ↦ (u0_ne_u1_u2_of_hasDegTwoW hdeg).1 (congrArg Subtype.val h).symm
  have h4 : 4 ≤ Fintype.card {u : U // u ≠ u₂} := by
    rw [Fintype.card_subtype_compl]; simp; omega
  let T : {u : U // u ≠ u₂} → Prop := fun u ↦ u = v₀ ∨ u = v₁ ∨ u ∈ A1 ∨ u ∈ B1 ∨ u ∈ B2
  have hT2 : ∃ t₁ t₂, t₁ ≠ t₂ ∧ T t₁ ∧ T t₂ := ⟨v₁, v₀, hv10, Or.inr (Or.inl rfl), Or.inl rfl⟩
  let x_z1 : {u : U // u ≠ u₂} := pm.symm z₁
  have hpm_xz1 : pm x_z1 = z₁ := Equiv.apply_symm_apply pm z₁
  have hTxz1 : T x_z1 := by
    rcases hA1_eq : A1 with _ | ⟨x, xs⟩
    · have : pm v₁ = z₁ := hA1.empty_eq (by simp [hA1_eq])
      have : x_z1 = v₁ := pm.injective (hpm_xz1.trans this.symm)
      exact Or.inr (Or.inl this)
    · have hpos : 0 < A1.length := by simp [hA1_eq]
      have hlast : pm (A1[A1.length - 1]'(by omega)) = z₁ := hA1.last_eq hpos
      have : x_z1 = A1[A1.length - 1]'(by omega) := pm.injective (hpm_xz1.trans hlast.symm)
      exact Or.inr (Or.inr (Or.inl (this ▸ List.getElem_mem _)))
  have hA2_av : ∀ u ∈ A2, ¬ T u := fun u hu hTu ↦ by
    have h := hav _ (by simp) u hu
    rcases hTu with rfl | rfl | h1 | h2 | h3
    · exact h.2 rfl
    · exact h.1 rfl
    · exact hdisj 1 0 (by decide) u hu h1
    · exact hdisj 1 2 (by decide) u hu h2
    · exact hdisj 1 3 (by decide) u hu h3
  obtain ⟨A2', s, Q2, hTs, hA2', hQ2, hA2'_av, hQ2_av, hA2'Q2, hfe_or⟩ :=
    lemma32a_altChain hHbr h4 pm T hT2 v₁ x_z1 hTxz1 A2 (hpm_xz1.symm ▸ hA2) hA2_av w_e hw_e (hpm_xz1.symm ▸ hw_ne)
  have hA2'_z1 : AltChain H pm v₁ z₁ A2' := hpm_xz1 ▸ hA2'
  have hcA2' : G.adj c₂ (feW pm z₁ A2').1 := by
    rw [← hpm_xz1]; rcases hfe_or with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]; exact hpm_xz1 ▸ hcA2; exact hc_e
  have hcQ2 : G.adj c₂ (feW pm (pm s) Q2).1 := by
    rcases hfe_or with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]; exact hc_e; exact hpm_xz1 ▸ hcA2
  have hfe_ne : feW pm z₁ A2' ≠ feW pm (pm s) Q2 := by
    rw [← hpm_xz1]; rcases hfe_or with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact (hpm_xz1.symm ▸ hw_ne).symm
    · exact hpm_xz1.symm ▸ hw_ne
  have hcase_A1 : s = v₁ ∨ s ∈ A1 → False := fun hs_or ↦ by
    obtain ⟨pm', A1', hpm', hpm'_eq, hpm'_v1, hA1', hA1'_sub⟩ :=
      matchedChain_replace_by_altChain pm hpm v₁ z₁ A1 Q2 hA1
        (fun h ↦ (hav _ (by simp) v₁ h).1 rfl) s hs_or hQ2
        (fun h ↦ hQ2_av v₁ h (Or.inr (Or.inl rfl)))
        (fun u hu h ↦ hQ2_av u hu (Or.inr (Or.inr (Or.inl h))))
    have heq_v0 : pm' v₀ = pm v₀ := hpm'_eq v₀ hv10.symm (fun h ↦ hQ2_av v₀ h (Or.inl rfl))
      (fun h ↦ (hav _ (by simp) v₀ h).2 rfl)
    have heq_A2' : ∀ u ∈ A2', pm' u = pm u := fun u hu ↦
      hpm'_eq u (fun h ↦ hA2'_av u hu (Or.inr (Or.inl h))) (hA2'Q2 u hu)
        (fun h ↦ hA2'_av u hu (Or.inr (Or.inr (Or.inl h))))
    have heq_B1 : ∀ u ∈ B1, pm' u = pm u := fun u hu ↦
      hpm'_eq u (hav _ (by simp) u hu).1 (fun h ↦ hQ2_av u h (Or.inr (Or.inr (Or.inr (Or.inl hu)))))
        (fun h ↦ hdisj 2 0 (by decide) u hu h)
    have heq_B2 : ∀ u ∈ B2, pm' u = pm u := fun u hu ↦
      hpm'_eq u (hav _ (by simp) u hu).1 (fun h ↦ hQ2_av u h (Or.inr (Or.inr (Or.inr (Or.inr hu)))))
        (fun h ↦ hdisj 3 0 (by decide) u hu h)
    have hfeA2' : feW pm' z₁ A2' = feW pm z₁ A2' := by
      rcases h : A2' with _ | ⟨x, xs⟩; rfl; simp [feW, heq_A2' x (by rw [h]; simp)]
    have hfeB1 : feW pm' z₂ B1 = feW pm z₂ B1 := by
      rcases h : B1 with _ | ⟨x, xs⟩; rfl; simp [feW, heq_B1 x (by rw [h]; simp)]
    have hfeB2 : feW pm' z₂ B2 = feW pm z₂ B2 := by
      rcases h : B2 with _ | ⟨x, xs⟩; rfl; simp [feW, heq_B2 x (by rw [h]; simp)]
    exact hH32b c₂ c₁
      { hc_pair := hc_pair.symm.imp (fun h ↦ ⟨h.2, h.1⟩) (fun h ↦ ⟨h.2, h.1⟩)
        pm := pm', hpm := hpm', z₁ := z₁, z₂ := z₂, hz12 := hz12
        hv0_pm := heq_v0.trans h02, hv0_z1 := h01
        P11 := A1', P12 := A2', P21 := B1, P22 := B2
        hP11 := hA1', hP12 := altChain_of_pm_eq hA2'_z1 heq_A2'
        hP21 := altChain_of_pm_eq hB1 heq_B1, hP22 := altChain_of_pm_eq hB2 heq_B2
        hc11 := hpm'_v1 ▸ hcQ2, hc12 := hfeA2' ▸ hcA2', hc21 := hfeB1 ▸ hcB1, hc22 := hfeB2 ▸ hcB2
        he1 := by rw [hpm'_v1, hfeA2']; exact hfe_ne.symm
        he2 := by rw [hfeB1, hfeB2]; exact heB
        hP11_av := fun u hu ↦ by
          rcases hA1'_sub u hu with hQ | hA
          · exact ⟨fun h ↦ hQ2_av u hQ (Or.inr (Or.inl h)), fun h ↦ hQ2_av u hQ (Or.inl h)⟩
          · exact hav _ (by simp) u hA
        hP12_av := fun u hu ↦ ⟨fun h ↦ hA2'_av u hu (Or.inr (Or.inl h)), fun h ↦ hA2'_av u hu (Or.inl h)⟩
        hP21_av := hav _ (by simp), hP22_av := hav _ (by simp)
        h11_12 := fun u hu h ↦ by
          rcases hA1'_sub u hu with hQ | hA
          · exact hA2'Q2 u h hQ
          · exact hA2'_av u h (Or.inr (Or.inr (Or.inl hA)))
        h11_21 := fun u hu h ↦ by
          rcases hA1'_sub u hu with hQ | hA
          · exact hQ2_av u hQ (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact hdisj 0 2 (by decide) u hA h
        h11_22 := fun u hu h ↦ by
          rcases hA1'_sub u hu with hQ | hA
          · exact hQ2_av u hQ (Or.inr (Or.inr (Or.inr (Or.inr h))))
          · exact hdisj 0 3 (by decide) u hA h
        h12_21 := fun u hu h ↦ hA2'_av u hu (Or.inr (Or.inr (Or.inr (Or.inl h))))
        h12_22 := fun u hu h ↦ hA2'_av u hu (Or.inr (Or.inr (Or.inr (Or.inr h))))
        h21_22 := hdisj 2 3 (by decide) }
  rcases hTs with rfl | rfl | hsA1 | hsB1 | hsB2
  · -- s = v₀ → H32a!
    exact not_pfaffian_of_H32a_nil_c hpf hadj hdeg hc_pair pm hpm z₁ z₂ hz12 h02 h01
      A1 A2' B1 Q2 hA1 hA2'_z1 hB1 (h02 ▸ hQ2) hcA1 hcA2' hcB1 (h02 ▸ hcQ2)
      (fun L hL u hu ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl | rfl | rfl
        · exact ⟨fun h ↦ (hav _ (by simp) u hu).2 (Subtype.ext h), fun h ↦ (hav _ (by simp) u hu).1 (Subtype.ext h)⟩
        · exact ⟨fun h ↦ hA2'_av u hu (Or.inl (Subtype.ext h)), fun h ↦ hA2'_av u hu (Or.inr (Or.inl (Subtype.ext h)))⟩
        · exact ⟨fun h ↦ (hav _ (by simp) u hu).2 (Subtype.ext h), fun h ↦ (hav _ (by simp) u hu).1 (Subtype.ext h)⟩
        · exact ⟨fun h ↦ hQ2_av u hu (Or.inl (Subtype.ext h)), fun h ↦ hQ2_av u hu (Or.inr (Or.inl (Subtype.ext h)))⟩)
      (fun a b hab u hu hv ↦ by
        have h01' : ∀ x ∈ A1, x ∉ A2' := fun x hx h ↦ hA2'_av x h (Or.inr (Or.inr (Or.inl hx)))
        have h02' : ∀ x ∈ A1, x ∉ B1 := hdisj 0 2 (by decide)
        have h03' : ∀ x ∈ A1, x ∉ Q2 := fun x hx h ↦ hQ2_av x h (Or.inr (Or.inr (Or.inl hx)))
        have h12' : ∀ x ∈ A2', x ∉ B1 := fun x hx h ↦ hA2'_av x hx (Or.inr (Or.inr (Or.inr (Or.inl h))))
        have h13' : ∀ x ∈ A2', x ∉ Q2 := hA2'Q2
        have h23' : ∀ x ∈ B1, x ∉ Q2 := fun x hx h ↦ hQ2_av x h (Or.inr (Or.inr (Or.inr (Or.inl hx))))
        fin_cases a <;> fin_cases b <;> dsimp at hu hv ⊢
        all_goals first
          | exact absurd rfl hab
          | exact h01' u hu hv | exact h02' u hu hv | exact h03' u hu hv
          | exact h12' u hu hv | exact h13' u hu hv | exact h23' u hu hv
          | exact h01' u hv hu | exact h02' u hv hu | exact h03' u hv hu
          | exact h12' u hv hu | exact h13' u hv hu | exact h23' u hv hu)
  · exact hcase_A1 (Or.inl rfl)
  · exact hcase_A1 (Or.inr hsA1)
  · -- s ∈ B1 → H32a with (A1, A2', B2, Q2 ++ s :: B1_suf)!
    let idx := B1.idxOf s
    have hidx : idx < B1.length := List.idxOf_lt_length_of_mem hsB1
    let L_suf := B1.drop (idx + 1)
    have hLsuf : AltChain H pm s z₂ L_suf := by convert (altChain_split hB1 hsB1).2
    have hLsuf_sub : ∀ u ∈ L_suf, u ∈ B1 := fun _ hu ↦ List.mem_of_mem_drop hu
    have hs_suf : s ∉ L_suf := fun h ↦ by
      obtain ⟨j, hj, hjs⟩ := List.getElem_of_mem h; rw [List.getElem_drop] at hjs
      have := (List.Nodup.getElem_inj_iff hB1.nodup).mp (hjs.trans (List.getElem_idxOf hidx).symm); omega
    have hQL : AltChain H pm v₁ z₂ (Q2 ++ s :: L_suf) :=
      altChain_concat hQ2 hLsuf (fun h ↦ hQ2_av s h (Or.inr (Or.inr (Or.inr (Or.inl hsB1)))))
        hs_suf (fun u hu h ↦ hQ2_av u hu (Or.inr (Or.inr (Or.inr (Or.inl (hLsuf_sub u h))))))
    have hfe_QL : feW pm z₂ (Q2 ++ s :: L_suf) = feW pm (pm s) Q2 := by
      rcases h : Q2 with _ | ⟨x, xs⟩ <;> simp [feW]
    have hQL_sub : ∀ x ∈ Q2 ++ s :: L_suf, x ∈ Q2 ∨ x ∈ B1 := fun x hx ↦ by
      rcases List.mem_append.mp hx with h1 | h2
      · exact Or.inl h1
      · rcases List.mem_cons.mp h2 with rfl | h3; exact Or.inr hsB1; exact Or.inr (hLsuf_sub x h3)
    exact not_pfaffian_of_H32a_nil_c hpf hadj hdeg hc_pair pm hpm z₁ z₂ hz12 h02 h01
      A1 A2' B2 (Q2 ++ s :: L_suf) hA1 hA2'_z1 hB2 hQL hcA1 hcA2' hcB2 (hfe_QL ▸ hcQ2)
      (fun L hL u hu ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl | rfl | rfl
        · exact ⟨fun h ↦ (hav _ (by simp) u hu).2 (Subtype.ext h), fun h ↦ (hav _ (by simp) u hu).1 (Subtype.ext h)⟩
        · exact ⟨fun h ↦ hA2'_av u hu (Or.inl (Subtype.ext h)), fun h ↦ hA2'_av u hu (Or.inr (Or.inl (Subtype.ext h)))⟩
        · exact ⟨fun h ↦ (hav _ (by simp) u hu).2 (Subtype.ext h), fun h ↦ (hav _ (by simp) u hu).1 (Subtype.ext h)⟩
        · rcases hQL_sub u hu with hQ | hB
          · exact ⟨fun h ↦ hQ2_av u hQ (Or.inl (Subtype.ext h)), fun h ↦ hQ2_av u hQ (Or.inr (Or.inl (Subtype.ext h)))⟩
          · exact ⟨fun h ↦ (hav _ (by simp) u hB).2 (Subtype.ext h), fun h ↦ (hav _ (by simp) u hB).1 (Subtype.ext h)⟩)
      (fun a b hab u hu hv ↦ by
        have h01' : ∀ x ∈ A1, x ∉ A2' := fun x hx h ↦ hA2'_av x h (Or.inr (Or.inr (Or.inl hx)))
        have h02' : ∀ x ∈ A1, x ∉ B2 := hdisj 0 3 (by decide)
        have h03' : ∀ x ∈ A1, x ∉ Q2 ++ s :: L_suf := fun x hx h ↦ by
          rcases hQL_sub x h with hQ | hB
          · exact hQ2_av x hQ (Or.inr (Or.inr (Or.inl hx)))
          · exact hdisj 0 2 (by decide) x hx hB
        have h12' : ∀ x ∈ A2', x ∉ B2 := fun x hx h ↦ hA2'_av x hx (Or.inr (Or.inr (Or.inr (Or.inr h))))
        have h13' : ∀ x ∈ A2', x ∉ Q2 ++ s :: L_suf := fun x hx h ↦ by
          rcases hQL_sub x h with hQ | hB
          · exact hA2'Q2 x hx hQ
          · exact hA2'_av x hx (Or.inr (Or.inr (Or.inr (Or.inl hB))))
        have h23' : ∀ x ∈ B2, x ∉ Q2 ++ s :: L_suf := fun x hx h ↦ by
          rcases hQL_sub x h with hQ | hB
          · exact hQ2_av x hQ (Or.inr (Or.inr (Or.inr (Or.inr hx))))
          · exact hdisj 3 2 (by decide) x hx hB
        fin_cases a <;> fin_cases b <;> dsimp at hu hv ⊢
        all_goals first
          | exact absurd rfl hab
          | exact h01' u hu hv | exact h02' u hu hv | exact h03' u hu hv
          | exact h12' u hu hv | exact h13' u hu hv | exact h23' u hu hv
          | exact h01' u hv hu | exact h02' u hv hu | exact h03' u hv hu
          | exact h12' u hv hu | exact h13' u hv hu | exact h23' u hv hu)
  · -- s ∈ B2 → H32a with (A1, A2', B1, Q2 ++ s :: B2_suf)!
    let idx := B2.idxOf s
    have hidx : idx < B2.length := List.idxOf_lt_length_of_mem hsB2
    let L_suf := B2.drop (idx + 1)
    have hLsuf : AltChain H pm s z₂ L_suf := by convert (altChain_split hB2 hsB2).2
    have hLsuf_sub : ∀ u ∈ L_suf, u ∈ B2 := fun _ hu ↦ List.mem_of_mem_drop hu
    have hs_suf : s ∉ L_suf := fun h ↦ by
      obtain ⟨j, hj, hjs⟩ := List.getElem_of_mem h; rw [List.getElem_drop] at hjs
      have := (List.Nodup.getElem_inj_iff hB2.nodup).mp (hjs.trans (List.getElem_idxOf hidx).symm); omega
    have hQL : AltChain H pm v₁ z₂ (Q2 ++ s :: L_suf) :=
      altChain_concat hQ2 hLsuf (fun h ↦ hQ2_av s h (Or.inr (Or.inr (Or.inr (Or.inr hsB2)))))
        hs_suf (fun u hu h ↦ hQ2_av u hu (Or.inr (Or.inr (Or.inr (Or.inr (hLsuf_sub u h))))))
    have hfe_QL : feW pm z₂ (Q2 ++ s :: L_suf) = feW pm (pm s) Q2 := by
      rcases h : Q2 with _ | ⟨x, xs⟩ <;> simp [feW]
    have hQL_sub : ∀ x ∈ Q2 ++ s :: L_suf, x ∈ Q2 ∨ x ∈ B2 := fun x hx ↦ by
      rcases List.mem_append.mp hx with h1 | h2
      · exact Or.inl h1
      · rcases List.mem_cons.mp h2 with rfl | h3; exact Or.inr hsB2; exact Or.inr (hLsuf_sub x h3)
    exact not_pfaffian_of_H32a_nil_c hpf hadj hdeg hc_pair pm hpm z₁ z₂ hz12 h02 h01
      A1 A2' B1 (Q2 ++ s :: L_suf) hA1 hA2'_z1 hB1 hQL hcA1 hcA2' hcB1 (hfe_QL ▸ hcQ2)
      (fun L hL u hu ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl | rfl | rfl
        · exact ⟨fun h ↦ (hav _ (by simp) u hu).2 (Subtype.ext h), fun h ↦ (hav _ (by simp) u hu).1 (Subtype.ext h)⟩
        · exact ⟨fun h ↦ hA2'_av u hu (Or.inl (Subtype.ext h)), fun h ↦ hA2'_av u hu (Or.inr (Or.inl (Subtype.ext h)))⟩
        · exact ⟨fun h ↦ (hav _ (by simp) u hu).2 (Subtype.ext h), fun h ↦ (hav _ (by simp) u hu).1 (Subtype.ext h)⟩
        · rcases hQL_sub u hu with hQ | hB
          · exact ⟨fun h ↦ hQ2_av u hQ (Or.inl (Subtype.ext h)), fun h ↦ hQ2_av u hQ (Or.inr (Or.inl (Subtype.ext h)))⟩
          · exact ⟨fun h ↦ (hav _ (by simp) u hB).2 (Subtype.ext h), fun h ↦ (hav _ (by simp) u hB).1 (Subtype.ext h)⟩)
      (fun a b hab u hu hv ↦ by
        have h01' : ∀ x ∈ A1, x ∉ A2' := fun x hx h ↦ hA2'_av x h (Or.inr (Or.inr (Or.inl hx)))
        have h02' : ∀ x ∈ A1, x ∉ B1 := hdisj 0 2 (by decide)
        have h03' : ∀ x ∈ A1, x ∉ Q2 ++ s :: L_suf := fun x hx h ↦ by
          rcases hQL_sub x h with hQ | hB
          · exact hQ2_av x hQ (Or.inr (Or.inr (Or.inl hx)))
          · exact hdisj 0 3 (by decide) x hx hB
        have h12' : ∀ x ∈ A2', x ∉ B1 := fun x hx h ↦ hA2'_av x hx (Or.inr (Or.inr (Or.inr (Or.inl h))))
        have h13' : ∀ x ∈ A2', x ∉ Q2 ++ s :: L_suf := fun x hx h ↦ by
          rcases hQL_sub x h with hQ | hB
          · exact hA2'Q2 x hx hQ
          · exact hA2'_av x hx (Or.inr (Or.inr (Or.inr (Or.inr hB))))
        have h23' : ∀ x ∈ B1, x ∉ Q2 ++ s :: L_suf := fun x hx h ↦ by
          rcases hQL_sub x h with hQ | hB
          · exact hQ2_av x hQ (Or.inr (Or.inr (Or.inr (Or.inl hx))))
          · exact hdisj 2 3 (by decide) x hx hB
        fin_cases a <;> fin_cases b <;> dsimp at hu hv ⊢
        all_goals first
          | exact absurd rfl hab
          | exact h01' u hu hv | exact h02' u hu hv | exact h03' u hu hv
          | exact h12' u hu hv | exact h13' u hu hv | exact h23' u hu hv
          | exact h01' u hv hu | exact h02' u hv hu | exact h03' u hv hu
          | exact h12' u hv hu | exact h13' u hv hu | exact h23' u hv hu)

/-- Handle a monochromatic RawH32A (c₁, c₁, c₁) using two distinct c₂-edges w_b ≠ w_d! -/
theorem not_pfaffian_of_RawH32A_mono
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (h5 : 5 ≤ Fintype.card U) (hpf : HasBipartitePfaffianSigning G) (hadj : G.adj u₀ w₀)
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hHbr : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).IsBrace)
    {c₁ c₂ : U} (hc_pair : (c₁ = u₁ ∧ c₂ = u₂) ∨ (c₁ = u₂ ∧ c₂ = u₁))
    (R : RawH32A (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₁, hdeg.1⟩ ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩)
    (hc1 : G.adj c₁ (R.pm ⟨u₁, hdeg.1⟩).1)
    (hc2 : G.adj c₁ (feW R.pm R.z₂ R.P2).1)
    (hcM : G.adj c₁ (feW R.pm (R.pm R.u_b) R.Pmid).1)
    (w_b w_d : {w : W // w ≠ w₀}) (hbd : w_b ≠ w_d)
    (hwb : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj ⟨u₁, hdeg.1⟩ w_b)
    (hwd : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj ⟨u₁, hdeg.1⟩ w_d)
    (hcb : G.adj c₂ w_b.1) (hcd : G.adj c₂ w_d.1)
    (hH32b : ∀ c₁' c₂', H32bData G u₀ u₁ u₂ w₀ hdeg c₁' c₂' → False)
    (hH32h : ∀ c₁' c₂', H32hData G u₀ u₁ u₂ w₀ hdeg c₁' c₂' → False) : False := by
  classical
  let H := bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂
  let v₁ : {u : U // u ≠ u₂} := ⟨u₁, hdeg.1⟩
  let v₀ : {u : U // u ≠ u₂} := ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩
  have hv10 : v₁ ≠ v₀ := fun h ↦ (u0_ne_u1_u2_of_hasDegTwoW hdeg).1 (congrArg Subtype.val h).symm
  have h4 : 4 ≤ Fintype.card {u : U // u ≠ u₂} := by
    rw [Fintype.card_subtype_compl]; simp; omega
  -- Helper: from any (c₁, c₂, c₁) RawH32A, pick w_e ∈ {w_b, w_d} distinct from feW P2 and close!
  have h121 : ∀ R' : RawH32A H v₁ v₀,
      G.adj c₁ (R'.pm v₁).1 → G.adj c₂ (feW R'.pm R'.z₂ R'.P2).1 →
      G.adj c₁ (feW R'.pm (R'.pm R'.u_b) R'.Pmid).1 → False := fun R' h1 h2 hM ↦ by
    by_cases h : w_b = feW R'.pm R'.z₂ R'.P2
    · exact not_pfaffian_of_H32_1112 h5 hpf hadj hdeg hHbr hc_pair R' h1 h2 hM w_d hwd hcd
        (fun heq ↦ hbd (h.trans heq.symm)) hH32b hH32h
    · exact not_pfaffian_of_H32_1112 h5 hpf hadj hdeg hHbr hc_pair R' h1 h2 hM w_b hwb hcb h hH32b hH32h
  by_cases he2 : G.adj c₂ (feW R.pm R.z₂ R.P2).1
  · exact h121 R hc1 he2 hcM
  have hwb_ne : w_b ≠ feW R.pm R.z₂ R.P2 := fun h ↦ he2 (h ▸ hcb)
  let T : {u : U // u ≠ u₂} → Prop := fun u ↦
    u = v₀ ∨ u = v₁ ∨ u = R.u_b ∨ u ∈ R.P1 ∨ u ∈ R.Lu1 ∨ u ∈ R.Lu2 ∨ u ∈ R.Pmid
  have hT2 : ∃ t₁ t₂, t₁ ≠ t₂ ∧ T t₁ ∧ T t₂ := ⟨v₁, v₀, hv10, Or.inr (Or.inl rfl), Or.inl rfl⟩
  have hP2_av : ∀ u ∈ R.P2, ¬ T u := fun u hu hTu ↦ by
    have hav := R.hav R.P2 (by simp) u hu
    rcases hTu with rfl | rfl | rfl | h | h | h | h
    · exact hav.1 rfl
    · exact hav.2.1 rfl
    · exact hav.2.2 rfl
    · exact R.hdisj 1 0 (by decide) u hu h
    · exact R.hdisj 1 2 (by decide) u hu h
    · exact R.hdisj 1 3 (by decide) u hu h
    · exact R.hdisj 1 4 (by decide) u hu h
  obtain ⟨P2', t, Q', hTt, hP2', hQ', hP2'_av, hQ'_av, hP2'Q', hfe_or⟩ :=
    lemma32a_altChain hHbr h4 R.pm T hT2 v₁ v₀ (Or.inl rfl) R.P2 (R.h02.symm ▸ R.hP2) hP2_av w_b hwb (R.h02.symm ▸ hwb_ne)
  have hP2'_z2 : AltChain H R.pm v₁ R.z₂ P2' := R.h02 ▸ hP2'
  let R_new : RawH32A H v₁ v₀ :=
    { pm := R.pm, hpm := R.hpm, u_b := R.u_b, hub0 := R.hub0, hub1 := R.hub1
      z₁ := R.z₁, z₂ := R.z₂, hz12 := R.hz12, h02 := R.h02, h01 := R.h01
      P1 := R.P1, P2 := P2', Lu1 := R.Lu1, Lu2 := R.Lu2, Pmid := R.Pmid
      hP1 := R.hP1, hP2 := hP2'_z2, hLu1 := R.hLu1, hLu2 := R.hLu2, hPmid := R.hPmid
      hav := fun L hL u hu ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl | rfl | rfl | rfl
        · exact R.hav R.P1 (by simp) u hu
        · exact ⟨fun h ↦ hP2'_av u hu (Or.inl h), fun h ↦ hP2'_av u hu (Or.inr (Or.inl h)),
            fun h ↦ hP2'_av u hu (Or.inr (Or.inr (Or.inl h)))⟩
        · exact R.hav R.Lu1 (by simp) u hu
        · exact R.hav R.Lu2 (by simp) u hu
        · exact R.hav R.Pmid (by simp) u hu
      hdisj := fun a b hab u hu hv ↦ by
        fin_cases a <;> fin_cases b <;> dsimp at hu hv ⊢
        all_goals first
          | exact absurd rfl hab
          | exact hP2'_av u hu (Or.inr (Or.inr (Or.inr (Or.inl hv))))
          | exact hP2'_av u hu (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv)))))
          | exact hP2'_av u hu (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv))))))
          | exact hP2'_av u hu (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hv))))))
          | exact hP2'_av u hv (Or.inr (Or.inr (Or.inr (Or.inl hu))))
          | exact hP2'_av u hv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu)))))
          | exact hP2'_av u hv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu))))))
          | exact hP2'_av u hv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hu))))))
          | exact R.hdisj 0 2 (by decide) u hu hv | exact R.hdisj 0 3 (by decide) u hu hv | exact R.hdisj 0 4 (by decide) u hu hv
          | exact R.hdisj 2 0 (by decide) u hu hv | exact R.hdisj 2 3 (by decide) u hu hv | exact R.hdisj 2 4 (by decide) u hu hv
          | exact R.hdisj 3 0 (by decide) u hu hv | exact R.hdisj 3 2 (by decide) u hu hv | exact R.hdisj 3 4 (by decide) u hu hv
          | exact R.hdisj 4 0 (by decide) u hu hv | exact R.hdisj 4 2 (by decide) u hu hv | exact R.hdisj 4 3 (by decide) u hu hv }
  rcases hfe_or with ⟨hfeP2', hfeQ'⟩ | ⟨hfeP2', _⟩
  swap
  · -- feW P2' = w_b (color c₂) → R_new is (c₁, c₂, c₁)!
    exact h121 R_new hc1 (by change G.adj c₂ (feW R.pm R.z₂ P2').1; rw [← R.h02, hfeP2']; exact hcb) hcM
  -- Now feW P2' = feW P2 (color c₁) and feW Q' = w_b (color c₂)!
  have hcP2' : G.adj c₁ (feW R.pm R.z₂ P2').1 := by rw [← R.h02, hfeP2', R.h02]; exact hc2
  have hcQ' : G.adj c₂ (feW R.pm (R.pm t) Q').1 := hfeQ' ▸ hcb
  have hcase_P1 : t = v₁ ∨ t ∈ R.P1 → False := fun ht_or ↦ by
    obtain ⟨pm', P1', hpm', hpm'_eq, hpm'_v1, hP1', hP1'_sub⟩ :=
      matchedChain_replace_by_altChain R.pm R.hpm v₁ R.z₁ R.P1 Q' R.hP1
        (fun h ↦ (R.hav R.P1 (by simp) v₁ h).2.1 rfl) t ht_or hQ'
        (fun h ↦ hQ'_av v₁ h (Or.inr (Or.inl rfl)))
        (fun u hu h ↦ hQ'_av u hu (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have heq_v0 : pm' v₀ = R.pm v₀ := hpm'_eq v₀ hv10.symm (fun h ↦ hQ'_av v₀ h (Or.inl rfl))
      (fun h ↦ (R.hav R.P1 (by simp) v₀ h).1 rfl)
    have heq_ub : pm' R.u_b = R.pm R.u_b := hpm'_eq R.u_b R.hub1 (fun h ↦ hQ'_av R.u_b h (Or.inr (Or.inr (Or.inl rfl))))
      (fun h ↦ (R.hav R.P1 (by simp) R.u_b h).2.2 rfl)
    have heq_P2 : ∀ u ∈ P2', pm' u = R.pm u := fun u hu ↦
      hpm'_eq u (fun h ↦ hP2'_av u hu (Or.inr (Or.inl h))) (hP2'Q' u hu)
        (fun h ↦ hP2'_av u hu (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have heq_Lu1 : ∀ u ∈ R.Lu1, pm' u = R.pm u := fun u hu ↦
      hpm'_eq u (R.hav R.Lu1 (by simp) u hu).2.1 (fun h ↦ hQ'_av u h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu))))))
        (fun h ↦ R.hdisj 2 0 (by decide) u hu h)
    have heq_Lu2 : ∀ u ∈ R.Lu2, pm' u = R.pm u := fun u hu ↦
      hpm'_eq u (R.hav R.Lu2 (by simp) u hu).2.1 (fun h ↦ hQ'_av u h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu)))))))
        (fun h ↦ R.hdisj 3 0 (by decide) u hu h)
    have heq_Pm : ∀ u ∈ R.Pmid, pm' u = R.pm u := fun u hu ↦
      hpm'_eq u (R.hav R.Pmid (by simp) u hu).2.1 (fun h ↦ hQ'_av u h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hu)))))))
        (fun h ↦ R.hdisj 4 0 (by decide) u hu h)
    let R2 : RawH32A H v₁ v₀ :=
      { pm := pm', hpm := hpm', u_b := R.u_b, hub0 := R.hub0, hub1 := R.hub1
        z₁ := R.z₁, z₂ := R.z₂, hz12 := R.hz12, h02 := heq_v0.trans R.h02, h01 := R.h01
        P1 := P1', P2 := P2', Lu1 := R.Lu1, Lu2 := R.Lu2, Pmid := R.Pmid
        hP1 := hP1', hP2 := altChain_of_pm_eq hP2'_z2 heq_P2
        hLu1 := altChain_of_pm_eq R.hLu1 heq_Lu1, hLu2 := altChain_of_pm_eq R.hLu2 heq_Lu2
        hPmid := heq_ub.symm ▸ altChain_of_pm_eq R.hPmid heq_Pm
        hav := fun L hL u hu ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
          rcases hL with rfl | rfl | rfl | rfl | rfl
          · rcases hP1'_sub u hu with hQ | hP
            · exact ⟨fun h ↦ hQ'_av u hQ (Or.inl h), fun h ↦ hQ'_av u hQ (Or.inr (Or.inl h)),
                fun h ↦ hQ'_av u hQ (Or.inr (Or.inr (Or.inl h)))⟩
            · exact R.hav R.P1 (by simp) u hP
          · exact R_new.hav _ (by simp [R_new]) u hu
          · exact R.hav R.Lu1 (by simp) u hu
          · exact R.hav R.Lu2 (by simp) u hu
          · exact R.hav R.Pmid (by simp) u hu
        hdisj := fun a b hab u hu hv ↦ by
          have hP1'_no : ∀ (u : {u : U // u ≠ u₂}), u ∈ P1' →
              u ∉ P2' ∧ u ∉ R.Lu1 ∧ u ∉ R.Lu2 ∧ u ∉ R.Pmid := fun u hu ↦ by
            rcases hP1'_sub u hu with hQ | hP
            · exact ⟨fun h ↦ hP2'Q' u h hQ,
                fun h ↦ hQ'_av u hQ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))),
                fun h ↦ hQ'_av u hQ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
                fun h ↦ hQ'_av u hQ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))⟩
            · exact ⟨fun h ↦ hP2'_av u h (Or.inr (Or.inr (Or.inr (Or.inl hP)))),
                fun h ↦ R.hdisj 0 2 (by decide) u hP h,
                fun h ↦ R.hdisj 0 3 (by decide) u hP h,
                fun h ↦ R.hdisj 0 4 (by decide) u hP h⟩
          fin_cases a <;> fin_cases b <;> dsimp at hu hv ⊢
          all_goals first
            | exact absurd rfl hab
            | exact (hP1'_no u hu).1 hv | exact (hP1'_no u hu).2.1 hv | exact (hP1'_no u hu).2.2.1 hv | exact (hP1'_no u hu).2.2.2 hv
            | exact (hP1'_no u hv).1 hu | exact (hP1'_no u hv).2.1 hu | exact (hP1'_no u hv).2.2.1 hu | exact (hP1'_no u hv).2.2.2 hu
            | exact R_new.hdisj 1 2 (by decide) u hu hv | exact R_new.hdisj 1 3 (by decide) u hu hv | exact R_new.hdisj 1 4 (by decide) u hu hv
            | exact R_new.hdisj 2 1 (by decide) u hu hv | exact R_new.hdisj 2 3 (by decide) u hu hv | exact R_new.hdisj 2 4 (by decide) u hu hv
            | exact R_new.hdisj 3 1 (by decide) u hu hv | exact R_new.hdisj 3 2 (by decide) u hu hv | exact R_new.hdisj 3 4 (by decide) u hu hv
            | exact R_new.hdisj 4 1 (by decide) u hu hv | exact R_new.hdisj 4 2 (by decide) u hu hv | exact R_new.hdisj 4 3 (by decide) u hu hv }
    have hfe2 : feW pm' R.z₂ P2' = feW R.pm R.z₂ P2' := by
      rcases h : P2' with _ | ⟨x, xs⟩; rfl; simp [feW, heq_P2 x (by rw [h]; simp)]
    have hfeM : feW pm' (pm' R.u_b) R.Pmid = feW R.pm (R.pm R.u_b) R.Pmid := by
      rcases h : R.Pmid with _ | ⟨x, xs⟩; simp [feW, heq_ub]; simp [feW, heq_Pm x (by rw [h]; simp)]
    obtain ⟨R3, h31, h32, h3M⟩ := rawH32A_flip_top hv10 R2
    exact h121 R3 (h31 ▸ hfe2 ▸ hcP2') (h32 ▸ hpm'_v1 ▸ hcQ') (h3M ▸ hfeM ▸ hcM)
  have hPmLu1 : AltChain H R.pm v₁ R.z₁ (R.Pmid ++ R.u_b :: R.Lu1) :=
    altChain_concat R.hPmid R.hLu1 (fun h ↦ (R.hav R.Pmid (by simp) R.u_b h).2.2 rfl)
      (fun h ↦ (R.hav R.Lu1 (by simp) R.u_b h).2.2 rfl) (fun u hu h ↦ R.hdisj 4 2 (by decide) u hu h)
  have hPmLu2 : AltChain H R.pm v₁ R.z₂ (R.Pmid ++ R.u_b :: R.Lu2) :=
    altChain_concat R.hPmid R.hLu2 (fun h ↦ (R.hav R.Pmid (by simp) R.u_b h).2.2 rfl)
      (fun h ↦ (R.hav R.Lu2 (by simp) R.u_b h).2.2 rfl) (fun u hu h ↦ R.hdisj 4 3 (by decide) u hu h)
  have hfe_PmLu1 : feW R.pm R.z₁ (R.Pmid ++ R.u_b :: R.Lu1) = feW R.pm (R.pm R.u_b) R.Pmid := by
    rcases h : R.Pmid with _ | ⟨x, xs⟩ <;> simp [feW]
  have hfe_PmLu2 : feW R.pm R.z₂ (R.Pmid ++ R.u_b :: R.Lu2) = feW R.pm (R.pm R.u_b) R.Pmid := by
    rcases h : R.Pmid with _ | ⟨x, xs⟩ <;> simp [feW]
  have hfe_v1_ne_Pm : R.pm v₁ ≠ feW R.pm (R.pm R.u_b) R.Pmid := by
    rcases h : R.Pmid with _ | ⟨x, xs⟩
    · simp [feW]; exact fun heq ↦ R.hub1 heq.symm
    · simp [feW]; exact fun heq ↦ (R.hav R.Pmid (by simp) x (by rw [h]; simp)).2.1 heq.symm
  rcases hTt with rfl | rfl | rfl | htP1 | htLu1 | htLu2 | htPm
  · -- t = v₀ → replace R.P2 by Q' → (c₁, c₂, c₁)!
    let R_q : RawH32A H v₁ v₀ :=
      { pm := R.pm, hpm := R.hpm, u_b := R.u_b, hub0 := R.hub0, hub1 := R.hub1
        z₁ := R.z₁, z₂ := R.z₂, hz12 := R.hz12, h02 := R.h02, h01 := R.h01
        P1 := R.P1, P2 := Q', Lu1 := R.Lu1, Lu2 := R.Lu2, Pmid := R.Pmid
        hP1 := R.hP1, hP2 := R.h02 ▸ hQ', hLu1 := R.hLu1, hLu2 := R.hLu2, hPmid := R.hPmid
        hav := fun L hL u hu ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
          rcases hL with rfl | rfl | rfl | rfl | rfl
          · exact R.hav R.P1 (by simp) u hu
          · exact ⟨fun h ↦ hQ'_av u hu (Or.inl h), fun h ↦ hQ'_av u hu (Or.inr (Or.inl h)),
              fun h ↦ hQ'_av u hu (Or.inr (Or.inr (Or.inl h)))⟩
          · exact R.hav R.Lu1 (by simp) u hu
          · exact R.hav R.Lu2 (by simp) u hu
          · exact R.hav R.Pmid (by simp) u hu
        hdisj := fun a b hab u hu hv ↦ by
          fin_cases a <;> fin_cases b <;> dsimp at hu hv ⊢
          all_goals first
            | exact absurd rfl hab
            | exact hQ'_av u hu (Or.inr (Or.inr (Or.inr (Or.inl hv))))
            | exact hQ'_av u hu (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv)))))
            | exact hQ'_av u hu (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv))))))
            | exact hQ'_av u hu (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hv))))))
            | exact hQ'_av u hv (Or.inr (Or.inr (Or.inr (Or.inl hu))))
            | exact hQ'_av u hv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu)))))
            | exact hQ'_av u hv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu))))))
            | exact hQ'_av u hv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hu))))))
            | exact R.hdisj 0 2 (by decide) u hu hv | exact R.hdisj 0 3 (by decide) u hu hv | exact R.hdisj 0 4 (by decide) u hu hv
            | exact R.hdisj 2 0 (by decide) u hu hv | exact R.hdisj 2 3 (by decide) u hu hv | exact R.hdisj 2 4 (by decide) u hu hv
            | exact R.hdisj 3 0 (by decide) u hu hv | exact R.hdisj 3 2 (by decide) u hu hv | exact R.hdisj 3 4 (by decide) u hu hv
            | exact R.hdisj 4 0 (by decide) u hu hv | exact R.hdisj 4 2 (by decide) u hu hv | exact R.hdisj 4 3 (by decide) u hu hv }
    exact h121 R_q hc1 (R.h02 ▸ hcQ') hcM
  · exact hcase_P1 (Or.inl rfl)
  · -- t = u_b → replace Pmid by Q' → RawH32A with (c₁, c₁, c₂) → False!
    let R_m : RawH32A H v₁ v₀ :=
      { pm := R.pm, hpm := R.hpm, u_b := R.u_b, hub0 := R.hub0, hub1 := R.hub1
        z₁ := R.z₁, z₂ := R.z₂, hz12 := R.hz12, h02 := R.h02, h01 := R.h01
        P1 := R.P1, P2 := P2', Lu1 := R.Lu1, Lu2 := R.Lu2, Pmid := Q'
        hP1 := R.hP1, hP2 := hP2'_z2, hLu1 := R.hLu1, hLu2 := R.hLu2, hPmid := hQ'
        hav := fun L hL u hu ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
          rcases hL with rfl | rfl | rfl | rfl | rfl
          · exact R.hav R.P1 (by simp) u hu
          · exact R_new.hav _ (by simp [R_new]) u hu
          · exact R.hav R.Lu1 (by simp) u hu
          · exact R.hav R.Lu2 (by simp) u hu
          · exact ⟨fun h ↦ hQ'_av u hu (Or.inl h), fun h ↦ hQ'_av u hu (Or.inr (Or.inl h)),
              fun h ↦ hQ'_av u hu (Or.inr (Or.inr (Or.inl h)))⟩
        hdisj := fun a b hab u hu hv ↦ by
          fin_cases a <;> fin_cases b <;> dsimp at hu hv ⊢
          all_goals first
            | exact absurd rfl hab
            | exact hQ'_av u hu (Or.inr (Or.inr (Or.inr (Or.inl hv))))
            | exact hP2'Q' u hv hu
            | exact hQ'_av u hu (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv)))))
            | exact hQ'_av u hu (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hv))))))
            | exact hQ'_av u hv (Or.inr (Or.inr (Or.inr (Or.inl hu))))
            | exact hP2'Q' u hu hv
            | exact hQ'_av u hv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu)))))
            | exact hQ'_av u hv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu))))))
            | exact R_new.hdisj 0 1 (by decide) u hu hv | exact R_new.hdisj 0 2 (by decide) u hu hv | exact R_new.hdisj 0 3 (by decide) u hu hv
            | exact R_new.hdisj 1 0 (by decide) u hu hv | exact R_new.hdisj 1 2 (by decide) u hu hv | exact R_new.hdisj 1 3 (by decide) u hu hv
            | exact R_new.hdisj 2 0 (by decide) u hu hv | exact R_new.hdisj 2 1 (by decide) u hu hv | exact R_new.hdisj 2 3 (by decide) u hu hv
            | exact R_new.hdisj 3 0 (by decide) u hu hv | exact R_new.hdisj 3 1 (by decide) u hu hv | exact R_new.hdisj 3 2 (by decide) u hu hv }
    exact not_pfaffian_of_RawH32A_c112 hpf hadj hdeg hc_pair R_m hc1 hcP2' hcQ'
  · exact hcase_P1 (Or.inr htP1)
  · -- t ∈ R.Lu1 → four paths (c₁, c₂, c₁, c₁) + second c₂-edge w_d!
    let idx := R.Lu1.idxOf t
    have hidx : idx < R.Lu1.length := List.idxOf_lt_length_of_mem htLu1
    let L_suf := R.Lu1.drop (idx + 1)
    have hLsuf : AltChain H R.pm t R.z₁ L_suf := by convert (altChain_split R.hLu1 htLu1).2
    have hLsuf_sub : ∀ u ∈ L_suf, u ∈ R.Lu1 := fun _ hu ↦ List.mem_of_mem_drop hu
    have ht_suf : t ∉ L_suf := fun h ↦ by
      obtain ⟨j, hj, hjt⟩ := List.getElem_of_mem h; rw [List.getElem_drop] at hjt
      have := (List.Nodup.getElem_inj_iff R.hLu1.nodup).mp (hjt.trans (List.getElem_idxOf hidx).symm); omega
    have hQL : AltChain H R.pm v₁ R.z₁ (Q' ++ t :: L_suf) :=
      altChain_concat hQ' hLsuf (fun h ↦ hQ'_av t h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl htLu1))))))
        ht_suf (fun u hu h ↦ hQ'_av u hu (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hLsuf_sub u h)))))))
    have hfe_QL : feW R.pm R.z₁ (Q' ++ t :: L_suf) = w_b := by
      rw [← hfeQ']; rcases h : Q' with _ | ⟨x, xs⟩ <;> simp [feW]
    have hQL_sub : ∀ x ∈ Q' ++ t :: L_suf, x ∈ Q' ∨ x ∈ R.Lu1 := fun x hx ↦ by
      rcases List.mem_append.mp hx with h1 | h2
      · exact Or.inl h1
      · rcases List.mem_cons.mp h2 with rfl | h3; exact Or.inr htLu1; exact Or.inr (hLsuf_sub x h3)
    have hPm2_sub : ∀ x ∈ R.Pmid ++ R.u_b :: R.Lu2, x ∈ R.Pmid ∨ x = R.u_b ∨ x ∈ R.Lu2 := fun x hx ↦ by
      rcases List.mem_append.mp hx with h1 | h2
      · exact Or.inl h1
      · rcases List.mem_cons.mp h2 with rfl | h3; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr h3)
    have hfeB_ne : feW R.pm R.z₂ P2' ≠ feW R.pm R.z₂ (R.Pmid ++ R.u_b :: R.Lu2) := by
      rw [hfe_PmLu2]
      rcases h1 : P2' with _ | ⟨x1, xs1⟩ <;> rcases h2 : R.Pmid with _ | ⟨x2, xs2⟩ <;> simp [feW]
      · exact fun h ↦ R.hub0 (R.pm.injective (h.symm.trans R.h02.symm))
      · exact fun h ↦ (R.hav R.Pmid (by simp) x2 (by rw [h2]; simp)).1 (R.pm.injective (h.symm.trans R.h02.symm))
      · exact fun h ↦ hP2'_av x1 (by rw [h1]; simp) (Or.inr (Or.inr (Or.inl h)))
      · exact fun h ↦ hP2'_av x1 (by rw [h1]; simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h ▸ (by rw [h2]; simp))))))))
    exact not_pfaffian_of_four_paths_1211_z1 h5 hpf hadj hdeg hHbr hc_pair R.pm R.hpm R.z₁ R.z₂ R.hz12 R.h02 R.h01
      R.P1 (Q' ++ t :: L_suf) P2' (R.Pmid ++ R.u_b :: R.Lu2) R.hP1 hQL hP2'_z2 hPmLu2
      hc1 (hfe_QL ▸ hcb) hcP2' (hfe_PmLu2 ▸ hcM) hfeB_ne
      (fun L hL u hu ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl | rfl | rfl
        · exact ⟨(R.hav R.P1 (by simp) u hu).2.1, (R.hav R.P1 (by simp) u hu).1⟩
        · rcases hQL_sub u hu with hQ | hL1
          · exact ⟨fun h ↦ hQ'_av u hQ (Or.inr (Or.inl h)), fun h ↦ hQ'_av u hQ (Or.inl h)⟩
          · exact ⟨(R.hav R.Lu1 (by simp) u hL1).2.1, (R.hav R.Lu1 (by simp) u hL1).1⟩
        · exact ⟨fun h ↦ hP2'_av u hu (Or.inr (Or.inl h)), fun h ↦ hP2'_av u hu (Or.inl h)⟩
        · rcases hPm2_sub u hu with hP | rfl | hL2
          · exact ⟨(R.hav R.Pmid (by simp) u hP).2.1, (R.hav R.Pmid (by simp) u hP).1⟩
          · exact ⟨R.hub1, R.hub0⟩
          · exact ⟨(R.hav R.Lu2 (by simp) u hL2).2.1, (R.hav R.Lu2 (by simp) u hL2).1⟩)
      (fun a b hab u hu hv ↦ by
        have h01' : ∀ x ∈ R.P1, x ∉ Q' ++ t :: L_suf := fun x hx h ↦ by
          rcases hQL_sub x h with hQ | hL; exact hQ'_av x hQ (Or.inr (Or.inr (Or.inr (Or.inl hx)))); exact R.hdisj 0 2 (by decide) x hx hL
        have h02' : ∀ x ∈ R.P1, x ∉ P2' := fun x hx h ↦ hP2'_av x h (Or.inr (Or.inr (Or.inr (Or.inl hx))))
        have h03' : ∀ x ∈ R.P1, x ∉ R.Pmid ++ R.u_b :: R.Lu2 := fun x hx h ↦ by
          rcases hPm2_sub x h with hP | rfl | hL
          · exact R.hdisj 0 4 (by decide) x hx hP
          · exact (R.hav R.P1 (by simp) R.u_b hx).2.2 rfl
          · exact R.hdisj 0 3 (by decide) x hx hL
        have h12' : ∀ x ∈ Q' ++ t :: L_suf, x ∉ P2' := fun x hx h ↦ by
          rcases hQL_sub x hx with hQ | hL; exact hP2'Q' x h hQ; exact hP2'_av x h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hL)))))
        have h13' : ∀ x ∈ Q' ++ t :: L_suf, x ∉ R.Pmid ++ R.u_b :: R.Lu2 := fun x hx h ↦ by
          rcases hQL_sub x hx with hQ | hL <;> rcases hPm2_sub x h with hP | rfl | hL2
          · exact hQ'_av x hQ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hP))))))
          · exact hQ'_av R.u_b hQ (Or.inr (Or.inr (Or.inl rfl)))
          · exact hQ'_av x hQ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hL2))))))
          · exact R.hdisj 2 4 (by decide) x hL hP
          · exact (R.hav R.Lu1 (by simp) R.u_b hL).2.2 rfl
          · exact R.hdisj 2 3 (by decide) x hL hL2
        have h23' : ∀ x ∈ P2', x ∉ R.Pmid ++ R.u_b :: R.Lu2 := fun x hx h ↦ by
          rcases hPm2_sub x h with hP | rfl | hL2
          · exact hP2'_av x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hP))))))
          · exact hP2'_av R.u_b hx (Or.inr (Or.inr (Or.inl rfl)))
          · exact hP2'_av x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hL2))))))
        fin_cases a <;> fin_cases b <;> dsimp at hu hv ⊢
        all_goals first
          | exact absurd rfl hab
          | exact h01' u hu hv | exact h02' u hu hv | exact h03' u hu hv
          | exact h12' u hu hv | exact h13' u hu hv | exact h23' u hu hv
          | exact h01' u hv hu | exact h02' u hv hu | exact h03' u hv hu
          | exact h12' u hv hu | exact h13' u hv hu | exact h23' u hv hu)
      w_d hwd hcd (hfe_QL ▸ hbd.symm) hH32b
  · -- t ∈ R.Lu2 → four paths (c₁, c₁, c₁, c₂) + second c₂-edge w_d!
    let idx := R.Lu2.idxOf t
    have hidx : idx < R.Lu2.length := List.idxOf_lt_length_of_mem htLu2
    let L_suf := R.Lu2.drop (idx + 1)
    have hLsuf : AltChain H R.pm t R.z₂ L_suf := by convert (altChain_split R.hLu2 htLu2).2
    have hLsuf_sub : ∀ u ∈ L_suf, u ∈ R.Lu2 := fun _ hu ↦ List.mem_of_mem_drop hu
    have ht_suf : t ∉ L_suf := fun h ↦ by
      obtain ⟨j, hj, hjt⟩ := List.getElem_of_mem h; rw [List.getElem_drop] at hjt
      have := (List.Nodup.getElem_inj_iff R.hLu2.nodup).mp (hjt.trans (List.getElem_idxOf hidx).symm); omega
    have hQL : AltChain H R.pm v₁ R.z₂ (Q' ++ t :: L_suf) :=
      altChain_concat hQ' hLsuf (fun h ↦ hQ'_av t h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl htLu2)))))))
        ht_suf (fun u hu h ↦ hQ'_av u hu (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hLsuf_sub u h))))))))
    have hfe_QL : feW R.pm R.z₂ (Q' ++ t :: L_suf) = w_b := by
      rw [← hfeQ']; rcases h : Q' with _ | ⟨x, xs⟩ <;> simp [feW]
    have hQL_sub : ∀ x ∈ Q' ++ t :: L_suf, x ∈ Q' ∨ x ∈ R.Lu2 := fun x hx ↦ by
      rcases List.mem_append.mp hx with h1 | h2
      · exact Or.inl h1
      · rcases List.mem_cons.mp h2 with rfl | h3; exact Or.inr htLu2; exact Or.inr (hLsuf_sub x h3)
    have hPm1_sub : ∀ x ∈ R.Pmid ++ R.u_b :: R.Lu1, x ∈ R.Pmid ∨ x = R.u_b ∨ x ∈ R.Lu1 := fun x hx ↦ by
      rcases List.mem_append.mp hx with h1 | h2
      · exact Or.inl h1
      · rcases List.mem_cons.mp h2 with rfl | h3; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr h3)
    exact not_pfaffian_of_four_paths_1112_z2 h5 hpf hadj hdeg hHbr hc_pair R.pm R.hpm R.z₁ R.z₂ R.hz12 R.h02 R.h01
      R.P1 (R.Pmid ++ R.u_b :: R.Lu1) P2' (Q' ++ t :: L_suf) R.hP1 hPmLu1 hP2'_z2 hQL
      hc1 (hfe_PmLu1 ▸ hcM) hcP2' (hfe_QL ▸ hcb) (hfe_PmLu1 ▸ hfe_v1_ne_Pm)
      (fun L hL u hu ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl | rfl | rfl
        · exact ⟨(R.hav R.P1 (by simp) u hu).2.1, (R.hav R.P1 (by simp) u hu).1⟩
        · rcases hPm1_sub u hu with hP | rfl | hL1
          · exact ⟨(R.hav R.Pmid (by simp) u hP).2.1, (R.hav R.Pmid (by simp) u hP).1⟩
          · exact ⟨R.hub1, R.hub0⟩
          · exact ⟨(R.hav R.Lu1 (by simp) u hL1).2.1, (R.hav R.Lu1 (by simp) u hL1).1⟩
        · exact ⟨fun h ↦ hP2'_av u hu (Or.inr (Or.inl h)), fun h ↦ hP2'_av u hu (Or.inl h)⟩
        · rcases hQL_sub u hu with hQ | hL2
          · exact ⟨fun h ↦ hQ'_av u hQ (Or.inr (Or.inl h)), fun h ↦ hQ'_av u hQ (Or.inl h)⟩
          · exact ⟨(R.hav R.Lu2 (by simp) u hL2).2.1, (R.hav R.Lu2 (by simp) u hL2).1⟩)
      (fun a b hab u hu hv ↦ by
        have h01' : ∀ x ∈ R.P1, x ∉ R.Pmid ++ R.u_b :: R.Lu1 := fun x hx h ↦ by
          rcases hPm1_sub x h with hP | rfl | hL
          · exact R.hdisj 0 4 (by decide) x hx hP
          · exact (R.hav R.P1 (by simp) R.u_b hx).2.2 rfl
          · exact R.hdisj 0 2 (by decide) x hx hL
        have h02' : ∀ x ∈ R.P1, x ∉ P2' := fun x hx h ↦ hP2'_av x h (Or.inr (Or.inr (Or.inr (Or.inl hx))))
        have h03' : ∀ x ∈ R.P1, x ∉ Q' ++ t :: L_suf := fun x hx h ↦ by
          rcases hQL_sub x h with hQ | hL; exact hQ'_av x hQ (Or.inr (Or.inr (Or.inr (Or.inl hx)))); exact R.hdisj 0 3 (by decide) x hx hL
        have h12' : ∀ x ∈ R.Pmid ++ R.u_b :: R.Lu1, x ∉ P2' := fun x hx h ↦ by
          rcases hPm1_sub x hx with hP | rfl | hL1
          · exact hP2'_av x h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hP))))))
          · exact hP2'_av R.u_b h (Or.inr (Or.inr (Or.inl rfl)))
          · exact hP2'_av x h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hL1)))))
        have h13' : ∀ x ∈ R.Pmid ++ R.u_b :: R.Lu1, x ∉ Q' ++ t :: L_suf := fun x hx h ↦ by
          rcases hPm1_sub x hx with hP | hEq | hL1 <;> [skip; subst hEq; skip] <;> rcases hQL_sub _ h with hQ | hL2
          · exact hQ'_av x hQ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hP))))))
          · exact R.hdisj 4 3 (by decide) x hP hL2
          · exact hQ'_av R.u_b hQ (Or.inr (Or.inr (Or.inl rfl)))
          · exact (R.hav R.Lu2 (by simp) R.u_b hL2).2.2 rfl
          · exact hQ'_av x hQ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hL1)))))
          · exact R.hdisj 2 3 (by decide) x hL1 hL2
        have h23' : ∀ x ∈ P2', x ∉ Q' ++ t :: L_suf := fun x hx h ↦ by
          rcases hQL_sub x h with hQ | hL2; exact hP2'Q' x hx hQ; exact hP2'_av x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hL2))))))
        fin_cases a <;> fin_cases b <;> dsimp at hu hv ⊢
        all_goals first
          | exact absurd rfl hab
          | exact h01' u hu hv | exact h02' u hu hv | exact h03' u hu hv
          | exact h12' u hu hv | exact h13' u hu hv | exact h23' u hu hv
          | exact h01' u hv hu | exact h02' u hv hu | exact h03' u hv hu
          | exact h12' u hv hu | exact h13' u hv hu | exact h23' u hv hu)
      w_d hwd hcd (hfe_QL ▸ hbd.symm) hH32b
  · -- t ∈ R.Pmid → replace Pmid by Q' ++ t :: Pmid_suf → RawH32A with (c₁, c₁, c₂) → False!
    let idx := R.Pmid.idxOf t
    have hidx : idx < R.Pmid.length := List.idxOf_lt_length_of_mem htPm
    let L_suf := R.Pmid.drop (idx + 1)
    have hLsuf : AltChain H R.pm t (R.pm R.u_b) L_suf := by convert (altChain_split R.hPmid htPm).2
    have hLsuf_sub : ∀ u ∈ L_suf, u ∈ R.Pmid := fun _ hu ↦ List.mem_of_mem_drop hu
    have ht_suf : t ∉ L_suf := fun h ↦ by
      obtain ⟨j, hj, hjt⟩ := List.getElem_of_mem h; rw [List.getElem_drop] at hjt
      have := (List.Nodup.getElem_inj_iff R.hPmid.nodup).mp (hjt.trans (List.getElem_idxOf hidx).symm); omega
    have hQL : AltChain H R.pm v₁ (R.pm R.u_b) (Q' ++ t :: L_suf) :=
      altChain_concat hQ' hLsuf (fun h ↦ hQ'_av t h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr htPm)))))))
        ht_suf (fun u hu h ↦ hQ'_av u hu (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hLsuf_sub u h))))))))
    have hfe_QL : feW R.pm (R.pm R.u_b) (Q' ++ t :: L_suf) = feW R.pm (R.pm t) Q' := by
      rcases h : Q' with _ | ⟨x, xs⟩ <;> simp [feW]
    have hQL_sub : ∀ x ∈ Q' ++ t :: L_suf, x ∈ Q' ∨ x ∈ R.Pmid := fun x hx ↦ by
      rcases List.mem_append.mp hx with h1 | h2
      · exact Or.inl h1
      · rcases List.mem_cons.mp h2 with rfl | h3; exact Or.inr htPm; exact Or.inr (hLsuf_sub x h3)
    let R_m : RawH32A H v₁ v₀ :=
      { pm := R.pm, hpm := R.hpm, u_b := R.u_b, hub0 := R.hub0, hub1 := R.hub1
        z₁ := R.z₁, z₂ := R.z₂, hz12 := R.hz12, h02 := R.h02, h01 := R.h01
        P1 := R.P1, P2 := P2', Lu1 := R.Lu1, Lu2 := R.Lu2, Pmid := Q' ++ t :: L_suf
        hP1 := R.hP1, hP2 := hP2'_z2, hLu1 := R.hLu1, hLu2 := R.hLu2, hPmid := hQL
        hav := fun L hL u hu ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
          rcases hL with rfl | rfl | rfl | rfl | rfl
          · exact R.hav R.P1 (by simp) u hu
          · exact R_new.hav _ (by simp [R_new]) u hu
          · exact R.hav R.Lu1 (by simp) u hu
          · exact R.hav R.Lu2 (by simp) u hu
          · rcases hQL_sub u hu with hQ | hP
            · exact ⟨fun h ↦ hQ'_av u hQ (Or.inl h), fun h ↦ hQ'_av u hQ (Or.inr (Or.inl h)),
                fun h ↦ hQ'_av u hQ (Or.inr (Or.inr (Or.inl h)))⟩
            · exact R.hav R.Pmid (by simp) u hP
        hdisj := fun a b hab u hu hv ↦ by
          have hno : ∀ x ∈ Q' ++ t :: L_suf, x ∉ R.P1 ∧ x ∉ P2' ∧ x ∉ R.Lu1 ∧ x ∉ R.Lu2 := fun x hx ↦ by
            rcases hQL_sub x hx with hQ | hP
            · exact ⟨fun h ↦ hQ'_av x hQ (Or.inr (Or.inr (Or.inr (Or.inl h)))),
                fun h ↦ hP2'Q' x h hQ,
                fun h ↦ hQ'_av x hQ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))),
                fun h ↦ hQ'_av x hQ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))⟩
            · exact ⟨fun h ↦ R.hdisj 4 0 (by decide) x hP h,
                fun h ↦ hP2'_av x h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hP)))))),
                fun h ↦ R.hdisj 4 2 (by decide) x hP h,
                fun h ↦ R.hdisj 4 3 (by decide) x hP h⟩
          fin_cases a <;> fin_cases b <;> dsimp at hu hv ⊢
          all_goals first
            | exact absurd rfl hab
            | exact (hno u hu).1 hv | exact (hno u hu).2.1 hv | exact (hno u hu).2.2.1 hv | exact (hno u hu).2.2.2 hv
            | exact (hno u hv).1 hu | exact (hno u hv).2.1 hu | exact (hno u hv).2.2.1 hu | exact (hno u hv).2.2.2 hu
            | exact R_new.hdisj 0 1 (by decide) u hu hv | exact R_new.hdisj 0 2 (by decide) u hu hv | exact R_new.hdisj 0 3 (by decide) u hu hv
            | exact R_new.hdisj 1 0 (by decide) u hu hv | exact R_new.hdisj 1 2 (by decide) u hu hv | exact R_new.hdisj 1 3 (by decide) u hu hv
            | exact R_new.hdisj 2 0 (by decide) u hu hv | exact R_new.hdisj 2 1 (by decide) u hu hv | exact R_new.hdisj 2 3 (by decide) u hu hv
            | exact R_new.hdisj 3 0 (by decide) u hu hv | exact R_new.hdisj 3 1 (by decide) u hu hv | exact R_new.hdisj 3 2 (by decide) u hu hv }
    exact not_pfaffian_of_RawH32A_c112 hpf hadj hdeg hc_pair R_m hc1 hcP2' (hfe_QL ▸ hcQ')

/-- **Complete reduction of hO2 to H32bData → False and H32hData → False!** -/
theorem hO2_of_H32b_and_H32h
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (h5 : 5 ≤ Fintype.card U) (hpf : HasBipartitePfaffianSigning G) (hadj : G.adj u₀ w₀)
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hHbr : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).IsBrace)
    (M : SphereBipMap (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂))
    (d_v1 : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂))
    (hd1 : d_v1.tail = Sum.inl ⟨u₁, hdeg.1⟩)
    (m : ℕ) (_hm : 4 ≤ m)
    (_hper : (M.σ^[m]) d_v1 = d_v1)
    (hmin : ∀ r, 0 < r → r < m → (M.σ^[r]) d_v1 ≠ d_v1)
    (a b c d : Fin m) (hab : a.val < b.val) (hbc : b.val < c.val) (hcd : c.val < d.val)
    (ha : G.adj u₁ ((M.σ^[a.val]) d_v1).1.1.2.1)
    (hb : G.adj u₂ ((M.σ^[b.val]) d_v1).1.1.2.1)
    (hc : G.adj u₁ ((M.σ^[c.val]) d_v1).1.1.2.1)
    (hd : G.adj u₂ ((M.σ^[d.val]) d_v1).1.1.2.1)
    (hH32b : ∀ c₁' c₂', H32bData G u₀ u₁ u₂ w₀ hdeg c₁' c₂' → False)
    (hH32h : ∀ c₁' c₂', H32hData G u₀ u₁ u₂ w₀ hdeg c₁' c₂' → False) : False := by
  classical
  let H := bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂
  let v₁ : {u : U // u ≠ u₂} := ⟨u₁, hdeg.1⟩
  let v₀ : {u : U // u ≠ u₂} := ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩
  have hv10 : v₁ ≠ v₀ := fun h ↦ (u0_ne_u1_u2_of_hasDegTwoW hdeg).1 (congrArg Subtype.val h).symm
  have h4 : 4 ≤ Fintype.card {u : U // u ≠ u₂} := by
    rw [Fintype.card_subtype_compl]; simp; omega
  have hσ_tail : ∀ k, ((M.σ^[k]) d_v1).tail = Sum.inl v₁ := fun k ↦ by
    induction k with
    | zero => exact hd1
    | succ k ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
  have hσ_adj : ∀ k, H.adj v₁ ((M.σ^[k]) d_v1).1.1.2 := fun k ↦ by
    have ht := hσ_tail k
    rcases hk : (M.σ^[k]) d_v1 with ⟨⟨⟨u, w⟩, bl⟩, had⟩
    rw [hk] at ht; cases bl <;> simp [Dart.tail] at ht
    subst ht; exact had
  have hσ_w_ne : ∀ (i j : Fin m), i.val < j.val →
      ((M.σ^[i.val]) d_v1).1.1.2 ≠ ((M.σ^[j.val]) d_v1).1.1.2 := fun i j hij heq ↦ by
    have h1 := hσ_tail i.val; have h2 := hσ_tail j.val
    have hdeq : (M.σ^[i.val]) d_v1 = (M.σ^[j.val]) d_v1 := by
      rcases hi : (M.σ^[i.val]) d_v1 with ⟨⟨⟨ui, wi⟩, bi⟩, _⟩
      rcases hj : (M.σ^[j.val]) d_v1 with ⟨⟨⟨uj, wj⟩, bj⟩, _⟩
      rw [hi] at h1 heq; rw [hj] at h2 heq
      cases bi <;> cases bj <;> simp [Dart.tail] at h1 h2
      subst h1; subst h2; dsimp at heq; subst heq; rfl
    have hshift : (M.σ^[j.val - i.val]) d_v1 = d_v1 := by
      have hcomp : (M.σ^[i.val]) ((M.σ^[j.val - i.val]) d_v1) = (M.σ^[i.val]) d_v1 := by
        rw [← Function.iterate_add_apply, show i.val + (j.val - i.val) = j.val by omega, ← hdeq]
      exact M.σ.injective.iterate i.val hcomp
    exact hmin (j.val - i.val) (by omega) (by omega) hshift
  let w_a := ((M.σ^[a.val]) d_v1).1.1.2
  let w_b := ((M.σ^[b.val]) d_v1).1.1.2
  let w_c := ((M.σ^[c.val]) d_v1).1.1.2
  let w_d := ((M.σ^[d.val]) d_v1).1.1.2
  have hac_ne : w_a ≠ w_c := hσ_w_ne a c (by omega)
  have hbd_ne : w_b ≠ w_d := hσ_w_ne b d (by omega)
  have hcolor : ∀ w : {w : W // w ≠ w₀}, H.adj v₁ w → G.adj u₁ w.1 ∨ G.adj u₂ w.1 := fun w hw ↦ by
    simp only [H, v₁, bicontractW, deleteEdge, ite_true] at hw
    rcases hw with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Or.inl h1
    · exact Or.inr h2
  obtain ⟨R0⟩ := exists_RawH32_DE hHbr h4 v₁ v₀ hv10
  let R := rawH32_to_dirA hv10 R0
  have he1_adj : H.adj v₁ (R.pm v₁) := R.hpm v₁
  have he2_adj : H.adj v₁ (feW R.pm R.z₂ R.P2) := by
    rcases h : R.P2 with _ | ⟨x, xs⟩
    · simp [feW]; exact R.hP2.empty_adj (by simp [h])
    · simp [feW]; have := R.hP2.head_adj (by simp [h]); simpa [h] using this
  have heM_adj : H.adj v₁ (feW R.pm (R.pm R.u_b) R.Pmid) := by
    rcases h : R.Pmid with _ | ⟨x, xs⟩
    · simp [feW]; exact R.hPmid.empty_adj (by simp [h])
    · simp [feW]; have := R.hPmid.head_adj (by simp [h]); simpa [h] using this
  have h121_u1 : ∀ R' : RawH32A H v₁ v₀,
      G.adj u₁ (R'.pm v₁).1 → G.adj u₂ (feW R'.pm R'.z₂ R'.P2).1 →
      G.adj u₁ (feW R'.pm (R'.pm R'.u_b) R'.Pmid).1 → False := fun R' h1 h2 hM ↦ by
    by_cases h : w_b = feW R'.pm R'.z₂ R'.P2
    · exact not_pfaffian_of_H32_1112 h5 hpf hadj hdeg hHbr (Or.inl ⟨rfl, rfl⟩) R' h1 h2 hM w_d (hσ_adj d.val) hd
        (fun heq ↦ hbd_ne (h.trans heq.symm)) hH32b hH32h
    · exact not_pfaffian_of_H32_1112 h5 hpf hadj hdeg hHbr (Or.inl ⟨rfl, rfl⟩) R' h1 h2 hM w_b (hσ_adj b.val) hb h hH32b hH32h
  have h121_u2 : ∀ R' : RawH32A H v₁ v₀,
      G.adj u₂ (R'.pm v₁).1 → G.adj u₁ (feW R'.pm R'.z₂ R'.P2).1 →
      G.adj u₂ (feW R'.pm (R'.pm R'.u_b) R'.Pmid).1 → False := fun R' h1 h2 hM ↦ by
    by_cases h : w_a = feW R'.pm R'.z₂ R'.P2
    · exact not_pfaffian_of_H32_1112 h5 hpf hadj hdeg hHbr (Or.inr ⟨rfl, rfl⟩) R' h1 h2 hM w_c (hσ_adj c.val) hc
        (fun heq ↦ hac_ne (h.trans heq.symm)) hH32b hH32h
    · exact not_pfaffian_of_H32_1112 h5 hpf hadj hdeg hHbr (Or.inr ⟨rfl, rfl⟩) R' h1 h2 hM w_a (hσ_adj a.val) ha h hH32b hH32h
  rcases hcolor _ he1_adj with h1u1 | h1u2 <;>
  rcases hcolor _ he2_adj with h2u1 | h2u2 <;>
  rcases hcolor _ heM_adj with hMu1 | hMu2
  · exact not_pfaffian_of_RawH32A_mono h5 hpf hadj hdeg hHbr (Or.inl ⟨rfl, rfl⟩) R h1u1 h2u1 hMu1
      w_b w_d hbd_ne (hσ_adj b.val) (hσ_adj d.val) hb hd hH32b hH32h
  · exact not_pfaffian_of_RawH32A_c112 hpf hadj hdeg (Or.inl ⟨rfl, rfl⟩) R h1u1 h2u1 hMu2
  · exact h121_u1 R h1u1 h2u2 hMu1
  · obtain ⟨R', h1', h2', hM'⟩ := rawH32A_flip_top hv10 R
    exact h121_u2 R' (h1' ▸ h2u2) (h2' ▸ h1u1) (hM' ▸ hMu2)
  · obtain ⟨R', h1', h2', hM'⟩ := rawH32A_flip_top hv10 R
    exact h121_u1 R' (h1' ▸ h2u1) (h2' ▸ h1u2) (hM' ▸ hMu1)
  · exact h121_u2 R h1u2 h2u1 hMu2
  · exact not_pfaffian_of_RawH32A_c112 hpf hadj hdeg (Or.inr ⟨rfl, rfl⟩) R h1u2 h2u2 hMu1
  · exact not_pfaffian_of_RawH32A_mono h5 hpf hadj hdeg hHbr (Or.inr ⟨rfl, rfl⟩) R h1u2 h2u2 hMu2
      w_a w_c hac_ne (hσ_adj a.val) (hσ_adj c.val) ha hc hH32b hH32h

end Case3O2Close2
end MathLean.Erdos151.D5.BicWCaseB

-- === Merged from hbicw_case3_o2_close3.lean ===
namespace MathLean.Erdos151.D5.BicWCaseB

open MathLean.Erdos151.D1 MathLean.Erdos151.D2 MathLean.Erdos151.D3 MathLean.Erdos151.D5
open MathLean.Erdos151.D5.SphereMap
open MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.CaseB2
open MathLean.Erdos151.D5.BicW

section Case3O2Close3

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-! ### Part 1: Alternating cycle vectors and the 25-line ZMod 2 shortcut lemma -/

/-- ZMod 2 edge indicator of an alternating cycle (uC, wC) of length 2n. -/
noncomputable def altCycleVec {H : BipGraph U W} (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    (n : ℕ) (hn : 2 ≤ n) (uC : Fin n → U) (wC : Fin n → W)
    (hpmC : ∀ r : Fin n, pm (uC r) = wC r)
    (hadj_next : ∀ r : Fin n, H.adj (uC r) (wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) :
    SphereMap.Edge H → ZMod 2 :=
  ∑ r : Fin n,
    (Pi.single (⟨(uC r, wC r), hpmC r ▸ hpm (uC r)⟩ : SphereMap.Edge H) (1 : ZMod 2) +
     Pi.single (⟨(uC r, wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩), hadj_next r⟩ : SphereMap.Edge H) (1 : ZMod 2))

/-- altCycleVec lies in CycleSpace H. -/
lemma altCycleVec_mem_cycleSpace {H : BipGraph U W} (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    (n : ℕ) (hn : 2 ≤ n) (uC : Fin n → U) (wC : Fin n → W)
    (hpmC : ∀ r : Fin n, pm (uC r) = wC r)
    (hadj_next : ∀ r : Fin n, H.adj (uC r) (wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) :
    altCycleVec pm hpm n hn uC wC hpmC hadj_next ∈ CycleSpace H := by
  rw [CycleSpace, LinearMap.mem_ker]
  unfold altCycleVec
  rw [map_sum]
  have hterm : ∀ r : Fin n,
      bdryMap H (Pi.single (⟨(uC r, wC r), hpmC r ▸ hpm (uC r)⟩ : SphereMap.Edge H) (1 : ZMod 2) +
        Pi.single (⟨(uC r, wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩), hadj_next r⟩ : SphereMap.Edge H) (1 : ZMod 2)) =
      Pi.single (Sum.inr (wC r) : U ⊕ W) (1 : ZMod 2) +
      Pi.single (Sum.inr (wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) : U ⊕ W) (1 : ZMod 2) := fun r ↦ by
    rw [map_add, bdryMap_single, bdryMap_single]
    ext v; simp only [Pi.add_apply]
    have h2 : ∀ a b c : ZMod 2, a + b + (a + c) = b + c := by decide
    exact h2 _ _ _
  simp_rw [hterm, Finset.sum_add_distrib]
  let rot : Fin n ≃ Fin n :=
    { toFun := fun r ↦ ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩
      invFun := fun r ↦ ⟨(r.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
      left_inv := fun ⟨k, hk⟩ ↦ Fin.ext (by
        dsimp only
        by_cases h : k + 1 < n
        · rw [Nat.mod_eq_of_lt h, show k + 1 + n - 1 = k + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
        · have hk1 : k + 1 = n := by omega
          rw [hk1, Nat.mod_self, show 0 + n - 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega)
      right_inv := fun ⟨k, hk⟩ ↦ Fin.ext (by
        dsimp only
        by_cases h : k = 0
        · subst h
          have h1 : (0 + n - 1) % n = n - 1 := by rw [show 0 + n - 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]
          rw [h1, show n - 1 + 1 = n by omega, Nat.mod_self]
        · have h1 : (k + n - 1) % n = k - 1 := by
            rw [show k + n - 1 = (k - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt hk]) }
  let g : Fin n → (U ⊕ W → ZMod 2) := fun r ↦ Pi.single (Sum.inr (wC r) : U ⊕ W) (1 : ZMod 2)
  have hshift : (∑ r : Fin n, g (rot r)) = ∑ r : Fin n, g r := Equiv.sum_comp rot g
  change (∑ r : Fin n, g r) + (∑ r : Fin n, g (rot r)) = 0
  rw [hshift]
  ext v; simp only [Pi.add_apply, Pi.zero_apply]
  exact zmod2_add_self _

/-- Exact support characterization of altCycleVec. -/
lemma altCycleVec_ne_zero_iff {H : BipGraph U W} (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    (n : ℕ) (hn : 2 ≤ n) (uC : Fin n → U) (wC : Fin n → W)
    (huC_inj : Function.Injective uC) (hwC_inj : Function.Injective wC)
    (hpmC : ∀ r : Fin n, pm (uC r) = wC r)
    (hadj_next : ∀ r : Fin n, H.adj (uC r) (wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (d : Dart H) :
    altCycleVec pm hpm n hn uC wC hpmC hadj_next d.edge ≠ 0 ↔
      ∃ r : Fin n, d.1.1 = (uC r, wC r) ∨
        d.1.1 = (uC r, wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
  have hval : ∀ e : SphereMap.Edge H,
      altCycleVec pm hpm n hn uC wC hpmC hadj_next e =
        ∑ r : Fin n,
          ((if e.1 = (uC r, wC r) then (1 : ZMod 2) else 0) +
           (if e.1 = (uC r, wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) then (1 : ZMod 2) else 0)) := by
    intro e; unfold altCycleVec
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Pi.add_apply, Pi.single_apply, Subtype.ext_iff]
  rw [hval d.edge]
  have hne_pair : ∀ r : Fin n, (uC r, wC r) ≠ (uC r, wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro r h
    have h1 := congrArg Fin.val (hwC_inj (Prod.mk.inj h).2)
    dsimp at h1
    by_cases hr : r.val + 1 < n
    · rw [Nat.mod_eq_of_lt hr] at h1; omega
    · have hr1 : r.val + 1 = n := by omega
      rw [hr1, Nat.mod_self] at h1; omega
  constructor
  · intro hne
    by_contra hall; push Not at hall
    apply hne
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have h1 := (hall r).1; have h2 := (hall r).2
    change d.1.1 ≠ _ at h1 h2
    simp [Dart.edge, h1, h2]
  · rintro ⟨r₀, h | h⟩
    · rw [Finset.sum_eq_single r₀]
      · have hwne : wC r₀ ≠ wC ⟨(r₀.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := fun hw ↦ hne_pair r₀ (Prod.ext rfl hw)
        simp [Dart.edge, h, hwne]; decide
      · intro r _ hrr
        have h1 : d.1.1 ≠ (uC r, wC r) := fun heq ↦ hrr (huC_inj (Prod.mk.inj (h.symm.trans heq)).1).symm
        have h2 : d.1.1 ≠ (uC r, wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) :=
          fun heq ↦ hrr (huC_inj (Prod.mk.inj (h.symm.trans heq)).1).symm
        simp [Dart.edge, h1, h2]
      · intro h0; exact absurd (Finset.mem_univ r₀) h0
    · rw [Finset.sum_eq_single r₀]
      · have hwne : wC ⟨(r₀.val + 1) % n, Nat.mod_lt _ (by omega)⟩ ≠ wC r₀ := fun hw ↦ hne_pair r₀ (Prod.ext rfl hw.symm)
        simp [Dart.edge, h, hwne]; decide
      · intro r _ hrr
        have h1 : d.1.1 ≠ (uC r, wC r) := fun heq ↦ hrr (huC_inj (Prod.mk.inj (h.symm.trans heq)).1).symm
        have h2 : d.1.1 ≠ (uC r, wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) :=
          fun heq ↦ hrr (huC_inj (Prod.mk.inj (h.symm.trans heq)).1).symm
        simp [Dart.edge, h1, h2]
      · intro h0; exact absurd (Finset.mem_univ r₀) h0

/-- Any y ∈ CycleSpace H supported on a simple alternating cycle (uC, wC) is either 0 or altCycleVec! -/
lemma cycleSpace_supported_on_altCycle {H : BipGraph U W} (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    (n : ℕ) (hn : 2 ≤ n) (uC : Fin n → U) (wC : Fin n → W)
    (huC_inj : Function.Injective uC) (hwC_inj : Function.Injective wC)
    (hpmC : ∀ r : Fin n, pm (uC r) = wC r)
    (hadj_next : ∀ r : Fin n, H.adj (uC r) (wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (y : SphereMap.Edge H → ZMod 2) (hy : y ∈ CycleSpace H)
    (hsupp : ∀ e : SphereMap.Edge H, y e ≠ 0 →
      altCycleVec pm hpm n hn uC wC hpmC hadj_next e ≠ 0) :
    y = 0 ∨ y = altCycleVec pm hpm n hn uC wC hpmC hadj_next := by
  let xC := altCycleVec pm hpm n hn uC wC hpmC hadj_next
  let eM : Fin n → SphereMap.Edge H := fun r ↦ ⟨(uC r, wC r), hpmC r ▸ hpm (uC r)⟩
  let eN : Fin n → SphereMap.Edge H := fun r ↦ ⟨(uC r, wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩), hadj_next r⟩
  have hMN_ne : ∀ r : Fin n, eM r ≠ eN r := fun r h ↦ by
    have h1 := congrArg Fin.val (hwC_inj (Prod.mk.inj (congrArg Subtype.val h)).2)
    dsimp at h1
    by_cases hr : r.val + 1 < n
    · rw [Nat.mod_eq_of_lt hr] at h1; omega
    · have hr1 : r.val + 1 = n := by omega
      rw [hr1, Nat.mod_self] at h1; omega
  have hU_eq : ∀ r : Fin n, y (eM r) = y (eN r) := by
    intro r
    have hker : bdryMap H y (Sum.inl (uC r)) = 0 := congrFun (LinearMap.mem_ker.mp hy) (Sum.inl (uC r))
    change (∑ e : SphereMap.Edge H, if e.1.1 = uC r then y e else 0) = 0 at hker
    have hsplit : (∑ e : SphereMap.Edge H, if e.1.1 = uC r then y e else 0) = y (eM r) + y (eN r) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({eM r, eN r} : Finset (SphereMap.Edge H)))]
      · rw [Finset.sum_pair (hMN_ne r)]; simp [eM, eN]
      · intro e _ he
        by_cases hu : e.1.1 = uC r
        · by_cases hye : y e = 0
          · simp [hu, hye]
          · exfalso
            have hxe := hsupp e hye
            let d : Dart H := ⟨(e.1, false), e.2⟩
            have hd_eq : d.edge = e := by ext <;> rfl
            rcases (altCycleVec_ne_zero_iff pm hpm n hn uC wC huC_inj hwC_inj hpmC hadj_next d).mp (hd_eq ▸ hxe) with ⟨r', h1 | h2⟩
            · have hr' : r' = r := huC_inj ((Prod.mk.inj h1).1.symm.trans hu)
              subst hr'
              exact he (Finset.mem_insert_self _ _ |> fun hm ↦ by convert hm using 1; exact Subtype.ext h1)
            · have hr' : r' = r := huC_inj ((Prod.mk.inj h2).1.symm.trans hu)
              subst hr'
              exact he (Finset.mem_insert_of_mem (Finset.mem_singleton_self _) |> fun hm ↦ by convert hm using 1; exact Subtype.ext h2)
        · simp [hu]
    rw [hsplit] at hker
    have hz2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    exact hz2 _ _ hker
  have hW_eq : ∀ r : Fin n, y (eN r) = y (eM ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro r
    let r1 : Fin n := ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hr_ne : r ≠ r1 := fun h ↦ by
      have h1 := congrArg Fin.val h; dsimp [r1] at h1
      by_cases hr : r.val + 1 < n
      · rw [Nat.mod_eq_of_lt hr] at h1; omega
      · have hr1 : r.val + 1 = n := by omega
        rw [hr1, Nat.mod_self] at h1; omega
    have hne : eN r ≠ eM r1 := fun h ↦ hr_ne (huC_inj (Prod.mk.inj (congrArg Subtype.val h)).1)
    have hker : bdryMap H y (Sum.inr (wC r1)) = 0 := congrFun (LinearMap.mem_ker.mp hy) (Sum.inr (wC r1))
    change (∑ e : SphereMap.Edge H, if e.1.2 = wC r1 then y e else 0) = 0 at hker
    have hsplit : (∑ e : SphereMap.Edge H, if e.1.2 = wC r1 then y e else 0) = y (eN r) + y (eM r1) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({eN r, eM r1} : Finset (SphereMap.Edge H)))]
      · rw [Finset.sum_pair hne]; simp [eN, eM, r1]
      · intro e _ he
        by_cases hw : e.1.2 = wC r1
        · by_cases hye : y e = 0
          · simp [hw, hye]
          · exfalso
            have hxe := hsupp e hye
            let d : Dart H := ⟨(e.1, false), e.2⟩
            have hd_eq : d.edge = e := by ext <;> rfl
            rcases (altCycleVec_ne_zero_iff pm hpm n hn uC wC huC_inj hwC_inj hpmC hadj_next d).mp (hd_eq ▸ hxe) with ⟨r', h1 | h2⟩
            · have hr' : r' = r1 := hwC_inj ((Prod.mk.inj h1).2.symm.trans hw)
              subst hr'
              exact he (Finset.mem_insert_of_mem (Finset.mem_singleton_self _) |> fun hm ↦ by convert hm using 1; exact Subtype.ext h1)
            · have hr' : (r'.val + 1) % n = (r.val + 1) % n := congrArg Fin.val (hwC_inj ((Prod.mk.inj h2).2.symm.trans hw))
              have hreq : r' = r := Fin.ext (by
                by_cases h1' : r'.val + 1 < n <;> by_cases h2' : r.val + 1 < n
                · rw [Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2'] at hr'; omega
                · have h2e : r.val + 1 = n := by omega
                  rw [Nat.mod_eq_of_lt h1', h2e, Nat.mod_self] at hr'; omega
                · have h1e : r'.val + 1 = n := by omega
                  rw [h1e, Nat.mod_self, Nat.mod_eq_of_lt h2'] at hr'; omega
                · omega)
              subst hreq
              exact he (Finset.mem_insert_self _ _ |> fun hm ↦ by convert hm using 1; exact Subtype.ext h2)
        · simp [hw]
    rw [hsplit] at hker
    have hz2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    exact hz2 _ _ hker
  have hall_M : ∀ k (hk : k < n), y (eM ⟨k, hk⟩) = y (eM ⟨0, by omega⟩) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have h1 := hU_eq ⟨k, by omega⟩
      have h2 := hW_eq ⟨k, by omega⟩
      have hmod : (⟨(k + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨k + 1, hk⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hk)
      rw [hmod] at h2
      rw [← h2, ← h1, ih (by omega)]
  have hz2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hz2_cases (y (eM ⟨0, by omega⟩)) with h0 | h1
  · left; ext e
    by_cases hye : y e = 0
    · exact hye
    · exfalso
      let d : Dart H := ⟨(e.1, false), e.2⟩
      have hd_eq : d.edge = e := by ext <;> rfl
      rcases (altCycleVec_ne_zero_iff pm hpm n hn uC wC huC_inj hwC_inj hpmC hadj_next d).mp (hd_eq ▸ hsupp e hye) with ⟨r, hr1 | hr2⟩
      · have : e = eM r := Subtype.ext hr1
        rw [this, hall_M r.val r.isLt, h0] at hye; exact hye rfl
      · have : e = eN r := Subtype.ext hr2
        rw [this, ← hU_eq r, hall_M r.val r.isLt, h0] at hye; exact hye rfl
  · right; ext e
    change y e = xC e
    by_cases hxe : xC e = 0
    · have hye : y e = 0 := by by_contra hne; exact hsupp e hne hxe
      rw [hye, hxe]
    · have hxe1 : xC e = 1 := (hz2_cases (xC e)).resolve_left hxe
      let d : Dart H := ⟨(e.1, false), e.2⟩
      have hd_eq : d.edge = e := by ext <;> rfl
      rcases (altCycleVec_ne_zero_iff pm hpm n hn uC wC huC_inj hwC_inj hpmC hadj_next d).mp (hd_eq ▸ hxe) with ⟨r, hr1 | hr2⟩
      · have : e = eM r := Subtype.ext hr1
        rw [hxe1, this, hall_M r.val r.isLt, h1]
      · have : e = eN r := Subtype.ext hr2
        rw [hxe1, this, ← hU_eq r, hall_M r.val r.isLt, h1]

/-- **25-line ZMod 2 Shortcut Lemma:**
If C is a simple alternating cycle with side function S, and C_sm is another cycle (with side function S_sm)
that has NO edge with both incident faces in {S = s_in}, and S_sm f_ub = 0 at some face f_ub with S f_ub = s_in,
then S_sm f = 0 for ALL f with S f = s_in! -/
lemma side_zero_on_other_side {H : BipGraph U W} (M : SphereBipMap H) (hconn : IsBipConnected H)
    [Nonempty (U ⊕ W)] [Nonempty M.F]
    (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    (n : ℕ) (hn : 2 ≤ n) (uC : Fin n → U) (wC : Fin n → W)
    (huC_inj : Function.Injective uC) (hwC_inj : Function.Injective wC)
    (hpmC : ∀ r : Fin n, pm (uC r) = wC r)
    (hadj_next : ∀ r : Fin n, H.adj (uC r) (wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (S S_sm : M.F → ZMod 2)
    (hS : faceBdryMap M S = altCycleVec pm hpm n hn uC wC hpmC hadj_next)
    (s_in : ZMod 2) (f_ub f_s : M.F) (hfub : S f_ub = s_in) (hfub_sm : S_sm f_ub = 0)
    (hfs : S f_s ≠ s_in)
    (hno_in : ∀ d : Dart H, S (M.faceOf d) = s_in → S (M.faceOf (Dart.rev d)) = s_in →
      faceBdryMap M S_sm d.edge = 0) :
    ∀ f : M.F, S f = s_in → S_sm f = 0 := by
  let xC := altCycleVec pm hpm n hn uC wC hpmC hadj_next
  let T : M.F → ZMod 2 := fun f ↦ if S f = s_in ∧ S_sm f = 1 then 1 else 0
  have hT_ub : T f_ub = 0 := by dsimp [T]; rw [hfub_sm]; simp [show (0 : ZMod 2) ≠ 1 by decide]
  have hT_s : T f_s = 0 := by simp [T, hfs]
  have hT_mem : faceBdryMap M T ∈ CycleSpace H := by
    rw [← range_faceBdryMap_eq_cycleSpace M hconn]; exact ⟨T, rfl⟩
  have hT_supp : ∀ e : SphereMap.Edge H, faceBdryMap M T e ≠ 0 → xC e ≠ 0 := by
    intro e hne hx0
    let d : Dart H := ⟨(e.1, false), e.2⟩
    have hd_e : d.edge = e := by ext <;> rfl
    have hS_eq : S (M.faceOf d) = S (M.faceOf (Dart.rev d)) := by
      have he : faceBdryMap M S e = xC e := congrFun hS e
      rw [hx0] at he
      change S (M.faceOf d) + S (M.faceOf (Dart.rev d)) = 0 at he
      have hz2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
      exact hz2 _ _ he
    apply hne
    change T (M.faceOf d) + T (M.faceOf (Dart.rev d)) = 0
    by_cases h1 : S (M.faceOf d) = s_in
    · have h2 : S (M.faceOf (Dart.rev d)) = s_in := hS_eq ▸ h1
      have hsm := hno_in d h1 h2
      rw [hd_e] at hsm
      change S_sm (M.faceOf d) + S_sm (M.faceOf (Dart.rev d)) = 0 at hsm
      have hsm_eq : S_sm (M.faceOf d) = S_sm (M.faceOf (Dart.rev d)) := by
        have hz2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
        exact hz2 _ _ hsm
      simp [T, h1, h2, hsm_eq, zmod2_add_self]
    · have h2 : S (M.faceOf (Dart.rev d)) ≠ s_in := fun h ↦ h1 (hS_eq.trans h)
      simp [T, h1, h2]
  rcases cycleSpace_supported_on_altCycle pm hpm n hn uC wC huC_inj hwC_inj hpmC hadj_next
      (faceBdryMap M T) hT_mem hT_supp with h0 | hC
  · intro f hf
    have hTf : T f = T f_ub := ker_faceBdryMap_const M hconn T h0 f f_ub
    rw [hT_ub] at hTf
    by_contra hne
    have hz2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    have h1 : S_sm f = 1 := (hz2_cases (S_sm f)).resolve_left hne
    simp [T, hf, h1] at hTf; exact absurd hTf (by decide)
  · exfalso
    have hTS0 : faceBdryMap M (T + S) = 0 := by
      rw [map_add, hC, hS]; ext e; simp [zmod2_add_self]
    have hconst := ker_faceBdryMap_const M hconn (T + S) hTS0 f_s f_ub
    simp only [Pi.add_apply, hT_s, hT_ub, zero_add, hfub] at hconst
    exact hfs hconst

/-! ### Part 2: Lifting chains from H to G + not_pfaffian_of_H32g -/

/-- Lift a PM pm of H to G when G.adj u₁ (pm v₁).1. -/
def liftPM1_c3 {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (_hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (pm : {u : U // u ≠ u₂} ≃ {w : W // w ≠ w₀}) : U ≃ W where
  toFun u := if h : u = u₂ then w₀ else (pm ⟨u, h⟩).1
  invFun w := if h : w = w₀ then u₂ else (pm.symm ⟨w, h⟩).1
  left_inv u := by
    by_cases h : u = u₂
    · simp [h]
    · have hw : (pm ⟨u, h⟩).1 ≠ w₀ := (pm ⟨u, h⟩).2
      simp [h, hw]
  right_inv w := by
    by_cases h : w = w₀
    · simp [h]
    · have hu : (pm.symm ⟨w, h⟩).1 ≠ u₂ := (pm.symm ⟨w, h⟩).2
      simp [h, hu]

lemma liftPM1_c3_adj {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (pm : {u : U // u ≠ u₂} ≃ {w : W // w ≠ w₀})
    (hpm : ∀ u, (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj u (pm u))
    (hcol1 : G.adj u₁ (pm ⟨u₁, hdeg.1⟩).1) :
    ∀ u, G.adj u (liftPM1_c3 hdeg pm u) := by
  intro u
  by_cases h2 : u = u₂
  · rw [h2]; simp only [liftPM1_c3, Equiv.coe_fn_mk, ↓reduceDIte]
    exact ((hdeg.2 u₂).mpr (Or.inr rfl)).1
  · simp only [liftPM1_c3, Equiv.coe_fn_mk, h2, ↓reduceDIte]
    by_cases h1 : u = u₁
    · subst h1; exact hcol1
    · have hadj := hpm ⟨u, h2⟩
      simp only [bicontractW, h1, ↓reduceIte, deleteEdge] at hadj
      exact hadj.1

lemma hadj_of_bicontractW_ne {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    {u : {u : U // u ≠ u₂}} {w : {w : W // w ≠ w₀}}
    (hu1 : u.1 ≠ u₁) (h : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj u w) :
    G.adj u.1 w.1 := by
  simp only [bicontractW, hu1, ↓reduceIte, deleteEdge] at h; exact h.1

/-- Lift an AltChain in H avoiding v₁ (with start a ≠ v₁) to G under liftPM1_c3. -/
lemma altChain_lift1_ne {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (pm : {u : U // u ≠ u₂} ≃ {w : W // w ≠ w₀})
    {a : {u : U // u ≠ u₂}} {b : {w : W // w ≠ w₀}} {L : List {u : U // u ≠ u₂}}
    (ha1 : a.1 ≠ u₁) (hL_av : ∀ u ∈ L, u.1 ≠ u₁)
    (hL : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm a b L) :
    AltChain G (liftPM1_c3 hdeg pm) a.1 b.1 (L.map Subtype.val) := by
  have hpm_val : ∀ u : {u : U // u ≠ u₂}, liftPM1_c3 hdeg pm u.1 = (pm u).1 := fun u ↦ by
    simp [liftPM1_c3, u.2]
  refine ⟨hL.nodup.map Subtype.val_injective, fun h0 ↦ ?_, fun hp ↦ ?_, fun r hr ↦ ?_, fun hp ↦ ?_⟩
  · have h0' : L.length = 0 := by simpa using h0
    exact hadj_of_bicontractW_ne ha1 (hL.empty_adj h0')
  · simp only [List.length_map] at hp
    rw [List.getElem_map, hpm_val]
    exact hadj_of_bicontractW_ne ha1 (hL.head_adj hp)
  · simp only [List.length_map] at hr
    rw [List.getElem_map, List.getElem_map, hpm_val]
    exact hadj_of_bicontractW_ne (hL_av _ (List.getElem_mem (by omega))) (hL.mid_adj r hr)
  · simp only [List.length_map] at hp
    simp only [List.length_map, List.getElem_map]
    exact hadj_of_bicontractW_ne (hL_av _ (List.getElem_mem (by omega))) (hL.last_adj hp)

/-- Lift a MatchedChain in H avoiding v₁ (with start a ≠ v₁) to G under liftPM1_c3. -/
lemma matchedChain_lift1_ne {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (pm : {u : U // u ≠ u₂} ≃ {w : W // w ≠ w₀})
    {a : {u : U // u ≠ u₂}} {b : {w : W // w ≠ w₀}} {L : List {u : U // u ≠ u₂}}
    (hL_av : ∀ u ∈ L, u.1 ≠ u₁)
    (hL : MatchedChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm a b L) :
    MatchedChain G (liftPM1_c3 hdeg pm) a.1 b.1 (L.map Subtype.val) := by
  have hpm_val : ∀ u : {u : U // u ≠ u₂}, liftPM1_c3 hdeg pm u.1 = (pm u).1 := fun u ↦ by
    simp [liftPM1_c3, u.2]
  refine ⟨hL.nodup.map Subtype.val_injective, fun h0 ↦ ?_, fun hp ↦ ?_, fun r hr ↦ ?_, fun hp ↦ ?_⟩
  · have h0' : L.length = 0 := by simpa using h0
    rw [hpm_val, hL.empty_eq h0']
  · simp only [List.length_map] at hp
    rw [List.getElem_map, hpm_val]
    exact hadj_of_bicontractW_ne (hL_av _ (List.getElem_mem hp)) (hL.head_adj hp)
  · simp only [List.length_map] at hr
    rw [List.getElem_map, List.getElem_map, hpm_val]
    exact hadj_of_bicontractW_ne (hL_av _ (List.getElem_mem hr)) (hL.mid_adj r hr)
  · simp only [List.length_map] at hp
    simp only [List.length_map, List.getElem_map, hpm_val]
    exact congrArg Subtype.val (hL.last_eq hp)

/-- Reverse an AltChain in H from v₁ to pm u_b (whose first edge has color u₂) into a
MatchedChain in G from u_b to w₀ (with internal list L.reverse.map val ++ [u₂])! -/
lemma altChain_rev_to_matchedChain_u2 {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (pm : {u : U // u ≠ u₂} ≃ {w : W // w ≠ w₀})
    {u_b : {u : U // u ≠ u₂}} {L : List {u : U // u ≠ u₂}}
    (hL : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ (pm u_b) L)
    (hc2 : G.adj u₂ (feW pm (pm u_b) L).1)
    (hL_av : ∀ u ∈ L, u.1 ≠ u₁) :
    MatchedChain G (liftPM1_c3 hdeg pm) u_b.1 w₀ (L.reverse.map Subtype.val ++ [u₂]) := by
  have hpm_val : ∀ u : {u : U // u ≠ u₂}, liftPM1_c3 hdeg pm u.1 = (pm u).1 := fun u ↦ by
    simp [liftPM1_c3, u.2]
  have hpm_u2 : liftPM1_c3 hdeg pm u₂ = w₀ := by simp [liftPM1_c3]
  let M : List U := L.reverse.map Subtype.val ++ [u₂]
  have hM_len : M.length = L.length + 1 := by simp [M]
  have hM_nd : M.Nodup := by
    rw [List.nodup_append]
    refine ⟨List.Nodup.map Subtype.val_injective (List.nodup_reverse.mpr hL.nodup), List.nodup_singleton _, fun x hx y hy hxy ↦ ?_⟩
    rw [List.mem_singleton] at hy; subst hy; subst hxy
    rcases List.mem_map.mp hx with ⟨z, _, hz⟩
    exact z.2 hz
  refine ⟨hM_nd, fun h0 ↦ by simp at h0, fun hp ↦ ?_, fun r hr ↦ ?_, fun hp ↦ ?_⟩
  · by_cases hL0 : L.length = 0
    · have hLnil : L = [] := List.eq_nil_of_length_eq_zero hL0
      subst hLnil
      simp only [List.reverse_nil, List.map_nil, List.nil_append, List.getElem_cons_zero, hpm_val]
      simpa [feW] using hc2
    · have hget0 : M[0]'hp = (L[L.length - 1]'(by omega)).1 := by
        dsimp only [M]
        rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_reverse]
        simp
      rw [hget0, hpm_val]
      exact hadj_of_bicontractW_ne (hL_av _ (List.getElem_mem (by omega))) (hL.last_adj (by omega))
  · have hr' : r + 1 < L.length + 1 := by simp only [List.length_append, List.length_map, List.length_reverse, List.length_singleton] at hr; omega
    by_cases hrL : r + 1 < L.length
    · have h1 : M[r]'(by omega) = (L[L.length - 1 - r]'(by omega)).1 := by
        dsimp only [M]
        rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_reverse]
      have h2 : M[r + 1]'hr = (L[L.length - 1 - (r + 1)]'(by omega)).1 := by
        dsimp only [M]
        rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_reverse]
      rw [h1, h2, hpm_val]
      have hmid := hL.mid_adj (L.length - 1 - (r + 1)) (by omega)
      have hidx : L[L.length - 1 - (r + 1) + 1]'(by omega) = L[L.length - 1 - r]'(by omega) := by congr 1; omega
      rw [hidx] at hmid
      exact hadj_of_bicontractW_ne (hL_av _ (List.getElem_mem (by omega))) hmid
    · have hreq : r = L.length - 1 := by omega
      have hLpos : 0 < L.length := by omega
      have h1 : M[r]'(by omega) = (L[0]'hLpos).1 := by
        dsimp only [M]
        rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_reverse]
        congr 2; omega
      have h2 : M[r + 1]'hr = u₂ := by
        dsimp only [M]
        rw [List.getElem_append_right (by simp; omega)]
        simp [show r + 1 - L.length = 0 by omega]
      rw [h1, h2, hpm_val]
      rw [feW_eq_of_pos pm (pm u_b) L hLpos] at hc2
      exact hc2
  · have hlast : M[M.length - 1]'(by omega) = u₂ := by
      dsimp only [M]
      rw [List.getElem_append_right (by simp)]
      simp
    rw [hlast, hpm_u2]

/-- Reverse the prefix of a MatchedChain in H from v₁ to u_s (with u_s ∈ P1) into an
AltChain in G from u_s to w₀ (with internal list P1_pre.reverse.map val ++ [u₁])! -/
lemma matchedChain_pre_to_altChain_w0 {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (pm : {u : U // u ≠ u₂} ≃ {w : W // w ≠ w₀})
    {z₁ : {w : W // w ≠ w₀}} {P1 : List {u : U // u ≠ u₂}}
    (hP1 : MatchedChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ z₁ P1)
    (hP1_av : ∀ u ∈ P1, u.1 ≠ u₁)
    {k : ℕ} (hk : k < P1.length) :
    AltChain G (liftPM1_c3 hdeg pm) (P1[k]'hk).1 w₀ (((P1.take k).reverse).map Subtype.val ++ [u₁]) := by
  have hpm_val : ∀ u : {u : U // u ≠ u₂}, liftPM1_c3 hdeg pm u.1 = (pm u).1 := fun u ↦ by
    simp [liftPM1_c3, u.2]
  have hu1_w0 : G.adj u₁ w₀ := ((hdeg.2 u₁).mpr (Or.inl rfl)).1
  let L : List U := ((P1.take k).reverse).map Subtype.val ++ [u₁]
  have hL_len : L.length = k + 1 := by simp [L, Nat.min_eq_left (by omega : k ≤ P1.length)]
  have hL_nd : L.Nodup := by
    rw [List.nodup_append]
    refine ⟨List.Nodup.map Subtype.val_injective (List.nodup_reverse.mpr hP1.nodup.take), List.nodup_singleton _, fun x hx y hy hxy ↦ ?_⟩
    rw [List.mem_singleton] at hy; subst hy; subst hxy
    rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩
    exact hP1_av z (List.mem_of_mem_take (List.mem_reverse.mp hz)) rfl
  refine ⟨hL_nd, fun h0 ↦ by simp at h0, fun hp ↦ ?_, fun r hr ↦ ?_, fun hp ↦ ?_⟩
  · by_cases hk0 : k = 0
    · subst hk0
      simp only [List.take_zero, List.reverse_nil, List.map_nil, List.nil_append, List.getElem_cons_zero]
      have hpm1 : liftPM1_c3 hdeg pm u₁ = (pm ⟨u₁, hdeg.1⟩).1 := hpm_val ⟨u₁, hdeg.1⟩
      rw [hpm1]
      exact hadj_of_bicontractW_ne (hP1_av _ (List.getElem_mem hk)) (hP1.head_adj (by omega))
    · have hget0 : L[0]'hp = (P1[k - 1]'(by omega)).1 := by
        dsimp only [L]
        rw [List.getElem_append_left (by simp [Nat.min_eq_left (by omega : k ≤ P1.length)]; omega),
            List.getElem_map, List.getElem_reverse, List.getElem_take]
        simp [Nat.min_eq_left (by omega : k ≤ P1.length)]
      rw [hget0, hpm_val]
      have hmid := hP1.mid_adj (k - 1) (by omega)
      have hidx : P1[k - 1 + 1]'(by omega) = P1[k]'hk := by congr 1; omega
      rw [hidx] at hmid
      exact hadj_of_bicontractW_ne (hP1_av _ (List.getElem_mem hk)) hmid
  · have hr' : r + 1 < k + 1 := by simp only [List.length_append, List.length_map, List.length_reverse, List.length_take, List.length_singleton, Nat.min_eq_left (by omega : k ≤ P1.length)] at hr; omega
    by_cases hrk : r + 1 < k
    · have h1 : L[r]'(by omega) = (P1[k - 1 - r]'(by omega)).1 := by
        dsimp only [L]
        rw [List.getElem_append_left (by simp [Nat.min_eq_left (by omega : k ≤ P1.length)]; omega),
            List.getElem_map, List.getElem_reverse, List.getElem_take]
        simp [Nat.min_eq_left (by omega : k ≤ P1.length)]
      have h2 : L[r + 1]'hr = (P1[k - 1 - (r + 1)]'(by omega)).1 := by
        dsimp only [L]
        rw [List.getElem_append_left (by simp [Nat.min_eq_left (by omega : k ≤ P1.length)]; omega),
            List.getElem_map, List.getElem_reverse, List.getElem_take]
        simp [Nat.min_eq_left (by omega : k ≤ P1.length)]
      rw [h1, h2, hpm_val]
      have hmid := hP1.mid_adj (k - 1 - (r + 1)) (by omega)
      have hidx : P1[k - 1 - (r + 1) + 1]'(by omega) = P1[k - 1 - r]'(by omega) := by congr 1; omega
      rw [hidx] at hmid
      exact hadj_of_bicontractW_ne (hP1_av _ (List.getElem_mem (by omega))) hmid
    · have hreq : r = k - 1 := by omega
      have hkpos : 0 < k := by omega
      have h1 : L[r]'(by omega) = (P1[0]'(by omega)).1 := by
        dsimp only [L]
        rw [List.getElem_append_left (by simp [Nat.min_eq_left (by omega : k ≤ P1.length)]; omega),
            List.getElem_map, List.getElem_reverse, List.getElem_take]
        congr 2; simp [Nat.min_eq_left (by omega : k ≤ P1.length)]; omega
      have h2 : L[r + 1]'hr = u₁ := by
        dsimp only [L]
        rw [List.getElem_append_right (by simp [Nat.min_eq_left (by omega : k ≤ P1.length)]; omega)]
        simp [Nat.min_eq_left (by omega : k ≤ P1.length), show r + 1 - k = 0 by omega]
      rw [h1, h2]
      have hpm1 : liftPM1_c3 hdeg pm u₁ = (pm ⟨u₁, hdeg.1⟩).1 := hpm_val ⟨u₁, hdeg.1⟩
      rw [hpm1]
      exact hadj_of_bicontractW_ne (hP1_av _ (List.getElem_mem (by omega))) (hP1.head_adj (by omega))
  · have hlast : L[L.length - 1]'(by omega) = u₁ := by
      dsimp only [L]
      rw [List.getElem_append_right (by simp [Nat.min_eq_left (by omega : k ≤ P1.length)])]
      simp [Nat.min_eq_left (by omega : k ≤ P1.length)]
    rw [hlast]; exact hu1_w0

/-- Suffix of a MatchedChain starting at index k < P1.length. -/
lemma matchedChain_drop_suffix {H : BipGraph U W} {pm : U ≃ W} {a : U} {b : W} {P1 : List U}
    (hP1 : MatchedChain H pm a b P1) {k : ℕ} (hk : k < P1.length) :
    MatchedChain H pm (P1[k]'hk) b (P1.drop (k + 1)) := by
  refine ⟨hP1.nodup.sublist (List.drop_sublist _ _), fun h0 ↦ ?_, fun hp ↦ ?_, fun r hr ↦ ?_, fun hp ↦ ?_⟩
  · rw [List.length_drop] at h0
    have hkeq : k = P1.length - 1 := by omega
    convert hP1.last_eq (by omega) using 2; congr 1
  · rw [List.length_drop] at hp
    rw [List.getElem_drop]
    simpa [Nat.zero_add] using hP1.mid_adj k (by omega)
  · rw [List.length_drop] at hr
    rw [List.getElem_drop, List.getElem_drop]
    simpa [Nat.add_assoc] using hP1.mid_adj (k + 1 + r) (by omega)
  · rw [List.length_drop] at hp
    rw [List.getElem_drop]
    have hidx : k + 1 + (P1.length - (k + 1) - 1) = P1.length - 1 := by omega
    convert hP1.last_eq (by omega) using 2; simp [List.length_drop, hidx]

/-- **Core K_{3,3} closure for H32g (Direction 2):**
Given RawH32A with P1 having color u₁, Pmid' (v₁ → pm u_b) having color u₂,
and an AltChain E from u_s = R.P1[k] to z₂ (avoiding {v₀, v₁, u_b}, P1, Lu1, Lu2, Pmid'),
G is NOT Pfaffian (via not_pfaffian_of_k33_bisubdivision on fU = (u₀, u_s, u_b), fW = (z₂, z₁, w₀))! -/
theorem not_pfaffian_of_H32g_core
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (hpf : HasBipartitePfaffianSigning G) (hadj : G.adj u₀ w₀)
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (pm : {u : U // u ≠ u₂} ≃ {w : W // w ≠ w₀})
    (hpm : ∀ u, (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj u (pm u))
    (u_b : {u : U // u ≠ u₂}) (hub0 : u_b.1 ≠ u₀) (hub1 : u_b.1 ≠ u₁)
    (z₁ z₂ : {w : W // w ≠ w₀}) (hz12 : z₁ ≠ z₂)
    (h02 : pm ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ = z₂)
    (h01 : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ z₁)
    (P1 Lu1 Lu2 Pmid' : List {u : U // u ≠ u₂})
    (hP1 : MatchedChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ z₁ P1)
    (hLu1 : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm u_b z₁ Lu1)
    (hLu2 : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm u_b z₂ Lu2)
    (hPmid' : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ (pm u_b) Pmid')
    (hc1 : G.adj u₁ (pm ⟨u₁, hdeg.1⟩).1)
    (hcM : G.adj u₂ (feW pm (pm u_b) Pmid').1)
    (k : ℕ) (hk : k < P1.length)
    (E : List {u : U // u ≠ u₂})
    (hE : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm (P1[k]'hk) z₂ E)
    (hav : ∀ L ∈ [P1, Lu1, Lu2, Pmid', E], ∀ u ∈ L, u.1 ≠ u₀ ∧ u.1 ≠ u₁ ∧ u ≠ u_b)
    (hdisj : ∀ (a b : Fin 5), a ≠ b →
      ∀ u ∈ ([P1, Lu1, Lu2, Pmid', E].get a), u ∉ ([P1, Lu1, Lu2, Pmid', E].get b)) : False := by
  classical
  let pmG := liftPM1_c3 hdeg pm
  have hpmG : ∀ u, G.adj u (pmG u) := liftPM1_c3_adj hdeg pm hpm hc1
  let u_s := P1[k]'hk
  have hus_av := hav P1 (by simp) u_s (List.getElem_mem hk)
  let fU : Fin 3 → U := ![u₀, u_s.1, u_b.1]
  let fW : Fin 3 → W := ![z₂.1, z₁.1, w₀]
  have hfU_inj : Function.Injective fU := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [fU] at h ⊢
    all_goals first
      | rfl
      | exact absurd h.symm hus_av.1
      | exact absurd h hus_av.1
      | exact absurd h.symm hub0
      | exact absurd h hub0
      | exact absurd (Subtype.ext h) hus_av.2.2
      | exact absurd (Subtype.ext h.symm) hus_av.2.2
  have hfW_inj : Function.Injective fW := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [fW] at h ⊢
    all_goals first
      | rfl
      | exact absurd (Subtype.ext h.symm) hz12
      | exact absurd (Subtype.ext h) hz12
      | exact absurd h z₂.2
      | exact absurd h.symm z₂.2
      | exact absurd h z₁.2
      | exact absurd h.symm z₁.2
  let M0 : List U := []
  let M1 : List U := (P1.drop (k + 1)).map Subtype.val
  let M2 : List U := Pmid'.reverse.map Subtype.val ++ [u₂]
  let M_int : Fin 3 → List U := ![M0, M1, M2]
  have hM : ∀ i : Fin 3, MatchedChain G pmG (fU i) (fW i) (M_int i) := fun i ↦ by
    fin_cases i <;> dsimp [fU, fW, M_int, M0, M1, M2]
    · refine ⟨List.nodup_nil, fun _ ↦ ?_, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      have hu02 := (u0_ne_u1_u2_of_hasDegTwoW hdeg).2
      simp [pmG, liftPM1_c3, hu02, h02]
    · exact matchedChain_lift1_ne hdeg pm (fun u hu ↦ (hav P1 (by simp) u (List.mem_of_mem_drop hu)).2.1)
        (matchedChain_drop_suffix hP1 hk)
    · exact altChain_rev_to_matchedChain_u2 hdeg pm hPmid' hcM (fun u hu ↦ (hav Pmid' (by simp) u hu).2.1)
  let L01 : List U := []
  let L02 : List U := []
  let L10 : List U := E.map Subtype.val
  let L12 : List U := ((P1.take k).reverse).map Subtype.val ++ [u₁]
  let L20 : List U := Lu2.map Subtype.val
  let L21 : List U := Lu1.map Subtype.val
  let Ls : Fin 3 → Fin 3 → List U := fun i j ↦
    match i.val, j.val with
    | 0, 1 => L01 | 0, 2 => L02
    | 1, 0 => L10 | 1, 2 => L12
    | 2, 0 => L20 | 2, 1 => L21
    | _, _ => []
  have hL : ∀ i j : Fin 3, i ≠ j → AltChain G pmG (fU i) (fW j) (Ls i j) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [fU, fW, Ls, L01, L02, L10, L12, L20, L21]
    all_goals try exact absurd rfl hij
    · exact ⟨List.nodup_nil, fun _ ↦ hadj_of_bicontractW_ne (u0_ne_u1_u2_of_hasDegTwoW hdeg).1 h01,
        fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
    · exact ⟨List.nodup_nil, fun _ ↦ hadj, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
    · exact altChain_lift1_ne hdeg pm hus_av.2.1 (fun u hu ↦ (hav E (by simp) u hu).2.1) hE
    · exact matchedChain_pre_to_altChain_w0 hdeg pm hP1 (fun u hu ↦ (hav P1 (by simp) u hu).2.1) hk
    · exact altChain_lift1_ne hdeg pm hub1 (fun u hu ↦ (hav Lu2 (by simp) u hu).2.1) hLu2
    · exact altChain_lift1_ne hdeg pm hub1 (fun u hu ↦ (hav Lu1 (by simp) u hu).2.1) hLu1
  have hus_not_drop : u_s ∉ P1.drop (k + 1) := fun h ↦ by
    obtain ⟨j, hj, hju⟩ := List.getElem_of_mem h; rw [List.getElem_drop] at hju
    have := (List.Nodup.getElem_inj_iff hP1.nodup).mp hju; omega
  have hus_not_take : u_s ∉ P1.take k := fun h ↦ by
    obtain ⟨j, hj, hju⟩ := List.getElem_of_mem h; rw [List.length_take] at hj; rw [List.getElem_take] at hju
    have := (List.Nodup.getElem_inj_iff hP1.nodup).mp hju; omega
  have htake_drop : ∀ x ∈ P1.take k, x ∉ P1.drop (k + 1) := fun x h1 h2 ↦ by
    obtain ⟨j1, hj1, rfl⟩ := List.getElem_of_mem h1; rw [List.length_take] at hj1
    obtain ⟨j2, hj2, h12⟩ := List.getElem_of_mem h2; rw [List.getElem_take, List.getElem_drop] at h12
    have := (List.Nodup.getElem_inj_iff hP1.nodup).mp h12; omega
  have hu_not_fU : ∀ u : U, u ≠ u₀ → u ≠ u_s.1 → u ≠ u_b.1 → u ∉ Set.range fU := fun u h0 hs hb ⟨i, hi⟩ ↦ by
    fin_cases i <;> dsimp [fU] at hi
    · exact h0 hi.symm
    · exact hs hi.symm
    · exact hb hi.symm
  have hM_av : ∀ (i : Fin 3) (u : U), u ∈ M_int i → u ∉ Set.range fU := fun i u hu ↦ by
    fin_cases i <;> dsimp [M_int, M0, M1, M2] at hu
    · cases hu
    · rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
      have h := hav P1 (by simp) x (List.mem_of_mem_drop hx)
      exact hu_not_fU x.1 h.1 (fun he ↦ hus_not_drop (Subtype.ext he.symm ▸ hx)) (fun he ↦ h.2.2 (Subtype.ext he))
    · rcases List.mem_append.mp hu with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨x, hx, rfl⟩
        have hx' := List.mem_reverse.mp hx
        have h := hav Pmid' (by simp) x hx'
        exact hu_not_fU x.1 h.1 (fun he ↦ hdisj 3 0 (by decide) x hx' (Subtype.ext he ▸ List.getElem_mem hk))
          (fun he ↦ h.2.2 (Subtype.ext he))
      · rw [List.mem_singleton] at h2; rw [h2]
        exact hu_not_fU u₂ (u0_ne_u1_u2_of_hasDegTwoW hdeg).2.symm u_s.2.symm u_b.2.symm
  have hL_av : ∀ (i j : Fin 3), i ≠ j → ∀ u ∈ Ls i j, u ∉ Set.range fU := fun i j hij u hu ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [Ls, L01, L02, L10, L12, L20, L21] at hu
    all_goals try first | exact absurd rfl hij | cases hu
    · rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
      have h := hav E (by simp) x hx
      exact hu_not_fU x.1 h.1 (fun he ↦ hdisj 4 0 (by decide) x hx (Subtype.ext he ▸ List.getElem_mem hk))
        (fun he ↦ h.2.2 (Subtype.ext he))
    · rcases List.mem_append.mp hu with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨x, hx, rfl⟩
        have hx' := List.mem_reverse.mp hx
        have h := hav P1 (by simp) x (List.mem_of_mem_take hx')
        exact hu_not_fU x.1 h.1 (fun he ↦ hus_not_take (Subtype.ext he.symm ▸ hx')) (fun he ↦ h.2.2 (Subtype.ext he))
      · rw [List.mem_singleton] at h2; rw [h2]
        exact hu_not_fU u₁ (u0_ne_u1_u2_of_hasDegTwoW hdeg).1.symm hus_av.2.1.symm hub1.symm
    · rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
      have h := hav Lu2 (by simp) x hx
      exact hu_not_fU x.1 h.1 (fun he ↦ hdisj 2 0 (by decide) x hx (Subtype.ext he ▸ List.getElem_mem hk))
        (fun he ↦ h.2.2 (Subtype.ext he))
    · rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
      have h := hav Lu1 (by simp) x hx
      exact hu_not_fU x.1 h.1 (fun he ↦ hdisj 1 0 (by decide) x hx (Subtype.ext he ▸ List.getElem_mem hk))
        (fun he ↦ h.2.2 (Subtype.ext he))
  -- Disjointness helpers between the 6 non-empty lists M1, M2, L10, L12, L20, L21
  have hM1_sub : ∀ u ∈ M1, ∃ x ∈ P1.drop (k + 1), x.1 = u := fun u hu ↦ by
    rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  have hM2_sub : ∀ u ∈ M2, u = u₂ ∨ ∃ x ∈ Pmid', x.1 = u := fun u hu ↦ by
    rcases List.mem_append.mp hu with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨x, hx, rfl⟩; exact Or.inr ⟨x, List.mem_reverse.mp hx, rfl⟩
    · rw [List.mem_singleton] at h2; exact Or.inl h2
  have hL12_sub : ∀ u ∈ L12, u = u₁ ∨ ∃ x ∈ P1.take k, x.1 = u := fun u hu ↦ by
    rcases List.mem_append.mp hu with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨x, hx, rfl⟩; exact Or.inr ⟨x, List.mem_reverse.mp hx, rfl⟩
    · rw [List.mem_singleton] at h2; exact Or.inl h2
  have hM1_M2 : ∀ u ∈ M1, u ∉ M2 := fun u h1 h2 ↦ by
    rcases hM1_sub u h1 with ⟨x, hx, rfl⟩
    rcases hM2_sub x.1 h2 with h2' | ⟨y, hy, hyx⟩
    · exact x.2 h2'
    · exact hdisj 0 3 (by decide) x (List.mem_of_mem_drop hx) (Subtype.ext hyx ▸ hy)
  have hM1_L10 : ∀ u ∈ M1, u ∉ L10 := fun u h1 h2 ↦ by
    rcases hM1_sub u h1 with ⟨x, hx, rfl⟩; rcases List.mem_map.mp h2 with ⟨y, hy, hyx⟩
    exact hdisj 0 4 (by decide) x (List.mem_of_mem_drop hx) (Subtype.ext hyx ▸ hy)
  have hM1_L12 : ∀ u ∈ M1, u ∉ L12 := fun u h1 h2 ↦ by
    rcases hM1_sub u h1 with ⟨x, hx, rfl⟩
    rcases hL12_sub x.1 h2 with h2' | ⟨y, hy, hyx⟩
    · exact (hav P1 (by simp) x (List.mem_of_mem_drop hx)).2.1 h2'
    · exact htake_drop y hy (Subtype.ext hyx.symm ▸ hx)
  have hM1_L20 : ∀ u ∈ M1, u ∉ L20 := fun u h1 h2 ↦ by
    rcases hM1_sub u h1 with ⟨x, hx, rfl⟩; rcases List.mem_map.mp h2 with ⟨y, hy, hyx⟩
    exact hdisj 0 2 (by decide) x (List.mem_of_mem_drop hx) (Subtype.ext hyx ▸ hy)
  have hM1_L21 : ∀ u ∈ M1, u ∉ L21 := fun u h1 h2 ↦ by
    rcases hM1_sub u h1 with ⟨x, hx, rfl⟩; rcases List.mem_map.mp h2 with ⟨y, hy, hyx⟩
    exact hdisj 0 1 (by decide) x (List.mem_of_mem_drop hx) (Subtype.ext hyx ▸ hy)
  have hM2_L10 : ∀ u ∈ M2, u ∉ L10 := fun u h1 h2 ↦ by
    rcases List.mem_map.mp h2 with ⟨y, hy, rfl⟩
    rcases hM2_sub y.1 h1 with h1' | ⟨x, hx, hxy⟩
    · exact y.2 h1'
    · exact hdisj 3 4 (by decide) y (Subtype.ext hxy.symm ▸ hx) hy
  have hM2_L12 : ∀ u ∈ M2, u ∉ L12 := fun u h1 h2 ↦ by
    rcases hM2_sub u h1 with rfl | ⟨x, hx, rfl⟩ <;> rcases hL12_sub _ h2 with h2' | ⟨y, hy, hyx⟩
    · exact hdeg.1.symm h2'
    · exact y.2 hyx
    · exact (hav Pmid' (by simp) x hx).2.1 h2'
    · exact hdisj 3 0 (by decide) x hx (Subtype.ext hyx ▸ List.mem_of_mem_take hy)
  have hM2_L20 : ∀ u ∈ M2, u ∉ L20 := fun u h1 h2 ↦ by
    rcases List.mem_map.mp h2 with ⟨y, hy, rfl⟩
    rcases hM2_sub y.1 h1 with h1' | ⟨x, hx, hxy⟩
    · exact y.2 h1'
    · exact hdisj 3 2 (by decide) y (Subtype.ext hxy.symm ▸ hx) hy
  have hM2_L21 : ∀ u ∈ M2, u ∉ L21 := fun u h1 h2 ↦ by
    rcases List.mem_map.mp h2 with ⟨y, hy, rfl⟩
    rcases hM2_sub y.1 h1 with h1' | ⟨x, hx, hxy⟩
    · exact y.2 h1'
    · exact hdisj 3 1 (by decide) y (Subtype.ext hxy.symm ▸ hx) hy
  have hL10_L12 : ∀ u ∈ L10, u ∉ L12 := fun u h1 h2 ↦ by
    rcases List.mem_map.mp h1 with ⟨x, hx, rfl⟩
    rcases hL12_sub x.1 h2 with h2' | ⟨y, hy, hyx⟩
    · exact (hav E (by simp) x hx).2.1 h2'
    · exact hdisj 4 0 (by decide) x hx (Subtype.ext hyx ▸ List.mem_of_mem_take hy)
  have hL10_L20 : ∀ u ∈ L10, u ∉ L20 := fun u h1 h2 ↦ by
    rcases List.mem_map.mp h1 with ⟨x, hx, rfl⟩; rcases List.mem_map.mp h2 with ⟨y, hy, hyx⟩
    exact hdisj 4 2 (by decide) x hx (Subtype.ext hyx ▸ hy)
  have hL10_L21 : ∀ u ∈ L10, u ∉ L21 := fun u h1 h2 ↦ by
    rcases List.mem_map.mp h1 with ⟨x, hx, rfl⟩; rcases List.mem_map.mp h2 with ⟨y, hy, hyx⟩
    exact hdisj 4 1 (by decide) x hx (Subtype.ext hyx ▸ hy)
  have hL12_L20 : ∀ u ∈ L12, u ∉ L20 := fun u h1 h2 ↦ by
    rcases List.mem_map.mp h2 with ⟨y, hy, rfl⟩
    rcases hL12_sub y.1 h1 with h1' | ⟨x, hx, hxy⟩
    · exact (hav Lu2 (by simp) y hy).2.1 h1'
    · exact hdisj 0 2 (by decide) y (Subtype.ext hxy.symm ▸ List.mem_of_mem_take hx) hy
  have hL12_L21 : ∀ u ∈ L12, u ∉ L21 := fun u h1 h2 ↦ by
    rcases List.mem_map.mp h2 with ⟨y, hy, rfl⟩
    rcases hL12_sub y.1 h1 with h1' | ⟨x, hx, hxy⟩
    · exact (hav Lu1 (by simp) y hy).2.1 h1'
    · exact hdisj 0 1 (by decide) y (Subtype.ext hxy.symm ▸ List.mem_of_mem_take hx) hy
  have hL20_L21 : ∀ u ∈ L20, u ∉ L21 := fun u h1 h2 ↦ by
    rcases List.mem_map.mp h1 with ⟨x, hx, rfl⟩; rcases List.mem_map.mp h2 with ⟨y, hy, hyx⟩
    exact hdisj 2 1 (by decide) x hx (Subtype.ext hyx ▸ hy)
  exact not_pfaffian_of_k33_bisubdivision ((M_int 0).length + (M_int 1).length + (M_int 2).length)
    hpf pmG hpmG fU fW hfU_inj hfW_inj M_int hM Ls hL hM_av hL_av
    (fun i₁ i₂ hne u hu hv ↦ by
      fin_cases i₁ <;> fin_cases i₂ <;> dsimp [M_int, M0] at hu hv ⊢
      all_goals first
        | exact absurd rfl hne
        | cases hu
        | cases hv
        | exact hM1_M2 u hu hv
        | exact hM1_M2 u hv hu)
    (fun i₁ i₂ j₂ hij u hu hv ↦ by
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> dsimp [M_int, M0, Ls, L01, L02] at hu hv ⊢
      all_goals first
        | exact absurd rfl hij
        | cases hu
        | cases hv
        | exact hM1_L10 u hu hv
        | exact hM1_L12 u hu hv
        | exact hM1_L20 u hu hv
        | exact hM1_L21 u hu hv
        | exact hM2_L10 u hu hv
        | exact hM2_L12 u hu hv
        | exact hM2_L20 u hu hv
        | exact hM2_L21 u hu hv)
    (fun i₁ j₁ i₂ j₂ h1 h2 hpair u hu hv ↦ by
      fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
        dsimp [Ls, L01, L02] at hu hv ⊢
      all_goals first
        | exact absurd rfl h1
        | exact absurd rfl h2
        | exact absurd rfl hpair
        | cases hu
        | cases hv
        | exact hL10_L12 u hu hv
        | exact hL10_L20 u hu hv
        | exact hL10_L21 u hu hv
        | exact hL12_L20 u hu hv
        | exact hL12_L21 u hu hv
        | exact hL20_L21 u hu hv
        | exact hL10_L12 u hv hu
        | exact hL10_L20 u hv hu
        | exact hL10_L21 u hv hu
        | exact hL12_L20 u hv hu
        | exact hL12_L21 u hv hu
        | exact hL20_L21 u hv hu)
    rfl


/-! ### Part 3: Helpers for H32h induction & not_pfaffian_of_H32h -/

/-- Symmetric version of not_pfaffian_of_H32g_core for any {c₁, c₂} = {u₁, u₂}. -/
theorem not_pfaffian_of_H32g_c
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (hpf : HasBipartitePfaffianSigning G) (hadj : G.adj u₀ w₀)
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    {c₁ c₂ : U} (hc_pair : (c₁ = u₁ ∧ c₂ = u₂) ∨ (c₁ = u₂ ∧ c₂ = u₁))
    (pm : {u : U // u ≠ u₂} ≃ {w : W // w ≠ w₀})
    (hpm : ∀ u, (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj u (pm u))
    (u_b : {u : U // u ≠ u₂}) (hub0 : u_b.1 ≠ u₀) (hub1 : u_b.1 ≠ u₁)
    (z₁ z₂ : {w : W // w ≠ w₀}) (hz12 : z₁ ≠ z₂)
    (h02 : pm ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ = z₂)
    (h01 : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ z₁)
    (P1 Lu1 Lu2 Pmid' : List {u : U // u ≠ u₂})
    (hP1 : MatchedChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ z₁ P1)
    (hLu1 : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm u_b z₁ Lu1)
    (hLu2 : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm u_b z₂ Lu2)
    (hPmid' : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ (pm u_b) Pmid')
    (hc1 : G.adj c₁ (pm ⟨u₁, hdeg.1⟩).1)
    (hcM : G.adj c₂ (feW pm (pm u_b) Pmid').1)
    (k : ℕ) (hk : k < P1.length)
    (E : List {u : U // u ≠ u₂})
    (hE : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm (P1[k]'hk) z₂ E)
    (hav : ∀ L ∈ [P1, Lu1, Lu2, Pmid', E], ∀ u ∈ L, u.1 ≠ u₀ ∧ u.1 ≠ u₁ ∧ u ≠ u_b)
    (hdisj : ∀ (a b : Fin 5), a ≠ b →
      ∀ u ∈ ([P1, Lu1, Lu2, Pmid', E].get a), u ∉ ([P1, Lu1, Lu2, Pmid', E].get b)) : False := by
  rcases hc_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact not_pfaffian_of_H32g_core hpf hadj hdeg pm hpm u_b hub0 hub1 z₁ z₂ hz12 h02 h01
      P1 Lu1 Lu2 Pmid' hP1 hLu1 hLu2 hPmid' hc1 hcM k hk E hE hav hdisj
  · let hdeg_sw := hasDegTwoW_swap hdeg
    let e := bicontractW_swapIso hdeg_sw
    let pm' := e.eU.symm.trans (pm.trans e.eW)
    have hev1 : e.eU ⟨c₂, hdeg.1⟩ = ⟨c₁, hdeg_sw.1⟩ := by simp [e, bicontractW_swapIso]
    have hev0 : e.eU ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ =
        ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg_sw).2⟩ := by
      have hu01 := (u0_ne_u1_u2_of_hasDegTwoW hdeg).1
      simp [e, bicontractW_swapIso, hu01]
    have he_val : ∀ x : {u : U // u ≠ c₁}, x.1 ≠ c₂ → (e.eU x).1 = x.1 := fun x hx ↦ by
      simp [e, bicontractW_swapIso, hx]
    have hub_val : (e.eU u_b).1 = u_b.1 := he_val u_b hub1
    have hpm_ub : pm' (e.eU u_b) = e.eW (pm u_b) := by simp [pm']
    have hmap : ∀ i : Fin 5,
        ([P1.map e.eU, Lu1.map e.eU, Lu2.map e.eU, Pmid'.map e.eU, E.map e.eU].get i) =
        ([P1, Lu1, Lu2, Pmid', E].get i).map e.eU := fun i ↦ by fin_cases i <;> rfl
    have hP1' := hev1 ▸ matchedChain_mapIso e hP1
    have hLu1' := altChain_mapIso e hLu1
    have hLu2' := altChain_mapIso e hLu2
    have hPmid'' := hpm_ub ▸ hev1 ▸ altChain_mapIso e hPmid'
    have hE' : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ c₁ c₂) pm'
        ((P1.map e.eU)[k]'(by simp [hk])) (e.eW z₂) (E.map e.eU) := by
      rw [List.getElem_map]; exact altChain_mapIso e hE
    exact not_pfaffian_of_H32g_core hpf hadj hdeg_sw pm'
      (fun u ↦ by
        have h := (e.map_adj (e.eU.symm u) (pm (e.eU.symm u))).mpr (hpm (e.eU.symm u))
        simpa [pm', Equiv.trans_apply] using h)
      (e.eU u_b) (hub_val ▸ hub0) (hub_val ▸ u_b.2)
      (e.eW z₁) (e.eW z₂) (fun h ↦ hz12 (e.eW.injective h))
      (by rw [← hev0]; simp [pm', h02])
      (by rw [← hev0]; exact (e.map_adj _ _).mpr h01)
      (P1.map e.eU) (Lu1.map e.eU) (Lu2.map e.eU) (Pmid'.map e.eU)
      hP1' hLu1' hLu2' hPmid''
      (by
        convert hc1 using 2
        change pm' ⟨c₁, hdeg_sw.1⟩ = pm ⟨c₂, hdeg.1⟩
        rw [← hev1]; simp [pm', e, bicontractW_swapIso])
      (by
        convert hcM using 2
        change feW pm' (pm' (e.eU u_b)) (Pmid'.map e.eU) = feW pm (pm u_b) Pmid'
        rw [hpm_ub]
        exact feW_mapIso e pm (pm u_b) Pmid')
      k (by simp [hk]) (E.map e.eU) hE'
      (fun L hL u hu ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl | rfl | rfl | rfl <;>
        · rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
          have h := hav _ (by simp) x hx
          have hxv : (e.eU x).1 = x.1 := he_val x h.2.1
          exact ⟨hxv ▸ h.1, hxv ▸ x.2, fun he ↦ h.2.2 (e.eU.injective he)⟩)
      (fun a b hab u hu hv ↦ by
        rw [hmap a] at hu; rw [hmap b] at hv
        rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
        rcases List.mem_map.mp hv with ⟨y, hy, hxy⟩
        exact hdisj a b hab x hx (e.eU.injective hxy ▸ hy))

/-- Given a non-C dart d at uC 0 = v₁ on side s in a planar brace H (4 ≤ |U|),
there exists a pm-alternating ear path L from v₁ to some wC k (1 ≤ k < n) with first edge d.1.1.2,
avoiding all of uC internally, and lying strictly on side s! -/
lemma exists_altChain_to_cycle_of_dart {H : BipGraph U W} (hbr : H.IsBrace)
    (h4 : 4 ≤ Fintype.card U) (M : SphereBipMap H)
    (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    (n : ℕ) (hn : 2 ≤ n) (uC : Fin n → U) (wC : Fin n → W)
    (huC_inj : Function.Injective uC)
    (hpmC : ∀ r : Fin n, pm (uC r) = wC r)
    (xC : SphereMap.Edge H → ZMod 2)
    (hxC_iff : ∀ d : Dart H, xC d.edge ≠ 0 ↔
      ∃ r : Fin n, (d.1.1 = (uC r, wC r)) ∨ (d.1.1 = (uC r, wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩)))
    (S : M.F → ZMod 2)
    (hS_rev : ∀ d : Dart H, xC d.edge = 0 → S (M.faceOf d) = S (M.faceOf (Dart.rev d)))
    (hS_avoid : ∀ (B : Set (U ⊕ W)), (∀ d : Dart H, xC d.edge ≠ 0 → d.tail ∈ B) →
      ∀ {v₁ v₂ : U ⊕ W}, BipReachAvoiding H B v₁ v₂ →
      ∀ d₁ d₂ : Dart H, d₁.tail = v₁ → d₂.tail = v₂ → S (M.faceOf d₁) = S (M.faceOf d₂))
    (s : ZMod 2)
    (d₀ : Dart H) (hd0_tail : d₀.tail = Sum.inl (uC ⟨0, by omega⟩))
    (hd0_out : xC d₀.edge = 0) (hd0_side : S (M.faceOf d₀) = s) :
    ∃ (k : Fin n) (L : List U), 1 ≤ k.val ∧
      AltChain H pm (uC ⟨0, by omega⟩) (wC k) L ∧
      feW pm (wC k) L = d₀.1.1.2 ∧
      (∀ u ∈ L, ∀ r : Fin n, u ≠ uC r) ∧
      (∀ u ∈ L, ∀ d : Dart H, d.tail = Sum.inl u → S (M.faceOf d) = s) := by
  classical
  let v₁ := uC ⟨0, by omega⟩
  let w₀ := d₀.1.1.2
  have hd0_u : d₀.1.1.1 = v₁ := by
    rcases d₀ with ⟨⟨⟨u, w⟩, b⟩, h⟩
    cases b
    · exact Sum.inl.inj hd0_tail
    · exact nomatch hd0_tail
  have hadj0 : H.adj v₁ w₀ := hd0_u ▸ d₀.2
  have hw0_ne0 : w₀ ≠ wC ⟨0, by omega⟩ := fun h ↦ by
    have : xC d₀.edge ≠ 0 := (hxC_iff d₀).mpr ⟨⟨0, by omega⟩, Or.inl (Prod.ext hd0_u h)⟩
    exact this hd0_out
  by_cases hw_on : ∃ k : Fin n, w₀ = wC k
  · rcases hw_on with ⟨k, hk⟩
    have hk1 : 1 ≤ k.val := by
      by_contra h0
      have hk0 : k = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      exact hw0_ne0 (hk.trans (congrArg wC hk0))
    refine ⟨k, [], hk1, ⟨List.nodup_nil, fun _ ↦ hk ▸ hadj0, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩,
      by simp [feW]; exact hk.symm, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  · push Not at hw_on
    let u_d : U := pm.symm w₀
    have hud_notC : ∀ r : Fin n, u_d ≠ uC r := fun r h ↦
      hw_on r (by rw [← hpmC r, ← h, pm.apply_symm_apply])
    -- Reachability set from u_d in U  range uC via pm-directed edges
    let B_U : Set U := Set.range uC
    let R : Finset U := Finset.univ.filter (fun u ↦
      ∃ P : List U, P.Nodup ∧ P ≠ [] ∧ P.head? = some u_d ∧ P.getLast? = some u ∧
        (∀ x ∈ P, x ∉ B_U) ∧
        (∀ r (hr : r + 1 < P.length), H.adj P[r] (pm P[r + 1])))
    have hud_R : u_d ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      [u_d], List.nodup_singleton _, List.cons_ne_nil _ _, rfl, rfl,
      fun x hx ⟨r, hr⟩ ↦ hud_notC r ((List.mem_singleton.mp hx).symm.trans hr.symm),
      fun _ hr ↦ by simp at hr⟩
    have hR_disj : ∀ u ∈ R, ∀ r : Fin n, u ≠ uC r := fun u hu r hr ↦ by
      rcases (Finset.mem_filter.mp hu).2 with ⟨P, _, hne, _, hlast, hav, _⟩
      exact hav u (List.mem_of_getLast? hlast) ⟨r, hr.symm⟩
    have hR_card : R.card + 2 ≤ Fintype.card U := by
      let Cset : Finset U := Finset.univ.image uC
      have hC_card : Cset.card = n := by rw [Finset.card_image_of_injective _ huC_inj, Finset.card_fin]
      have hdisj : Disjoint R Cset := Finset.disjoint_left.mpr fun u hu hC ↦ by
        rcases Finset.mem_image.mp hC with ⟨r, _, rfl⟩
        exact hR_disj _ hu r rfl
      have hle := Finset.card_le_univ (R ∪ Cset)
      rw [Finset.card_union_of_disjoint hdisj, hC_card] at hle
      omega
    have hN : R.card + 2 ≤ (nbrU H R).card := hbr.2 R ⟨u_d, hud_R⟩ hR_card
    have hsub_ex : ∃ w ∈ nbrU H R, w ∉ R.image pm ∧ w ≠ wC ⟨0, by omega⟩ := by
      by_contra hall; push Not at hall
      have hsub : nbrU H R ⊆ insert (wC ⟨0, by omega⟩) (R.image pm) := fun w hw ↦ by
        by_cases h0 : w = wC ⟨0, by omega⟩
        · exact Finset.mem_insert_self _ _ |> fun h ↦ h0 ▸ h
        · exact Finset.mem_insert_of_mem (by by_contra hni; exact h0 (hall w hw hni))
      have hle := Finset.card_le_card hsub
      have hle2 := Finset.card_insert_le (wC ⟨0, by omega⟩) (R.image pm)
      rw [Finset.card_image_of_injective _ pm.injective] at hle2
      omega
    rcases hsub_ex with ⟨w_hit, hw_nbr, hw_notR, hw_ne0⟩
    rcases Finset.mem_filter.mp hw_nbr with ⟨_, u_hit, hu_R, hadj_hit⟩
    have hw_onC : ∃ k : Fin n, w_hit = wC k := by
      by_contra hnotC; push Not at hnotC
      let u_new := pm.symm w_hit
      have hu_new_notB : u_new ∉ B_U := fun ⟨r, hr⟩ ↦
        hnotC r (by rw [← hpmC r, hr]; simp [u_new])
      have hu_new_notR : u_new ∉ R := fun h ↦
        hw_notR (Finset.mem_image.mpr ⟨u_new, h, pm.apply_symm_apply w_hit⟩)
      rcases (Finset.mem_filter.mp hu_R).2 with ⟨P, hPnd, hPne, hPhd, hPlt, hPav, hPstep⟩
      have hu_new_notP : u_new ∉ P := fun hmem ↦ by
        obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem hmem
        have hP_pre : P.take (idx + 1) ≠ [] := by simp [List.take_eq_nil_iff]; omega
        apply hu_new_notR
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.take (idx + 1), hPnd.take, hP_pre, ?_, ?_, ?_, ?_⟩
        · have h0 : 0 < P.length := List.length_pos_of_ne_nil hPne
          rw [List.head?_eq_getElem?, List.getElem?_take_of_lt (by omega), ← List.head?_eq_getElem?]
          exact hPhd
        · rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left (by omega : idx + 1 ≤ P.length),
              show idx + 1 - 1 = idx by omega, List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hidx, hidx_eq]
        · exact fun x hx ↦ hPav x (List.mem_of_mem_take hx)
        · intro r hr
          rw [List.length_take, Nat.min_eq_left (by omega : idx + 1 ≤ P.length)] at hr
          rw [List.getElem_take, List.getElem_take]
          exact hPstep r (by omega)
      -- Append u_new to P to get u_new ∈ R, contradiction!
      apply hu_new_notR
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, P ++ [u_new],
        List.nodup_append.mpr ⟨hPnd, List.nodup_singleton _, fun x hx y hy hxy ↦ by
          subst hxy; rw [List.mem_singleton.mp hy] at hx; exact hu_new_notP hx⟩,
        by simp, by rw [List.head?_append_of_ne_nil _ hPne]; exact hPhd,
        by simp,
        fun x hx ↦ by
          rcases List.mem_append.mp hx with h1 | h2
          · exact hPav x h1
          · rw [List.mem_singleton.mp h2]; exact hu_new_notB,
        fun r hr ↦ by
          simp only [List.length_append, List.length_singleton] at hr
          by_cases hrP : r + 1 < P.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hrP]
            exact hPstep r hrP
          · have hreq : r = P.length - 1 := by omega
            have hPpos : 0 < P.length := List.length_pos_of_ne_nil hPne
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            simp only [show r + 1 - P.length = 0 by omega, List.getElem_singleton, pm.apply_symm_apply]
            have hlu : P[r]'(by omega) = u_hit := by
              have h1 : P.getLast? = some (P[P.length - 1]'(by omega)) := by
                rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
              rw [hPlt] at h1
              have h2 := Option.some.inj h1
              convert h2.symm using 2
            rw [hlu]; simpa [u_new] using hadj_hit⟩
    rcases hw_onC with ⟨k, hk⟩
    have hk1 : 1 ≤ k.val := by
      by_contra h0
      have hk0 : k = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      exact hw_ne0 (hk.trans (congrArg wC hk0))
    rcases (Finset.mem_filter.mp hu_R).2 with ⟨P, hPnd, hPne, hPhd, hPlt, hPav, hPstep⟩
    have hPpos : 0 < P.length := List.length_pos_of_ne_nil hPne
    have hP0 : P[0]'hPpos = u_d := by
      have := List.head?_eq_getElem? (l := P)
      rw [hPhd, List.getElem?_eq_getElem hPpos] at this
      exact (Option.some.inj this).symm
    have hPlast : P[P.length - 1]'(by omega) = u_hit := by
      have := List.getLast?_eq_getElem? (l := P)
      rw [hPlt, List.getElem?_eq_getElem (by omega)] at this
      exact (Option.some.inj this).symm
    have hAlt : AltChain H pm v₁ (wC k) P :=
      ⟨hPnd, fun h ↦ absurd (List.eq_nil_of_length_eq_zero h) hPne,
       fun _ ↦ by rw [hP0, pm.apply_symm_apply]; exact hadj0,
       hPstep,
       fun _ ↦ by rw [hPlast, ← hk]; exact hadj_hit⟩
    have hfe : feW pm (wC k) P = w₀ := by
      rw [feW_eq_of_pos pm (wC k) P hPpos, hP0, pm.apply_symm_apply]
    -- Show every u ∈ P has all darts on side s via BipReachAvoiding from Sum.inr w₀
    let VC : Set (U ⊕ W) := { v | (∃ r : Fin n, v = Sum.inl (uC r)) ∨ (∃ r : Fin n, v = Sum.inr (wC r)) }
    have hVC_cover : ∀ d : Dart H, xC d.edge ≠ 0 → d.tail ∈ VC := fun d hd ↦ by
      rcases (hxC_iff d).mp hd with ⟨r, h | h⟩ <;>
      · rcases hd0 : d with ⟨⟨⟨u, w⟩, b⟩, _⟩
        rw [hd0] at h; dsimp at h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        cases b
        · exact Or.inl ⟨r, rfl⟩
        · exact Or.inr ⟨_, rfl⟩
    have hw0_notVC : Sum.inr w₀ ∉ VC := by
      rintro (⟨r, hr⟩ | ⟨r, hr⟩)
      · exact nomatch hr
      · exact hw_on r (Sum.inr.inj hr)
    have hP_notVC : ∀ i (hi : i < P.length), Sum.inl (P[i]'hi) ∉ VC ∧ Sum.inr (pm (P[i]'hi)) ∉ VC := by
      intro i hi
      have hnotB := hPav (P[i]'hi) (List.getElem_mem hi)
      refine ⟨?_, ?_⟩
      · rintro (⟨r, hr⟩ | ⟨r, hr⟩)
        · exact hnotB ⟨r, (Sum.inl.inj hr).symm⟩
        · exact nomatch hr
      · rintro (⟨r, hr⟩ | ⟨r, hr⟩)
        · exact nomatch hr
        · exact hnotB ⟨r, pm.injective ((Sum.inr.inj hr).trans (hpmC r).symm).symm⟩
    have hreach : ∀ i (hi : i < P.length), BipReachAvoiding H VC (Sum.inr w₀) (Sum.inl (P[i]'hi)) := by
      intro i
      induction i with
      | zero =>
        intro hi
        have h1 : BipReachAvoiding H VC (Sum.inr w₀) (Sum.inl u_d) :=
          BipReachAvoiding.stepW (BipReachAvoiding.refl hw0_notVC)
            (by simpa [u_d] using hpm u_d) (hP0 ▸ (hP_notVC 0 hi).1)
        exact hP0.symm ▸ h1
      | succ m ih =>
        intro hi
        have hm := ih (by omega)
        have hstep1 : BipReachAvoiding H VC (Sum.inr w₀) (Sum.inr (pm (P[m + 1]'hi))) :=
          BipReachAvoiding.stepU hm (hPstep m hi) (hP_notVC (m + 1) hi).2
        exact BipReachAvoiding.stepW hstep1 (hpm _) (hP_notVC (m + 1) hi).1
    refine ⟨k, P, hk1, hAlt, hfe, fun u hu r hr ↦ hPav u hu ⟨r, hr.symm⟩, fun u hu d hd ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    have hrev_tail : (Dart.rev d₀).tail = Sum.inr w₀ := by
      rcases d₀ with ⟨⟨⟨u, w⟩, b⟩, h⟩
      cases b
      · rfl
      · exact nomatch hd0_tail
    have hSrev : S (M.faceOf d₀) = S (M.faceOf (Dart.rev d₀)) := hS_rev d₀ hd0_out
    exact (hS_avoid VC hVC_cover (hreach i hi) (Dart.rev d₀) d hrev_tail hd).symm.trans (hSrev.symm.trans hd0_side)


/-- Splice an AltChain L from a to pm (P[m]) onto the suffix P.drop m of an AltChain P to z. -/
lemma altChain_splice_suffix {H : BipGraph U W} {pm : U ≃ W} {a v : U} {z : W}
    {L P : List U} {m : ℕ} (hm : m < P.length)
    (hL : AltChain H pm a (pm (P[m]'hm)) L) (hP : AltChain H pm v z P)
    (hdisj : ∀ u ∈ L, u ∉ P.drop m) :
    AltChain H pm a z (L ++ P.drop m) ∧ feW pm z (L ++ P.drop m) = feW pm (pm (P[m]'hm)) L := by
  have hdrop_len : (P.drop m).length = P.length - m := List.length_drop
  have hdrop_pos : 0 < (P.drop m).length := by omega
  have hlen : (L ++ P.drop m).length = L.length + (P.length - m) := by simp
  have hnd : (L ++ P.drop m).Nodup :=
    List.nodup_append.mpr ⟨hL.nodup, hP.nodup.drop, fun x hx y hy hxy ↦ hdisj x hx (hxy ▸ hy)⟩
  have hfe : feW pm z (L ++ P.drop m) = feW pm (pm (P[m]'hm)) L := by
    by_cases hL0 : L.length = 0
    · have hnil : L = [] := List.eq_nil_of_length_eq_zero hL0
      subst hnil
      simp only [List.nil_append]; rw [feW_eq_of_pos pm z (P.drop m) hdrop_pos]; simp [feW]
    · rw [feW_eq_of_pos pm z (L ++ P.drop m) (by omega),
          feW_eq_of_pos pm (pm (P[m]'hm)) L (by omega),
          List.getElem_append_left (by omega)]
  refine ⟨⟨hnd, fun h0 ↦ by omega, fun hp ↦ ?_, fun r hr ↦ ?_, fun hp ↦ ?_⟩, hfe⟩
  · by_cases hL0 : L.length = 0
    · have hnil : L = [] := List.eq_nil_of_length_eq_zero hL0
      subst hnil
      simp only [List.nil_append, List.getElem_drop, Nat.zero_add]
      exact hL.empty_adj rfl
    · rw [List.getElem_append_left (by omega)]
      exact hL.head_adj (by omega)
  · by_cases hrL : r + 1 < L.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hrL]
      exact hL.mid_adj r hrL
    · by_cases hreq : r + 1 = L.length
      · have hLpos : 0 < L.length := by omega
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        simp only [show r + 1 - L.length = 0 by omega, List.getElem_drop, Nat.zero_add]
        have h1 : L[r]'(by omega) = L[L.length - 1]'(by omega) := by congr 1; omega
        rw [h1]; exact hL.last_adj hLpos
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simp only [List.getElem_drop]
        have hmid := hP.mid_adj (m + (r - L.length)) (by omega)
        have hidx : m + (r - L.length) + 1 = m + (r + 1 - L.length) := by omega
        have h2 : P[m + (r - L.length) + 1]'(by omega) = P[m + (r + 1 - L.length)]'(by omega) := by congr 1
        rw [h2] at hmid; exact hmid
  · rw [List.getElem_append_right (by omega), List.getElem_drop]
    have hidx : m + ((L ++ P.drop m).length - 1 - L.length) = P.length - 1 := by omega
    have h2 : P[m + ((L ++ P.drop m).length - 1 - L.length)]'(by omega) = P[P.length - 1]'(by omega) := by congr 1
    rw [h2]; exact hP.last_adj (by omega)

/-- Every vertex u ∈ L of an AltChain H pm a (pm b) L avoiding VC has all its darts on the same
S-side as b (when Sum.inl b ∉ VC)! -/
lemma altChain_to_pm_side_eq {H : BipGraph U W} (M : SphereBipMap H)
    (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    (n : ℕ) (hn : 2 ≤ n) (uC : Fin n → U) (wC : Fin n → W) (hpmC : ∀ r : Fin n, pm (uC r) = wC r)
    (xC : SphereMap.Edge H → ZMod 2)
    (hxC_iff : ∀ d : Dart H, xC d.edge ≠ 0 ↔
      ∃ r : Fin n, (d.1.1 = (uC r, wC r)) ∨ (d.1.1 = (uC r, wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩)))
    (S : M.F → ZMod 2)
    (hS_avoid : ∀ (B : Set (U ⊕ W)), (∀ d : Dart H, xC d.edge ≠ 0 → d.tail ∈ B) →
      ∀ {v₁ v₂ : U ⊕ W}, BipReachAvoiding H B v₁ v₂ →
      ∀ d₁ d₂ : Dart H, d₁.tail = v₁ → d₂.tail = v₂ → S (M.faceOf d₁) = S (M.faceOf d₂))
    {a b : U} {L : List U} (hL : AltChain H pm a (pm b) L)
    (hb_notC : ∀ r : Fin n, b ≠ uC r) (hL_notC : ∀ u ∈ L, ∀ r : Fin n, u ≠ uC r)
    (s_in : ZMod 2) (hb_side : ∀ d : Dart H, d.tail = Sum.inl b → S (M.faceOf d) = s_in) :
    ∀ u ∈ L, ∀ d : Dart H, d.tail = Sum.inl u → S (M.faceOf d) = s_in := by
  let VC : Set (U ⊕ W) := { v | (∃ r : Fin n, v = Sum.inl (uC r)) ∨ (∃ r : Fin n, v = Sum.inr (wC r)) }
  have hVC_cover : ∀ d : Dart H, xC d.edge ≠ 0 → d.tail ∈ VC := fun d hd ↦ by
    rcases (hxC_iff d).mp hd with ⟨r, h | h⟩ <;>
    · rcases hd0 : d with ⟨⟨⟨u, w⟩, b'⟩, _⟩
      rw [hd0] at h; dsimp at h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      cases b'
      · exact Or.inl ⟨r, rfl⟩
      · exact Or.inr ⟨_, rfl⟩
  have hnotVC : ∀ u : U, (∀ r : Fin n, u ≠ uC r) → Sum.inl u ∉ VC ∧ Sum.inr (pm u) ∉ VC := fun u hu ↦
    ⟨fun h ↦ Or.elim h (fun ⟨r, hr⟩ ↦ hu r (Sum.inl.inj hr)) (fun ⟨_, hr⟩ ↦ nomatch hr),
     fun h ↦ Or.elim h (fun ⟨_, hr⟩ ↦ nomatch hr) (fun ⟨r, hr⟩ ↦ hu r (pm.injective ((Sum.inr.inj hr).trans (hpmC r).symm)))⟩
  have hb_nVC := hnotVC b hb_notC
  have hreach : ∀ k (hk : k < L.length), BipReachAvoiding H VC (Sum.inl b) (Sum.inl (L[L.length - 1 - k]'(by omega))) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h1 := BipReachAvoiding.stepU (BipReachAvoiding.refl hb_nVC.1) (hpm b) hb_nVC.2
      exact BipReachAvoiding.stepW h1 (hL.last_adj (by omega)) (hnotVC _ (hL_notC _ (List.getElem_mem (by omega)))).1
    | succ m ih =>
      intro hk
      have hm := ih (by omega)
      have hstep1 := BipReachAvoiding.stepU hm (hpm _) (hnotVC _ (hL_notC _ (List.getElem_mem (by omega)))).2
      have hmid := hL.mid_adj (L.length - 1 - (m + 1)) (by omega)
      have hidx : L[L.length - 1 - (m + 1) + 1]'(by omega) = L[L.length - 1 - m]'(by omega) := by congr 1; omega
      rw [hidx] at hmid
      exact BipReachAvoiding.stepW hstep1 hmid (hnotVC _ (hL_notC _ (List.getElem_mem (by omega)))).1
  intro u hu d hd
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  let hdb : Dart H := ⟨((b, pm b), false), hpm b⟩
  have hdb_tail : hdb.tail = Sum.inl b := rfl
  have hr := hreach (L.length - 1 - i) (by omega)
  have hidx : L[L.length - 1 - (L.length - 1 - i)]'(by omega) = L[i]'hi := by congr 1; omega
  rw [hidx] at hr
  exact (hS_avoid VC hVC_cover hr hdb d hdb_tail hd).symm.trans (hb_side hdb hdb_tail)

/-- Every vertex u ∈ L of an AltChain H pm b z L avoiding VC has all its darts on the same
S-side as b (when Sum.inl b ∉ VC)! -/
lemma altChain_from_u_side_eq {H : BipGraph U W} (M : SphereBipMap H)
    (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    (n : ℕ) (hn : 2 ≤ n) (uC : Fin n → U) (wC : Fin n → W) (hpmC : ∀ r : Fin n, pm (uC r) = wC r)
    (xC : SphereMap.Edge H → ZMod 2)
    (hxC_iff : ∀ d : Dart H, xC d.edge ≠ 0 ↔
      ∃ r : Fin n, (d.1.1 = (uC r, wC r)) ∨ (d.1.1 = (uC r, wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩)))
    (S : M.F → ZMod 2)
    (hS_avoid : ∀ (B : Set (U ⊕ W)), (∀ d : Dart H, xC d.edge ≠ 0 → d.tail ∈ B) →
      ∀ {v₁ v₂ : U ⊕ W}, BipReachAvoiding H B v₁ v₂ →
      ∀ d₁ d₂ : Dart H, d₁.tail = v₁ → d₂.tail = v₂ → S (M.faceOf d₁) = S (M.faceOf d₂))
    {b : U} {z : W} {L : List U} (hL : AltChain H pm b z L)
    (hb_notC : ∀ r : Fin n, b ≠ uC r) (hL_notC : ∀ u ∈ L, ∀ r : Fin n, u ≠ uC r)
    (s_in : ZMod 2) (hb_side : ∀ d : Dart H, d.tail = Sum.inl b → S (M.faceOf d) = s_in) :
    ∀ u ∈ L, ∀ d : Dart H, d.tail = Sum.inl u → S (M.faceOf d) = s_in := by
  let VC : Set (U ⊕ W) := { v | (∃ r : Fin n, v = Sum.inl (uC r)) ∨ (∃ r : Fin n, v = Sum.inr (wC r)) }
  have hVC_cover : ∀ d : Dart H, xC d.edge ≠ 0 → d.tail ∈ VC := fun d hd ↦ by
    rcases (hxC_iff d).mp hd with ⟨r, h | h⟩ <;>
    · rcases hd0 : d with ⟨⟨⟨u, w⟩, b'⟩, _⟩
      rw [hd0] at h; dsimp at h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      cases b'
      · exact Or.inl ⟨r, rfl⟩
      · exact Or.inr ⟨_, rfl⟩
  have hnotVC : ∀ u : U, (∀ r : Fin n, u ≠ uC r) → Sum.inl u ∉ VC ∧ Sum.inr (pm u) ∉ VC := fun u hu ↦
    ⟨fun h ↦ Or.elim h (fun ⟨r, hr⟩ ↦ hu r (Sum.inl.inj hr)) (fun ⟨_, hr⟩ ↦ nomatch hr),
     fun h ↦ Or.elim h (fun ⟨_, hr⟩ ↦ nomatch hr) (fun ⟨r, hr⟩ ↦ hu r (pm.injective ((Sum.inr.inj hr).trans (hpmC r).symm)))⟩
  have hb_nVC := hnotVC b hb_notC
  have hreach : ∀ k (hk : k < L.length), BipReachAvoiding H VC (Sum.inl b) (Sum.inl (L[k]'hk)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h1 := BipReachAvoiding.stepU (BipReachAvoiding.refl hb_nVC.1) (hL.head_adj hk)
        (hnotVC _ (hL_notC _ (List.getElem_mem hk))).2
      exact BipReachAvoiding.stepW h1 (hpm _) (hnotVC _ (hL_notC _ (List.getElem_mem hk))).1
    | succ m ih =>
      intro hk
      have hm := ih (by omega)
      have h1 := BipReachAvoiding.stepU hm (hL.mid_adj m hk) (hnotVC _ (hL_notC _ (List.getElem_mem hk))).2
      exact BipReachAvoiding.stepW h1 (hpm _) (hnotVC _ (hL_notC _ (List.getElem_mem hk))).1
  intro u hu d hd
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  let hdb : Dart H := ⟨((b, pm b), false), hpm b⟩
  exact (hS_avoid VC hVC_cover (hreach i hi) hdb d rfl hd).symm.trans (hb_side hdb rfl)

end Case3O2Close3
end MathLean.Erdos151.D5.BicWCaseB
