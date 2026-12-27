module

public import MathLean.Erdos151.D5.BicBoth_CaseA

@[expose] public section
-- === Merged from hbicBoth_caseB.lean ===
/-!
# Phase D5: Case B of hbicBoth_strong (Planar H = bicBothGraph G ...)

Proves Case B of `hbicBoth_strong`: given a planar embedding `M : SphereBipMap H` of
`H = bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂`, deduce `StrongPfaffianDichotomyAt G`.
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

set_option maxHeartbeats 800000

section CaseBFoundations

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- Transport a SphereBipMap across identical adjacency on the same vertex types. -/
noncomputable def sphereBipMap_of_adj_iff {G₁ G₂ : BipGraph U W}
    (M : SphereBipMap G₁) (hiff : ∀ u w, G₁.adj u w ↔ G₂.adj u w) : SphereBipMap G₂ :=
  M.ofIso ⟨Equiv.refl U, Equiv.refl W, fun u w ↦ (hiff u w).symm⟩

/-- **Core Planar-Completion Lemma:**
If `deleteEdge G u₀ w₀` admits ANY `SphereBipMap`, then `G` itself admits a `SphereBipMap`!
Proof: either `u₀` and `w₀` are cofacing in `deleteEdge G u₀ w₀` (so `addEdge_cofacing` yields
`SphereBipMap G`), or they are not cofacing (contradicting `hpf` via
`not_pfaffian_addEdge_not_cofacing_of_isBrace`). -/
theorem sphereBipMap_of_deleteEdge_sphereBipMap
    {G : BipGraph U W} {u₀ : U} {w₀ : W}
    (h4 : 4 ≤ Fintype.card U) (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀) (hGbr : G.IsBrace)
    (M : SphereBipMap (deleteEdge G u₀ w₀)) :
    Nonempty (SphereBipMap G) := by
  by_cases hcof : ∃ d_u d_w : Dart (deleteEdge G u₀ w₀),
      M.faceOf d_u = M.faceOf d_w ∧ d_u.head = Sum.inl u₀ ∧ d_w.head = Sum.inr w₀
  · rcases hcof with ⟨d_u, d_w, hface, hu, hw⟩
    have hnot : ¬ (deleteEdge G u₀ w₀).adj u₀ w₀ := by simp [deleteEdge]
    let M' := M.addEdge_cofacing hnot d_u d_w hface hu hw
    refine ⟨sphereBipMap_of_adj_iff M' (fun u w ↦ ?_)⟩
    simp only [addEdge, deleteEdge]
    by_cases h : u = u₀ ∧ w = w₀
    · rcases h with ⟨rfl, rfl⟩; simp [hadj]
    · simp [h]
  · push Not at hcof
    exact False.elim (not_pfaffian_addEdge_not_cofacing_of_isBrace h4 hpf hadj hGbr M hcof)

/-- Any Pfaffian brace with at least 3 vertices per side has at least 4 vertices per side
(since a 3+3 brace is isomorphic to K_{3,3}, which is non-Pfaffian). -/
lemma card_U_ge_four_of_pfaffian_brace {U' W' : Type} [Fintype U'] [Fintype W']
    [DecidableEq U'] [DecidableEq W']
    {H : BipGraph U' W'} (hbr : H.IsBrace) (hpf : HasBipartitePfaffianSigning H)
    (h3 : 3 ≤ Fintype.card U') : 4 ≤ Fintype.card U' := by
  by_contra hlt
  have hcardU : Fintype.card U' = 3 := by omega
  have hcardW : Fintype.card W' = 3 := hbr.1.symm.trans hcardU
  have hall : ∀ u : U', ∀ w : W', H.adj u w := by
    intro u w
    have hdeg := hbr.2 {u} (Finset.singleton_nonempty u) (by simp [hcardU])
    have hge : 3 ≤ (nbrU H {u}).card := by
      change 3 ≤ (Finset.univ.filter (fun w : W' ↦ ∃ u' ∈ ({u} : Finset U'), H.adj u' w)).card
      simpa using hdeg
    have heq : nbrU H {u} = Finset.univ := Finset.eq_univ_of_card _ (by
      have hle := Finset.card_le_univ (nbrU H {u})
      rw [hcardW] at hle ⊢; omega)
    have hw : w ∈ nbrU H {u} := heq ▸ Finset.mem_univ w
    simpa [nbrU] using hw
  let eU : Fin 3 ≃ U' := (Fintype.equivFinOfCardEq hcardU).symm
  let eW : Fin 3 ≃ W' := (Fintype.equivFinOfCardEq hcardW).symm
  have hiso : K33.toBipGraph.Iso H :=
    ⟨eU, eW, fun u w ↦ by
      simp only [hall (eU u) (eW w), true_iff]
      trivial⟩
  exact not_pfaffian_of_k33_minor (HasMatchingMinor.iso hiso) hpf

/-- For H = bicBothGraph G ..., |U_H| ≥ 4 whenever G is a Pfaffian brace with |U| ≥ 5. -/
lemma bicBoth_card_U_ge_four
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace) :
    4 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := by
  have hpfH : HasBipartitePfaffianSigning (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) :=
    hasBipartitePfaffianSigning_of_matchingMinor (hasMatchingMinor_bicBoth hGbr hadj hdegW hdegU) hpf
  have h3 : 3 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq,
        Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega
  exact card_U_ge_four_of_pfaffian_brace hHbr hpfH h3

/-- `SphereBipMap.addEdge_cofacing` does not change `σ` on any dart whose tail is neither `u₀` nor `w₀`. -/
lemma addEdge_cofacing_sigma_of_tail_ne {H : BipGraph U W} (M : SphereBipMap H)
    {u₀ : U} {w₀ : W} (hnotadj : ¬ H.adj u₀ w₀)
    (d_u d_w : Dart H) (hface : M.faceOf d_u = M.faceOf d_w)
    (hu : d_u.head = Sum.inl u₀) (hw : d_w.head = Sum.inr w₀)
    (a : Dart H) (hau : a.tail ≠ Sum.inl u₀) (haw : a.tail ≠ Sum.inr w₀) :
    (M.addEdge_cofacing hnotadj d_u d_w hface hu hw).σ ⟨a.1, Or.inl a.2⟩ =
      ⟨(M.σ a).1, Or.inl (M.σ a).2⟩ := by
  have hne_u : a ≠ Dart.rev d_u := fun h ↦ hau (by rw [h, Dart.tail_rev, hu])
  have hne_w : a ≠ Dart.rev d_w := fun h ↦ haw (by rw [h, Dart.tail_rev, hw])
  have hne_pair : a.1.1 ≠ (u₀, w₀) := fun h ↦ by
    have h1 : a.1.1.1 = u₀ := congrArg Prod.fst h
    have h2 : a.1.1.2 = w₀ := congrArg Prod.snd h
    exact hnotadj (h1 ▸ h2 ▸ a.2)
  have hne_plus : (⟨a.1, Or.inl a.2⟩ : Dart (addEdge H u₀ w₀)) ≠ ⟨((u₀, w₀), false), Or.inr ⟨rfl, rfl⟩⟩ :=
    fun h ↦ hne_pair (congrArg (fun x : Dart (addEdge H u₀ w₀) ↦ x.1.1) h)
  have hne_minus : (⟨a.1, Or.inl a.2⟩ : Dart (addEdge H u₀ w₀)) ≠ ⟨((u₀, w₀), true), Or.inr ⟨rfl, rfl⟩⟩ :=
    fun h ↦ hne_pair (congrArg (fun x : Dart (addEdge H u₀ w₀) ↦ x.1.1) h)
  dsimp only [SphereBipMap.addEdge_cofacing, Equiv.ofBijective_apply]
  simp only [hne_plus, hne_minus, hne_pair, hne_u, hne_w, ↓reduceIte, ↓reduceDIte]

/-- Expanding a U-vertex `v₁ = ⟨u₁, hdeg.1⟩` in `M' : SphereBipMap (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂)`
into `u₁ — w₀ — u₂` yields a `SphereBipMap (deleteEdge G u₀ w₀)` whenever `u₂`'s neighbors lie in
`[d₁, d₂)` (with `w_k = (σ⁻¹ d₂).w` adjacent to `u₂`) and `u₁`'s neighbors (except possibly `w_k`)
lie in `[d₂, d₁)`. Also preserves `σ` at every W-vertex `w_t` not adjacent to `v₁` (when faces at `w_t`
are simple). -/
theorem exists_sphereBipMap_expandU_del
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
      ∀ (w_t : {w : W // w ≠ w₀}),
        ¬ (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj ⟨u₁, hdeg.1⟩ w_t →
        (∀ d₁' d₂' : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂),
          M'.faceOf d₁' = M'.faceOf d₂' → d₁'.tail = Sum.inr w_t → d₂'.tail = Sum.inr w_t → d₁' = d₂') →
        ∀ (d : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂))
          (_hd : d.tail = Sum.inr w_t),
          ∃ (h1 : (deleteEdge G u₀ w₀).adj d.1.1.1.1 w_t.1)
            (h2 : (deleteEdge G u₀ w₀).adj (M'.σ d).1.1.1.1 w_t.1),
            M_del.σ ⟨((d.1.1.1.1, w_t.1), true), h1⟩ = ⟨(((M'.σ d).1.1.1.1, w_t.1), true), h2⟩ := by
  classical
  let H := bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂
  let v₁ : {u : U // u ≠ u₂} := ⟨u₁, hdeg.1⟩
  have hu1_ne_u2 : u₁ ≠ u₂ := hdeg.1
  let w_k : W := (M'.σ.symm d₂).1.1.2.1
  have hwk_ne_w0 : w_k ≠ w₀ := (M'.σ.symm d₂).1.1.2.2
  have hd12_orb : ∃ k : ℕ, (M'.σ^[k]) d₁ = d₂ := M'.σ_trans d₁ d₂ (hd1_tail.trans hd2_tail.symm)
  rcases exists_sphereBipMap_expandU hdeg M' d₁ d₂ hd1_tail hd2_tail hd12_ne with
    ⟨M_exp, f_emb, hlift, _, ⟨e1m, he1m_head, he1m_face⟩, ⟨dk, hdk_head, hdk_face⟩, _⟩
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
        · intro hu2w
          exact hsplit_u2 w hw hu2w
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
  have hMexp_σ_pres : ∀ (w_t : {w : W // w ≠ w₀}),
      ¬ H.adj v₁ w_t →
      (∀ d₁' d₂' : Dart H, M'.faceOf d₁' = M'.faceOf d₂' → d₁'.tail = Sum.inr w_t → d₂'.tail = Sum.inr w_t → d₁' = d₂') →
      ∀ (d : Dart H) (hd : d.tail = Sum.inr w_t),
        w_t.1 ≠ w_k ∧
        ∃ (h1_exp : G_exp.adj d.1.1.1.1 w_t.1) (h2_exp : G_exp.adj (M'.σ d).1.1.1.1 w_t.1),
          M_exp.σ ⟨((d.1.1.1.1, w_t.1), true), h1_exp⟩ = ⟨(((M'.σ d).1.1.1.1, w_t.1), true), h2_exp⟩ := by
    intro w_t hnotadj_wt hsimple_wt d hd
    have hwt_ne_wk : w_t.1 ≠ w_k := by
      intro h
      have hwk_adj : H.adj v₁ ⟨w_k, hwk_ne_w0⟩ := by
        have h2 : (deleteEdge G u₀ w₀).adj u₂ w_k := hwk_u2
        simpa [H, bicontractW, v₁] using Or.inr h2
      have hwt_eq : w_t = ⟨w_k, hwk_ne_w0⟩ := Subtype.ext h
      exact hnotadj_wt (hwt_eq ▸ hwk_adj)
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
    have hd_u_ne : d.1.1.1 ≠ v₁ := by
      intro h; exact hnotadj_wt (by rw [← h, ← hd_w]; exact d.2)
    have hσd_u_ne : (M'.σ d).1.1.1 ≠ v₁ := by
      intro h; exact hnotadj_wt (by rw [← h, ← hσd_w]; exact (M'.σ d).2)
    have h1_exp : G_exp.adj d.1.1.1.1 w_t.1 := by
      rcases hlift d with ⟨d', hd'_w, _, hd'_u, _⟩
      have h1 := hd'_u hd_u_ne
      have h2 := hd'_w.trans (congrArg Subtype.val hd_w)
      exact h1 ▸ h2 ▸ d'.2
    have h2_exp : G_exp.adj (M'.σ d).1.1.1.1 w_t.1 := by
      rcases hlift (M'.σ d) with ⟨d', hd'_w, _, hd'_u, _⟩
      have h1 := hd'_u hσd_u_ne
      have h2 := hd'_w.trans (congrArg Subtype.val hσd_w)
      exact h1 ▸ h2 ▸ d'.2
    refine ⟨hwt_ne_wk, h1_exp, h2_exp, ?_⟩
    let a_exp : Dart G_exp := ⟨((d.1.1.1.1, w_t.1), true), h1_exp⟩
    have hface_a_rev : M_exp.faceOf a_exp.rev = f_emb (M'.faceOf d.rev) := by
      rcases hlift d.rev with ⟨dr', hdr'_w, hdr'_dir, hdr'_u, hdr'_face⟩
      have hEq : dr' = a_exp.rev := by
        apply Subtype.ext; apply Prod.ext
        · apply Prod.ext
          · exact hdr'_u hd_u_ne
          · exact hdr'_w.trans (congrArg Subtype.val hd_w)
        · exact hdr'_dir.trans (by simp [Dart.rev, hd_dir, a_exp])
      exact hEq ▸ hdr'_face
    have hσa_tail : (M_exp.σ a_exp).tail = Sum.inr w_t.1 := by rw [M_exp.tail_σ]; rfl
    have hσa_dir : (M_exp.σ a_exp).1.2 = true := by
      rcases h : M_exp.σ a_exp with ⟨⟨⟨u, w⟩, b⟩, _⟩; rw [h] at hσa_tail; cases b <;> simp [Dart.tail] at hσa_tail ⊢
    have hσa_w : (M_exp.σ a_exp).1.1.2 = w_t.1 := by
      rcases h : M_exp.σ a_exp with ⟨⟨⟨u, w⟩, b⟩, _⟩; rw [h] at hσa_tail; cases b
      · simp [Dart.tail] at hσa_tail
      · simpa [Dart.tail] using hσa_tail
    have hσa_u_ne_u2 : (M_exp.σ a_exp).1.1.1 ≠ u₂ := by
      intro hu2
      have hadj_u2 : G_exp.adj u₂ w_t.1 := hu2 ▸ hσa_w ▸ (M_exp.σ a_exp).2
      have h1' : (deleteEdge G u₀ w₀).adj u₂ w_t.1 := (hG_exp_iff u₂ w_t.1 (Or.inr hwt_ne_wk)).mp hadj_u2
      exact hnotadj_wt (by simpa [H, bicontractW, v₁] using Or.inr h1')
    have hσa_u_ne_u1 : (M_exp.σ a_exp).1.1.1 ≠ u₁ := by
      intro hu1
      have hadj_u1 : G_exp.adj u₁ w_t.1 := hu1 ▸ hσa_w ▸ (M_exp.σ a_exp).2
      have h1' : (deleteEdge G u₀ w₀).adj u₁ w_t.1 := (hG_exp_iff u₁ w_t.1 (Or.inr hwt_ne_wk)).mp hadj_u1
      exact hnotadj_wt (by simpa [H, bicontractW, v₁] using Or.inl h1')
    have hσa_H_adj : H.adj ⟨(M_exp.σ a_exp).1.1.1, hσa_u_ne_u2⟩ w_t := by
      have h1' : (deleteEdge G u₀ w₀).adj (M_exp.σ a_exp).1.1.1 w_t.1 :=
        (hG_exp_iff _ _ (Or.inr hwt_ne_wk)).mp (hσa_w ▸ (M_exp.σ a_exp).2)
      simp only [H, bicontractW, hσa_u_ne_u1, ↓reduceIte]
      exact h1'
    let c_H : Dart H := ⟨((⟨(M_exp.σ a_exp).1.1.1, hσa_u_ne_u2⟩, w_t), true), hσa_H_adj⟩
    have hface_c : M_exp.faceOf (M_exp.σ a_exp) = f_emb (M'.faceOf c_H) := by
      rcases hlift c_H with ⟨dc', hdc'_w, hdc'_dir, hdc'_u, hdc'_face⟩
      have hne_v1 : c_H.1.1.1 ≠ v₁ := fun h ↦ hσa_u_ne_u1 (congrArg Subtype.val h)
      have hEq : dc' = M_exp.σ a_exp := by
        apply Subtype.ext; apply Prod.ext
        · apply Prod.ext
          · exact hdc'_u hne_v1
          · exact hdc'_w.trans hσa_w.symm
        · exact hdc'_dir.trans hσa_dir.symm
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
    refine ⟨M_del, fun w_t hnotadj_wt hsimple_wt d hd ↦ ?_⟩
    rcases hMexp_σ_pres w_t hnotadj_wt hsimple_wt d hd with ⟨hwt_ne_wk, h1_exp, h2_exp, hσ_exp⟩
    refine ⟨(hiff1 _ _).mp (Or.inl h1_exp), (hiff1 _ _).mp (Or.inl h2_exp), ?_⟩
    have hM1_σ := addEdge_cofacing_sigma_of_tail_ne M_exp hnotadj_exp_wk e1m dk
      (he1m_face.trans hdk_face.symm) he1m_head hdk_head
      ⟨((d.1.1.1.1, w_t.1), true), h1_exp⟩ (by simp [Dart.tail]) (by simp [Dart.tail, hwt_ne_wk])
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
    refine ⟨M_del, fun w_t hnotadj_wt hsimple_wt d hd ↦ ?_⟩
    rcases hMexp_σ_pres w_t hnotadj_wt hsimple_wt d hd with ⟨_, h1_exp, h2_exp, hσ_exp⟩
    refine ⟨(hiff0 _ _).mp h1_exp, (hiff0 _ _).mp h2_exp, ?_⟩
    apply Subtype.ext
    change (M_exp.σ ⟨((d.1.1.1.1, w_t.1), true), h1_exp⟩).1 = _
    exact congrArg Subtype.val hσ_exp


/-- Helper: `inCyclicArc` is preserved under any permutation equivariant map. -/
lemma inCyclicArc_map {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {σ₁ : Equiv.Perm α} {σ₂ : Equiv.Perm β} (f : α → β)
    (hf_inj : Function.Injective f) (hf_σ : ∀ a, f (σ₁ a) = σ₂ (f a))
    {a b x : α} (h : inCyclicArc σ₁ a b x) : inCyclicArc σ₂ (f a) (f b) (f x) := by
  have hiter : ∀ k z, f ((σ₁^[k]) z) = (σ₂^[k]) (f z) := by
    intro k; induction k with
    | zero => intro z; rfl
    | succ k ih => intro z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, hf_σ]
  rcases h with ⟨k, hk, hne⟩
  refine ⟨k, by rw [← hiter, hk], fun j hj hjb ↦ hne j hj (hf_inj (by rw [hiter, hjb]))⟩

/-- Helper: `inCyclicArc` is preserved along an orbit when `σ₂` agrees with `σ₁` on the orbit of `a`. -/
lemma inCyclicArc_orbit_map {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {σ₁ : Equiv.Perm α} {σ₂ : Equiv.Perm β} {P : α → Prop}
    (f : ∀ a, P a → β)
    (hP_σ : ∀ a, P a → P (σ₁ a))
    (hf_inj : ∀ a₁ h₁ a₂ h₂, f a₁ h₁ = f a₂ h₂ → a₁ = a₂)
    (hf_σ : ∀ a (ha : P a), f (σ₁ a) (hP_σ a ha) = σ₂ (f a ha))
    {a b x : α} (ha : P a) (hb : P b) (hx : P x)
    (h : inCyclicArc σ₁ a b x) : inCyclicArc σ₂ (f a ha) (f b hb) (f x hx) := by
  have hP_iter : ∀ k z, P z → P ((σ₁^[k]) z) := by
    intro k; induction k with
    | zero => intro z hz; exact hz
    | succ k ih => intro z hz; rw [Function.iterate_succ_apply']; exact hP_σ _ (ih z hz)
  have hiter : ∀ k z (hz : P z), f ((σ₁^[k]) z) (hP_iter k z hz) = (σ₂^[k]) (f z hz) := by
    intro k; induction k with
    | zero => intro z hz; rfl
    | succ k ih =>
      intro z hz
      simp only [Function.iterate_succ_apply']
      rw [hf_σ _ (hP_iter k z hz), ih z hz]
  rcases h with ⟨k, hk, hne⟩
  refine ⟨k, ?_, fun j hj hjb ↦ hne j hj (hf_inj _ _ _ _ (by rw [hiter j a ha, hjb]))⟩
  have := hiter k a ha
  rw [← this]
  congr 1

/-- **Planar Double-Expansion Theorem (Type 3: `¬ H.adj x y`):**
If `H = bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂` is a brace with `M : SphereBipMap H` and `¬ H.adj x y`,
and BOTH `x` and `y` admit contiguous splits (allowing at most one shared boundary edge at `σ⁻¹ d₂`),
then `deleteEdge G u₀ w₀` admits a `SphereBipMap`, and hence `G` admits a `SphereBipMap`! -/
theorem expandBoth_nonadj_planar
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (M : SphereBipMap (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hnotadj : ¬ (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩)
    -- Contiguous split at y = ⟨w₁, hdegU.1⟩:
    (d₁y d₂y : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hd1y_tail : d₁y.tail = Sum.inr ⟨w₁, hdegU.1⟩)
    (hd2y_tail : d₂y.tail = Sum.inr ⟨w₁, hdegU.1⟩)
    (hd12y_ne : d₁y ≠ d₂y)
    (huk_w2 : G.adj (M.σ.symm d₂y).1.1.1.1.1 w₂.1)
    (hsplit_w2 : ∀ u (hu2 : u ≠ u₂) (hu0 : u ≠ u₀), G.adj u w₂.1 →
      ∃ (ha : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj ⟨⟨u, hu2⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩ ⟨w₁, hdegU.1⟩),
        inCyclicArc M.σ d₁y d₂y ⟨((⟨⟨u, hu2⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩, ⟨w₁, hdegU.1⟩), true), ha⟩)
    (hsplit_w1 : ∀ u (hu2 : u ≠ u₂) (hu0 : u ≠ u₀), G.adj u w₁.1 →
      u ≠ (M.σ.symm d₂y).1.1.1.1.1 →
      ∃ (ha : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj ⟨⟨u, hu2⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩ ⟨w₁, hdegU.1⟩),
        inCyclicArc M.σ d₂y d₁y ⟨((⟨⟨u, hu2⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩, ⟨w₁, hdegU.1⟩), true), ha⟩)
    -- Contiguous split at x = ⟨⟨u₁, hdegW.1⟩, _⟩:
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
    Nonempty (SphereBipMap G) := by
  classical
  let G_del := deleteEdge G u₀ w₀
  let G₁ := bicontractW G_del w₀ u₁ u₂
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  have hu01 : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
  have hcardH : 4 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    bicBoth_card_U_ge_four h5 hGbr hpf hadj hdegW hdegU hHbr
  have hcardW1 : 4 ≤ Fintype.card {w : W // w ≠ w₀} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, ← hGbr.1]; omega
  have hex_wa : ∃ w_a : {w : W // w ≠ w₀}, w_a ≠ w₁ ∧ w_a ≠ w₂ := by
    have hlt : ({w₁, w₂} : Finset {w : W // w ≠ w₀}).card < (Finset.univ : Finset {w : W // w ≠ w₀}).card := by
      have h1 : ({w₁, w₂} : Finset {w : W // w ≠ w₀}).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ]; omega
    obtain ⟨w_a, _, hmem⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨w_a, by simpa [Finset.mem_insert, Finset.mem_singleton] using hmem⟩
  rcases hex_wa with ⟨w_a, hwa1, hwa2⟩
  let G₁_aug : BipGraph {w : W // w ≠ w₀} {u : U // u ≠ u₂} := addEdge G₁.dual w_a ⟨u₀, hu₀⟩
  have hdel_G1_iff : ∀ w u, (deleteEdge G₁_aug w_a ⟨u₀, hu₀⟩).adj w u ↔ G₁.dual.adj w u := by
    intro w u
    simp only [G₁_aug, deleteEdge, addEdge]
    constructor
    · rintro ⟨h | ⟨rfl, rfl⟩, hne⟩
      · exact h
      · exact False.elim (hne ⟨rfl, rfl⟩)
    · intro h
      refine ⟨Or.inl h, fun ⟨hw, hu⟩ ↦ ?_⟩
      rw [hw, hu] at h
      have := (hdegU.2 w_a).mp h
      exact this.elim hwa1 hwa2
  have hdegW_G1 : HasDegTwoW (deleteEdge G₁_aug w_a ⟨u₀, hu₀⟩) ⟨u₀, hu₀⟩ w₁ w₂ := by
    refine ⟨hdegU.1, fun w ↦ (hdel_G1_iff w ⟨u₀, hu₀⟩).trans (hdegU.2 w)⟩
  have hHdual_iff : ∀ w u, H.dual.adj w u ↔
      (bicontractW (deleteEdge G₁_aug w_a ⟨u₀, hu₀⟩) ⟨u₀, hu₀⟩ w₁ w₂).adj w u := by
    intro w u
    by_cases hw : w.1 = w₁
    · simp only [BipGraph.dual, H, bicBothGraph, bicontractU, bicontractW, hw, ↓reduceIte, hdel_G1_iff]
      rfl
    · simp only [BipGraph.dual, H, bicBothGraph, bicontractU, bicontractW, hw, ↓reduceIte, hdel_G1_iff]
      rfl
  let M_Hd : SphereBipMap (bicontractW (deleteEdge G₁_aug w_a ⟨u₀, hu₀⟩) ⟨u₀, hu₀⟩ w₁ w₂) :=
    sphereBipMap_of_adj_iff M.dual hHdual_iff
  let toHd : Dart H → Dart (bicontractW (deleteEdge G₁_aug w_a ⟨u₀, hu₀⟩) ⟨u₀, hu₀⟩ w₁ w₂) :=
    fun d ↦ ⟨((d.1.1.2, d.1.1.1), !d.1.2), (hHdual_iff _ _).mp d.2⟩
  have htoHd_inj : Function.Injective toHd := by
    intro a b h
    have h1 := congrArg (fun z : Dart _ ↦ z.1) h
    rcases a with ⟨⟨⟨ua, wa⟩, ba⟩, _⟩; rcases b with ⟨⟨⟨ub, wb⟩, bb⟩, _⟩
    simp only [toHd, Prod.mk.injEq] at h1
    rcases h1 with ⟨⟨hw, hu⟩, hb⟩
    exact Subtype.ext (Prod.ext (Prod.ext hu hw) (by cases ba <;> cases bb <;> simp_all))
  have htoHd_σ : ∀ d : Dart H, toHd (M.σ d) = M_Hd.σ (toHd d) := fun d ↦ by
    apply Subtype.ext; simp [toHd, M_Hd, sphereBipMap_of_adj_iff, SphereBipMap.ofIso, SphereBipMap.dual]
  have htoHd_symm : ∀ d : Dart H, toHd (M.σ.symm d) = M_Hd.σ.symm (toHd d) := fun d ↦ by
    apply M_Hd.σ.injective; rw [← htoHd_σ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hd1y_tail' : (toHd d₁y).tail = Sum.inl y := by
    rcases d₁y with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simp [Dart.tail, toHd] at hd1y_tail ⊢; exact hd1y_tail
  have hd2y_tail' : (toHd d₂y).tail = Sum.inl y := by
    rcases d₂y with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simp [Dart.tail, toHd] at hd2y_tail ⊢; exact hd2y_tail
  have hnot_u1w2 : ¬ G.adj u₁ w₂.1 := fun h ↦ hnotadj ((bicBoth_adj_iff hdegW x y).mpr (by
    simp only [x, y, ↓reduceIte]; tauto))
  have hnot_u2w2 : ¬ G.adj u₂ w₂.1 := fun h ↦ hnotadj ((bicBoth_adj_iff hdegW x y).mpr (by
    simp only [x, y, ↓reduceIte]; tauto))
  have hnot_u1w1 : ¬ G.adj u₁ w₁.1 := fun h ↦ hnotadj ((bicBoth_adj_iff hdegW x y).mpr (by
    simp only [x, y, ↓reduceIte]; tauto))
  have hnot_u2w1 : ¬ G.adj u₂ w₁.1 := fun h ↦ hnotadj ((bicBoth_adj_iff hdegW x y).mpr (by
    simp only [x, y, ↓reduceIte]; tauto))
  have hwk_w2' : (deleteEdge G₁_aug w_a ⟨u₀, hu₀⟩).adj w₂ (M_Hd.σ.symm (toHd d₂y)).1.1.2.1 := by
    rw [← htoHd_symm, hdel_G1_iff]
    change G₁.adj (M.σ.symm d₂y).1.1.1.1 w₂
    have hu_ne_u1 : (M.σ.symm d₂y).1.1.1.1.1 ≠ u₁ := fun h ↦ hnot_u1w2 (h ▸ huk_w2)
    have hu_ne_u0 : (M.σ.symm d₂y).1.1.1.1.1 ≠ u₀ := fun h ↦ (M.σ.symm d₂y).1.1.1.2 (Subtype.ext h)
    simp only [G₁, bicontractW, hu_ne_u1, ↓reduceIte, G_del, deleteEdge]
    exact ⟨huk_w2, fun ⟨he, _⟩ ↦ hu_ne_u0 he⟩
  have hsplit_w2' : ∀ u (hu : u ≠ ⟨u₀, hu₀⟩), (deleteEdge G₁_aug w_a ⟨u₀, hu₀⟩).adj w₂ u →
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
  have hsplit_w1' : ∀ u (hu : u ≠ ⟨u₀, hu₀⟩), (deleteEdge G₁_aug w_a ⟨u₀, hu₀⟩).adj w₁ u →
      u ≠ (M_Hd.σ.symm (toHd d₂y)).1.1.2.1 →
      ∃ (ha : (bicontractW (deleteEdge G₁_aug w_a ⟨u₀, hu₀⟩) ⟨u₀, hu₀⟩ w₁ w₂).adj y ⟨u, hu⟩),
        inCyclicArc M_Hd.σ (toHd d₂y) (toHd d₁y) ⟨((y, ⟨u, hu⟩), false), ha⟩ := by
    intro u hu hadj_w1 hu_ne
    rw [hdel_G1_iff] at hadj_w1
    have hu_ne_u0 : u.1 ≠ u₀ := fun h ↦ hu (Subtype.ext h)
    have hGu : G.adj u.1 w₁.1 := by
      change G₁.adj u w₁ at hadj_w1
      by_cases hu1 : u.1 = u₁
      · simp only [G₁, bicontractW, hu1, ↓reduceIte, G_del, deleteEdge] at hadj_w1
        exact hadj_w1.elim (fun h ↦ False.elim (hnot_u1w1 h.1)) (fun h ↦ False.elim (hnot_u2w1 h.1))
      · simp only [G₁, bicontractW, hu1, ↓reduceIte, G_del, deleteEdge] at hadj_w1
        exact hadj_w1.1
    have hu_ne' : u.1 ≠ (M.σ.symm d₂y).1.1.1.1.1 := by
      intro h; apply hu_ne; rw [← htoHd_symm]; exact Subtype.ext h
    rcases hsplit_w1 u.1 u.2 hu_ne_u0 hGu hu_ne' with ⟨haH, harc⟩
    refine ⟨(hHdual_iff _ _).mp haH, ?_⟩
    exact inCyclicArc_map toHd htoHd_inj htoHd_σ harc
  rcases exists_sphereBipMap_expandU_del hdegW_G1 M_Hd (toHd d₁y) (toHd d₂y) hd1y_tail' hd2y_tail'
      (fun h ↦ hd12y_ne (htoHd_inj h)) hwk_w2' hsplit_w2' hsplit_w1' with
    ⟨M_G1_del, hσ_pres_G1⟩
  let M₁ : SphereBipMap G₁ := (sphereBipMap_of_adj_iff M_G1_del hdel_G1_iff).dual
  have hnotadj_Hd : ¬ (bicontractW (deleteEdge G₁_aug w_a ⟨u₀, hu₀⟩) ⟨u₀, hu₀⟩ w₁ w₂).adj y x :=
    fun h ↦ hnotadj ((hHdual_iff y x).mpr h)
  have hsimple_x : ∀ d₁' d₂' : Dart (bicontractW (deleteEdge G₁_aug w_a ⟨u₀, hu₀⟩) ⟨u₀, hu₀⟩ w₁ w₂),
      M_Hd.faceOf d₁' = M_Hd.faceOf d₂' → d₁'.tail = Sum.inr x → d₂'.tail = Sum.inr x → d₁' = d₂' := by
    have hHbr' : (bicontractW (deleteEdge G₁_aug w_a ⟨u₀, hu₀⟩) ⟨u₀, hu₀⟩ w₁ w₂).IsBrace := by
      have hiso : H.dual.Iso (bicontractW (deleteEdge G₁_aug w_a ⟨u₀, hu₀⟩) ⟨u₀, hu₀⟩ w₁ w₂) :=
        ⟨Equiv.refl _, Equiv.refl _, fun w u ↦ (hHdual_iff w u).symm⟩
      exact isBrace_of_iso hiso (isBrace_dual hHbr)
    have hcardW_H : 4 ≤ Fintype.card {w : {w : W // w ≠ w₀} // w ≠ w₂} := by
      rw [hHbr'.1]; exact hcardH
    have hH2 : IsBip2Connected (bicontractW (deleteEdge G₁_aug w_a ⟨u₀, hu₀⟩) ⟨u₀, hu₀⟩ w₁ w₂) :=
      isBip2Connected_of_strictHall (strictHall_of_isBrace hHbr' hcardW_H) (by omega)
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
    rcases hσ_pres_G1 x hnotadj_Hd hsimple_x (toHd d) hto_tail with ⟨h1, _, _⟩
    exact (hdel_G1_iff _ _).mp h1
  let liftX : ∀ d : Dart H, atX d → Dart G₁ :=
    fun d hd ↦ ⟨((⟨u₁, hdegW.1⟩, d.1.1.2.1), false), hatX_adj d hd⟩
  have hliftX_inj : ∀ d₁ h₁ d₂ h₂, liftX d₁ h₁ = liftX d₂ h₂ → d₁ = d₂ := by
    intro d₁ h₁ d₂ h₂ heq
    have hw : d₁.1.1.2.1 = d₂.1.1.2.1 := congrArg (fun z : Dart G₁ ↦ z.1.1.2) heq
    have hd1_u : d₁.1.1.1 = x := by
      rcases d₁ with ⟨⟨⟨u, w⟩, b⟩, _⟩
      cases b
      · simpa [atX, Dart.tail] using h₁
      · simp [atX, Dart.tail] at h₁
    have hd2_u : d₂.1.1.1 = x := by
      rcases d₂ with ⟨⟨⟨u, w⟩, b⟩, _⟩
      cases b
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
    rcases hσ_pres_G1 x hnotadj_Hd hsimple_x (toHd d) hto_tail with ⟨h1, h2, hσeq⟩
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
  rcases exists_sphereBipMap_expandU_del hdegW M₁ (liftX d₁x hd1x_tail) (liftX d₂x hd2x_tail)
      rfl rfl (fun h ↦ hd12x_ne (hliftX_inj d₁x hd1x_tail d₂x hd2x_tail h)) hwk_u2' hsplit_u2' hsplit_u1' with
    ⟨M_del, _⟩
  exact sphereBipMap_of_deleteEdge_sphereBipMap (by omega) hpf hadj hGbr M_del

end CaseBFoundations


section Case6K33

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- **K_{3,3} killer for Case 6 `H36b`:**
Given a cycle `(uC, wC)` of length `2n` (`2 ≤ t < n`) in `G` with `u₀, u₁, u₂, w₀, w₁, w₂`
attached as in `H36b`, and two disjoint alternating paths `L₁ : u₁ → wC q` (`1 ≤ q < t`)
and `L₂ : u₂ → wC (p % n)` (`t < p ≤ n`), `G` is NOT Pfaffian! -/
theorem not_pfaffian_bicBoth_H36b {G : BipGraph U W}
    (hpf : HasBipartitePfaffianSigning G)
    (u₀ u₁ u₂ : U) (w₀ w₁ w₂ : W)
    (hu01 : u₀ ≠ u₁) (hu02 : u₀ ≠ u₂) (hu12 : u₁ ≠ u₂)
    (hadj10 : G.adj u₁ w₀) (hadj20 : G.adj u₂ w₀)
    (hadj01 : G.adj u₀ w₁) (hadj02 : G.adj u₀ w₂)
    (n : ℕ) (hn : 3 ≤ n) (t : ℕ) (ht2 : 2 ≤ t) (htn : t < n)
    (uC : Fin n → U) (wC : Fin n → W)
    (huC_inj : Function.Injective uC) (hwC_inj : Function.Injective wC)
    (huC_ne : ∀ r : Fin n, 1 ≤ r.val → uC r ≠ u₀ ∧ uC r ≠ u₁ ∧ uC r ≠ u₂)
    (hwC_ne : ∀ r : Fin n, r.val ≠ t → wC r ≠ w₀ ∧ wC r ≠ w₁ ∧ wC r ≠ w₂)
    (pmG : U ≃ W) (hpmG : ∀ u, G.adj u (pmG u))
    (hpm0 : pmG u₀ = w₀) (hpm1 : pmG u₁ = wC ⟨0, by omega⟩) (hpm2 : pmG u₂ = wC ⟨1, by omega⟩)
    (hpmQ : ∀ (r : Fin n) (_ : 1 ≤ r.val) (_ : r.val + 1 < t), pmG (uC r) = wC ⟨r.val + 1, by omega⟩)
    (hpmTm1 : pmG (uC ⟨t - 1, by omega⟩) = w₁)
    (hpmT : pmG (uC ⟨t, by omega⟩) = w₂)
    (hpmP : ∀ r : Fin n, t < r.val → pmG (uC r) = wC r)
    (hadjQ : ∀ r : Fin n, 1 ≤ r.val → r.val < t → G.adj (uC r) (wC r))
    (hadjP : ∀ r : Fin n, t ≤ r.val → G.adj (uC r) (wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by (try dsimp); omega)⟩))
    (q p : ℕ) (hq1 : 1 ≤ q) (hqt : q < t) (htp : t < p) (hpn : p ≤ n)
    (L₁ L₂ : List U)
    (hL₁ : AltChain G pmG u₁ (wC ⟨q, by omega⟩) L₁)
    (hL₂ : AltChain G pmG u₂ (wC ⟨p % n, Nat.mod_lt _ (by (try dsimp); omega)⟩) L₂)
    (hL₁_ne : ∀ v ∈ L₁, v ≠ u₀ ∧ v ≠ u₁ ∧ v ≠ u₂)
    (hL₂_ne : ∀ v ∈ L₂, v ≠ u₀ ∧ v ≠ u₁ ∧ v ≠ u₂)
    (hL₁_notC : ∀ v ∈ L₁, ∀ r : Fin n, 1 ≤ r.val → v ≠ uC r)
    (hL₂_notC : ∀ v ∈ L₂, ∀ r : Fin n, 1 ≤ r.val → v ≠ uC r)
    (hL12_disj : ∀ v ∈ L₁, v ∉ L₂) :
    False := by
  classical
  let fq : Fin n := ⟨q, by omega⟩
  let fp : Fin n := ⟨p % n, Nat.mod_lt _ (by (try dsimp); omega)⟩
  have hfp_ne_t : fp.val ≠ t := by
    dsimp [fp]
    by_cases hpe : p = n
    · rw [hpe, Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (by (try dsimp); omega)]; omega
  have hfq_ne_t : fq.val ≠ t := by dsimp [fq]; omega
  have hfp_ne_fq : fp ≠ fq := by
    intro h; have hv := congrArg Fin.val h; dsimp [fp, fq] at hv
    by_cases hpe : p = n
    · rw [hpe, Nat.mod_self] at hv; omega
    · rw [Nat.mod_eq_of_lt (by (try dsimp); omega)] at hv; omega
  let fU : Fin 3 → U := fun a ↦ if a = 0 then u₀ else if a = 1 then u₁ else u₂
  let fW : Fin 3 → W := fun b ↦ if b = 0 then w₀ else if b = 1 then wC fp else wC fq
  have hfU_inj : Function.Injective fU := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [fU] at hab ⊢
    all_goals first | exact absurd hab hu01 | exact absurd hab hu02 | exact absurd hab hu12
                    | exact absurd hab.symm hu01 | exact absurd hab.symm hu02 | exact absurd hab.symm hu12
  have hfW_inj : Function.Injective fW := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [fW] at hab ⊢
    all_goals first
      | exact absurd hab.symm (hwC_ne fp hfp_ne_t).1
      | exact absurd hab.symm (hwC_ne fq hfq_ne_t).1
      | exact absurd hab (hwC_ne fp hfp_ne_t).1
      | exact absurd hab (hwC_ne fq hfq_ne_t).1
      | exact absurd (hwC_inj hab) hfp_ne_fq
      | exact absurd (hwC_inj hab.symm) hfp_ne_fq
  -- MatchedChain M0 (u₀ ↔ w₀): []
  -- MatchedChain M1 (u₁ ↔ wC fp): [uC (n-1), uC (n-2), ..., uC p]
  let M1 : List U := (List.finRange (n - p)).map (fun k ↦ uC ⟨n - 1 - k.val, by omega⟩)
  have hM1 : MatchedChain G pmG u₁ (wC fp) M1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (List.nodup_finRange _).map (fun a b h ↦ Fin.ext (by
        have := congrArg Fin.val (huC_inj h); dsimp at this; omega))
    · intro hlen
      have hpe : p = n := by simp [M1] at hlen; omega
      have hfp0 : fp = ⟨0, by omega⟩ := Fin.ext (by dsimp [fp]; rw [hpe, Nat.mod_self])
      rw [hfp0]; exact hpm1
    · intro hne
      have hpn' : p < n := by simp [M1] at hne; omega
      simp only [M1, List.getElem_map, List.getElem_finRange, Fin.val_cast, Nat.sub_zero, hpm1]
      have h1 := hadjP ⟨n - 1, by omega⟩ (by (try dsimp); omega)
      have hmod : (n - 1 + 1) % n = 0 := by rw [show n - 1 + 1 = n by omega, Nat.mod_self]
      convert h1 using 2; exact Fin.ext hmod.symm
    · intro k hk
      simp only [M1, List.length_map, List.length_finRange] at hk
      simp only [M1, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      rw [hpmP ⟨n - 1 - k, by omega⟩ (by (try dsimp); omega)]
      have h1 := hadjP ⟨n - 1 - (k + 1), by omega⟩ (by (try dsimp); omega)
      have hmod : (n - 1 - (k + 1) + 1) % n = n - 1 - k := by
        rw [show n - 1 - (k + 1) + 1 = n - 1 - k by omega, Nat.mod_eq_of_lt (by (try dsimp); omega)]
      convert h1 using 2; exact Fin.ext hmod.symm
    · intro hne
      have hpn' : p < n := by simp [M1] at hne; omega
      simp only [M1, List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      rw [hpmP ⟨n - 1 - (n - p - 1), by omega⟩ (by (try dsimp); omega)]
      congr 1; apply Fin.ext; dsimp [fp]; rw [Nat.mod_eq_of_lt hpn']; omega
  -- MatchedChain M2 (u₂ ↔ wC fq): [uC 1, uC 2, ..., uC (q-1)]
  let M2 : List U := (List.finRange (q - 1)).map (fun k ↦ uC ⟨1 + k.val, by omega⟩)
  have hM2 : MatchedChain G pmG u₂ (wC fq) M2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (List.nodup_finRange _).map (fun a b h ↦ Fin.ext (by
        have := congrArg Fin.val (huC_inj h); dsimp at this; omega))
    · intro hlen
      have hqeq : q = 1 := by simp [M2] at hlen; omega
      have hfq1 : fq = ⟨1, by omega⟩ := Fin.ext (by dsimp [fq]; exact hqeq)
      rw [hfq1]; exact hpm2
    · intro hne
      have hqgt : 1 < q := by simp [M2] at hne; omega
      simp only [M2, List.getElem_map, List.getElem_finRange, Fin.val_cast, Nat.add_zero, hpm2]
      exact hadjQ ⟨1, by omega⟩ (by (try dsimp); omega) (by (try dsimp); omega)
    · intro k hk
      simp only [M2, List.length_map, List.length_finRange] at hk
      simp only [M2, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      rw [hpmQ ⟨1 + k, by omega⟩ (by (try dsimp); omega) (by (try dsimp); omega)]
      have h1 := hadjQ ⟨1 + (k + 1), by omega⟩ (by (try dsimp); omega) (by (try dsimp); omega)
      convert h1 using 2
    · intro hne
      have hqgt : 1 < q := by simp [M2] at hne; omega
      simp only [M2, List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      rw [hpmQ ⟨1 + (q - 1 - 1), by omega⟩ (by (try dsimp); omega) (by (try dsimp); omega)]
      congr 1; apply Fin.ext; dsimp [fq]; omega
  -- AltChain L01 (u₀ → wC fp): [uC t, uC (t+1), ..., uC (p-1)]
  let L01 : List U := (List.finRange (p - t)).map (fun k ↦ uC ⟨t + k.val, by omega⟩)
  have hL01 : AltChain G pmG u₀ (wC fp) L01 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (List.nodup_finRange _).map (fun a b h ↦ Fin.ext (by
        have := congrArg Fin.val (huC_inj h); dsimp at this; omega))
    · intro hlen; simp [L01] at hlen; omega
    · intro _
      simp only [L01, List.getElem_map, List.getElem_finRange, Fin.val_cast, Nat.add_zero, hpmT]
      exact hadj02
    · intro k hk
      simp only [L01, List.length_map, List.length_finRange] at hk
      simp only [L01, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      rw [hpmP ⟨t + (k + 1), by omega⟩ (by (try dsimp); omega)]
      have h1 := hadjP ⟨t + k, by omega⟩ (by (try dsimp); omega)
      have hmod : (t + k + 1) % n = t + (k + 1) := by
        rw [show t + k + 1 = t + (k + 1) by omega, Nat.mod_eq_of_lt (by (try dsimp); omega)]
      convert h1 using 2; exact Fin.ext hmod.symm
    · intro _
      simp only [L01, List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      have h1 := hadjP ⟨t + (p - t - 1), by omega⟩ (by (try dsimp); omega)
      have hmod : (t + (p - t - 1) + 1) % n = p % n := by
        rw [show t + (p - t - 1) + 1 = p by omega]
      convert h1 using 2; exact Fin.ext hmod.symm
  -- AltChain L02 (u₀ → wC fq): [uC (t-1), uC (t-2), ..., uC q]
  let L02 : List U := (List.finRange (t - q)).map (fun k ↦ uC ⟨t - 1 - k.val, by omega⟩)
  have hL02 : AltChain G pmG u₀ (wC fq) L02 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (List.nodup_finRange _).map (fun a b h ↦ Fin.ext (by
        have := congrArg Fin.val (huC_inj h); dsimp at this; omega))
    · intro hlen; simp [L02] at hlen; omega
    · intro _
      simp only [L02, List.getElem_map, List.getElem_finRange, Fin.val_cast, Nat.sub_zero, hpmTm1]
      exact hadj01
    · intro k hk
      simp only [L02, List.length_map, List.length_finRange] at hk
      simp only [L02, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      rw [hpmQ ⟨t - 1 - (k + 1), by omega⟩ (by (try dsimp); omega) (by (try dsimp); omega)]
      have h1 := hadjQ ⟨t - 1 - k, by omega⟩ (by (try dsimp); omega) (by (try dsimp); omega)
      convert h1 using 2; exact Fin.ext (by (try dsimp); omega)
    · intro _
      simp only [L02, List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      have h1 := hadjQ ⟨t - 1 - (t - q - 1), by omega⟩ (by (try dsimp); omega) (by (try dsimp); omega)
      convert h1 using 2; exact Fin.ext (by dsimp [fq]; omega)
  -- Helper membership bounds for the 4 cycle-segment lists:
  have hM1_mem : ∀ u ∈ M1, ∃ r : Fin n, u = uC r ∧ p ≤ r.val := by
    intro u hu; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hu; exact ⟨⟨n - 1 - k.val, by omega⟩, rfl, by dsimp; omega⟩
  have hM2_mem : ∀ u ∈ M2, ∃ r : Fin n, u = uC r ∧ 1 ≤ r.val ∧ r.val < q := by
    intro u hu; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hu; exact ⟨⟨1 + k.val, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩
  have hL01_mem : ∀ u ∈ L01, ∃ r : Fin n, u = uC r ∧ t ≤ r.val ∧ r.val < p := by
    intro u hu; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hu; exact ⟨⟨t + k.val, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩
  have hL02_mem : ∀ u ∈ L02, ∃ r : Fin n, u = uC r ∧ q ≤ r.val ∧ r.val < t := by
    intro u hu; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hu; exact ⟨⟨t - 1 - k.val, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩
  -- Assemble M_int and Ls for not_pfaffian_of_k33_bisubdivision!
  let M_int : Fin 3 → List U := fun i ↦ if i = 0 then [] else if i = 1 then M1 else M2
  let Ls : Fin 3 → Fin 3 → List U := fun i j ↦
    if i = 0 then (if j = 1 then L01 else L02)
    else if i = 1 then (if j = 0 then [] else L₁)
    else (if j = 0 then [] else L₂)
  have hnot_range_of_ne : ∀ u, (u ≠ u₀ ∧ u ≠ u₁ ∧ u ≠ u₂) → u ∉ Set.range fU := by
    intro u ⟨h0, h1, h2⟩ ⟨a, ha⟩
    fin_cases a <;> simp [fU] at ha
    · exact h0 ha.symm
    · exact h1 ha.symm
    · exact h2 ha.symm
  exact not_pfaffian_of_k33_bisubdivision
    ((M_int 0).length + (M_int 1).length + (M_int 2).length)
    hpf pmG hpmG fU fW hfU_inj hfW_inj M_int
    (fun i ↦ by
      fin_cases i
      · change MatchedChain G pmG u₀ w₀ []
        exact ⟨List.nodup_nil, fun _ ↦ hpm0, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · exact hM1
      · exact hM2)
    Ls
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
      · exact hL01
      · exact hL02
      · change AltChain G pmG u₁ w₀ []
        exact ⟨List.nodup_nil, fun _ ↦ hadj10, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · exact hL₁
      · change AltChain G pmG u₂ w₀ []
        exact ⟨List.nodup_nil, fun _ ↦ hadj20, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · exact hL₂)
    (fun i u hu ↦ by
      fin_cases i <;> simp [M_int] at hu
      · rcases hM1_mem u hu with ⟨r, rfl, hr⟩; exact hnot_range_of_ne _ (huC_ne r (by (try dsimp); omega))
      · rcases hM2_mem u hu with ⟨r, rfl, hr, _⟩; exact hnot_range_of_ne _ (huC_ne r hr))
    (fun i j hij u hu ↦ by
      fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;>
        simp [Ls] at hu
      · rcases hL01_mem u hu with ⟨r, rfl, hr, _⟩; exact hnot_range_of_ne _ (huC_ne r (by (try dsimp); omega))
      · rcases hL02_mem u hu with ⟨r, rfl, hr, _⟩; exact hnot_range_of_ne _ (huC_ne r (by (try dsimp); omega))
      · exact hnot_range_of_ne _ (hL₁_ne u hu)
      · exact hnot_range_of_ne _ (hL₂_ne u hu))
    (fun i₁ i₂ hne u hu1 hu2 ↦ by
      fin_cases i₁ <;> fin_cases i₂ <;> simp only [ne_eq, not_true_eq_false] at hne <;>
        simp [M_int] at hu1 hu2
      · rcases hM1_mem u hu1 with ⟨r1, rfl, hr1⟩; rcases hM2_mem _ hu2 with ⟨r2, heq, _, hr2⟩
        have := congrArg Fin.val (huC_inj heq); omega
      · rcases hM2_mem u hu1 with ⟨r1, rfl, _, hr1⟩; rcases hM1_mem _ hu2 with ⟨r2, heq, hr2⟩
        have := congrArg Fin.val (huC_inj heq); omega)
    (fun i₁ i₂ j₂ hne u hu1 hu2 ↦ by
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> simp only [ne_eq, not_true_eq_false] at hne <;>
        simp [M_int, Ls] at hu1 hu2
      · rcases hM1_mem u hu1 with ⟨r1, rfl, hr1⟩; rcases hL01_mem _ hu2 with ⟨r2, heq, _, hr2⟩
        have := congrArg Fin.val (huC_inj heq); omega
      · rcases hM1_mem u hu1 with ⟨r1, rfl, hr1⟩; rcases hL02_mem _ hu2 with ⟨r2, heq, _, hr2⟩
        have := congrArg Fin.val (huC_inj heq); omega
      · rcases hM1_mem u hu1 with ⟨r1, rfl, hr1⟩; exact hL₁_notC _ hu2 r1 (by (try dsimp); omega) rfl
      · rcases hM1_mem u hu1 with ⟨r1, rfl, hr1⟩; exact hL₂_notC _ hu2 r1 (by (try dsimp); omega) rfl
      · rcases hM2_mem u hu1 with ⟨r1, rfl, _, hr1⟩; rcases hL01_mem _ hu2 with ⟨r2, heq, hr2, _⟩
        have := congrArg Fin.val (huC_inj heq); omega
      · rcases hM2_mem u hu1 with ⟨r1, rfl, _, hr1⟩; rcases hL02_mem _ hu2 with ⟨r2, heq, hr2, _⟩
        have := congrArg Fin.val (huC_inj heq); omega
      · rcases hM2_mem u hu1 with ⟨r1, rfl, hr1, _⟩; exact hL₁_notC _ hu2 r1 hr1 rfl
      · rcases hM2_mem u hu1 with ⟨r1, rfl, hr1, _⟩; exact hL₂_notC _ hu2 r1 hr1 rfl)
    (fun i₁ j₁ i₂ j₂ h1 h2 hpair u hu1 hu2 ↦ by
      fin_cases i₁ <;> fin_cases j₁ <;> simp only [ne_eq, not_true_eq_false] at h1 <;>
        fin_cases i₂ <;> fin_cases j₂ <;> simp only [ne_eq, not_true_eq_false] at h2 <;>
        simp only [ne_eq, Prod.mk.injEq, not_true_eq_false] at hpair <;>
        simp [Ls] at hu1 hu2
      · rcases hL01_mem u hu1 with ⟨r1, rfl, hr1, _⟩; rcases hL02_mem _ hu2 with ⟨r2, heq, _, hr2⟩
        have := congrArg Fin.val (huC_inj heq); omega
      · rcases hL01_mem u hu1 with ⟨r1, rfl, hr1, _⟩; exact hL₁_notC _ hu2 r1 (by (try dsimp); omega) rfl
      · rcases hL01_mem u hu1 with ⟨r1, rfl, hr1, _⟩; exact hL₂_notC _ hu2 r1 (by (try dsimp); omega) rfl
      · rcases hL02_mem u hu1 with ⟨r1, rfl, _, hr1⟩; rcases hL01_mem _ hu2 with ⟨r2, heq, hr2, _⟩
        have := congrArg Fin.val (huC_inj heq); omega
      · rcases hL02_mem u hu1 with ⟨r1, rfl, hr1, _⟩; exact hL₁_notC _ hu2 r1 (by (try dsimp); omega) rfl
      · rcases hL02_mem u hu1 with ⟨r1, rfl, hr1, _⟩; exact hL₂_notC _ hu2 r1 (by (try dsimp); omega) rfl
      · rcases hL01_mem u hu2 with ⟨r2, rfl, hr2, _⟩; exact hL₁_notC _ hu1 r2 (by (try dsimp); omega) rfl
      · rcases hL02_mem u hu2 with ⟨r2, rfl, hr2, _⟩; exact hL₁_notC _ hu1 r2 (by (try dsimp); omega) rfl
      · exact hL12_disj u hu1 hu2
      · rcases hL01_mem u hu2 with ⟨r2, rfl, hr2, _⟩; exact hL₂_notC _ hu1 r2 (by (try dsimp); omega) rfl
      · rcases hL02_mem u hu2 with ⟨r2, rfl, hr2, _⟩; exact hL₂_notC _ hu1 r2 (by (try dsimp); omega) rfl
      · exact hL12_disj u hu2 hu1)
    rfl

/-- **K_{3,3} killer for Case 6 `H36a`:**
Same cycle `(uC, wC)` as `H36b`, except `u₁` is adjacent to `wC 1` (instead of `u₂`),
`M2_L1` is a `MatchedChain G pmG u₂ (wC q)` (flipped along `L₁`), and `L₂` is an
`AltChain G pmG u₂ (wC (p % n))`! -/
theorem not_pfaffian_bicBoth_H36a {G : BipGraph U W}
    (hpf : HasBipartitePfaffianSigning G)
    (u₀ u₁ u₂ : U) (w₀ w₁ w₂ : W)
    (hu01 : u₀ ≠ u₁) (hu02 : u₀ ≠ u₂) (hu12 : u₁ ≠ u₂)
    (hadj10 : G.adj u₁ w₀) (hadj20 : G.adj u₂ w₀)
    (hadj01 : G.adj u₀ w₁) (hadj02 : G.adj u₀ w₂)
    (n : ℕ) (hn : 3 ≤ n) (t : ℕ) (ht2 : 2 ≤ t) (htn : t < n)
    (uC : Fin n → U) (wC : Fin n → W)
    (hadj1w1 : G.adj u₁ (wC ⟨1, by omega⟩))
    (huC_inj : Function.Injective uC) (hwC_inj : Function.Injective wC)
    (huC_ne : ∀ r : Fin n, 1 ≤ r.val → uC r ≠ u₀ ∧ uC r ≠ u₁ ∧ uC r ≠ u₂)
    (hwC_ne : ∀ r : Fin n, r.val ≠ t → wC r ≠ w₀ ∧ wC r ≠ w₁ ∧ wC r ≠ w₂)
    (q p : ℕ) (hq1 : 1 ≤ q) (hqt : q < t) (htp : t < p) (hpn : p ≤ n)
    (pmG : U ≃ W) (hpmG : ∀ u, G.adj u (pmG u))
    (hpm0 : pmG u₀ = w₀) (hpm1 : pmG u₁ = wC ⟨0, by omega⟩)
    (hpmQ_lo : ∀ r : Fin n, 1 ≤ r.val → r.val < q → pmG (uC r) = wC r)
    (hpmQ_hi : ∀ (r : Fin n) (_ : q ≤ r.val) (_ : r.val + 1 < t), pmG (uC r) = wC ⟨r.val + 1, by omega⟩)
    (hpmTm1 : pmG (uC ⟨t - 1, by omega⟩) = w₁)
    (hpmT : pmG (uC ⟨t, by omega⟩) = w₂)
    (hpmP : ∀ r : Fin n, t < r.val → pmG (uC r) = wC r)
    (hadjQ_lo : ∀ (r : Fin n) (_ : 1 ≤ r.val) (_ : r.val < q), G.adj (uC r) (wC ⟨r.val + 1, by omega⟩))
    (hadjQ_hi : ∀ r : Fin n, q ≤ r.val → r.val < t → G.adj (uC r) (wC r))
    (hadjP : ∀ r : Fin n, t ≤ r.val → G.adj (uC r) (wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by (try dsimp); omega)⟩))
    (M2_L1 L₂ : List U)
    (hM2 : MatchedChain G pmG u₂ (wC ⟨q, by omega⟩) M2_L1)
    (hL₂ : AltChain G pmG u₂ (wC ⟨p % n, Nat.mod_lt _ (by (try dsimp); omega)⟩) L₂)
    (hM2_ne : ∀ v ∈ M2_L1, v ≠ u₀ ∧ v ≠ u₁ ∧ v ≠ u₂)
    (hL₂_ne : ∀ v ∈ L₂, v ≠ u₀ ∧ v ≠ u₁ ∧ v ≠ u₂)
    (hM2_notC : ∀ v ∈ M2_L1, ∀ r : Fin n, 1 ≤ r.val → v ≠ uC r)
    (hL₂_notC : ∀ v ∈ L₂, ∀ r : Fin n, 1 ≤ r.val → v ≠ uC r)
    (hM2L2_disj : ∀ v ∈ M2_L1, v ∉ L₂) :
    False := by
  classical
  let fq : Fin n := ⟨q, by omega⟩
  let fp : Fin n := ⟨p % n, Nat.mod_lt _ (by (try dsimp); omega)⟩
  have hfp_ne_t : fp.val ≠ t := by
    dsimp [fp]
    by_cases hpe : p = n
    · rw [hpe, Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (by (try dsimp); omega)]; omega
  have hfq_ne_t : fq.val ≠ t := by dsimp [fq]; omega
  have hfp_ne_fq : fp ≠ fq := by
    intro h; have hv := congrArg Fin.val h; dsimp [fp, fq] at hv
    by_cases hpe : p = n
    · rw [hpe, Nat.mod_self] at hv; omega
    · rw [Nat.mod_eq_of_lt (by (try dsimp); omega)] at hv; omega
  let fU : Fin 3 → U := fun a ↦ if a = 0 then u₀ else if a = 1 then u₁ else u₂
  let fW : Fin 3 → W := fun b ↦ if b = 0 then w₀ else if b = 1 then wC fp else wC fq
  have hfU_inj : Function.Injective fU := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [fU] at hab ⊢
    all_goals first | exact absurd hab hu01 | exact absurd hab hu02 | exact absurd hab hu12
                    | exact absurd hab.symm hu01 | exact absurd hab.symm hu02 | exact absurd hab.symm hu12
  have hfW_inj : Function.Injective fW := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [fW] at hab ⊢
    all_goals first
      | exact absurd hab.symm (hwC_ne fp hfp_ne_t).1
      | exact absurd hab.symm (hwC_ne fq hfq_ne_t).1
      | exact absurd hab (hwC_ne fp hfp_ne_t).1
      | exact absurd hab (hwC_ne fq hfq_ne_t).1
      | exact absurd (hwC_inj hab) hfp_ne_fq
      | exact absurd (hwC_inj hab.symm) hfp_ne_fq
  let M1 : List U := (List.finRange (n - p)).map (fun k ↦ uC ⟨n - 1 - k.val, by omega⟩)
  have hM1 : MatchedChain G pmG u₁ (wC fp) M1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (List.nodup_finRange _).map (fun a b h ↦ Fin.ext (by
        have := congrArg Fin.val (huC_inj h); dsimp at this; omega))
    · intro hlen
      have hpe : p = n := by simp [M1] at hlen; omega
      have hfp0 : fp = ⟨0, by omega⟩ := Fin.ext (by dsimp [fp]; rw [hpe, Nat.mod_self])
      rw [hfp0]; exact hpm1
    · intro hne
      have hpn' : p < n := by simp [M1] at hne; omega
      simp only [M1, List.getElem_map, List.getElem_finRange, Fin.val_cast, Nat.sub_zero, hpm1]
      have h1 := hadjP ⟨n - 1, by omega⟩ (by (try dsimp); omega)
      have hmod : (n - 1 + 1) % n = 0 := by rw [show n - 1 + 1 = n by omega, Nat.mod_self]
      convert h1 using 2; exact Fin.ext hmod.symm
    · intro k hk
      simp only [M1, List.length_map, List.length_finRange] at hk
      simp only [M1, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      rw [hpmP ⟨n - 1 - k, by omega⟩ (by (try dsimp); omega)]
      have h1 := hadjP ⟨n - 1 - (k + 1), by omega⟩ (by (try dsimp); omega)
      have hmod : (n - 1 - (k + 1) + 1) % n = n - 1 - k := by
        rw [show n - 1 - (k + 1) + 1 = n - 1 - k by omega, Nat.mod_eq_of_lt (by (try dsimp); omega)]
      convert h1 using 2; exact Fin.ext hmod.symm
    · intro hne
      have hpn' : p < n := by simp [M1] at hne; omega
      simp only [M1, List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      rw [hpmP ⟨n - 1 - (n - p - 1), by omega⟩ (by (try dsimp); omega)]
      congr 1; apply Fin.ext; dsimp [fp]; rw [Nat.mod_eq_of_lt hpn']; omega
  -- AltChain L12 (u₁ → wC fq): [uC 1, uC 2, ..., uC (q-1)]
  let L12 : List U := (List.finRange (q - 1)).map (fun k ↦ uC ⟨1 + k.val, by omega⟩)
  have hL12 : AltChain G pmG u₁ (wC fq) L12 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (List.nodup_finRange _).map (fun a b h ↦ Fin.ext (by
        have := congrArg Fin.val (huC_inj h); dsimp at this; omega))
    · intro hlen
      have hqeq : q = 1 := by simp [L12] at hlen; omega
      have hfq1 : fq = ⟨1, by omega⟩ := Fin.ext (by dsimp [fq]; exact hqeq)
      rw [hfq1]; exact hadj1w1
    · intro hne
      have hqgt : 1 < q := by simp [L12] at hne; omega
      simp only [L12, List.getElem_map, List.getElem_finRange, Fin.val_cast, Nat.add_zero]
      rw [hpmQ_lo ⟨1, by omega⟩ (by (try dsimp); omega) hqgt]; exact hadj1w1
    · intro k hk
      simp only [L12, List.length_map, List.length_finRange] at hk
      simp only [L12, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      rw [hpmQ_lo ⟨1 + (k + 1), by omega⟩ (by (try dsimp); omega) (by (try dsimp); omega)]
      have h1 := hadjQ_lo ⟨1 + k, by omega⟩ (by (try dsimp); omega) (by (try dsimp); omega)
      convert h1 using 2
    · intro hne
      have hqgt : 1 < q := by simp [L12] at hne; omega
      simp only [L12, List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      have h1 := hadjQ_lo ⟨1 + (q - 1 - 1), by omega⟩ (by (try dsimp); omega) (by (try dsimp); omega)
      convert h1 using 2; exact Fin.ext (by dsimp [fq]; omega)
  let L01 : List U := (List.finRange (p - t)).map (fun k ↦ uC ⟨t + k.val, by omega⟩)
  have hL01 : AltChain G pmG u₀ (wC fp) L01 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (List.nodup_finRange _).map (fun a b h ↦ Fin.ext (by
        have := congrArg Fin.val (huC_inj h); dsimp at this; omega))
    · intro hlen; simp [L01] at hlen; omega
    · intro _
      simp only [L01, List.getElem_map, List.getElem_finRange, Fin.val_cast, Nat.add_zero, hpmT]
      exact hadj02
    · intro k hk
      simp only [L01, List.length_map, List.length_finRange] at hk
      simp only [L01, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      rw [hpmP ⟨t + (k + 1), by omega⟩ (by (try dsimp); omega)]
      have h1 := hadjP ⟨t + k, by omega⟩ (by (try dsimp); omega)
      have hmod : (t + k + 1) % n = t + (k + 1) := by
        rw [show t + k + 1 = t + (k + 1) by omega, Nat.mod_eq_of_lt (by (try dsimp); omega)]
      convert h1 using 2; exact Fin.ext hmod.symm
    · intro _
      simp only [L01, List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      have h1 := hadjP ⟨t + (p - t - 1), by omega⟩ (by (try dsimp); omega)
      have hmod : (t + (p - t - 1) + 1) % n = p % n := by
        rw [show t + (p - t - 1) + 1 = p by omega]
      convert h1 using 2; exact Fin.ext hmod.symm
  let L02 : List U := (List.finRange (t - q)).map (fun k ↦ uC ⟨t - 1 - k.val, by omega⟩)
  have hL02 : AltChain G pmG u₀ (wC fq) L02 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (List.nodup_finRange _).map (fun a b h ↦ Fin.ext (by
        have := congrArg Fin.val (huC_inj h); dsimp at this; omega))
    · intro hlen; simp [L02] at hlen; omega
    · intro _
      simp only [L02, List.getElem_map, List.getElem_finRange, Fin.val_cast, Nat.sub_zero, hpmTm1]
      exact hadj01
    · intro k hk
      simp only [L02, List.length_map, List.length_finRange] at hk
      simp only [L02, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      rw [hpmQ_hi ⟨t - 1 - (k + 1), by omega⟩ (by (try dsimp); omega) (by (try dsimp); omega)]
      have h1 := hadjQ_hi ⟨t - 1 - k, by omega⟩ (by (try dsimp); omega) (by (try dsimp); omega)
      convert h1 using 2; exact Fin.ext (by (try dsimp); omega)
    · intro _
      simp only [L02, List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      have h1 := hadjQ_hi ⟨t - 1 - (t - q - 1), by omega⟩ (by (try dsimp); omega) (by (try dsimp); omega)
      convert h1 using 2; exact Fin.ext (by dsimp [fq]; omega)
  have hM1_mem : ∀ u ∈ M1, ∃ r : Fin n, u = uC r ∧ p ≤ r.val := by
    intro u hu; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hu; exact ⟨⟨n - 1 - k.val, by omega⟩, rfl, by dsimp; omega⟩
  have hL12_mem : ∀ u ∈ L12, ∃ r : Fin n, u = uC r ∧ 1 ≤ r.val ∧ r.val < q := by
    intro u hu; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hu; exact ⟨⟨1 + k.val, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩
  have hL01_mem : ∀ u ∈ L01, ∃ r : Fin n, u = uC r ∧ t ≤ r.val ∧ r.val < p := by
    intro u hu; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hu; exact ⟨⟨t + k.val, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩
  have hL02_mem : ∀ u ∈ L02, ∃ r : Fin n, u = uC r ∧ q ≤ r.val ∧ r.val < t := by
    intro u hu; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hu; exact ⟨⟨t - 1 - k.val, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩
  let M_int : Fin 3 → List U := fun i ↦ if i = 0 then [] else if i = 1 then M1 else M2_L1
  let Ls : Fin 3 → Fin 3 → List U := fun i j ↦
    if i = 0 then (if j = 1 then L01 else L02)
    else if i = 1 then (if j = 0 then [] else L12)
    else (if j = 0 then [] else L₂)
  have hnot_range_of_ne : ∀ u, (u ≠ u₀ ∧ u ≠ u₁ ∧ u ≠ u₂) → u ∉ Set.range fU := by
    intro u ⟨h0, h1, h2⟩ ⟨a, ha⟩
    fin_cases a <;> simp [fU] at ha
    · exact h0 ha.symm
    · exact h1 ha.symm
    · exact h2 ha.symm
  exact not_pfaffian_of_k33_bisubdivision
    ((M_int 0).length + (M_int 1).length + (M_int 2).length)
    hpf pmG hpmG fU fW hfU_inj hfW_inj M_int
    (fun i ↦ by
      fin_cases i
      · change MatchedChain G pmG u₀ w₀ []
        exact ⟨List.nodup_nil, fun _ ↦ hpm0, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · exact hM1
      · exact hM2)
    Ls
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
      · exact hL01
      · exact hL02
      · change AltChain G pmG u₁ w₀ []
        exact ⟨List.nodup_nil, fun _ ↦ hadj10, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · exact hL12
      · change AltChain G pmG u₂ w₀ []
        exact ⟨List.nodup_nil, fun _ ↦ hadj20, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · exact hL₂)
    (fun i u hu ↦ by
      fin_cases i <;> simp [M_int] at hu
      · rcases hM1_mem u hu with ⟨r, rfl, hr⟩; exact hnot_range_of_ne _ (huC_ne r (by (try dsimp); omega))
      · exact hnot_range_of_ne _ (hM2_ne u hu))
    (fun i j hij u hu ↦ by
      fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;>
        simp [Ls] at hu
      · rcases hL01_mem u hu with ⟨r, rfl, hr, _⟩; exact hnot_range_of_ne _ (huC_ne r (by (try dsimp); omega))
      · rcases hL02_mem u hu with ⟨r, rfl, hr, _⟩; exact hnot_range_of_ne _ (huC_ne r (by (try dsimp); omega))
      · rcases hL12_mem u hu with ⟨r, rfl, hr, _⟩; exact hnot_range_of_ne _ (huC_ne r hr)
      · exact hnot_range_of_ne _ (hL₂_ne u hu))
    (fun i₁ i₂ hne u hu1 hu2 ↦ by
      fin_cases i₁ <;> fin_cases i₂ <;> simp only [ne_eq, not_true_eq_false] at hne <;>
        simp [M_int] at hu1 hu2
      · rcases hM1_mem u hu1 with ⟨r1, rfl, hr1⟩; exact hM2_notC _ hu2 r1 (by (try dsimp); omega) rfl
      · rcases hM1_mem u hu2 with ⟨r2, rfl, hr2⟩; exact hM2_notC _ hu1 r2 (by (try dsimp); omega) rfl)
    (fun i₁ i₂ j₂ hne u hu1 hu2 ↦ by
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> simp only [ne_eq, not_true_eq_false] at hne <;>
        simp [M_int, Ls] at hu1 hu2
      · rcases hM1_mem u hu1 with ⟨r1, rfl, hr1⟩; rcases hL01_mem _ hu2 with ⟨r2, heq, _, hr2⟩
        have := congrArg Fin.val (huC_inj heq); omega
      · rcases hM1_mem u hu1 with ⟨r1, rfl, hr1⟩; rcases hL02_mem _ hu2 with ⟨r2, heq, _, hr2⟩
        have := congrArg Fin.val (huC_inj heq); omega
      · rcases hM1_mem u hu1 with ⟨r1, rfl, hr1⟩; rcases hL12_mem _ hu2 with ⟨r2, heq, _, hr2⟩
        have := congrArg Fin.val (huC_inj heq); omega
      · rcases hM1_mem u hu1 with ⟨r1, rfl, hr1⟩; exact hL₂_notC _ hu2 r1 (by (try dsimp); omega) rfl
      · rcases hL01_mem u hu2 with ⟨r2, rfl, hr2, _⟩; exact hM2_notC _ hu1 r2 (by (try dsimp); omega) rfl
      · rcases hL02_mem u hu2 with ⟨r2, rfl, hr2, _⟩; exact hM2_notC _ hu1 r2 (by (try dsimp); omega) rfl
      · rcases hL12_mem u hu2 with ⟨r2, rfl, hr2, _⟩; exact hM2_notC _ hu1 r2 hr2 rfl
      · exact hM2L2_disj u hu1 hu2)
    (fun i₁ j₁ i₂ j₂ h1 h2 hpair u hu1 hu2 ↦ by
      fin_cases i₁ <;> fin_cases j₁ <;> simp only [ne_eq, not_true_eq_false] at h1 <;>
        fin_cases i₂ <;> fin_cases j₂ <;> simp only [ne_eq, not_true_eq_false] at h2 <;>
        simp only [ne_eq, Prod.mk.injEq, not_true_eq_false] at hpair <;>
        simp [Ls] at hu1 hu2
      · rcases hL01_mem u hu1 with ⟨r1, rfl, hr1, _⟩; rcases hL02_mem _ hu2 with ⟨r2, heq, _, hr2⟩
        have := congrArg Fin.val (huC_inj heq); omega
      · rcases hL01_mem u hu1 with ⟨r1, rfl, hr1, _⟩; rcases hL12_mem _ hu2 with ⟨r2, heq, _, hr2⟩
        have := congrArg Fin.val (huC_inj heq); omega
      · rcases hL01_mem u hu1 with ⟨r1, rfl, hr1, _⟩; exact hL₂_notC _ hu2 r1 (by (try dsimp); omega) rfl
      · rcases hL02_mem u hu1 with ⟨r1, rfl, _, hr1⟩; rcases hL01_mem _ hu2 with ⟨r2, heq, hr2, _⟩
        have := congrArg Fin.val (huC_inj heq); omega
      · rcases hL02_mem u hu1 with ⟨r1, rfl, hr1, _⟩; rcases hL12_mem _ hu2 with ⟨r2, heq, _, hr2⟩
        have := congrArg Fin.val (huC_inj heq); omega
      · rcases hL02_mem u hu1 with ⟨r1, rfl, hr1, _⟩; exact hL₂_notC _ hu2 r1 (by (try dsimp); omega) rfl
      · rcases hL12_mem u hu1 with ⟨r1, rfl, _, hr1⟩; rcases hL01_mem _ hu2 with ⟨r2, heq, hr2, _⟩
        have := congrArg Fin.val (huC_inj heq); omega
      · rcases hL12_mem u hu1 with ⟨r1, rfl, _, hr1⟩; rcases hL02_mem _ hu2 with ⟨r2, heq, hr2, _⟩
        have := congrArg Fin.val (huC_inj heq); omega
      · rcases hL12_mem u hu1 with ⟨r1, rfl, hr1, _⟩; exact hL₂_notC _ hu2 r1 hr1 rfl
      · rcases hL01_mem u hu2 with ⟨r2, rfl, hr2, _⟩; exact hL₂_notC _ hu1 r2 (by (try dsimp); omega) rfl
      · rcases hL02_mem u hu2 with ⟨r2, rfl, hr2, _⟩; exact hL₂_notC _ hu1 r2 (by (try dsimp); omega) rfl
      · rcases hL12_mem u hu2 with ⟨r2, rfl, hr2, _⟩; exact hL₂_notC _ hu1 r2 hr2 rfl)
    rfl

end Case6K33


section Lemma45StrictXY

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- **Strict `(x, y)`-avoiding McCuaig Lemma 45:**
Under the same hypotheses as `mccuaig_lemma45` with `2 ≤ t < n`, there exist `q, p` with
**`1 ≤ q < t < p ≤ n`** (strictly avoiding `t`!) and two internally vertex-disjoint `DirPath`s
`P₁` (from `pm.symm w_i` to `uF q`) and `P₂` (from `pm.symm w_j` to `uF (p % n)`)
whose non-final vertices lie outside `V(F)`. -/
theorem mccuaig_lemma45_strict_xy {H : BipGraph U W} (hbr : H.IsBrace)
    (h4 : 4 ≤ Fintype.card U) (M : SphereBipMap H)
    (h2 : IsBip2Connected H) (v₁ : U) [Nonempty (U ⊕ W)]
    (F : M.F) (n : ℕ) (hn : 3 ≤ n) (d₀ : Dart H) (hd₀_face : M.faceOf d₀ = F) (hd₀_dir : d₀.dir = true)
    (hd₀_head : d₀.head = Sum.inl v₁)
    (hper : (M.φ^[2 * n]) d₀ = d₀)
    (hmin : ∀ i, 0 < i → i < 2 * n → (M.φ^[i]) d₀ ≠ d₀)
    (hsurj : ∀ d : Dart H, M.faceOf d = F → ∃ i < 2 * n, (M.φ^[i]) d₀ = d)
    (m : ℕ) (hm : 3 ≤ m)
    (hσ_per : (M.σ^[m]) (M.φ d₀) = M.φ d₀)
    (hσ_min : ∀ r, 0 < r → r < m → (M.σ^[r]) (M.φ d₀) ≠ M.φ d₀)
    (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    (hpm_face : ∀ r : Fin n, pm ((M.φ^[2 * r.val]) d₀).1.1.1 = ((M.φ^[2 * r.val]) d₀).1.1.2)
    (t : ℕ) (ht2 : 2 ≤ t) (htn : t < n)
    (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j + 1 < m) :
    let uF : Fin n → U := fun r ↦ ((M.φ^[2 * r.val]) d₀).1.1.1
    let w_i : W := ((M.σ^[i]) (M.φ d₀)).1.1.2
    let w_j : W := ((M.σ^[j]) (M.φ d₀)).1.1.2
    ∃ (q p : ℕ) (hq1 : 1 ≤ q) (hqt : q < t) (htp : t < p) (hpn : p ≤ n)
      (P₁ P₂ : DirPath H pm),
      P₁.head = pm.symm w_i ∧ P₁.last = uF ⟨q, by omega⟩ ∧
      P₂.head = pm.symm w_j ∧ P₂.last = uF ⟨p % n, Nat.mod_lt _ (by omega)⟩ ∧
      (∀ u ∈ P₁.verts.dropLast, ∀ r : Fin n, u ≠ uF r) ∧
      (∀ u ∈ P₂.verts.dropLast, ∀ r : Fin n, u ≠ uF r) ∧
      (∀ u ∈ P₁.verts.dropLast, u ∉ P₂.verts.dropLast) := by
  classical
  let uF : Fin n → U := fun r ↦ ((M.φ^[2 * r.val]) d₀).1.1.1
  let wF : Fin n → W := fun r ↦ ((M.φ^[2 * r.val]) d₀).1.1.2
  let d_v : ℕ → Dart H := fun r ↦ (M.σ^[r]) (M.φ d₀)
  let w_i : W := (d_v i).1.1.2
  let w_j : W := (d_v j).1.1.2
  -- First call: mccuaig_lemma45 with t (gives 1 ≤ q ≤ t < p ≤ n)
  obtain ⟨q, p, hq1, hqt_le, htp, hpn, P₁, P₂, hP1h, hP1l, hP2h, hP2l, hP1_dl, hP2_dl, hP12_disj⟩ :=
    mccuaig_lemma45 hbr h4 M h2 v₁ F n (by omega) d₀ hd₀_face hd₀_dir hd₀_head
      hper hmin hsurj m hm hσ_per hσ_min pm hpm hpm_face t (by omega) htn i j hi hij hj
  by_cases hqt : q < t
  · exact ⟨q, p, hq1, hqt, htp, hpn, P₁, P₂, hP1h, hP1l, hP2h, hP2l, hP1_dl, hP2_dl, hP12_disj⟩
  -- Otherwise q = t! Run mccuaig_lemma45 with t - 1 (gives 1 ≤ q' ≤ t - 1 < p' ≤ n)
  have hqt_eq : q = t := by omega
  obtain ⟨q', p', hq'1, hq't, _, _, P₁', _, hP1'h, hP1'l, _, _, hP1'_dl, _, _⟩ :=
    mccuaig_lemma45 hbr h4 M h2 v₁ F n (by omega) d₀ hd₀_face hd₀_dir hd₀_head
      hper hmin hsurj m hm hσ_per hσ_min pm hpm hpm_face (t - 1) (by omega) (by omega) i j hi hij hj
  -- Basic face and σ-orbit facts (short!)
  have hface_iter : ∀ s, M.faceOf ((M.φ^[s]) d₀) = F := fun s ↦ by
    induction s with | zero => exact hd₀_face | succ s ih => rw [Function.iterate_succ_apply', M.faceOf_φ, ih]
  have htail_inj : ∀ a b, a < 2 * n → b < 2 * n →
      ((M.φ^[a]) d₀).tail = ((M.φ^[b]) d₀).tail → a = b := by
    intro a b ha hb ht
    by_contra hne
    have hneq_d : (M.φ^[a]) d₀ ≠ (M.φ^[b]) d₀ := by
      intro h
      rcases lt_or_gt_of_ne hne with hab | hba
      · apply hmin (b - a) (by omega) (by omega)
        apply (M.φ ^ a).injective; change (M.φ^[a]) ((M.φ^[b - a]) d₀) = (M.φ^[a]) d₀
        rw [← Function.iterate_add_apply, show a + (b - a) = b by omega, h]
      · apply hmin (a - b) (by omega) (by omega)
        apply (M.φ ^ b).injective; change (M.φ^[b]) ((M.φ^[a - b]) d₀) = (M.φ^[b]) d₀
        rw [← Function.iterate_add_apply, show b + (a - b) = a by omega, h.symm]
    exact hneq_d (CaseB2.SphereBipMap.face_simple_tail M h2 _ _ ((hface_iter a).trans (hface_iter b).symm) ht)
  have hdir_even : ∀ r : Fin n, ((M.φ^[2 * r.val]) d₀).dir = true := fun r ↦ by
    rw [φ_iter_dir, hd₀_dir]; simp
  have htail_even : ∀ r : Fin n, ((M.φ^[2 * r.val]) d₀).tail = Sum.inr (wF r) := fun r ↦ by
    have hd := hdir_even r; rcases h : (M.φ^[2 * r.val]) d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [h] at hd; simp [Dart.dir] at hd; subst hd; simp [Dart.tail, wF, h]
  have htail_odd : ∀ r : Fin n, ((M.φ^[2 * r.val + 1]) d₀).tail = Sum.inl (uF r) := fun r ↦ by
    rw [Function.iterate_succ_apply', M.tail_φ]
    have hd := hdir_even r; rcases h : (M.φ^[2 * r.val]) d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [h] at hd; simp [Dart.dir] at hd; subst hd; simp [Dart.head, uF, h]
  have huF_0 : uF ⟨0, by omega⟩ = v₁ := by
    have hd := hd₀_dir; rcases h : d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [h] at hd hd₀_head; simp [Dart.dir] at hd; subst hd
    simp [Dart.head] at hd₀_head; simp [uF, h, hd₀_head]
  have huF_inj : Function.Injective uF := fun r₁ r₂ h ↦ by
    have := htail_inj (2 * r₁.val + 1) (2 * r₂.val + 1) (by omega) (by omega) (by rw [htail_odd, htail_odd, h])
    exact Fin.ext (by omega)
  have hadj_F_next : ∀ r : Fin n, H.adj (uF r) (wF ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro r
    have h1 : ((M.φ^[2 * r.val + 1]) d₀).tail = Sum.inl (uF r) := htail_odd r
    have h2' : ((M.φ^[2 * r.val + 1]) d₀).head = Sum.inr (wF ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
      rw [← M.tail_φ, ← Function.iterate_succ_apply' M.φ]
      by_cases hlast : r.val + 1 = n
      · rw [show (2 * r.val + 1).succ = 2 * n by omega, hper]
        have hmod : (r.val + 1) % n = 0 := by rw [hlast, Nat.mod_self]
        have h0 : (⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext hmod
        rw [h0]; exact htail_even ⟨0, by omega⟩
      · have hmod : (r.val + 1) % n = r.val + 1 := Nat.mod_eq_of_lt (by omega)
        have h0 : (⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨r.val + 1, by omega⟩ := Fin.ext hmod
        rw [h0, show (2 * r.val + 1).succ = 2 * (r.val + 1) by omega]
        exact htail_even ⟨r.val + 1, by omega⟩
    rcases h : (M.φ^[2 * r.val + 1]) d₀ with ⟨⟨⟨u, w⟩, b⟩, hadj⟩
    rw [h] at h1 h2'
    cases b
    · simp only [Dart.tail, Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq] at h1
      simp only [Dart.head, Bool.false_eq_true, ↓reduceIte, Sum.inr.injEq] at h2'
      exact h1 ▸ h2' ▸ hadj
    · simp [Dart.tail] at h1
  have hdv_tail : ∀ r, (d_v r).tail = Sum.inl v₁ := fun r ↦ by
    induction r with
    | zero => change (M.φ d₀).tail = Sum.inl v₁; rw [M.tail_φ, hd₀_head]
    | succ r ih => dsimp only [d_v]; rw [Function.iterate_succ_apply', M.tail_σ]; exact ih
  have hdv_u : ∀ r, (d_v r).1.1.1 = v₁ := fun r ↦ by
    have ht := hdv_tail r; rcases h : d_v r with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [h] at ht; cases b <;> simp [Dart.tail] at ht; exact ht
  have hdv_dir : ∀ r, (d_v r).dir = false := fun r ↦ by
    have ht := hdv_tail r; rcases h : d_v r with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [h] at ht; cases b <;> simp [Dart.tail, Dart.dir] at ht ⊢
  have hdv_adj : ∀ r, H.adj v₁ (d_v r).1.1.2 := fun r ↦ hdv_u r ▸ (d_v r).2
  have hdv_w_inj : ∀ r₁ r₂, r₁ < m → r₂ < m → (d_v r₁).1.1.2 = (d_v r₂).1.1.2 → r₁ = r₂ := by
    intro r₁ r₂ hr1 hr2 hw
    have hdeq : d_v r₁ = d_v r₂ := by
      apply Subtype.ext; apply Prod.ext
      · exact Prod.ext ((hdv_u r₁).trans (hdv_u r₂).symm) hw
      · exact (hdv_dir r₁).trans (hdv_dir r₂).symm
    by_contra hne
    rcases lt_or_gt_of_ne hne with h12 | h21
    · apply hσ_min (r₂ - r₁) (by omega) (by omega)
      apply (M.σ ^ r₁).injective; change (M.σ^[r₁]) ((M.σ^[r₂ - r₁]) (M.φ d₀)) = (M.σ^[r₁]) (M.φ d₀)
      rw [← Function.iterate_add_apply, show r₁ + (r₂ - r₁) = r₂ by omega]; exact hdeq.symm
    · apply hσ_min (r₁ - r₂) (by omega) (by omega)
      apply (M.σ ^ r₂).injective; change (M.σ^[r₂]) ((M.σ^[r₁ - r₂]) (M.φ d₀)) = (M.σ^[r₂]) (M.φ d₀)
      rw [← Function.iterate_add_apply, show r₂ + (r₁ - r₂) = r₁ by omega]; exact hdeq
  have hd0_eq_rev : d₀ = Dart.rev (d_v (m - 1)) := by
    have h1 : M.σ (d_v (m - 1)) = M.φ d₀ := by
      dsimp only [d_v]; rw [← Function.iterate_succ_apply' M.σ, Nat.succ_eq_add_one, show m - 1 + 1 = m by omega, hσ_per]
    have h3 : d_v (m - 1) = Dart.rev d₀ := M.σ.injective h1
    rw [h3, Dart.rev_rev]
  have hwF_0_eq : wF ⟨0, by omega⟩ = (d_v (m - 1)).1.1.2 := by
    change d₀.1.1.2 = (Dart.rev (d_v (m - 1))).1.1.2
    exact congrArg (fun x : Dart H ↦ x.1.1.2) hd0_eq_rev
  -- Show P₁, P₁', P₂ each have length ≥ 2 (since w_i, w_j are not in wF!)
  have hdv_ne_wF : ∀ r, 1 ≤ r → r + 1 < m → ∀ s : Fin n, (d_v r).1.1.2 ≠ wF s := by
    intro r hr1 hrm s heq
    -- Check face_chordless on i₁ = 1 (tail = Sum.inl v₁) and i₂ = 2 * s.val (tail = Sum.inr (wF s))
    by_cases hs0 : s.val = 0
    · have : s = ⟨0, by omega⟩ := Fin.ext hs0
      rw [this, hwF_0_eq] at heq
      exact absurd (hdv_w_inj r (m - 1) (by omega) (by omega) heq) (by omega)
    · by_cases hs1 : s.val = 1
      · have hw1 : wF ⟨1, by omega⟩ = (d_v 0).1.1.2 := by
          have h1 := htail_even ⟨1, by omega⟩
          have h2' : ((M.φ^[2]) d₀).tail = (d_v 0).head := by
            change (M.φ (M.φ d₀)).tail = (M.φ d₀).head; exact M.tail_φ _
          have h3 : (d_v 0).head = Sum.inr (d_v 0).1.1.2 := by
            have hd := hdv_dir 0; rcases h : d_v 0 with ⟨⟨⟨u, w⟩, b⟩, _⟩
            rw [h] at hd; simp [Dart.dir] at hd; subst hd; rfl
          exact Sum.inr.inj (h1.symm.trans (h2'.trans h3))
        have : s = ⟨1, by omega⟩ := Fin.ext hs1
        rw [this, hw1] at heq
        exact absurd (hdv_w_inj r 0 (by omega) (by omega) heq) (by omega)
      · have hadj_c : BipAdj H ((M.φ^[1]) d₀).tail ((M.φ^[2 * s.val]) d₀).tail := by
          have h1 := htail_odd ⟨0, by omega⟩; simp only [Nat.mul_zero, Nat.zero_add] at h1
          rw [h1, htail_even s, huF_0]
          exact heq ▸ hdv_adj r
        have hch := face_chordless hbr h4 M h2 F n (by omega) d₀ hd₀_face hper hmin 1 (2 * s.val) (by omega) (by omega) hadj_c
        omega
  have hP1_len : 2 ≤ P₁.verts.length := by
    by_contra hlt
    have h1 : P₁.verts.length = 1 := by have := List.length_pos_of_ne_nil P₁.hne; omega
    have hhl : P₁.head = P₁.last := by
      simp only [DirPath.head, DirPath.last, List.head_eq_getElem_zero, List.getLast_eq_getElem]
      congr 1; omega
    have := hP1h.symm.trans (hhl.trans hP1l)
    have hw : w_i = wF ⟨q, by omega⟩ := by
      have := congrArg pm this; rw [Equiv.apply_symm_apply, hpm_face] at this; exact this
    exact hdv_ne_wF i hi (by omega) ⟨q, by omega⟩ hw
  have hP1'_len : 2 ≤ P₁'.verts.length := by
    by_contra hlt
    have h1 : P₁'.verts.length = 1 := by have := List.length_pos_of_ne_nil P₁'.hne; omega
    have hhl : P₁'.head = P₁'.last := by
      simp only [DirPath.head, DirPath.last, List.head_eq_getElem_zero, List.getLast_eq_getElem]
      congr 1; omega
    have := hP1'h.symm.trans (hhl.trans hP1'l)
    have hw : w_i = wF ⟨q', by omega⟩ := by
      have := congrArg pm this; rw [Equiv.apply_symm_apply, hpm_face] at this; exact this
    exact hdv_ne_wF i hi (by omega) ⟨q', by omega⟩ hw
  have hP2_len : 2 ≤ P₂.verts.length := by
    by_contra hlt
    have h1 : P₂.verts.length = 1 := by have := List.length_pos_of_ne_nil P₂.hne; omega
    have hhl : P₂.head = P₂.last := by
      simp only [DirPath.head, DirPath.last, List.head_eq_getElem_zero, List.getLast_eq_getElem]
      congr 1; omega
    have := hP2h.symm.trans (hhl.trans hP2l)
    have hw : w_j = wF ⟨p % n, Nat.mod_lt _ (by omega)⟩ := by
      have := congrArg pm this; rw [Equiv.apply_symm_apply, hpm_face] at this; exact this
    exact hdv_ne_wF j (by omega) hj ⟨p % n, Nat.mod_lt _ (by omega)⟩ hw
  -- Build the alternating cycle C_P = [v₁] ++ P₁.verts.dropLast ++ [uF t, ..., uF (n-1)]
  let k : ℕ := P₁.verts.dropLast.length
  have hk_pos : 1 ≤ k := by dsimp [k]; rw [List.length_dropLast]; omega
  let N : ℕ := 1 + k + (n - t)
  have hN : 2 ≤ N := by omega
  let uC : Fin N → U := fun r ↦
    if h0 : r.val = 0 then v₁
    else if h1 : r.val < 1 + k then P₁.verts.dropLast[r.val - 1]'(by omega)
    else uF ⟨t + (r.val - (1 + k)), by omega⟩
  let wC : Fin N → W := fun r ↦ pm (uC r)
  have huC_inj : Function.Injective uC := by
    intro a b hab
    have hP1_nd : P₁.verts.dropLast.Nodup := P₁.hnodup.sublist (List.dropLast_sublist _)
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · exact Fin.ext (ha0.trans hb0.symm)
    · simp only [uC, ha0, hb0, ↓reduceDIte] at hab
      split_ifs at hab with hb1
      · exact absurd (hab.symm.trans huF_0.symm) (hP1_dl _ (List.getElem_mem _) ⟨0, by omega⟩)
      · have := congrArg Fin.val (huF_inj (huF_0.trans hab)); dsimp at this; omega
    · simp only [uC, ha0, hb0, ↓reduceDIte] at hab
      split_ifs at hab with ha1
      · exact absurd (hab.trans huF_0.symm) (hP1_dl _ (List.getElem_mem _) ⟨0, by omega⟩)
      · have := congrArg Fin.val (huF_inj (hab.trans huF_0.symm)); dsimp at this; omega
    · simp only [uC, ha0, hb0, ↓reduceDIte] at hab
      split_ifs at hab with ha1 hb1
      · have := (List.Nodup.getElem_inj_iff hP1_nd).mp hab; exact Fin.ext (by omega)
      · exact absurd hab (hP1_dl _ (List.getElem_mem _) _)
      · exact absurd hab.symm (hP1_dl _ (List.getElem_mem _) _)
      · have := congrArg Fin.val (huF_inj hab); dsimp at this; exact Fin.ext (by omega)
  have hwC_inj : Function.Injective wC := fun a b h ↦ huC_inj (pm.injective h)
  have hadj_next : ∀ r : Fin N, H.adj (uC r) (wC ⟨(r.val + 1) % N, Nat.mod_lt _ (by omega)⟩) := by
    intro r
    by_cases hr0 : r.val = 0
    · have h1 : (0 + 1) % N = 1 := Nat.mod_eq_of_lt (by omega)
      simp only [uC, wC, hr0, ↓reduceDIte]; simp only [h1, show ¬(1 = 0) by omega, show 1 < 1 + k by omega, ↓reduceDIte]
      have h0eq : P₁.verts.dropLast[1 - 1]'(by omega) = P₁.head := by
        rw [List.getElem_dropLast, DirPath.head, List.head_eq_getElem_zero]
      rw [h0eq, hP1h, Equiv.apply_symm_apply]; exact hdv_adj i
    · by_cases hr1 : r.val < 1 + k
      · by_cases hlast : r.val + 1 < 1 + k
        · have hmod : (r.val + 1) % N = r.val + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [uC, wC, hr0, hr1, hmod, ↓reduceDIte, show ¬(r.val + 1 = 0) by omega, hlast]
          rw [List.getElem_dropLast, List.getElem_dropLast]
          have hstep := P₁.hstep (r.val - 1) (by dsimp [k] at hlast; rw [List.length_dropLast] at hlast; omega)
          have hidx : r.val + 1 - 1 = r.val - 1 + 1 := by omega
          simp only [hidx]; exact hstep
        · have hrk : r.val = k := by omega
          have hmod : (r.val + 1) % N = 1 + k := by rw [hrk, Nat.mod_eq_of_lt (by omega)]; omega
          simp only [uC, wC, hr0, hr1, hmod, ↓reduceDIte, show ¬(1 + k = 0) by omega, lt_irrefl, Nat.sub_self, Nat.add_zero]
          rw [List.getElem_dropLast]
          have hstep := P₁.hstep (k - 1) (by dsimp [k]; rw [List.length_dropLast]; omega)
          have hlast_eq : P₁.verts[k - 1 + 1]'(by dsimp [k]; rw [List.length_dropLast]; omega) = uF ⟨t, htn⟩ := by
            have h1' : P₁.last = uF ⟨t, htn⟩ := by rw [hP1l]; congr 1; exact Fin.ext hqt_eq
            rw [← h1', DirPath.last, List.getLast_eq_getElem]; congr 1; dsimp [k]; rw [List.length_dropLast]; omega
          rw [hlast_eq] at hstep
          simpa [hrk] using hstep
      · by_cases hlast : r.val + 1 = N
        · have hmod : (r.val + 1) % N = 0 := by rw [hlast, Nat.mod_self]
          simp only [uC, wC, hr0, hr1, hmod, ↓reduceDIte]
          rw [← huF_0, hpm_face ⟨0, by omega⟩]
          have h1 := hadj_F_next ⟨n - 1, by omega⟩
          have hmod' : (n - 1 + 1) % n = 0 := by rw [show n - 1 + 1 = n by omega, Nat.mod_self]
          have h_eq1 : (⟨t + (r.val - (1 + k)), by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have h_eq2 : (⟨(n - 1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext hmod'
          rw [h_eq1, ← h_eq2]; exact h1
        · have hmod : (r.val + 1) % N = r.val + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [uC, wC, hr0, hr1, hmod, ↓reduceDIte, show ¬(r.val + 1 = 0) by omega, show ¬(r.val + 1 < 1 + k) by omega]
          rw [hpm_face]
          have h1 := hadj_F_next ⟨t + (r.val - (1 + k)), by omega⟩
          have hmod' : (t + (r.val - (1 + k)) + 1) % n = t + (r.val + 1 - (1 + k)) := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have h_eq2 : (⟨(t + (r.val - (1 + k)) + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨t + (r.val + 1 - (1 + k)), by omega⟩ := Fin.ext hmod'
          rw [← h_eq2]; exact h1
  -- Apply Jordan curve separation to xC = altCycleVec ...
  let xC := altCycleVec pm hpm N hN uC wC (fun _ ↦ rfl) hadj_next
  have hconn : IsBipConnected H := isBipConnected_of_isBrace hbr h4
  haveI : Nonempty M.F := ⟨F⟩
  obtain ⟨S, hS_bdry, hS_rev, hS_reach⟩ :=
    sphereBipMap_cycle_separates M hconn xC (altCycleVec_mem_cycleSpace pm hpm N hN uC wC (fun _ ↦ rfl) hadj_next)
  -- Check exact support of xC at v₁: ONLY d_v i (with w_i = wC 1) and d_v (m-1) (with wF 0 = wC 0)!
  have hxC_dv : ∀ r, r + 1 < m → (xC (d_v r).edge ≠ 0 ↔ r = i) := by
    intro r hr
    rw [altCycleVec_ne_zero_iff pm hpm N hN uC wC huC_inj hwC_inj (fun _ ↦ rfl) hadj_next (d_v r)]
    constructor
    · rintro ⟨s, h1 | h2⟩
      · have hu : v₁ = uC s := (hdv_u r).symm.trans (congrArg Prod.fst h1)
        have hs0 : s = ⟨0, by omega⟩ := huC_inj (by simpa [uC] using hu.symm)
        subst hs0
        have hw : (d_v r).1.1.2 = wF ⟨0, by omega⟩ := by
          have := congrArg Prod.snd h1; dsimp [wC, uC] at this
          rw [← huF_0, hpm_face] at this; exact this
        rw [hwF_0_eq] at hw
        exact absurd (hdv_w_inj r (m - 1) (by omega) (by omega) hw) (by omega)
      · have hu : v₁ = uC s := (hdv_u r).symm.trans (congrArg Prod.fst h2)
        have hs0 : s = ⟨0, by omega⟩ := huC_inj (by simpa [uC] using hu.symm)
        subst hs0
        have hw : (d_v r).1.1.2 = w_i := by
          have := congrArg Prod.snd h2
          have h1' : (0 + 1) % N = 1 := Nat.mod_eq_of_lt (by omega)
          simp only [wC, uC, h1', show ¬(1 = 0) by omega, show 1 < 1 + k by omega, ↓reduceDIte] at this
          have h0eq : P₁.verts.dropLast[0]'(by omega) = P₁.head := by
            rw [List.getElem_dropLast, DirPath.head, List.head_eq_getElem_zero]
          rw [h0eq, hP1h, Equiv.apply_symm_apply] at this; exact this
        exact hdv_w_inj r i (by omega) (by omega) hw
    · intro hri; subst hri
      refine ⟨⟨0, by omega⟩, Or.inr ?_⟩
      apply Prod.ext
      · exact (hdv_u r).trans (by simp [uC])
      · have h1' : (0 + 1) % N = 1 := Nat.mod_eq_of_lt (by omega)
        simp only [wC, uC, h1', show ¬(1 = 0) by omega, show 1 < 1 + k by omega, ↓reduceDIte]
        have h0eq : P₁.verts.dropLast[1 - 1]'(by omega) = P₁.head := by
          rw [List.getElem_dropLast, DirPath.head, List.head_eq_getElem_zero]
        rw [h0eq, hP1h, Equiv.apply_symm_apply]
  -- Compute S (M.faceOf (d_v r)) for all r < m: S F for r ≤ i, and S F + 1 for i < r < m!
  have hS_step : ∀ r, r + 1 < m →
      S (M.faceOf (d_v (r + 1))) = S (M.faceOf (d_v r)) + xC (d_v r).edge := by
    intro r _
    have h1 : M.faceOf (d_v (r + 1)) = M.faceOf (Dart.rev (d_v r)) := by
      have hσ : d_v (r + 1) = M.φ (Dart.rev (d_v r)) := by
        dsimp only [d_v]; rw [Function.iterate_succ_apply']; change M.σ _ = M.σ (Dart.rev (Dart.rev _)); rw [Dart.rev_rev]
      rw [hσ, M.faceOf_φ]
    rw [h1]
    have hbd := congrFun hS_bdry (d_v r).edge
    have hdir := hdv_dir r
    have hd_f : (⟨((d_v r).1.1, false), (d_v r).2⟩ : Dart H) = d_v r := by
      apply Subtype.ext; exact Prod.ext rfl hdir.symm
    have hd_t : (⟨((d_v r).1.1, true), (d_v r).2⟩ : Dart H) = Dart.rev (d_v r) := by
      apply Subtype.ext; exact Prod.ext rfl (by change true = !(d_v r).dir; rw [hdir]; rfl)
    change S (M.faceOf ⟨((d_v r).1.1, false), (d_v r).2⟩) + S (M.faceOf ⟨((d_v r).1.1, true), (d_v r).2⟩) = xC (d_v r).edge at hbd
    rw [hd_f, hd_t] at hbd
    have h2' : ∀ a b c : ZMod 2, a + b = c → b = a + c := by decide
    exact h2' _ _ _ hbd
  have hS_le_i : ∀ r, r ≤ i → S (M.faceOf (d_v r)) = S F := by
    intro r
    induction r with
    | zero => intro _; change S (M.faceOf (M.φ d₀)) = S F; rw [M.faceOf_φ, hd₀_face]
    | succ r ih =>
      intro hr
      rw [hS_step r (by omega)]
      have h0 : xC (d_v r).edge = 0 := by
        by_contra hne; exact absurd ((hxC_dv r (by omega)).mp hne) (by omega)
      rw [h0, add_zero]; exact ih (by omega)
  have hS_gt_i : ∀ r, i < r → r < m → S (M.faceOf (d_v r)) = S F + 1 := by
    intro r
    induction r with
    | zero => intro h; omega
    | succ r ih =>
      intro hr1 hr2
      rw [hS_step r (by omega)]
      by_cases hri : r = i
      · subst hri
        rw [hS_le_i r (le_refl _)]
        have h1 : xC (d_v r).edge ≠ 0 := (hxC_dv r (by omega)).mpr rfl
        have hval : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
        rw [hval _ h1]
      · have h0 : xC (d_v r).edge = 0 := by
          by_contra hne; exact absurd ((hxC_dv r (by omega)).mp hne) hri
        rw [h0, add_zero]; exact ih (by omega) (by omega)
  -- Define B = vertices of C_P = { Sum.inl (uC s) } ∪ { Sum.inr (wC s) }
  let B : Set (U ⊕ W) := { v | (∃ s : Fin N, v = Sum.inl (uC s)) ∨ (∃ s : Fin N, v = Sum.inr (wC s)) }
  have hB_xC : ∀ d : Dart H, xC d.edge ≠ 0 → d.tail ∈ B := by
    intro d hd
    rcases (altCycleVec_ne_zero_iff pm hpm N hN uC wC huC_inj hwC_inj (fun _ ↦ rfl) hadj_next d).mp hd with ⟨s, h1 | h2⟩
    · rcases d with ⟨⟨⟨u, w⟩, b⟩, _⟩; dsimp at h1; rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      cases b
      · exact Or.inl ⟨s, rfl⟩
      · exact Or.inr ⟨s, rfl⟩
    · rcases d with ⟨⟨⟨u, w⟩, b⟩, _⟩; dsimp at h2; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      cases b
      · exact Or.inl ⟨s, rfl⟩
      · exact Or.inr ⟨⟨(s.val + 1) % N, Nat.mod_lt _ (by omega)⟩, rfl⟩
  have hS_rev_B : ∀ d : Dart H, d.tail ∉ B → S (M.faceOf d) = S (M.faceOf (Dart.rev d)) := fun d hd ↦
    hS_rev d (by by_contra hne; exact hd (hB_xC d hne))
  have hS_vtx_B : ∀ v : U ⊕ W, v ∉ B → ∀ d₁ d₂ : Dart H, d₁.tail = v → d₂.tail = v → S (M.faceOf d₁) = S (M.faceOf d₂) := by
    intro v hv d₁ d₂ h1 h2
    exact hS_reach B hB_xC (BipReachAvoiding.refl hv) d₁ d₂ h1 h2
  -- Helper: u not in uF and not in P₁.verts.dropLast implies Sum.inl u ∉ B ∧ Sum.inr (pm u) ∉ B!
  have hnotB : ∀ u : U, (∀ r : Fin n, u ≠ uF r) → u ∉ P₁.verts.dropLast → Sum.inl u ∉ B ∧ Sum.inr (pm u) ∉ B := by
    intro u huF huP1
    have hnotU : ∀ s : Fin N, u ≠ uC s := by
      intro s heq
      by_cases hs0 : s.val = 0
      · simp only [uC, hs0, ↓reduceDIte] at heq; exact huF ⟨0, by omega⟩ (heq.trans huF_0.symm)
      · by_cases hs1 : s.val < 1 + k
        · simp only [uC, hs0, hs1, ↓reduceDIte] at heq; exact huP1 (heq ▸ List.getElem_mem _)
        · simp only [uC, hs0, hs1, ↓reduceDIte] at heq; exact huF _ heq
    refine ⟨?_, ?_⟩
    · rintro (⟨s, h⟩ | ⟨s, h⟩)
      · exact hnotU s (Sum.inl.inj h)
      · exact Sum.inl_ne_inr h
    · rintro (⟨s, h⟩ | ⟨s, h⟩)
      · exact Sum.inr_ne_inl h
      · exact hnotU s (pm.injective (Sum.inr.inj h))
  -- Every u ∈ P₂.verts.dropLast has S (M.faceOf d) = S F + 1!
  have hP2_S : ∀ u ∈ P₂.verts.dropLast, ∀ d : Dart H, d.tail = Sum.inl u → S (M.faceOf d) = S F + 1 := by
    have hP2_alt : AltChain H pm v₁ (wF ⟨p % n, Nat.mod_lt _ (by omega)⟩) P₂.verts.dropLast := by
      refine ⟨P₂.hnodup.sublist (List.dropLast_sublist _), ?_, ?_, ?_, ?_⟩
      · intro h; rw [List.length_dropLast] at h; omega
      · intro _
        rw [List.getElem_dropLast]
        have h0 : P₂.verts[0]'(by omega) = P₂.head := (List.head_eq_getElem_zero P₂.hne).symm
        rw [h0, hP2h, Equiv.apply_symm_apply]; exact hdv_adj j
      · intro r hr
        rw [List.length_dropLast] at hr
        rw [List.getElem_dropLast, List.getElem_dropLast]
        exact P₂.hstep r (by omega)
      · intro _
        rw [List.getElem_dropLast]
        have hstep := P₂.hstep (P₂.verts.length - 2) (by omega)
        have hlast : P₂.verts[P₂.verts.length - 2 + 1]'(by omega) = uF ⟨p % n, Nat.mod_lt _ (by omega)⟩ := by
          have hP2l' : P₂.last = uF ⟨p % n, Nat.mod_lt _ (by omega)⟩ := hP2l
          rw [← hP2l', DirPath.last, List.getLast_eq_getElem]; congr 1; omega
        rw [hlast, hpm_face] at hstep
        have hidx : P₂.verts.dropLast.length - 1 = P₂.verts.length - 2 := by rw [List.length_dropLast]; omega
        simp only [hidx]; exact hstep
    apply altChain_S_const_of_avoid M pm hpm S B hS_rev_B hS_vtx_B v₁ _ P₂.verts.dropLast hP2_alt
      (fun u hu ↦ hnotB u (hP2_dl u hu) (fun h ↦ hP12_disj u h hu)) (S F + 1)
    intro d hd
    have hfe : feW pm (wF ⟨p % n, Nat.mod_lt _ (by omega)⟩) P₂.verts.dropLast = w_j := by
      have hne : P₂.verts.dropLast ≠ [] := by intro h; have := congrArg List.length h; rw [List.length_dropLast] at this; simp at this; omega
      cases hL : P₂.verts.dropLast with
      | nil => exact absurd hL hne
      | cons a tl =>
        simp only [feW]
        have ha : a = P₂.verts.dropLast[0]'(by rw [List.length_dropLast]; omega) := by simp [hL]
        rw [ha, List.getElem_dropLast]
        have h0 : P₂.verts[0]'(by omega) = P₂.head := (List.head_eq_getElem_zero P₂.hne).symm
        rw [h0, hP2h, Equiv.apply_symm_apply]
    rw [hfe] at hd
    have hdj_eq : d = d_v j ∨ d = Dart.rev (d_v j) := by
      have hpair : d.1.1 = (d_v j).1.1 := hd.trans (Prod.ext (hdv_u j).symm rfl)
      cases hb : d.1.2
      · left; apply Subtype.ext; exact Prod.ext hpair (by rw [hb]; exact (hdv_dir j).symm)
      · right; apply Subtype.ext; exact Prod.ext hpair (by rw [hb]; change true = !(d_v j).dir; rw [hdv_dir j]; rfl)
    have hS_dj : S (M.faceOf (d_v j)) = S F + 1 := hS_gt_i j hij (by omega)
    rcases hdj_eq with rfl | rfl
    · exact hS_dj
    · rw [← hS_rev (d_v j) (by by_contra hne; exact absurd ((hxC_dv j (by omega)).mp hne) (by omega))]
      exact hS_dj
  -- Find the LARGEST index k* < P₁'.verts.dropLast.length such that P₁'.verts.dropLast[k*] ∈ P₁.verts.dropLast!
  let L1' := P₁'.verts.dropLast
  have hL1'_len : 1 ≤ L1'.length := by dsimp [L1']; rw [List.length_dropLast]; omega
  let S_hit : Finset (Fin L1'.length) := Finset.univ.filter (fun r ↦ L1'[r.val] ∈ P₁.verts.dropLast)
  have hS_hit_ne : S_hit.Nonempty := by
    refine ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have h0' : L1'[0]'(by omega) = P₁'.head := by
      dsimp [L1']; rw [List.getElem_dropLast, DirPath.head, List.head_eq_getElem_zero]
    have h0 : P₁.verts.dropLast[0]'(by omega) = P₁.head := by
      rw [List.getElem_dropLast, DirPath.head, List.head_eq_getElem_zero]
    rw [h0', hP1'h, ← hP1h, ← h0]; exact List.getElem_mem _
  let k_star : Fin L1'.length := S_hit.max' hS_hit_ne
  have hk_star_mem : L1'[k_star.val] ∈ P₁.verts.dropLast := (Finset.mem_filter.mp (Finset.max'_mem S_hit hS_hit_ne)).2
  have hk_star_max : ∀ r : Fin L1'.length, k_star.val < r.val → L1'[r.val] ∉ P₁.verts.dropLast := by
    intro r hr hmem
    have hle := Finset.le_max' S_hit r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
    exact absurd hle (not_le.mpr hr)
  -- Show wF q' ∉ B (since 1 ≤ q' < t)!
  have hwFq'_notB : Sum.inr (wF ⟨q', by omega⟩) ∉ B := by
    rintro (⟨s, h⟩ | ⟨s, h⟩)
    · exact Sum.inr_ne_inl h
    · have hu : uF ⟨q', by omega⟩ = uC s := pm.injective (by rw [hpm_face]; exact Sum.inr.inj h)
      by_cases hs0 : s.val = 0
      · simp only [uC, hs0, ↓reduceDIte] at hu
        have := congrArg Fin.val (huF_inj (hu.trans huF_0.symm)); dsimp at this; omega
      · by_cases hs1 : s.val < 1 + k
        · simp only [uC, hs0, hs1, ↓reduceDIte] at hu; exact hP1_dl _ (List.getElem_mem _) ⟨q', by omega⟩ hu.symm
        · simp only [uC, hs0, hs1, ↓reduceDIte] at hu
          have := congrArg Fin.val (huF_inj hu); dsimp at this; omega
  -- Show every suffix vertex L1'[r] (k_star < r) has BipReachAvoiding H B (Sum.inl L1'[r]) (Sum.inr (wF q'))!
  have hsuf_reach : ∀ (d : ℕ) (r : ℕ) (hr : r < L1'.length), k_star.val < r → L1'.length - r = d →
      BipReachAvoiding H B (Sum.inl (L1'[r]'hr)) (Sum.inr (wF ⟨q', by omega⟩)) := by
    intro d
    induction d with
    | zero => intro r hr _ h0; omega
    | succ d ih =>
      intro r hr hrgt hd
      have hr_notB := hnotB (L1'[r]'hr) (hP1'_dl _ (List.getElem_mem hr)) (hk_star_max ⟨r, hr⟩ hrgt)
      by_cases hlast : r + 1 = L1'.length
      · have hstep := P₁'.hstep r (by dsimp [L1'] at hlast; rw [List.length_dropLast] at hlast; omega)
        have hlast_eq : P₁'.verts[r + 1]'(by dsimp [L1'] at hlast; rw [List.length_dropLast] at hlast; omega) = uF ⟨q', by omega⟩ := by
          have h1' : P₁'.last = uF ⟨q', by omega⟩ := hP1'l
          rw [← h1', DirPath.last, List.getLast_eq_getElem]; congr 1; dsimp [L1'] at hlast; rw [List.length_dropLast] at hlast; omega
        rw [hlast_eq, hpm_face] at hstep
        have hL1r : L1'[r]'hr = P₁'.verts[r]'(by dsimp [L1'] at hr; rw [List.length_dropLast] at hr; omega) := by
          dsimp [L1']; exact List.getElem_dropLast hr
        rw [← hL1r] at hstep
        exact BipReachAvoiding.stepU (BipReachAvoiding.refl hr_notB.1) hstep hwFq'_notB
      · have hr1 : r + 1 < L1'.length := by omega
        have hr1_notB := hnotB (L1'[r + 1]'hr1) (hP1'_dl _ (List.getElem_mem hr1)) (hk_star_max ⟨r + 1, hr1⟩ (by dsimp; omega))
        have hstep := P₁'.hstep r (by dsimp [L1'] at hr1; rw [List.length_dropLast] at hr1; omega)
        have hL1r : L1'[r]'hr = P₁'.verts[r]'(by dsimp [L1'] at hr; rw [List.length_dropLast] at hr; omega) := by
          dsimp [L1']; exact List.getElem_dropLast hr
        have hL1r1 : L1'[r + 1]'hr1 = P₁'.verts[r + 1]'(by dsimp [L1'] at hr1; rw [List.length_dropLast] at hr1; omega) := by
          dsimp [L1']; exact List.getElem_dropLast hr1
        rw [← hL1r, ← hL1r1] at hstep
        have h2steps : BipReachAvoiding H B (Sum.inl (L1'[r]'hr)) (Sum.inl (L1'[r + 1]'hr1)) :=
          BipReachAvoiding.stepW (BipReachAvoiding.stepU (BipReachAvoiding.refl hr_notB.1) hstep hr1_notB.2)
            (hpm (L1'[r + 1]'hr1)) hr1_notB.1
        exact h2steps.trans (ih (r + 1) hr1 (by omega) (by omega))
  -- Therefore NO suffix vertex L1'[r] (k_star < r) is in P₂.verts.dropLast!
  have hsuf_disj_P2 : ∀ (r : ℕ) (hr : r < L1'.length), k_star.val < r → L1'[r]'hr ∉ P₂.verts.dropLast := by
    intro r hr hrgt hmemP2
    have hreach := hsuf_reach (L1'.length - r) r hr hrgt rfl
    let d1 : Dart H := ⟨((L1'[r]'hr, pm (L1'[r]'hr)), false), hpm _⟩
    let d2 : Dart H := (M.φ^[2 * q']) d₀
    have hd2_tail : d2.tail = Sum.inr (wF ⟨q', by omega⟩) := htail_even ⟨q', by omega⟩
    have hSeq : S (M.faceOf d1) = S (M.faceOf d2) := hS_reach B hB_xC hreach d1 d2 rfl hd2_tail
    have h1 : S (M.faceOf d1) = S F + 1 := hP2_S _ hmemP2 d1 rfl
    have h2 : S (M.faceOf d2) = S F := by rw [hface_iter]
    rw [h1, h2] at hSeq
    have hne : ∀ a : ZMod 2, a + 1 ≠ a := by decide
    exact hne (S F) hSeq
  -- Splice P₁ up to m_star with P₁' after k_star!
  obtain ⟨m_star, hm_star, hm_star_eq⟩ := List.mem_iff_getElem.mp hk_star_mem
  let R_verts : List U := P₁.verts.take (m_star + 1) ++ P₁'.verts.drop (k_star.val + 1)
  have hm_lt : m_star + 1 < P₁.verts.length := by rw [List.length_dropLast] at hm_star; omega
  have hL1'_len : L1'.length = P₁'.verts.length - 1 := List.length_dropLast
  have hk_lt : k_star.val + 1 < P₁'.verts.length := by have hk' := k_star.isLt; omega
  have htake_len : (P₁.verts.take (m_star + 1)).length = m_star + 1 := List.length_take_of_le (by omega)
  have hdrop_len : (P₁'.verts.drop (k_star.val + 1)).length = P₁'.verts.length - (k_star.val + 1) := List.length_drop
  have hR_ne : R_verts ≠ [] := by
    intro h; have := congrArg List.length h; simp [R_verts, htake_len] at this
  have htake_sub : ∀ u ∈ P₁.verts.take (m_star + 1), u ∈ P₁.verts.dropLast := by
    intro u hu
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu
    rw [htake_len] at hidx
    rw [List.getElem_take]
    have hidx' : idx < P₁.verts.dropLast.length := by omega
    rw [← List.getElem_dropLast (h := hidx')]; exact List.getElem_mem hidx'
  have hR_nd : R_verts.Nodup := by
    rw [List.nodup_append]
    refine ⟨P₁.hnodup.sublist (List.take_sublist _ _), P₁'.hnodup.sublist (List.drop_sublist _ _), ?_⟩
    intro u hu1 v hv2 heq; subst heq
    have huP1 : u ∈ P₁.verts.dropLast := htake_sub u hu1
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hv2
    rw [hdrop_len] at hidx
    rw [List.getElem_drop] at hget
    by_cases hlast : k_star.val + 1 + idx = P₁'.verts.length - 1
    · have hu_last : u = uF ⟨q', by omega⟩ := by
        have h1' : P₁'.last = uF ⟨q', by omega⟩ := hP1'l
        rw [← hget, ← h1', DirPath.last, List.getLast_eq_getElem]; congr 1
      exact hP1_dl u huP1 ⟨q', by omega⟩ hu_last
    · have hlt' : k_star.val + 1 + idx < L1'.length := by omega
      have hget' : L1'[k_star.val + 1 + idx]'hlt' = u := by dsimp [L1']; rw [List.getElem_dropLast]; exact hget
      exact hk_star_max ⟨k_star.val + 1 + idx, hlt'⟩ (by dsimp; omega) (hget' ▸ huP1)
  have hR_step : ∀ r (hr : r + 1 < R_verts.length),
      H.adj (R_verts[r]'(Nat.lt_of_succ_lt hr)) (pm (R_verts[r + 1]'hr)) := by
    intro r hr
    by_cases hr1 : r + 1 < m_star + 1
    · rw [List.getElem_append_left (by rw [htake_len]; omega),
          List.getElem_append_left (by rw [htake_len]; omega),
          List.getElem_take, List.getElem_take]
      exact P₁.hstep r (by omega)
    · by_cases hr2 : r = m_star
      · rw [List.getElem_append_left (by rw [htake_len]; omega),
            List.getElem_append_right (by rw [htake_len]; omega),
            List.getElem_take, List.getElem_drop]
        have heq1 : P₁.verts[r]'(by omega) = P₁'.verts[k_star.val]'(by omega) := by
          have h1 : P₁.verts[r]'(by omega) = P₁.verts.dropLast[m_star]'hm_star := by
            rw [List.getElem_dropLast]; congr 1
          have h2 : P₁'.verts[k_star.val]'(by omega) = L1'[k_star.val] := by
            dsimp [L1']; rw [List.getElem_dropLast]
          rw [h1, hm_star_eq, ← h2]
        rw [heq1]
        have hidx : k_star.val + 1 + (r + 1 - (P₁.verts.take (m_star + 1)).length) = k_star.val + 1 := by
          rw [htake_len]; omega
        simp only [hidx]; exact P₁'.hstep k_star.val hk_lt
      · rw [List.getElem_append_right (by rw [htake_len]; omega),
            List.getElem_append_right (by rw [htake_len]; omega),
            List.getElem_drop, List.getElem_drop]
        have hidx : k_star.val + 1 + (r + 1 - (P₁.verts.take (m_star + 1)).length) =
            (k_star.val + 1 + (r - (P₁.verts.take (m_star + 1)).length)) + 1 := by
          rw [htake_len]; omega
        have hbound : (k_star.val + 1 + (r - (P₁.verts.take (m_star + 1)).length)) + 1 < P₁'.verts.length := by
          simp only [R_verts, List.length_append, htake_len, hdrop_len] at hr; rw [htake_len]; omega
        simp only [hidx]; exact P₁'.hstep (k_star.val + 1 + (r - (P₁.verts.take (m_star + 1)).length)) hbound
  let R₁ : DirPath H pm := ⟨R_verts, hR_ne, hR_nd, hR_step⟩
  have hR_head : R₁.head = pm.symm w_i := by
    simp only [R₁, DirPath.head, List.head_eq_getElem_zero, R_verts]
    rw [List.getElem_append_left (by rw [htake_len]; omega), List.getElem_take]
    rw [← List.head_eq_getElem_zero P₁.hne]; exact hP1h
  have hR_last : R₁.last = uF ⟨q', by omega⟩ := by
    simp only [R₁, DirPath.last, List.getLast_eq_getElem, R_verts]
    have hdrop_pos : 0 < (P₁'.verts.drop (k_star.val + 1)).length := by rw [hdrop_len]; omega
    rw [List.getElem_append_right (by simp only [List.length_append, htake_len, hdrop_len]; omega), List.getElem_drop]
    have h1' : P₁'.last = uF ⟨q', by omega⟩ := hP1'l
    rw [← h1', DirPath.last, List.getLast_eq_getElem]; congr 1
    simp only [List.length_append, htake_len, hdrop_len]; omega
  have hR_dl_mem : ∀ u ∈ R₁.verts.dropLast, u ∈ P₁.verts.dropLast ∨ ∃ (r : ℕ) (hr : r < L1'.length), k_star.val < r ∧ u = L1'[r]'hr := by
    intro u hu
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu
    rw [List.length_dropLast] at hidx
    rw [List.getElem_dropLast]
    by_cases hlt : idx < m_star + 1
    · left; rw [List.getElem_append_left (by rw [htake_len]; omega)]
      exact htake_sub _ (List.getElem_mem _)
    · right
      rw [List.getElem_append_right (by rw [htake_len]; omega), List.getElem_drop]
      have hidx' : k_star.val + 1 + (idx - (P₁.verts.take (m_star + 1)).length) < L1'.length := by
        simp only [R₁, R_verts, List.length_append, htake_len, hdrop_len] at hidx
        rw [htake_len]; omega
      refine ⟨k_star.val + 1 + (idx - (P₁.verts.take (m_star + 1)).length), hidx', by omega, ?_⟩
      dsimp [L1']; rw [List.getElem_dropLast]
  refine ⟨q', p, hq'1, by omega, htp, hpn, R₁, P₂, hR_head, hR_last, hP2h, hP2l, ?_, hP2_dl, ?_⟩
  · intro u hu r
    rcases hR_dl_mem u hu with h1 | ⟨idx, hidx, _, rfl⟩
    · exact hP1_dl u h1 r
    · exact hP1'_dl _ (List.getElem_mem hidx) r
  · intro u hu
    rcases hR_dl_mem u hu with h1 | ⟨idx, hidx, hgt, rfl⟩
    · exact hP12_disj u h1
    · exact hsuf_disj_P2 idx hidx hgt

end Lemma45StrictXY

end MathLean.Erdos151.D5.BicBoth

-- === Merged from hbicBoth_caseB_case6.lean ===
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

set_option maxHeartbeats 800000

open Classical

section Case6Wiring

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- Helper: lift a DirPath H pm avoiding face vertices uF to an AltChain G pmG
when pmG agrees with pm on P.verts.dropLast. -/
lemma dirPath_to_altChain_bicBoth
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    {pm : ({u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) ≃ ({w : {w : W // w ≠ w₀} // w ≠ w₂})}
    {pmG : U ≃ W}
    (u_start : U) (w_end : W)
    (P : DirPath (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) pm)
    (hP_len : 2 ≤ P.verts.length)
    (hP_dl_ne : ∀ u ∈ P.verts.dropLast,
      u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧
      pm u ≠ ⟨w₁, hdegU.1⟩)
    (hpm_agree : ∀ u ∈ P.verts.dropLast, pmG u.1.1 = (pm u).1.1)
    (hhead_adj : G.adj u_start (pm P.head).1.1)
    (hlast_eq : (pm P.last).1.1 = w_end)
    (hlast_ne_y : pm P.last ≠ ⟨w₁, hdegU.1⟩) :
    AltChain G pmG u_start w_end (P.verts.dropLast.map (fun u ↦ u.1.1)) := by
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  have hdl_len : P.verts.dropLast.length = P.verts.length - 1 := List.length_dropLast
  have hdl_pos : 0 < P.verts.dropLast.length := by omega
  have hG_adj_of_H : ∀ (u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
      (w : {w : {w : W // w ≠ w₀} // w ≠ w₂}), u ≠ x → w ≠ y → H.adj u w → G.adj u.1.1 w.1.1 := by
    intro u w hux hwy hadj
    have h1 := (bicBoth_adj_iff hdegW u w).mp hadj
    have hu1 : u.1.1 ≠ u₁ := fun h ↦ hux (Subtype.ext (Subtype.ext h))
    have hw1 : w.1 ≠ w₁ := fun h ↦ hwy (Subtype.ext h)
    simp only [hu1, hw1, ↓reduceIte] at h1
    exact h1
  refine ⟨(P.hnodup.sublist (List.dropLast_sublist _)).map (fun a b h ↦ Subtype.ext (Subtype.ext h)),
    fun h0 ↦ by simp at h0; omega, ?_, ?_, ?_⟩
  · intro hne
    have h0_mem : P.verts.dropLast[0]'hdl_pos ∈ P.verts.dropLast := List.getElem_mem hdl_pos
    have h0_eq : P.verts.dropLast[0]'hdl_pos = P.head := by
      rw [List.getElem_dropLast, DirPath.head, List.head_eq_getElem_zero]
    rw [List.getElem_map, hpm_agree _ h0_mem, h0_eq]
    exact hhead_adj
  · intro r hr
    rw [List.length_map] at hr
    rw [List.getElem_map, List.getElem_map]
    have hr1_mem : P.verts.dropLast[r + 1]'hr ∈ P.verts.dropLast := List.getElem_mem hr
    have hr_mem : P.verts.dropLast[r]'(Nat.lt_of_succ_lt hr) ∈ P.verts.dropLast := List.getElem_mem _
    rw [hpm_agree _ hr1_mem]
    have hstep := P.hstep r (by omega)
    rw [← List.getElem_dropLast (h := Nat.lt_of_succ_lt hr), ← List.getElem_dropLast (h := hr)] at hstep
    exact hG_adj_of_H _ _ (hP_dl_ne _ hr_mem).1 (hP_dl_ne _ hr1_mem).2 hstep
  · intro hne
    rw [List.getElem_map]
    have hlast_mem : P.verts.dropLast[P.verts.dropLast.length - 1]'(by omega) ∈ P.verts.dropLast := List.getElem_mem _
    have hstep := P.hstep (P.verts.length - 2) (by omega)
    have h1 : P.verts.dropLast[P.verts.dropLast.length - 1]'(by omega) = P.verts[P.verts.length - 2]'(by omega) := by
      rw [List.getElem_dropLast]; congr 1; omega
    have h2 : P.verts[P.verts.length - 2 + 1]'(by omega) = P.last := by
      rw [DirPath.last, List.getLast_eq_getElem]; congr 1; omega
    rw [h2] at hstep
    have hstep' := hG_adj_of_H _ _ (h1 ▸ (hP_dl_ne _ hlast_mem).1) hlast_ne_y hstep
    have hlen_m : (P.verts.dropLast.map (fun u ↦ u.1.1)).length - 1 = P.verts.length - 2 := by rw [List.length_map, List.length_dropLast]; omega
    rw [← hlast_eq, List.getElem_dropLast]; simp only [hlen_m]; exact hstep'

/-- Helper: lift P₁ (when pmG is flipped along P₁) to a MatchedChain G pmG u₂ w_end. -/
lemma dirPath_to_matchedChain_bicBoth
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    {pm : ({u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) ≃ ({w : {w : W // w ≠ w₀} // w ≠ w₂})}
    {pmG : U ≃ W}
    (u_start : U) (w_end : W)
    (P : DirPath (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) pm)
    (hP_len : 2 ≤ P.verts.length)
    (hP_dl_ne : ∀ u ∈ P.verts.dropLast,
      u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧
      pm u ≠ ⟨w₁, hdegU.1⟩)
    (hpm_u_start : pmG u_start = (pm P.head).1.1)
    (hpm_shift : ∀ (r : ℕ) (hr : r + 1 < P.verts.dropLast.length),
      pmG (P.verts.dropLast[r]'(Nat.lt_of_succ_lt hr)).1.1 = (pm (P.verts.dropLast[r + 1]'hr)).1.1)
    (hpm_last : pmG (P.verts.dropLast[P.verts.dropLast.length - 1]'(by rw [List.length_dropLast]; omega)).1.1 = w_end)
    (hpm_adj : ∀ u, (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj u (pm u)) :
    MatchedChain G pmG u_start w_end (P.verts.dropLast.map (fun u ↦ u.1.1)) := by
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  have hdl_len : P.verts.dropLast.length = P.verts.length - 1 := List.length_dropLast
  have hdl_pos : 0 < P.verts.dropLast.length := by omega
  have hG_adj_of_H : ∀ (u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
      (w : {w : {w : W // w ≠ w₀} // w ≠ w₂}), u ≠ x → w ≠ y → H.adj u w → G.adj u.1.1 w.1.1 := by
    intro u w hux hwy hadj
    have h1 := (bicBoth_adj_iff hdegW u w).mp hadj
    have hu1 : u.1.1 ≠ u₁ := fun h ↦ hux (Subtype.ext (Subtype.ext h))
    have hw1 : w.1 ≠ w₁ := fun h ↦ hwy (Subtype.ext h)
    simp only [hu1, hw1, ↓reduceIte] at h1
    exact h1
  refine ⟨(P.hnodup.sublist (List.dropLast_sublist _)).map (fun a b h ↦ Subtype.ext (Subtype.ext h)),
    fun h0 ↦ by simp at h0; omega, ?_, ?_, ?_⟩
  · intro hne
    rw [List.getElem_map, hpm_u_start]
    have h0_mem : P.verts.dropLast[0]'hdl_pos ∈ P.verts.dropLast := List.getElem_mem hdl_pos
    have h0_eq : P.verts.dropLast[0]'hdl_pos = P.head := by
      rw [List.getElem_dropLast, DirPath.head, List.head_eq_getElem_zero]
    rw [← h0_eq]
    exact hG_adj_of_H _ _ (hP_dl_ne _ h0_mem).1 (hP_dl_ne _ h0_mem).2 (hpm_adj _)
  · intro r hr
    rw [List.length_map] at hr
    rw [List.getElem_map, List.getElem_map, hpm_shift r hr]
    have hr1_mem : P.verts.dropLast[r + 1]'hr ∈ P.verts.dropLast := List.getElem_mem hr
    exact hG_adj_of_H _ _ (hP_dl_ne _ hr1_mem).1 (hP_dl_ne _ hr1_mem).2 (hpm_adj _)
  · intro hne
    rw [List.getElem_map]
    convert hpm_last using 2; simp

/-- Case 6 obs4D1 killer (H36b). -/
theorem hbicBoth_case6_obs4D1
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (M : SphereBipMap (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (F : M.F) (n : ℕ) (hn : 3 ≤ n) (d₀ : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hd₀_face : M.faceOf d₀ = F) (hd₀_dir : d₀.dir = true)
    (hper : (M.φ^[2 * n]) d₀ = d₀)
    (hmin : ∀ r, 0 < r → r < 2 * n → (M.φ^[r]) d₀ ≠ d₀)
    (hsurj : ∀ d, M.faceOf d = F → ∃ r < 2 * n, (M.φ^[r]) d₀ = d)
    (hx_eq : d₀.1.1.1 = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩)
    (t : ℕ) (ht2 : 2 ≤ t) (htn : t < n)
    (hy_eq : ((M.φ^[2 * t]) d₀).1.1.2 = ⟨w₁, hdegU.1⟩)
    (m : ℕ) (hm : 3 ≤ m)
    (hσ_per : (M.σ^[m]) (M.φ d₀) = M.φ d₀)
    (hσ_min : ∀ r, 0 < r → r < m → (M.σ^[r]) (M.φ d₀) ≠ M.φ d₀)
    (hσ_surj : ∀ d, d.tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ →
      ∃ r < m, (M.σ^[r]) (M.φ d₀) = d)
    (hy_tm1 : G.adj ((M.φ^[2 * (t - 1)]) d₀).1.1.1.1.1 w₁.1)
    (hy_t : G.adj ((M.φ^[2 * t]) d₀).1.1.1.1.1 w₂.1)
    (hx_w0 : G.adj u₁ d₀.1.1.2.1.1)
    (hx_w1 : G.adj u₂ ((M.φ^[2]) d₀).1.1.2.1.1)
    (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j + 1 < m)
    (hx_i : G.adj u₁ ((M.σ^[i]) (M.φ d₀)).1.1.2.1.1)
    (hx_j : G.adj u₂ ((M.σ^[j]) (M.φ d₀)).1.1.2.1.1) :
    False := by
  classical
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  have h4H : 4 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    bicBoth_card_U_ge_four h5 hGbr hpf hadj hdegW hdegU hHbr
  have : Nonempty ({u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ⊕ {w : {w : W // w ≠ w₀} // w ≠ w₂}) :=
    ⟨Sum.inl x⟩
  have hshH : StrictHall H := strictHall_of_isBrace hHbr h4H
  have h2H : IsBip2Connected H := isBip2Connected_of_strictHall hshH (by omega)
  obtain ⟨pm, hpm, hpm_face⟩ := exists_pm_fitting_face M hshH (by omega) F n (by omega) d₀ hd₀_face hd₀_dir hper hmin
  have hd₀_head : d₀.head = Sum.inl x := by
    rcases h : d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩; rw [h] at hd₀_dir hx_eq; simp [Dart.dir] at hd₀_dir; subst hd₀_dir; simpa [Dart.head] using hx_eq
  obtain ⟨q, p, hq1, hqt, htp, hpn, P₁, P₂, hP1h, hP1l, hP2h, hP2l, hP1_dl, hP2_dl, hP12_disj⟩ :=
    mccuaig_lemma45_strict_xy hHbr h4H M h2H x F n hn d₀ hd₀_face hd₀_dir hd₀_head hper hmin hsurj
      m hm hσ_per hσ_min pm hpm hpm_face t ht2 htn i j hi hij hj
  let uF : Fin n → {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := fun r ↦ ((M.φ^[2 * r.val]) d₀).1.1.1
  let wF : Fin n → {w : {w : W // w ≠ w₀} // w ≠ w₂} := fun r ↦ ((M.φ^[2 * r.val]) d₀).1.1.2
  have huF_0 : uF ⟨0, by omega⟩ = x := hx_eq
  have hwF_t : wF ⟨t, htn⟩ = y := hy_eq
  have hdir_φ : ∀ d : Dart H, (M.φ d).dir = !d.dir := fun d ↦ by
    have ht : (M.φ d).tail = d.head := M.tail_φ d
    rcases hfd : M.φ d with ⟨⟨⟨u', w'⟩, b'⟩, _⟩
    rcases hd : d with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [hfd, hd] at ht
    cases b <;> cases b' <;> simp [Dart.tail, Dart.head, Dart.dir] at ht ⊢
  have hdir_even : ∀ k, ((M.φ^[2 * k]) d₀).dir = true := fun k ↦ by
    induction k with
    | zero => exact hd₀_dir
    | succ k ih => rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply',
        hdir_φ, Function.iterate_succ_apply', hdir_φ, ih]; rfl
  have htail_even : ∀ r : Fin n, ((M.φ^[2 * r.val]) d₀).tail = Sum.inr (wF r) := by
    intro r; have hdir := hdir_even r.val
    rcases h : (M.φ^[2 * r.val]) d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [h] at hdir; simp [Dart.dir] at hdir; subst hdir; simp [Dart.tail, wF, h]
  have htail_odd : ∀ r : Fin n, ((M.φ^[2 * r.val + 1]) d₀).tail = Sum.inl (uF r) := by
    intro r; rw [Function.iterate_succ_apply', M.tail_φ]; have hdir := hdir_even r.val
    rcases h : (M.φ^[2 * r.val]) d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [h] at hdir; simp [Dart.dir] at hdir; subst hdir; simp [Dart.head, uF, h]
  have hface_iter : ∀ k, M.faceOf ((M.φ^[k]) d₀) = F := fun k ↦ by
    induction k with | zero => exact hd₀_face | succ k ih => rw [Function.iterate_succ_apply', M.faceOf_φ, ih]
  have hface_inj : ∀ a b, a < 2 * n → b < 2 * n → ((M.φ^[a]) d₀).tail = ((M.φ^[b]) d₀).tail → a = b := by
    intro a b ha hb ht
    have hdeq : (M.φ^[a]) d₀ = (M.φ^[b]) d₀ :=
      CaseB2.SphereBipMap.face_simple_tail M h2H _ _ ((hface_iter a).trans (hface_iter b).symm) ht
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (M.φ^[b - a]) d₀ = d₀ := by
        have h2 : (M.φ^[a]) ((M.φ^[b - a]) d₀) = (M.φ^[a]) d₀ := by
          rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]; exact hdeq.symm
        exact (Equiv.Perm.iterate_eq_pow _ _ ▸ (M.φ ^ a).injective) h2
      exact hmin (b - a) (by omega) (by omega) h1
    · have h1 : (M.φ^[a - b]) d₀ = d₀ := by
        have h2 : (M.φ^[b]) ((M.φ^[a - b]) d₀) = (M.φ^[b]) d₀ := by
          rw [← Function.iterate_add_apply, show b + (a - b) = a by omega]; exact hdeq
        exact (Equiv.Perm.iterate_eq_pow _ _ ▸ (M.φ ^ b).injective) h2
      exact hmin (a - b) (by omega) (by omega) h1
  have huF_inj : Function.Injective uF := fun a b h ↦ by
    have := hface_inj (2 * a.val + 1) (2 * b.val + 1) (by omega) (by omega) (by rw [htail_odd, htail_odd, h])
    exact Fin.ext (by omega)
  have hwF_inj : Function.Injective wF := fun a b h ↦ by
    have := hface_inj (2 * a.val) (2 * b.val) (by omega) (by omega) (by rw [htail_even, htail_even, h])
    exact Fin.ext (by omega)
  have hadj_F_next : ∀ r : Fin n, H.adj (uF r) (wF ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro r
    have h1 : ((M.φ^[2 * r.val + 1]) d₀).tail = Sum.inl (uF r) := htail_odd r
    have h2' : ((M.φ^[2 * r.val + 1]) d₀).head = Sum.inr (wF ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
      rw [← M.tail_φ, ← Function.iterate_succ_apply' M.φ]
      by_cases hlast : r.val + 1 = n
      · rw [show (2 * r.val + 1).succ = 2 * n by omega, hper]
        have h0 : (⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; rw [hlast, Nat.mod_self])
        rw [h0]; exact htail_even ⟨0, by omega⟩
      · have h0 : (⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨r.val + 1, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [h0, show (2 * r.val + 1).succ = 2 * (r.val + 1) by omega]
        exact htail_even ⟨r.val + 1, by omega⟩
    rcases h : (M.φ^[2 * r.val + 1]) d₀ with ⟨⟨⟨u, w⟩, b⟩, hadj'⟩
    rw [h] at h1 h2'; cases b
    · simp only [Dart.tail, Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq] at h1
      simp only [Dart.head, Bool.false_eq_true, ↓reduceIte, Sum.inr.injEq] at h2'
      exact h1 ▸ h2' ▸ hadj'
    · simp only [Dart.tail, ↓reduceIte] at h1; exact absurd h1 (by simp)
  have hu01 : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
  have hu12 : u₁ ≠ u₂ := hdegW.1
  have hw01 : w₀ ≠ w₁.1 := w₁.2.symm
  have hw02 : w₀ ≠ w₂.1 := w₂.2.symm
  have hw12 : w₁.1 ≠ w₂.1 := fun h ↦ hdegU.1 (Subtype.ext h)
  have hadj10 : G.adj u₁ w₀ := ((hdegW.2 u₁).mpr (Or.inl rfl)).1
  have hadj20 : G.adj u₂ w₀ := ((hdegW.2 u₂).mpr (Or.inr rfl)).1
  have hadj01 : G.adj u₀ w₁.1 := by
    have h1 := (hdegU.2 w₁).mpr (Or.inl rfl)
    simp only [bicontractW, hu01, ↓reduceIte, deleteEdge] at h1
    exact h1.1
  have hadj02 : G.adj u₀ w₂.1 := by
    have h1 := (hdegU.2 w₂).mpr (Or.inr rfl)
    simp only [bicontractW, hu01, ↓reduceIte, deleteEdge] at h1
    exact h1.1
  let uC : Fin n → U := fun r ↦ (uF r).1.1
  let wC : Fin n → W := fun r ↦ (wF r).1.1
  have huC_inj : Function.Injective uC := fun a b h ↦ huF_inj (Subtype.ext (Subtype.ext h))
  have hwC_inj : Function.Injective wC := fun a b h ↦ hwF_inj (Subtype.ext (Subtype.ext h))
  have huC_ne : ∀ r : Fin n, 1 ≤ r.val → uC r ≠ u₀ ∧ uC r ≠ u₁ ∧ uC r ≠ u₂ := by
    intro r hr
    refine ⟨fun h ↦ (uF r).2 (Subtype.ext h), fun h ↦ ?_, (uF r).1.2⟩
    have : uF r = uF ⟨0, by omega⟩ := Subtype.ext (Subtype.ext (h.trans (congrArg (fun z ↦ z.1.1) huF_0.symm)))
    have := congrArg Fin.val (huF_inj this); dsimp at this; omega
  have hwC_ne : ∀ r : Fin n, r.val ≠ t → wC r ≠ w₀ ∧ wC r ≠ w₁.1 ∧ wC r ≠ w₂.1 := by
    intro r hr
    refine ⟨(wF r).1.2, fun h ↦ ?_, fun h ↦ (wF r).2 (Subtype.ext h)⟩
    have : wF r = wF ⟨t, htn⟩ := Subtype.ext (Subtype.ext (h.trans (congrArg (fun z ↦ z.1.1) hwF_t.symm)))
    exact hr (congrArg Fin.val (hwF_inj this))
  have hG_adj_of_H : ∀ (u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
      (w : {w : {w : W // w ≠ w₀} // w ≠ w₂}), u ≠ x → w ≠ y → H.adj u w → G.adj u.1.1 w.1.1 := by
    intro u w hux hwy h1
    have h2 := (bicBoth_adj_iff hdegW u w).mp h1
    have hu1 : u.1.1 ≠ u₁ := fun h ↦ hux (Subtype.ext (Subtype.ext h))
    have hw1 : w.1 ≠ w₁ := fun h ↦ hwy (Subtype.ext h)
    simp only [hu1, hw1, ↓reduceIte] at h2
    exact h2
  let fpm : U → W := fun u ↦
    if u = u₀ then w₀
    else if u = u₁ then wC ⟨0, by omega⟩
    else if u = u₂ then wC ⟨1, by omega⟩
    else if h : ∃ r : Fin n, u = uC r then
      let r := Classical.choose h
      if hr1 : 1 ≤ r.val ∧ r.val + 1 < t then wC ⟨r.val + 1, by omega⟩
      else if r.val = t - 1 then w₁.1
      else if r.val = t then w₂.1
      else wC r
    else
      if hu2 : u ≠ u₂ then
        if hu0 : (⟨u, hu2⟩ : {u : U // u ≠ u₂}) ≠ ⟨u₀, hu₀⟩ then
          (pm ⟨⟨u, hu2⟩, hu0⟩).1.1
        else w₀
      else w₀
  have hfpm_0 : fpm u₀ = w₀ := by simp [fpm]
  have hfpm_1 : fpm u₁ = wC ⟨0, by omega⟩ := by simp [fpm, hu01.symm]
  have hfpm_2 : fpm u₂ = wC ⟨1, by omega⟩ := by simp [fpm, hu₀.symm, hu12.symm]
  have hfpm_uC : ∀ (r : Fin n) (hr : 1 ≤ r.val),
      fpm (uC r) =
        if hr1 : 1 ≤ r.val ∧ r.val + 1 < t then wC ⟨r.val + 1, by omega⟩
        else if r.val = t - 1 then w₁.1
        else if r.val = t then w₂.1
        else wC r := by
    intro r hr
    have hne := huC_ne r hr
    have hex : ∃ s : Fin n, uC r = uC s := ⟨r, rfl⟩
    have hch : Classical.choose hex = r := huC_inj (Classical.choose_spec hex).symm
    simp only [fpm, hne.1, hne.2.1, hne.2.2, ↓reduceIte, hex, ↓reduceDIte, hch]
  have hfpm_other : ∀ (u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}),
      (∀ r : Fin n, u ≠ uF r) → fpm u.1.1 = (pm u).1.1 := by
    intro u hnotF
    have hne0 : u.1.1 ≠ u₀ := fun h ↦ u.2 (Subtype.ext h)
    have hne1 : u.1.1 ≠ u₁ := fun h ↦ hnotF ⟨0, by omega⟩ (Subtype.ext (Subtype.ext (h.trans (congrArg (fun z ↦ z.1.1) huF_0.symm))))
    have hne2 : u.1.1 ≠ u₂ := u.1.2
    have hnoex : ¬ ∃ r : Fin n, u.1.1 = uC r := by rintro ⟨r, hr⟩; exact hnotF r (Subtype.ext (Subtype.ext hr))
    simp only [fpm, hne0, hne1, hne2, hnoex, ↓reduceIte, ↓reduceDIte]
    rw [dif_pos hne2, dif_pos u.2]
  have hfpm_adj : ∀ u : U, G.adj u (fpm u) := by
    intro u
    by_cases h0 : u = u₀
    · subst h0; rw [hfpm_0]; exact hadj
    · by_cases h1 : u = u₁
      · subst h1; rw [hfpm_1]; exact hx_w0
      · by_cases h2 : u = u₂
        · subst h2; rw [hfpm_2]; exact hx_w1
        · let uH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u, h2⟩, fun h ↦ h0 (congrArg Subtype.val h)⟩
          by_cases hF : ∃ r : Fin n, uH = uF r
          · rcases hF with ⟨r, hr⟩
            have hu_eq : u = uC r := congrArg (fun z ↦ z.1.1) hr
            have hr1 : 1 ≤ r.val := by
              by_contra hlt; have : r = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [this, huF_0] at hr; exact h1 (congrArg (fun z ↦ z.1.1) hr)
            rw [hu_eq, hfpm_uC r hr1]
            split_ifs with hQ htm1 ht
            · have hnext := hG_adj_of_H (uF r) (wF ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩)
                (fun h ↦ (huC_ne r hr1).2.1 (congrArg (fun z ↦ z.1.1) h))
                (fun h ↦ (hwC_ne ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)).2.1
                  (congrArg (fun z ↦ z.1.1) h))
                (hadj_F_next r)
              have hmod : (⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨r.val + 1, by omega⟩ :=
                Fin.ext (Nat.mod_eq_of_lt (by omega))
              simpa [wC, hmod] using hnext
            · have : r = ⟨t - 1, by omega⟩ := Fin.ext htm1
              rw [this]; exact hy_tm1
            · have : r = ⟨t, htn⟩ := Fin.ext ht
              rw [this]; exact hy_t
            · exact hG_adj_of_H (uF r) (wF r)
                (fun h ↦ (huC_ne r hr1).2.1 (congrArg (fun z ↦ z.1.1) h))
                (fun h ↦ (hwC_ne r (by omega)).2.1 (congrArg (fun z ↦ z.1.1) h))
                (by have h1 := hpm (uF r); rw [hpm_face r] at h1; exact h1)
          · push Not at hF
            have heq : fpm u = (pm uH).1.1 := hfpm_other uH hF
            rw [heq]
            have hne_x : uH ≠ x := fun h ↦ hF ⟨0, by omega⟩ (h.trans huF_0.symm)
            have hne_y : pm uH ≠ y := fun h ↦ by
              have : uH = uF ⟨t, htn⟩ := pm.injective (h.trans (hwF_t.symm.trans (hpm_face ⟨t, htn⟩).symm))
              exact hF ⟨t, htn⟩ this
            exact hG_adj_of_H uH (pm uH) hne_x hne_y (hpm uH)
  -- Fast injectivity of fpm via explicit range tags (0=w₀, 1=w₁, 2=w₂, 3=wC r, 4=other):
  have hfpm_inj : Function.Injective fpm := by
    have hother_not : ∀ (u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}),
        (∀ r : Fin n, u ≠ uF r) →
        fpm u.1.1 ≠ w₀ ∧ fpm u.1.1 ≠ w₁.1 ∧ fpm u.1.1 ≠ w₂.1 ∧ ∀ r : Fin n, fpm u.1.1 ≠ wC r := by
      intro u hnotF
      rw [hfpm_other u hnotF]
      refine ⟨(pm u).1.2, fun h ↦ ?_, fun h ↦ (pm u).2 (Subtype.ext h), fun r h ↦ ?_⟩
      · have : pm u = wF ⟨t, htn⟩ := Subtype.ext (Subtype.ext (h.trans (congrArg (fun z ↦ z.1.1) hwF_t.symm)))
        exact hnotF ⟨t, htn⟩ (pm.injective (this.trans (hpm_face ⟨t, htn⟩).symm))
      · have : pm u = wF r := Subtype.ext (Subtype.ext h)
        exact hnotF r (pm.injective (this.trans (hpm_face r).symm))
    -- Compute the unique preimage of each w in W:
    let gpm : W → U := fun w ↦
      if w = w₀ then u₀
      else if w = w₁.1 then uC ⟨t - 1, by omega⟩
      else if w = w₂.1 then uC ⟨t, htn⟩
      else if h : ∃ r : Fin n, w = wC r then
        let r := Classical.choose h
        if r.val = 0 then u₁
        else if r.val = 1 then u₂
        else if r.val < t then uC ⟨r.val - 1, by omega⟩
        else uC r
      else
        if hw0 : w ≠ w₀ then
          if hw2 : (⟨w, hw0⟩ : {w : W // w ≠ w₀}) ≠ w₂ then
            (pm.symm ⟨⟨w, hw0⟩, hw2⟩).1.1
          else u₀
        else u₀
    have hleft : Function.LeftInverse gpm fpm := by
      intro u
      by_cases h0 : u = u₀
      · subst h0; simp [gpm, hfpm_0]
      · by_cases h1 : u = u₁
        · subst h1
          have hne := hwC_ne ⟨0, by omega⟩ (by dsimp; omega)
          have hex : ∃ r : Fin n, wC ⟨0, by omega⟩ = wC r := ⟨⟨0, by omega⟩, rfl⟩
          have hch : Classical.choose hex = ⟨0, by omega⟩ := hwC_inj (Classical.choose_spec hex).symm
          simp [gpm, hfpm_1, hne.1, hne.2.1, hne.2.2, hex, hch]
        · by_cases h2 : u = u₂
          · subst h2
            have hne := hwC_ne ⟨1, by omega⟩ (by dsimp; omega)
            have hex : ∃ r : Fin n, wC ⟨1, by omega⟩ = wC r := ⟨⟨1, by omega⟩, rfl⟩
            have hch : Classical.choose hex = ⟨1, by omega⟩ := hwC_inj (Classical.choose_spec hex).symm
            simp [gpm, hfpm_2, hne.1, hne.2.1, hne.2.2, hex, hch]
          · let uH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u, h2⟩, fun h ↦ h0 (congrArg Subtype.val h)⟩
            by_cases hF : ∃ r : Fin n, uH = uF r
            · rcases hF with ⟨r, hr⟩
              have hu_eq : u = uC r := congrArg (fun z ↦ z.1.1) hr
              have hr1 : 1 ≤ r.val := by
                by_contra hlt; have : r = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [this, huF_0] at hr; exact h1 (congrArg (fun z ↦ z.1.1) hr)
              rw [hu_eq, hfpm_uC r hr1]
              by_cases hQ : 1 ≤ r.val ∧ r.val + 1 < t
              · rw [dif_pos hQ]
                have hne := hwC_ne ⟨r.val + 1, by omega⟩ (by dsimp; omega)
                have hex : ∃ s : Fin n, wC ⟨r.val + 1, by omega⟩ = wC s := ⟨⟨r.val + 1, by omega⟩, rfl⟩
                have hch : Classical.choose hex = ⟨r.val + 1, by omega⟩ := hwC_inj (Classical.choose_spec hex).symm
                simp only [gpm, hne.1, hne.2.1, hne.2.2, ↓reduceIte, hex, ↓reduceDIte, hch]
                simp only [show r.val + 1 ≠ 0 by omega, show r.val + 1 ≠ 1 by omega, show r.val + 1 < t by omega, ↓reduceIte]
                exact congrArg uC (Fin.ext (by simp))
              · rw [dif_neg hQ]
                by_cases htm1 : r.val = t - 1
                · simp only [htm1, ↓reduceIte, gpm, hw01.symm]; exact congrArg uC (Fin.ext (by dsimp; omega))
                · simp only [htm1, ↓reduceIte]
                  by_cases ht : r.val = t
                  · simp only [ht, ↓reduceIte, gpm, hw02.symm, hw12.symm]; exact congrArg uC (Fin.ext (by dsimp; omega))
                  · simp only [ht, ↓reduceIte]
                    have hne := hwC_ne r (by omega)
                    have hex : ∃ s : Fin n, wC r = wC s := ⟨r, rfl⟩
                    have hch : Classical.choose hex = r := hwC_inj (Classical.choose_spec hex).symm
                    simp only [gpm, hne.1, hne.2.1, hne.2.2, ↓reduceIte, hex, ↓reduceDIte, hch]
                    simp only [show r.val ≠ 0 by omega, show r.val ≠ 1 by omega, show ¬(r.val < t) by omega, ↓reduceIte]
            · push Not at hF
              have hna := hother_not uH hF
              have hnoex : ¬ ∃ r : Fin n, fpm u = wC r := by rintro ⟨r, hr⟩; exact hna.2.2.2 r hr
              have heq : fpm u = (pm uH).1.1 := hfpm_other uH hF
              have hw2' : (⟨fpm u, hna.1⟩ : {w : W // w ≠ w₀}) ≠ w₂ := fun h ↦ hna.2.2.1 (congrArg Subtype.val h)
              simp only [gpm, hna.1, hna.2.1, hna.2.2.1, hnoex, ↓reduceIte, ↓reduceDIte]
              rw [dif_pos hna.1, dif_pos hw2']
              have hsub : (⟨⟨fpm u, hna.1⟩, hw2'⟩ : {w : {w : W // w ≠ w₀} // w ≠ w₂}) = pm uH := Subtype.ext (Subtype.ext heq)
              rw [hsub, Equiv.symm_apply_apply]
              have hna1 : fpm u ≠ w₀ := hna.1; have hna2 : fpm u ≠ w₁.1 := hna.2.1; have hna3 : fpm u ≠ w₂.1 := hna.2.2.1
              simp [hna1, hna2, hna3, uH]
    exact hleft.injective
  have hcardUW : Fintype.card U = Fintype.card W := by
    exact hGbr.1
  let pmG : U ≃ W := Equiv.ofBijective fpm ((Fintype.bijective_iff_injective_and_card fpm).mpr ⟨hfpm_inj, hcardUW⟩)
  have hP1_len : 2 ≤ P₁.verts.length := by
    by_contra hlt
    have h1 : P₁.verts.length = 1 := by have := List.length_pos_of_ne_nil P₁.hne; omega
    have hhl : P₁.head = P₁.last := by
      simp only [DirPath.head, DirPath.last, List.head_eq_getElem_zero, List.getLast_eq_getElem]; congr 1; omega
    have hw : ((M.σ^[i]) (M.φ d₀)).1.1.2 = wF ⟨q, by omega⟩ := by
      have := congrArg pm (hP1h.symm.trans (hhl.trans hP1l))
      rw [Equiv.apply_symm_apply, hpm_face] at this; exact this
    have hd_u : ((M.σ^[i]) (M.φ d₀)).1.1.1 = x := by
      have hiter : ∀ k, ((M.σ^[k]) (M.φ d₀)).tail = Sum.inl x := fun k ↦ by
        induction k with
        | zero =>
          have h1 := htail_odd ⟨0, by omega⟩; simp only [Nat.mul_zero, Nat.zero_add] at h1
          exact h1.trans (congrArg Sum.inl huF_0)
        | succ k ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
      have ht := hiter i
      rcases h : (M.σ^[i]) (M.φ d₀) with ⟨⟨⟨u, w⟩, b⟩, _⟩
      rw [h] at ht; cases b <;> simp [Dart.tail] at ht; exact ht
    by_cases hq1' : q = 1
    · have hw1 : wF ⟨1, by omega⟩ = (M.φ d₀).1.1.2 := by
        have h1 := htail_even ⟨1, by omega⟩
        have h2' : ((M.φ^[2]) d₀).tail = (M.φ d₀).head := M.tail_φ (M.φ d₀)
        have hdir : (M.φ d₀).dir = false := by rw [hdir_φ, hd₀_dir]; rfl
        have hhead : (M.φ d₀).head = Sum.inr (M.φ d₀).1.1.2 := by
          rcases h : M.φ d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩; rw [h] at hdir; simp [Dart.dir] at hdir; subst hdir; rfl
        exact Sum.inr.inj (h1.symm.trans (h2'.trans hhead))
      have hw_eq : ((M.σ^[i]) (M.φ d₀)).1.1.2 = (M.φ d₀).1.1.2 := by
        have hqeq : (⟨q, by omega⟩ : Fin n) = ⟨1, by omega⟩ := Fin.ext hq1'
        rw [hw, hqeq, hw1]
      have hdir_i : ((M.σ^[i]) (M.φ d₀)).dir = false := by
        have hiter : ∀ k, ((M.σ^[k]) (M.φ d₀)).tail = Sum.inl x := fun k ↦ by
          induction k with
          | zero =>
            have h1 := htail_odd ⟨0, by omega⟩; simp only [Nat.mul_zero, Nat.zero_add] at h1
            exact h1.trans (congrArg Sum.inl huF_0)
          | succ k ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
        have ht := hiter i
        rcases h : (M.σ^[i]) (M.φ d₀) with ⟨⟨⟨u, w⟩, b⟩, _⟩
        rw [h] at ht; cases b <;> simp [Dart.tail, Dart.dir] at ht ⊢
      have hdir_0 : (M.φ d₀).dir = false := by rw [hdir_φ, hd₀_dir]; rfl
      have h0_u : (M.φ d₀).1.1.1 = x := by
        have h1 := htail_odd ⟨0, by omega⟩; simp only [Nat.mul_zero, Nat.zero_add, Function.iterate_one] at h1
        rcases h : M.φ d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
        rw [h] at h1; cases b <;> simp [Dart.tail] at h1; exact h1.trans huF_0
      have hd_eq : (M.σ^[i]) (M.φ d₀) = M.φ d₀ := by
        apply Subtype.ext; exact Prod.ext (Prod.ext (hd_u.trans h0_u.symm) hw_eq) (hdir_i.trans hdir_0.symm)
      exact hσ_min i (by omega) (by omega) hd_eq
    · have hadj_c : BipAdj H ((M.φ^[1]) d₀).tail ((M.φ^[2 * q]) d₀).tail := by
        have h1 := htail_odd ⟨0, by omega⟩; simp only [Nat.mul_zero, Nat.zero_add] at h1
        rw [h1, htail_even ⟨q, by omega⟩, huF_0]
        exact hw ▸ hd_u ▸ ((M.σ^[i]) (M.φ d₀)).2
      have hch := face_chordless hHbr h4H M h2H F n (by omega) d₀ hd₀_face hper hmin 1 (2 * q) (by omega) (by omega) hadj_c
      omega
  have hP2_len : 2 ≤ P₂.verts.length := by
    by_contra hlt
    have h1 : P₂.verts.length = 1 := by have := List.length_pos_of_ne_nil P₂.hne; omega
    have hhl : P₂.head = P₂.last := by
      simp only [DirPath.head, DirPath.last, List.head_eq_getElem_zero, List.getLast_eq_getElem]; congr 1; omega
    have hw : ((M.σ^[j]) (M.φ d₀)).1.1.2 = wF ⟨p % n, Nat.mod_lt _ (by omega)⟩ := by
      have := congrArg pm (hP2h.symm.trans (hhl.trans hP2l))
      rw [Equiv.apply_symm_apply, hpm_face] at this; exact this
    have hd_u : ((M.σ^[j]) (M.φ d₀)).1.1.1 = x := by
      have hiter : ∀ k, ((M.σ^[k]) (M.φ d₀)).tail = Sum.inl x := fun k ↦ by
        induction k with
        | zero =>
          have h1 := htail_odd ⟨0, by omega⟩; simp only [Nat.mul_zero, Nat.zero_add] at h1
          exact h1.trans (congrArg Sum.inl huF_0)
        | succ k ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
      have ht := hiter j
      rcases h : (M.σ^[j]) (M.φ d₀) with ⟨⟨⟨u, w⟩, b⟩, _⟩
      rw [h] at ht; cases b <;> simp [Dart.tail] at ht; exact ht
    by_cases hpn' : p = n
    · have hw0 : wF ⟨p % n, Nat.mod_lt _ (by omega)⟩ = ((M.σ^[m - 1]) (M.φ d₀)).1.1.2 := by
        have hmod : (⟨p % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext (by dsimp; rw [hpn', Nat.mod_self])
        rw [hmod]
        have hlast : (M.σ^[m - 1]) (M.φ d₀) = Dart.rev d₀ := by
          apply M.σ.injective
          rw [← Function.iterate_succ_apply' M.σ, show (m - 1).succ = m by omega, hσ_per]
          rfl
        rw [hlast]; rfl
      have hw_eq : ((M.σ^[j]) (M.φ d₀)).1.1.2 = ((M.σ^[m - 1]) (M.φ d₀)).1.1.2 := hw.trans hw0
      have hdir_j : ((M.σ^[j]) (M.φ d₀)).dir = false := by
        have hiter : ∀ k, ((M.σ^[k]) (M.φ d₀)).tail = Sum.inl x := fun k ↦ by
          induction k with
          | zero =>
            have h1 := htail_odd ⟨0, by omega⟩; simp only [Nat.mul_zero, Nat.zero_add] at h1
            exact h1.trans (congrArg Sum.inl huF_0)
          | succ k ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
        have ht := hiter j
        rcases h : (M.σ^[j]) (M.φ d₀) with ⟨⟨⟨u, w⟩, b⟩, _⟩
        rw [h] at ht; cases b <;> simp [Dart.tail, Dart.dir] at ht ⊢
      have hdir_m : ((M.σ^[m - 1]) (M.φ d₀)).dir = false := by
        have hlast : (M.σ^[m - 1]) (M.φ d₀) = Dart.rev d₀ := by
          apply M.σ.injective
          rw [← Function.iterate_succ_apply' M.σ, show (m - 1).succ = m by omega, hσ_per]; rfl
        rw [hlast]; exact by rcases h : d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩; rw [h] at hd₀_dir; simp [Dart.rev, Dart.dir] at hd₀_dir ⊢; exact hd₀_dir
      have hm_u : ((M.σ^[m - 1]) (M.φ d₀)).1.1.1 = x := by
        have hlast : (M.σ^[m - 1]) (M.φ d₀) = Dart.rev d₀ := by
          apply M.σ.injective
          rw [← Function.iterate_succ_apply' M.σ, show (m - 1).succ = m by omega, hσ_per]; rfl
        rw [hlast]; exact hx_eq
      have hd_eq : (M.σ^[j]) (M.φ d₀) = (M.σ^[m - 1]) (M.φ d₀) := by
        apply Subtype.ext; exact Prod.ext (Prod.ext (hd_u.trans hm_u.symm) hw_eq) (hdir_j.trans hdir_m.symm)
      have hdiff : (M.σ^[m - 1 - j]) (M.φ d₀) = M.φ d₀ := by
        have h1 : (M.σ^[j]) ((M.σ^[m - 1 - j]) (M.φ d₀)) = (M.σ^[j]) (M.φ d₀) := by
          rw [← Function.iterate_add_apply, show j + (m - 1 - j) = m - 1 by omega]; exact hd_eq.symm
        exact (Equiv.Perm.iterate_eq_pow _ _ ▸ (M.σ ^ j).injective) h1
      exact hσ_min (m - 1 - j) (by omega) (by omega) hdiff
    · have hmod : p % n = p := Nat.mod_eq_of_lt (by omega)
      have hadj_c : BipAdj H ((M.φ^[1]) d₀).tail ((M.φ^[2 * p]) d₀).tail := by
        have h1 := htail_odd ⟨0, by omega⟩; simp only [Nat.mul_zero, Nat.zero_add] at h1
        rw [h1, htail_even ⟨p, by omega⟩, huF_0]
        have hpm' : wF ⟨p % n, Nat.mod_lt _ (by omega)⟩ = wF ⟨p, by omega⟩ := congrArg wF (Fin.ext hmod)
        rw [hpm'] at hw
        exact hw ▸ hd_u ▸ ((M.σ^[j]) (M.φ d₀)).2
      have hch := face_chordless hHbr h4H M h2H F n (by omega) d₀ hd₀_face hper hmin 1 (2 * p) (by omega) (by omega) hadj_c
      omega
  have hP1_dl_ne : ∀ u ∈ P₁.verts.dropLast, u ≠ x ∧ pm u ≠ y := fun u hu ↦
    ⟨fun h ↦ hP1_dl u hu ⟨0, by omega⟩ (h.trans huF_0.symm),
     fun h ↦ hP1_dl u hu ⟨t, htn⟩ (pm.injective (h.trans (hwF_t.symm.trans (hpm_face ⟨t, htn⟩).symm)))⟩
  have hP2_dl_ne : ∀ u ∈ P₂.verts.dropLast, u ≠ x ∧ pm u ≠ y := fun u hu ↦
    ⟨fun h ↦ hP2_dl u hu ⟨0, by omega⟩ (h.trans huF_0.symm),
     fun h ↦ hP2_dl u hu ⟨t, htn⟩ (pm.injective (h.trans (hwF_t.symm.trans (hpm_face ⟨t, htn⟩).symm)))⟩
  have hL1 : AltChain G pmG u₁ (wC ⟨q, by omega⟩) (P₁.verts.dropLast.map (fun u ↦ u.1.1)) :=
    dirPath_to_altChain_bicBoth hdegW hdegU u₁ (wC ⟨q, by omega⟩) P₁ hP1_len hP1_dl_ne
      (fun u hu ↦ hfpm_other u (hP1_dl u hu))
      (by rw [hP1h, Equiv.apply_symm_apply]; exact hx_i)
      (by rw [hP1l, hpm_face])
      (by rw [hP1l, hpm_face]; intro h; exact (hwC_ne ⟨q, by omega⟩ (by dsimp; omega)).2.1 (congrArg (fun z ↦ z.1.1) h))
  have hL2 : AltChain G pmG u₂ (wC ⟨p % n, Nat.mod_lt _ (by omega)⟩) (P₂.verts.dropLast.map (fun u ↦ u.1.1)) :=
    dirPath_to_altChain_bicBoth hdegW hdegU u₂ (wC ⟨p % n, Nat.mod_lt _ (by omega)⟩) P₂ hP2_len hP2_dl_ne
      (fun u hu ↦ hfpm_other u (hP2_dl u hu))
      (by rw [hP2h, Equiv.apply_symm_apply]; exact hx_j)
      (by rw [hP2l, hpm_face])
      (by rw [hP2l, hpm_face]; intro h
          have hne_t : p % n ≠ t := by
            by_cases hp : p = n
            · rw [hp, Nat.mod_self]; omega
            · rw [Nat.mod_eq_of_lt (by omega)]; omega
          exact (hwC_ne ⟨p % n, Nat.mod_lt _ (by omega)⟩ hne_t).2.1 (congrArg (fun z ↦ z.1.1) h))
  exact not_pfaffian_bicBoth_H36b hpf u₀ u₁ u₂ w₀ w₁.1 w₂.1 hu01 hu₀ hu12 hadj10 hadj20 hadj01 hadj02
    n hn t ht2 htn uC wC huC_inj hwC_inj huC_ne hwC_ne pmG hfpm_adj
    hfpm_0 hfpm_1 hfpm_2
    (fun r hr1 hr2 ↦ by rw [show pmG (uC r) = fpm (uC r) from rfl, hfpm_uC r hr1]; simp [hr1, hr2])
    (by rw [show pmG (uC ⟨t - 1, by omega⟩) = fpm (uC ⟨t - 1, by omega⟩) from rfl, hfpm_uC ⟨t - 1, by omega⟩ (by dsimp; omega)]
        simp [show ¬(t - 1 + 1 < t) by omega])
    (by rw [show pmG (uC ⟨t, htn⟩) = fpm (uC ⟨t, htn⟩) from rfl, hfpm_uC ⟨t, htn⟩ (by dsimp; omega)]
        simp [show ¬(t + 1 < t) by omega, show t ≠ t - 1 by omega])
    (fun r hr ↦ by rw [show pmG (uC r) = fpm (uC r) from rfl, hfpm_uC r (by omega)]
                   simp [show ¬(r.val + 1 < t) by omega, show r.val ≠ t - 1 by omega, show r.val ≠ t by omega])
    (fun r hr1 hrt ↦ hG_adj_of_H (uF r) (wF r)
      (fun h ↦ (huC_ne r hr1).2.1 (congrArg (fun z ↦ z.1.1) h))
      (fun h ↦ (hwC_ne r (by omega)).2.1 (congrArg (fun z ↦ z.1.1) h))
      (by have h1 := hpm (uF r); rw [hpm_face r] at h1; exact h1))
    (fun r hrt ↦ hG_adj_of_H (uF r) (wF ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩)
      (fun h ↦ (huC_ne r (by omega)).2.1 (congrArg (fun z ↦ z.1.1) h))
      (fun h ↦ (hwC_ne ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ (by
        dsimp
        by_cases hlast : r.val + 1 = n
        · rw [hlast, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega)).2.1
        (congrArg (fun z ↦ z.1.1) h))
      (hadj_F_next r))
    q p hq1 hqt htp hpn
    (P₁.verts.dropLast.map (fun u ↦ u.1.1)) (P₂.verts.dropLast.map (fun u ↦ u.1.1))
    hL1 hL2

    (by intro u hu; rcases List.mem_map.mp hu with ⟨uH, huH, rfl⟩
        exact ⟨fun h ↦ uH.2 (Subtype.ext h), fun h2 ↦ (hP1_dl_ne uH huH).1 (Subtype.ext (Subtype.ext h2)), uH.1.2⟩)
    (by intro u hu; rcases List.mem_map.mp hu with ⟨uH, huH, rfl⟩
        exact ⟨fun h ↦ uH.2 (Subtype.ext h), fun h2 ↦ (hP2_dl_ne uH huH).1 (Subtype.ext (Subtype.ext h2)), uH.1.2⟩)
    (by intro u hu r hr h; rcases List.mem_map.mp hu with ⟨uH, huH, rfl⟩
        exact hP1_dl uH huH r (Subtype.ext (Subtype.ext h)))
    (by intro u hu r hr h; rcases List.mem_map.mp hu with ⟨uH, huH, rfl⟩
        exact hP2_dl uH huH r (Subtype.ext (Subtype.ext h)))
    (by intro u hu1 hu2
        rcases List.mem_map.mp hu1 with ⟨uH, huH, rfl⟩
        rcases List.mem_map.mp hu2 with ⟨vH, hvH, hEq⟩
        have : uH = vH := Subtype.ext (Subtype.ext hEq.symm)
        exact hP12_disj uH huH (this ▸ hvH))

end Case6Wiring

end MathLean.Erdos151.D5.BicBoth

-- === Merged from hbicBoth_caseB_case6_close.lean ===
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

set_option maxHeartbeats 800000

open Classical

section Case6Close

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- Case 6 obs4A1 killer (H36a):
When x and y are cofacing on F, u₁ is adjacent to both facial neighbors wF 0 and wF 1,
y's facial neighbors are opposite colors (uF (t-1) adj w₁, uF t adj w₂),
and u₂ has two strictly interior neighbors w_i, w_j (1 ≤ i < j < m - 1),
then G is not Pfaffian (via mccuaig_lemma45_strict_xy + not_pfaffian_bicBoth_H36a). -/
theorem hbicBoth_case6_obs4A1
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (M : SphereBipMap (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (F : M.F) (n : ℕ) (hn : 3 ≤ n) (d₀ : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hd₀_face : M.faceOf d₀ = F) (hd₀_dir : d₀.dir = true)
    (hper : (M.φ^[2 * n]) d₀ = d₀)
    (hmin : ∀ r, 0 < r → r < 2 * n → (M.φ^[r]) d₀ ≠ d₀)
    (hsurj : ∀ d, M.faceOf d = F → ∃ r < 2 * n, (M.φ^[r]) d₀ = d)
    (hx_eq : d₀.1.1.1 = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩)
    (t : ℕ) (ht2 : 2 ≤ t) (htn : t < n)
    (hy_eq : ((M.φ^[2 * t]) d₀).1.1.2 = ⟨w₁, hdegU.1⟩)
    (m : ℕ) (hm : 3 ≤ m)
    (hσ_per : (M.σ^[m]) (M.φ d₀) = M.φ d₀)
    (hσ_min : ∀ r, 0 < r → r < m → (M.σ^[r]) (M.φ d₀) ≠ M.φ d₀)
    (hσ_surj : ∀ d, d.tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ →
      ∃ r < m, (M.σ^[r]) (M.φ d₀) = d)
    (hy_tm1 : G.adj ((M.φ^[2 * (t - 1)]) d₀).1.1.1.1.1 w₁.1)
    (hy_t : G.adj ((M.φ^[2 * t]) d₀).1.1.1.1.1 w₂.1)
    (hx_w0 : G.adj u₁ d₀.1.1.2.1.1)
    (hx_w1 : G.adj u₁ ((M.φ^[2]) d₀).1.1.2.1.1)
    (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j + 1 < m)
    (hx_i : G.adj u₂ ((M.σ^[i]) (M.φ d₀)).1.1.2.1.1)
    (hx_j : G.adj u₂ ((M.σ^[j]) (M.φ d₀)).1.1.2.1.1) :
    False := by
  classical
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  have h4H : 4 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    bicBoth_card_U_ge_four h5 hGbr hpf hadj hdegW hdegU hHbr
  have : Nonempty ({u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ⊕ {w : {w : W // w ≠ w₀} // w ≠ w₂}) :=
    ⟨Sum.inl x⟩
  have hshH : StrictHall H := strictHall_of_isBrace hHbr h4H
  have h2H : IsBip2Connected H := isBip2Connected_of_strictHall hshH (by omega)
  obtain ⟨pm, hpm, hpm_face⟩ := exists_pm_fitting_face M hshH (by omega) F n (by omega) d₀ hd₀_face hd₀_dir hper hmin
  have hd₀_head : d₀.head = Sum.inl x := by
    rcases h : d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩; rw [h] at hd₀_dir hx_eq; simp [Dart.dir] at hd₀_dir; subst hd₀_dir; simpa [Dart.head] using hx_eq
  obtain ⟨q, p, hq1, hqt, htp, hpn, P₁, P₂, hP1h, hP1l, hP2h, hP2l, hP1_dl, hP2_dl, hP12_disj⟩ :=
    mccuaig_lemma45_strict_xy hHbr h4H M h2H x F n hn d₀ hd₀_face hd₀_dir hd₀_head hper hmin hsurj
      m hm hσ_per hσ_min pm hpm hpm_face t ht2 htn i j hi hij hj
  let uF : Fin n → {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := fun r ↦ ((M.φ^[2 * r.val]) d₀).1.1.1
  let wF : Fin n → {w : {w : W // w ≠ w₀} // w ≠ w₂} := fun r ↦ ((M.φ^[2 * r.val]) d₀).1.1.2
  have huF_0 : uF ⟨0, by omega⟩ = x := hx_eq
  have hwF_t : wF ⟨t, htn⟩ = y := hy_eq
  have hdir_φ : ∀ d : Dart H, (M.φ d).dir = !d.dir := fun d ↦ by
    have ht : (M.φ d).tail = d.head := M.tail_φ d
    rcases hfd : M.φ d with ⟨⟨⟨u', w'⟩, b'⟩, _⟩
    rcases hd : d with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [hfd, hd] at ht
    cases b <;> cases b' <;> simp [Dart.tail, Dart.head, Dart.dir] at ht ⊢
  have hdir_even : ∀ k, ((M.φ^[2 * k]) d₀).dir = true := fun k ↦ by
    induction k with
    | zero => exact hd₀_dir
    | succ k ih => rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply',
        hdir_φ, Function.iterate_succ_apply', hdir_φ, ih]; rfl
  have htail_even : ∀ r : Fin n, ((M.φ^[2 * r.val]) d₀).tail = Sum.inr (wF r) := fun r ↦ by
    have hd := hdir_even r.val
    rcases h : (M.φ^[2 * r.val]) d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [h] at hd; simp [Dart.dir] at hd; subst hd; simp [Dart.tail, wF, h]
  have hhead_even : ∀ r : Fin n, ((M.φ^[2 * r.val]) d₀).head = Sum.inl (uF r) := fun r ↦ by
    have hd := hdir_even r.val
    rcases h : (M.φ^[2 * r.val]) d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [h] at hd; simp [Dart.dir] at hd; subst hd; simp [Dart.head, uF, h]
  have htail_odd : ∀ r : Fin n, ((M.φ^[2 * r.val + 1]) d₀).tail = Sum.inl (uF r) := fun r ↦ by
    rw [Function.iterate_succ_apply', M.tail_φ]; exact hhead_even r
  have hface_inj : ∀ a b, a < 2 * n → b < 2 * n →
      ((M.φ^[a]) d₀).tail = ((M.φ^[b]) d₀).tail → a = b := by
    intro a b ha hb ht
    by_contra hne
    have hneq_d : (M.φ^[a]) d₀ ≠ (M.φ^[b]) d₀ := by
      intro hdeq
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (M.φ^[b - a]) d₀ = d₀ := by
          have h2 : (M.φ^[a]) ((M.φ^[b - a]) d₀) = (M.φ^[a]) d₀ := by
            rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]; exact hdeq.symm
          exact (Equiv.Perm.iterate_eq_pow _ _ ▸ (M.φ ^ a).injective) h2
        exact hmin (b - a) (by omega) (by omega) h1
      · have h1 : (M.φ^[a - b]) d₀ = d₀ := by
          have h2 : (M.φ^[b]) ((M.φ^[a - b]) d₀) = (M.φ^[b]) d₀ := by
            rw [← Function.iterate_add_apply, show b + (a - b) = a by omega]; exact hdeq
          exact (Equiv.Perm.iterate_eq_pow _ _ ▸ (M.φ ^ b).injective) h2
        exact hmin (a - b) (by omega) (by omega) h1
    have hface_iter : ∀ s, M.faceOf ((M.φ^[s]) d₀) = F := fun s ↦ by
      induction s with | zero => exact hd₀_face | succ s ih => rw [Function.iterate_succ_apply', M.faceOf_φ, ih]
    exact hneq_d (CaseB2.SphereBipMap.face_simple_tail M h2H _ _ ((hface_iter a).trans (hface_iter b).symm) ht)
  have huF_inj : Function.Injective uF := fun a b h ↦ by
    have := hface_inj (2 * a.val + 1) (2 * b.val + 1) (by omega) (by omega) (by rw [htail_odd, htail_odd, h])
    exact Fin.ext (by omega)
  have hwF_inj : Function.Injective wF := fun a b h ↦ by
    have := hface_inj (2 * a.val) (2 * b.val) (by omega) (by omega) (by rw [htail_even, htail_even, h])
    exact Fin.ext (by omega)
  have hadj_F_next : ∀ r : Fin n, H.adj (uF r) (wF ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro r
    have h1 : ((M.φ^[2 * r.val + 1]) d₀).tail = Sum.inl (uF r) := htail_odd r
    have h2' : ((M.φ^[2 * r.val + 1]) d₀).head = Sum.inr (wF ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
      rw [← M.tail_φ, ← Function.iterate_succ_apply' M.φ]
      by_cases hlast : r.val + 1 = n
      · rw [show (2 * r.val + 1).succ = 2 * n by omega, hper]
        have h0 : (⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; rw [hlast, Nat.mod_self])
        rw [h0]; exact htail_even ⟨0, by omega⟩
      · have h0 : (⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨r.val + 1, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [h0, show (2 * r.val + 1).succ = 2 * (r.val + 1) by omega]
        exact htail_even ⟨r.val + 1, by omega⟩
    rcases h : (M.φ^[2 * r.val + 1]) d₀ with ⟨⟨⟨u, w⟩, b⟩, hadj'⟩
    rw [h] at h1 h2'; cases b
    · simp only [Dart.tail, Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq] at h1
      simp only [Dart.head, Bool.false_eq_true, ↓reduceIte, Sum.inr.injEq] at h2'
      exact h1 ▸ h2' ▸ hadj'
    · simp only [Dart.tail, ↓reduceIte] at h1; exact absurd h1 (by simp)
  have hu01 : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
  have hu12 : u₁ ≠ u₂ := hdegW.1
  have hw01 : w₀ ≠ w₁.1 := w₁.2.symm
  have hw02 : w₀ ≠ w₂.1 := w₂.2.symm
  have hw12 : w₁.1 ≠ w₂.1 := fun h ↦ hdegU.1 (Subtype.ext h)
  have hadj10 : G.adj u₁ w₀ := ((hdegW.2 u₁).mpr (Or.inl rfl)).1
  have hadj20 : G.adj u₂ w₀ := ((hdegW.2 u₂).mpr (Or.inr rfl)).1
  have hadj01 : G.adj u₀ w₁.1 := by
    have h1 := (hdegU.2 w₁).mpr (Or.inl rfl)
    simp only [bicontractW, hu01, ↓reduceIte, deleteEdge] at h1
    exact h1.1
  have hadj02 : G.adj u₀ w₂.1 := by
    have h1 := (hdegU.2 w₂).mpr (Or.inr rfl)
    simp only [bicontractW, hu01, ↓reduceIte, deleteEdge] at h1
    exact h1.1
  let uC : Fin n → U := fun r ↦ (uF r).1.1
  let wC : Fin n → W := fun r ↦ (wF r).1.1
  have huC_inj : Function.Injective uC := fun a b h ↦ huF_inj (Subtype.ext (Subtype.ext h))
  have hwC_inj : Function.Injective wC := fun a b h ↦ hwF_inj (Subtype.ext (Subtype.ext h))
  have huC_ne : ∀ r : Fin n, 1 ≤ r.val → uC r ≠ u₀ ∧ uC r ≠ u₁ ∧ uC r ≠ u₂ := by
    intro r hr
    refine ⟨fun h ↦ (uF r).2 (Subtype.ext h), fun h ↦ ?_, (uF r).1.2⟩
    have : uF r = uF ⟨0, by omega⟩ := Subtype.ext (Subtype.ext (h.trans (congrArg (fun z ↦ z.1.1) huF_0.symm)))
    have := congrArg Fin.val (huF_inj this); dsimp at this; omega
  have hwC_ne : ∀ r : Fin n, r.val ≠ t → wC r ≠ w₀ ∧ wC r ≠ w₁.1 ∧ wC r ≠ w₂.1 := by
    intro r hr
    refine ⟨(wF r).1.2, fun h ↦ ?_, fun h ↦ (wF r).2 (Subtype.ext h)⟩
    have : wF r = wF ⟨t, htn⟩ := Subtype.ext (Subtype.ext (h.trans (congrArg (fun z ↦ z.1.1) hwF_t.symm)))
    exact hr (congrArg Fin.val (hwF_inj this))
  have hG_adj_of_H : ∀ (u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
      (w : {w : {w : W // w ≠ w₀} // w ≠ w₂}), u ≠ x → w ≠ y → H.adj u w → G.adj u.1.1 w.1.1 := by
    intro u w hux hwy h1
    have h2 := (bicBoth_adj_iff hdegW u w).mp h1
    have hu1 : u.1.1 ≠ u₁ := fun h ↦ hux (Subtype.ext (Subtype.ext h))
    have hw1 : w.1 ≠ w₁ := fun h ↦ hwy (Subtype.ext h)
    simp only [hu1, hw1, ↓reduceIte] at h2
    exact h2
  -- Prove 2 ≤ P₁.verts.length and 2 ≤ P₂.verts.length via face_chordless
  have hP1_len : 2 ≤ P₁.verts.length := by
    by_contra hlt
    have h1 : P₁.verts.length = 1 := by have := List.length_pos_of_ne_nil P₁.hne; omega
    have hhl : P₁.head = P₁.last := by
      simp only [DirPath.head, DirPath.last, List.head_eq_getElem_zero, List.getLast_eq_getElem]; congr 1; omega
    have hw : ((M.σ^[i]) (M.φ d₀)).1.1.2 = wF ⟨q, by omega⟩ := by
      have := congrArg pm (hP1h.symm.trans (hhl.trans hP1l))
      rw [Equiv.apply_symm_apply, hpm_face] at this; exact this
    have hd_u : ((M.σ^[i]) (M.φ d₀)).1.1.1 = x := by
      have hiter : ∀ k, ((M.σ^[k]) (M.φ d₀)).tail = Sum.inl x := fun k ↦ by
        induction k with
        | zero =>
          have h1 := htail_odd ⟨0, by omega⟩; simp only [Nat.mul_zero, Nat.zero_add] at h1
          exact h1.trans (congrArg Sum.inl huF_0)
        | succ k ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
      have ht := hiter i
      rcases h : (M.σ^[i]) (M.φ d₀) with ⟨⟨⟨u, w⟩, b⟩, _⟩
      rw [h] at ht; cases b <;> simp [Dart.tail] at ht; exact ht
    by_cases hq1' : q = 1
    · have hw1 : wF ⟨1, by omega⟩ = (M.φ d₀).1.1.2 := by
        have h1 := htail_even ⟨1, by omega⟩
        have h2' : ((M.φ^[2]) d₀).tail = (M.φ d₀).head := M.tail_φ (M.φ d₀)
        have hdir : (M.φ d₀).dir = false := by rw [hdir_φ, hd₀_dir]; rfl
        have hhead : (M.φ d₀).head = Sum.inr (M.φ d₀).1.1.2 := by
          rcases h : M.φ d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩; rw [h] at hdir; simp [Dart.dir] at hdir; subst hdir; rfl
        exact Sum.inr.inj (h1.symm.trans (h2'.trans hhead))
      have hw_eq : ((M.σ^[i]) (M.φ d₀)).1.1.2 = (M.φ d₀).1.1.2 := by
        have hqeq : (⟨q, by omega⟩ : Fin n) = ⟨1, by omega⟩ := Fin.ext hq1'
        rw [hw, hqeq, hw1]
      have hdir_i : ((M.σ^[i]) (M.φ d₀)).dir = false := by
        have hiter : ∀ k, ((M.σ^[k]) (M.φ d₀)).tail = Sum.inl x := fun k ↦ by
          induction k with
          | zero =>
            have h1 := htail_odd ⟨0, by omega⟩; simp only [Nat.mul_zero, Nat.zero_add] at h1
            exact h1.trans (congrArg Sum.inl huF_0)
          | succ k ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
        have ht := hiter i
        rcases h : (M.σ^[i]) (M.φ d₀) with ⟨⟨⟨u, w⟩, b⟩, _⟩
        rw [h] at ht; cases b <;> simp [Dart.tail, Dart.dir] at ht ⊢
      have hdir_0 : (M.φ d₀).dir = false := by rw [hdir_φ, hd₀_dir]; rfl
      have h0_u : (M.φ d₀).1.1.1 = x := by
        have h1 := htail_odd ⟨0, by omega⟩; simp only [Nat.mul_zero, Nat.zero_add, Function.iterate_one] at h1
        rcases h : M.φ d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
        rw [h] at h1; cases b <;> simp [Dart.tail] at h1; exact h1.trans huF_0
      have hd_eq : (M.σ^[i]) (M.φ d₀) = M.φ d₀ := by
        apply Subtype.ext; exact Prod.ext (Prod.ext (hd_u.trans h0_u.symm) hw_eq) (hdir_i.trans hdir_0.symm)
      exact hσ_min i (by omega) (by omega) hd_eq
    · have hadj_c : BipAdj H ((M.φ^[1]) d₀).tail ((M.φ^[2 * q]) d₀).tail := by
        have h1 := htail_odd ⟨0, by omega⟩; simp only [Nat.mul_zero, Nat.zero_add] at h1
        rw [h1, htail_even ⟨q, by omega⟩, huF_0]
        exact hw ▸ hd_u ▸ ((M.σ^[i]) (M.φ d₀)).2
      have hch := face_chordless hHbr h4H M h2H F n (by omega) d₀ hd₀_face hper hmin 1 (2 * q) (by omega) (by omega) hadj_c
      omega
  have hP2_len : 2 ≤ P₂.verts.length := by
    by_contra hlt
    have h1 : P₂.verts.length = 1 := by have := List.length_pos_of_ne_nil P₂.hne; omega
    have hhl : P₂.head = P₂.last := by
      simp only [DirPath.head, DirPath.last, List.head_eq_getElem_zero, List.getLast_eq_getElem]; congr 1; omega
    have hw : ((M.σ^[j]) (M.φ d₀)).1.1.2 = wF ⟨p % n, Nat.mod_lt _ (by omega)⟩ := by
      have := congrArg pm (hP2h.symm.trans (hhl.trans hP2l))
      rw [Equiv.apply_symm_apply, hpm_face] at this; exact this
    have hd_u : ((M.σ^[j]) (M.φ d₀)).1.1.1 = x := by
      have hiter : ∀ k, ((M.σ^[k]) (M.φ d₀)).tail = Sum.inl x := fun k ↦ by
        induction k with
        | zero =>
          have h1 := htail_odd ⟨0, by omega⟩; simp only [Nat.mul_zero, Nat.zero_add] at h1
          exact h1.trans (congrArg Sum.inl huF_0)
        | succ k ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
      have ht := hiter j
      rcases h : (M.σ^[j]) (M.φ d₀) with ⟨⟨⟨u, w⟩, b⟩, _⟩
      rw [h] at ht; cases b <;> simp [Dart.tail] at ht; exact ht
    by_cases hpn' : p = n
    · have hw0 : wF ⟨p % n, Nat.mod_lt _ (by omega)⟩ = d₀.1.1.2 := by
        have h0 : (⟨p % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext (by dsimp; rw [hpn', Nat.mod_self])
        rw [h0]; rfl
      have hw_eq : ((M.σ^[j]) (M.φ d₀)).1.1.2 = d₀.1.1.2 := hw.trans hw0
      have hdir_j : ((M.σ^[j]) (M.φ d₀)).dir = false := by
        have hiter : ∀ k, ((M.σ^[k]) (M.φ d₀)).tail = Sum.inl x := fun k ↦ by
          induction k with
          | zero =>
            have h1 := htail_odd ⟨0, by omega⟩; simp only [Nat.mul_zero, Nat.zero_add] at h1
            exact h1.trans (congrArg Sum.inl huF_0)
          | succ k ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
        have ht := hiter j
        rcases h : (M.σ^[j]) (M.φ d₀) with ⟨⟨⟨u, w⟩, b⟩, _⟩
        rw [h] at ht; cases b <;> simp [Dart.tail, Dart.dir] at ht ⊢
      have hrev_eq : (M.σ^[m - 1]) (M.φ d₀) = d₀.rev := by
        have h1 : M.σ ((M.σ^[m - 1]) (M.φ d₀)) = M.φ d₀ := by
          rw [← Function.iterate_succ_apply' M.σ, show (m - 1).succ = m by omega]; exact hσ_per
        have h2 : M.σ d₀.rev = M.φ d₀ := rfl
        exact M.σ.injective (h1.trans h2.symm)
      have hd_eq : (M.σ^[j]) (M.φ d₀) = (M.σ^[m - 1]) (M.φ d₀) := by
        rw [hrev_eq]; apply Subtype.ext
        have hd0_dir' : d₀.rev.dir = false := by rcases h : d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩; rw [h] at hd₀_dir; simp [Dart.dir] at hd₀_dir; subst hd₀_dir; rfl
        exact Prod.ext (Prod.ext (hd_u.trans hx_eq.symm) hw_eq) (hdir_j.trans hd0_dir'.symm)
      have hdiff : (M.σ^[m - 1 - j]) (M.φ d₀) = M.φ d₀ := by
        have h1 : (M.σ^[j]) ((M.σ^[m - 1 - j]) (M.φ d₀)) = (M.σ^[j]) (M.φ d₀) := by
          rw [← Function.iterate_add_apply, show j + (m - 1 - j) = m - 1 by omega]; exact hd_eq.symm
        exact (Equiv.Perm.iterate_eq_pow _ _ ▸ (M.σ ^ j).injective) h1
      exact hσ_min (m - 1 - j) (by omega) (by omega) hdiff
    · have hmod : p % n = p := Nat.mod_eq_of_lt (by omega)
      have hadj_c : BipAdj H ((M.φ^[1]) d₀).tail ((M.φ^[2 * (p % n)]) d₀).tail := by
        have h1 := htail_odd ⟨0, by omega⟩; simp only [Nat.mul_zero, Nat.zero_add] at h1
        rw [h1, htail_even ⟨p % n, Nat.mod_lt _ (by omega)⟩, huF_0]
        exact hw ▸ hd_u ▸ ((M.σ^[j]) (M.φ d₀)).2
      have hch := face_chordless hHbr h4H M h2H F n (by omega) d₀ hd₀_face hper hmin 1 (2 * (p % n)) (by omega) (by omega) hadj_c
      omega
  -- Build the flipped perfect matching pmG along P₁ and Q[q..t-1]
  let dl := P₁.verts.dropLast
  have hdl_len : dl.length = P₁.verts.length - 1 := List.length_dropLast
  have hdl_pos : 0 < dl.length := by omega
  have hdl_nodup : dl.Nodup := P₁.hnodup.sublist (List.dropLast_sublist _)
  have hdl_u_inj : ∀ a b : Fin dl.length, (dl[a.val]'a.isLt).1.1 = (dl[b.val]'b.isLt).1.1 → a = b := by
    intro a b h; exact Fin.ext ((List.Nodup.getElem_inj_iff hdl_nodup).mp (Subtype.ext (Subtype.ext h)))
  have hdl_ne_u : ∀ k : Fin dl.length, (dl[k.val]'k.isLt).1.1 ≠ u₀ ∧ (dl[k.val]'k.isLt).1.1 ≠ u₁ ∧ (dl[k.val]'k.isLt).1.1 ≠ u₂ := by
    intro k
    have hmem : dl[k.val]'k.isLt ∈ dl := List.getElem_mem k.isLt
    refine ⟨fun h ↦ (dl[k.val]'k.isLt).2 (Subtype.ext h), fun h ↦ ?_, (dl[k.val]'k.isLt).1.2⟩
    exact hP1_dl _ hmem ⟨0, by omega⟩ (Subtype.ext (Subtype.ext (h.trans (congrArg (fun z ↦ z.1.1) huF_0.symm))))
  have hdl_not_uC : ∀ (k : Fin dl.length) (r : Fin n), (dl[k.val]'k.isLt).1.1 ≠ uC r := by
    intro k r h; exact hP1_dl _ (List.getElem_mem k.isLt) r (Subtype.ext (Subtype.ext h))
  have hdl_pm_ne : ∀ k : Fin dl.length, (pm (dl[k.val]'k.isLt)).1.1 ≠ w₀ ∧ (pm (dl[k.val]'k.isLt)).1.1 ≠ w₁.1 ∧
      (pm (dl[k.val]'k.isLt)).1.1 ≠ w₂.1 ∧ ∀ r : Fin n, (pm (dl[k.val]'k.isLt)).1.1 ≠ wC r := by
    intro k
    have hmem : dl[k.val]'k.isLt ∈ dl := List.getElem_mem k.isLt
    refine ⟨(pm _).1.2, fun h ↦ ?_, fun h ↦ (pm _).2 (Subtype.ext h), fun r h ↦ ?_⟩
    · have : pm (dl[k.val]'k.isLt) = wF ⟨t, htn⟩ := Subtype.ext (Subtype.ext (h.trans (congrArg (fun z ↦ z.1.1) hwF_t.symm)))
      exact hP1_dl _ hmem ⟨t, htn⟩ (pm.injective (this.trans (hpm_face ⟨t, htn⟩).symm))
    · have : pm (dl[k.val]'k.isLt) = wF r := Subtype.ext (Subtype.ext h)
      exact hP1_dl _ hmem r (pm.injective (this.trans (hpm_face r).symm))
  have hdl_0_eq : dl[0]'hdl_pos = P₁.head := by rw [List.getElem_dropLast, DirPath.head, List.head_eq_getElem_zero]
  -- Define fpm : U → W
  let fpm : U → W := fun u ↦
    if u = u₀ then w₀
    else if u = u₁ then wC ⟨0, by omega⟩
    else if u = u₂ then (pm P₁.head).1.1
    else if h : ∃ r : Fin n, u = uC r then
      let r := Classical.choose h
      if hr1 : 1 ≤ r.val ∧ r.val < q then wC r
      else if hr2 : q ≤ r.val ∧ r.val + 1 < t then wC ⟨r.val + 1, by omega⟩
      else if r.val = t - 1 then w₁.1
      else if r.val = t then w₂.1
      else wC r
    else if hP : ∃ k : Fin dl.length, u = (dl[k.val]'k.isLt).1.1 then
      let k := Classical.choose hP
      if hk : k.val + 1 < dl.length then (pm (dl[k.val + 1]'hk)).1.1
      else wC ⟨q, by omega⟩
    else
      if hu2 : u ≠ u₂ then
        if hu0 : (⟨u, hu2⟩ : {u : U // u ≠ u₂}) ≠ ⟨u₀, hu₀⟩ then
          (pm ⟨⟨u, hu2⟩, hu0⟩).1.1
        else w₀
      else w₀
  have hfpm_0 : fpm u₀ = w₀ := by simp [fpm]
  have hfpm_1 : fpm u₁ = wC ⟨0, by omega⟩ := by simp [fpm, hu01.symm]
  have hfpm_2 : fpm u₂ = (pm P₁.head).1.1 := by simp [fpm, hu₀.symm, hu12.symm]
  have hfpm_uC : ∀ (r : Fin n) (hr : 1 ≤ r.val),
      fpm (uC r) =
        if hr1 : 1 ≤ r.val ∧ r.val < q then wC r
        else if hr2 : q ≤ r.val ∧ r.val + 1 < t then wC ⟨r.val + 1, by omega⟩
        else if r.val = t - 1 then w₁.1
        else if r.val = t then w₂.1
        else wC r := by
    intro r hr
    have hne := huC_ne r hr
    have hex : ∃ s : Fin n, uC r = uC s := ⟨r, rfl⟩
    have hch : Classical.choose hex = r := huC_inj (Classical.choose_spec hex).symm
    simp only [fpm, hne.1, hne.2.1, hne.2.2, ↓reduceIte, hex, ↓reduceDIte, hch]
  have hfpm_dl : ∀ (k : Fin dl.length),
      fpm (dl[k.val]'k.isLt).1.1 =
        if hk : k.val + 1 < dl.length then (pm (dl[k.val + 1]'hk)).1.1
        else wC ⟨q, by omega⟩ := by
    intro k
    have hne := hdl_ne_u k
    have hnoF : ¬ ∃ r : Fin n, (dl[k.val]'k.isLt).1.1 = uC r := by rintro ⟨r, hr⟩; exact hdl_not_uC k r hr
    have hex : ∃ k' : Fin dl.length, (dl[k.val]'k.isLt).1.1 = (dl[k'.val]'k'.isLt).1.1 := ⟨k, rfl⟩
    have hch : Classical.choose hex = k := hdl_u_inj _ _ (Classical.choose_spec hex).symm
    simp only [fpm, hne.1, hne.2.1, hne.2.2, hnoF, ↓reduceIte, ↓reduceDIte, hex, hch]
  have hfpm_other : ∀ (u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}),
      (∀ r : Fin n, u ≠ uF r) → u ∉ dl → fpm u.1.1 = (pm u).1.1 := by
    intro u hnotF hnotdl
    have hne0 : u.1.1 ≠ u₀ := fun h ↦ u.2 (Subtype.ext h)
    have hne1 : u.1.1 ≠ u₁ := fun h ↦ hnotF ⟨0, by omega⟩ (Subtype.ext (Subtype.ext (h.trans (congrArg (fun z ↦ z.1.1) huF_0.symm))))
    have hne2 : u.1.1 ≠ u₂ := u.1.2
    have hnoF : ¬ ∃ r : Fin n, u.1.1 = uC r := by rintro ⟨r, hr⟩; exact hnotF r (Subtype.ext (Subtype.ext hr))
    have hnodl : ¬ ∃ k : Fin dl.length, u.1.1 = (dl[k.val]'k.isLt).1.1 := by
      rintro ⟨k, hk⟩; exact hnotdl (Subtype.ext (Subtype.ext hk) ▸ List.getElem_mem k.isLt)
    simp only [fpm, hne0, hne1, hne2, hnoF, hnodl, ↓reduceIte, ↓reduceDIte]
    rw [dif_pos hne2, dif_pos u.2]
  have hfpm_adj : ∀ u : U, G.adj u (fpm u) := by
    intro u
    by_cases h0 : u = u₀
    · subst h0; rw [hfpm_0]; exact hadj
    · by_cases h1 : u = u₁
      · subst h1; rw [hfpm_1]; exact hx_w0
      · by_cases h2 : u = u₂
        · subst h2; rw [hfpm_2, hP1h, Equiv.apply_symm_apply]; exact hx_i
        · let uH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u, h2⟩, fun h ↦ h0 (congrArg Subtype.val h)⟩
          by_cases hF : ∃ r : Fin n, uH = uF r
          · rcases hF with ⟨r, hr⟩
            have hu_eq : u = uC r := congrArg (fun z ↦ z.1.1) hr
            have hr1 : 1 ≤ r.val := by
              by_contra hlt; have : r = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [this, huF_0] at hr; exact h1 (congrArg (fun z ↦ z.1.1) hr)
            rw [hu_eq, hfpm_uC r hr1]
            split_ifs with hQlo hQhi htm1 ht
            · exact hG_adj_of_H (uF r) (wF r)
                (fun h ↦ (huC_ne r hr1).2.1 (congrArg (fun z ↦ z.1.1) h))
                (fun h ↦ (hwC_ne r (by omega)).2.1 (congrArg (fun z ↦ z.1.1) h))
                (by have h1 := hpm (uF r); rw [hpm_face r] at h1; exact h1)
            · have hnext := hG_adj_of_H (uF r) (wF ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩)
                (fun h ↦ (huC_ne r hr1).2.1 (congrArg (fun z ↦ z.1.1) h))
                (fun h ↦ (hwC_ne ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)).2.1
                  (congrArg (fun z ↦ z.1.1) h))
                (hadj_F_next r)
              have hmod : (⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨r.val + 1, by omega⟩ :=
                Fin.ext (Nat.mod_eq_of_lt (by omega))
              simpa [wC, hmod] using hnext
            · have : r = ⟨t - 1, by omega⟩ := Fin.ext htm1
              rw [this]; exact hy_tm1
            · have : r = ⟨t, htn⟩ := Fin.ext ht
              rw [this]; exact hy_t
            · exact hG_adj_of_H (uF r) (wF r)
                (fun h ↦ (huC_ne r hr1).2.1 (congrArg (fun z ↦ z.1.1) h))
                (fun h ↦ (hwC_ne r (by omega)).2.1 (congrArg (fun z ↦ z.1.1) h))
                (by have h1 := hpm (uF r); rw [hpm_face r] at h1; exact h1)
          · push Not at hF
            by_cases hdlm : uH ∈ dl
            · rcases List.mem_iff_getElem.mp hdlm with ⟨k, hk, hkeq⟩
              have hu_eq : u = (dl[k]'hk).1.1 := congrArg (fun z ↦ z.1.1) hkeq.symm
              rw [hu_eq, hfpm_dl ⟨k, hk⟩]
              split_ifs with hk1
              · have hstep := P₁.hstep k (by omega)
                rw [← List.getElem_dropLast (h := hk), ← List.getElem_dropLast (h := hk1)] at hstep
                have hne1 : dl[k]'hk ≠ x := fun h ↦ hP1_dl _ (List.getElem_mem hk) ⟨0, by omega⟩ (h.trans huF_0.symm)
                have hne2 : pm (dl[k + 1]'hk1) ≠ y := fun h ↦ (hdl_pm_ne ⟨k + 1, hk1⟩).2.1 (congrArg (fun z ↦ z.1.1) h)
                exact hG_adj_of_H _ _ hne1 hne2 hstep
              · have hk_last : k = P₁.verts.length - 2 := by
                  have hk' : k < P₁.verts.length - 1 := hdl_len ▸ hk
                  have hk1' : ¬(k + 1 < P₁.verts.length - 1) := hdl_len ▸ hk1
                  omega
                have hstep := P₁.hstep k (by omega)
                have h1 : P₁.verts[k]'(by omega) = dl[k]'hk := (List.getElem_dropLast (h := hk)).symm
                have h2 : P₁.verts[k + 1]'(by omega) = P₁.last := by
                  rw [DirPath.last, List.getLast_eq_getElem]; congr 1; omega
                rw [h1, h2, hP1l, hpm_face] at hstep
                have hne1 : dl[k]'hk ≠ x := fun h ↦ hP1_dl _ (List.getElem_mem hk) ⟨0, by omega⟩ (h.trans huF_0.symm)
                have hne2 : wF ⟨q, by omega⟩ ≠ y := fun h ↦ (hwC_ne ⟨q, by omega⟩ (by dsimp; omega)).2.1 (congrArg (fun z ↦ z.1.1) h)
                exact hG_adj_of_H _ _ hne1 hne2 hstep
            · rw [hfpm_other uH hF hdlm]
              have hne_x : uH ≠ x := fun h ↦ hF ⟨0, by omega⟩ (h.trans huF_0.symm)
              have hne_y : pm uH ≠ y := fun h ↦ by
                have : uH = uF ⟨t, htn⟩ := pm.injective (h.trans (hwF_t.symm.trans (hpm_face ⟨t, htn⟩).symm))
                exact hF ⟨t, htn⟩ this
              exact hG_adj_of_H uH (pm uH) hne_x hne_y (hpm uH)
  -- Injectivity of fpm via explicit left inverse gpm
  have hfpm_inj : Function.Injective fpm := by
    have hother_not : ∀ (u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}),
        (∀ r : Fin n, u ≠ uF r) → u ∉ dl →
        fpm u.1.1 ≠ w₀ ∧ fpm u.1.1 ≠ w₁.1 ∧ fpm u.1.1 ≠ w₂.1 ∧
        (∀ r : Fin n, fpm u.1.1 ≠ wC r) ∧ (∀ k : Fin dl.length, fpm u.1.1 ≠ (pm (dl[k.val]'k.isLt)).1.1) := by
      intro u hnotF hnotdl
      rw [hfpm_other u hnotF hnotdl]
      refine ⟨(pm u).1.2, fun h ↦ ?_, fun h ↦ (pm u).2 (Subtype.ext h), fun r h ↦ ?_, fun k h ↦ ?_⟩
      · have : pm u = wF ⟨t, htn⟩ := Subtype.ext (Subtype.ext (h.trans (congrArg (fun z ↦ z.1.1) hwF_t.symm)))
        exact hnotF ⟨t, htn⟩ (pm.injective (this.trans (hpm_face ⟨t, htn⟩).symm))
      · have : pm u = wF r := Subtype.ext (Subtype.ext h)
        exact hnotF r (pm.injective (this.trans (hpm_face r).symm))
      · have : u = dl[k.val]'k.isLt := pm.injective (Subtype.ext (Subtype.ext h))
        exact hnotdl (this ▸ List.getElem_mem k.isLt)
    let gpm : W → U := fun w ↦
      if w = w₀ then u₀
      else if w = w₁.1 then uC ⟨t - 1, by omega⟩
      else if w = w₂.1 then uC ⟨t, htn⟩
      else if h : ∃ r : Fin n, w = wC r then
        let r := Classical.choose h
        if r.val = 0 then u₁
        else if r.val < q then uC r
        else if r.val = q then (dl[dl.length - 1]'(by omega)).1.1
        else if r.val < t then uC ⟨r.val - 1, by omega⟩
        else uC r
      else if hP : ∃ k : Fin dl.length, w = (pm (dl[k.val]'k.isLt)).1.1 then
        let k := Classical.choose hP
        if k.val = 0 then u₂
        else (dl[k.val - 1]'(by omega)).1.1
      else
        if hw0 : w ≠ w₀ then
          if hw2 : (⟨w, hw0⟩ : {w : W // w ≠ w₀}) ≠ w₂ then
            (pm.symm ⟨⟨w, hw0⟩, hw2⟩).1.1
          else u₀
        else u₀
    have hpm_dl_inj : ∀ a b : Fin dl.length, (pm (dl[a.val]'a.isLt)).1.1 = (pm (dl[b.val]'b.isLt)).1.1 → a = b := by
      intro a b h; exact hdl_u_inj a b (congrArg (fun z ↦ z.1.1) (pm.injective (Subtype.ext (Subtype.ext h))))
    have hleft : Function.LeftInverse gpm fpm := by
      intro u
      by_cases h0 : u = u₀
      · rw [h0, hfpm_0]; simp only [gpm, ↓reduceIte]
      · by_cases h1 : u = u₁
        · rw [h1, hfpm_1]
          have hne := hwC_ne ⟨0, by omega⟩ (by dsimp; omega)
          have hex : ∃ r : Fin n, wC ⟨0, by omega⟩ = wC r := ⟨⟨0, by omega⟩, rfl⟩
          have hch : Classical.choose hex = ⟨0, by omega⟩ := hwC_inj (Classical.choose_spec hex).symm
          simp only [gpm, hne.1, hne.2.1, hne.2.2, ↓reduceIte, hex, ↓reduceDIte, hch]
        · by_cases h2 : u = u₂
          · rw [h2, hfpm_2]
            have hne := hdl_pm_ne ⟨0, hdl_pos⟩
            have hnoF : ¬ ∃ r : Fin n, (pm P₁.head).1.1 = wC r := by
              rw [← hdl_0_eq]; rintro ⟨r, hr⟩; exact hne.2.2.2 r hr
            have hex : ∃ k : Fin dl.length, (pm P₁.head).1.1 = (pm (dl[k.val]'k.isLt)).1.1 := ⟨⟨0, hdl_pos⟩, by rw [hdl_0_eq]⟩
            have hch : Classical.choose hex = ⟨0, hdl_pos⟩ := hpm_dl_inj _ _ (by rw [hdl_0_eq]; exact (Classical.choose_spec hex).symm)
            simp only [gpm, hdl_0_eq ▸ hne.1, hdl_0_eq ▸ hne.2.1, hdl_0_eq ▸ hne.2.2.1, hnoF, ↓reduceIte, ↓reduceDIte, hex, hch]
          · let uH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u, h2⟩, fun h ↦ h0 (congrArg Subtype.val h)⟩
            by_cases hF : ∃ r : Fin n, uH = uF r
            · rcases hF with ⟨r, hr⟩
              have hu_eq : u = uC r := congrArg (fun z ↦ z.1.1) hr
              have hr1 : 1 ≤ r.val := by
                by_contra hlt; have : r = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [this, huF_0] at hr; exact h1 (congrArg (fun z ↦ z.1.1) hr)
              rw [hu_eq, hfpm_uC r hr1]
              by_cases hQlo : 1 ≤ r.val ∧ r.val < q
              · rw [dif_pos hQlo]
                have hne := hwC_ne r (by omega)
                have hex : ∃ s : Fin n, wC r = wC s := ⟨r, rfl⟩
                have hch : Classical.choose hex = r := hwC_inj (Classical.choose_spec hex).symm
                simp only [gpm, hne.1, hne.2.1, hne.2.2, ↓reduceIte, hex, ↓reduceDIte, hch]
                simp only [show r.val ≠ 0 by omega, hQlo.2, ↓reduceIte]
              · rw [dif_neg hQlo]
                by_cases hQhi : q ≤ r.val ∧ r.val + 1 < t
                · rw [dif_pos hQhi]
                  have hne := hwC_ne ⟨r.val + 1, by omega⟩ (by dsimp; omega)
                  have hex : ∃ s : Fin n, wC ⟨r.val + 1, by omega⟩ = wC s := ⟨⟨r.val + 1, by omega⟩, rfl⟩
                  have hch : Classical.choose hex = ⟨r.val + 1, by omega⟩ := hwC_inj (Classical.choose_spec hex).symm
                  simp only [gpm, hne.1, hne.2.1, hne.2.2, ↓reduceIte, hex, ↓reduceDIte, hch]
                  simp only [show r.val + 1 ≠ 0 by omega, show ¬(r.val + 1 < q) by omega, show r.val + 1 ≠ q by omega, show r.val + 1 < t by omega, ↓reduceIte]
                  exact congrArg uC (Fin.ext (by simp))
                · rw [dif_neg hQhi]
                  by_cases htm1 : r.val = t - 1
                  · simp only [htm1, ↓reduceIte, gpm, hw01.symm]; exact congrArg uC (Fin.ext (by dsimp; omega))
                  · simp only [htm1, ↓reduceIte]
                    by_cases ht : r.val = t
                    · simp only [ht, ↓reduceIte, gpm, hw02.symm, hw12.symm]; exact congrArg uC (Fin.ext (by dsimp; omega))
                    · simp only [ht, ↓reduceIte]
                      have hne := hwC_ne r (by omega)
                      have hex : ∃ s : Fin n, wC r = wC s := ⟨r, rfl⟩
                      have hch : Classical.choose hex = r := hwC_inj (Classical.choose_spec hex).symm
                      simp only [gpm, hne.1, hne.2.1, hne.2.2, ↓reduceIte, hex, ↓reduceDIte, hch]
                      simp only [show r.val ≠ 0 by omega, show ¬(r.val < q) by omega, show r.val ≠ q by omega, show ¬(r.val < t) by omega, ↓reduceIte]
            · push Not at hF
              by_cases hdlm : uH ∈ dl
              · rcases List.mem_iff_getElem.mp hdlm with ⟨k, hk, hkeq⟩
                have hu_eq : u = (dl[k]'hk).1.1 := congrArg (fun z ↦ z.1.1) hkeq.symm
                rw [hu_eq, hfpm_dl ⟨k, hk⟩]
                by_cases hk1 : k + 1 < dl.length
                · rw [dif_pos hk1]
                  have hne := hdl_pm_ne ⟨k + 1, hk1⟩
                  have hnoF : ¬ ∃ r : Fin n, (pm (dl[k + 1]'hk1)).1.1 = wC r := by rintro ⟨r, hr⟩; exact hne.2.2.2 r hr
                  have hex : ∃ k' : Fin dl.length, (pm (dl[k + 1]'hk1)).1.1 = (pm (dl[k'.val]'k'.isLt)).1.1 := ⟨⟨k + 1, hk1⟩, rfl⟩
                  have hch : Classical.choose hex = ⟨k + 1, hk1⟩ := hpm_dl_inj _ _ (Classical.choose_spec hex).symm
                  simp only [gpm, hne.1, hne.2.1, hne.2.2.1, hnoF, ↓reduceIte, ↓reduceDIte, hex, hch]
                  simp only [show k + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel]
                · rw [dif_neg hk1]
                  have hne := hwC_ne ⟨q, by omega⟩ (by dsimp; omega)
                  have hex : ∃ s : Fin n, wC ⟨q, by omega⟩ = wC s := ⟨⟨q, by omega⟩, rfl⟩
                  have hch : Classical.choose hex = ⟨q, by omega⟩ := hwC_inj (Classical.choose_spec hex).symm
                  simp only [gpm, hne.1, hne.2.1, hne.2.2, ↓reduceIte, hex, ↓reduceDIte, hch]
                  simp only [show q ≠ 0 by omega, show ¬(q < q) by omega, ↓reduceIte]
                  have hkl : k = dl.length - 1 := by omega
                  simp only [hkl]
              · have hna := hother_not uH hF hdlm
                have hnoF : ¬ ∃ r : Fin n, fpm u = wC r := by rintro ⟨r, hr⟩; exact hna.2.2.2.1 r hr
                have hnodl : ¬ ∃ k : Fin dl.length, fpm u = (pm (dl[k.val]'k.isLt)).1.1 := by rintro ⟨k, hk⟩; exact hna.2.2.2.2 k hk
                have heq : fpm u = (pm uH).1.1 := hfpm_other uH hF hdlm
                have hw2' : (⟨fpm u, hna.1⟩ : {w : W // w ≠ w₀}) ≠ w₂ := fun h ↦ hna.2.2.1 (congrArg Subtype.val h)
                simp only [gpm, hna.1, hna.2.1, hna.2.2.1, hnoF, hnodl, ↓reduceIte, ↓reduceDIte]
                rw [dif_pos hna.1, dif_pos hw2']
                have hsub : (⟨⟨fpm u, hna.1⟩, hw2'⟩ : {w : {w : W // w ≠ w₀} // w ≠ w₂}) = pm uH := Subtype.ext (Subtype.ext heq)
                rw [hsub, Equiv.symm_apply_apply]
                have hna1 : fpm u ≠ w₀ := hna.1; have hna2 : fpm u ≠ w₁.1 := hna.2.1; have hna3 : fpm u ≠ w₂.1 := hna.2.2.1
                simp [hna1, hna2, hna3, uH]
    exact hleft.injective
  let pmG : U ≃ W := Equiv.ofBijective fpm ((Fintype.bijective_iff_injective_and_card fpm).mpr ⟨hfpm_inj, hGbr.1⟩)
  have hP1_dl_ne : ∀ u ∈ P₁.verts.dropLast, u ≠ x ∧ pm u ≠ y := by
    intro u hu
    refine ⟨fun h ↦ hP1_dl u hu ⟨0, by omega⟩ (h.trans huF_0.symm), fun h ↦ ?_⟩
    exact hP1_dl u hu ⟨t, htn⟩ (pm.injective (h.trans (hwF_t.symm.trans (hpm_face ⟨t, htn⟩).symm)))
  have hP2_dl_ne : ∀ u ∈ P₂.verts.dropLast, u ≠ x ∧ pm u ≠ y := by
    intro u hu
    refine ⟨fun h ↦ hP2_dl u hu ⟨0, by omega⟩ (h.trans huF_0.symm), fun h ↦ ?_⟩
    exact hP2_dl u hu ⟨t, htn⟩ (pm.injective (h.trans (hwF_t.symm.trans (hpm_face ⟨t, htn⟩).symm)))
  have hM2 : MatchedChain G pmG u₂ (wC ⟨q, by omega⟩) (P₁.verts.dropLast.map (fun u ↦ u.1.1)) :=
    dirPath_to_matchedChain_bicBoth hdegW hdegU u₂ (wC ⟨q, by omega⟩) P₁ hP1_len hP1_dl_ne
      hfpm_2
      (fun r hr ↦ by
        have h1 := hfpm_dl ⟨r, Nat.lt_of_succ_lt hr⟩
        rw [dif_pos hr] at h1
        exact h1)
      (by
        have h1 := hfpm_dl ⟨dl.length - 1, by omega⟩
        have hnot : ¬ (dl.length - 1 + 1 < dl.length) := by omega
        rw [dif_neg hnot] at h1
        exact h1)
      hpm
  have hL2 : AltChain G pmG u₂ (wC ⟨p % n, Nat.mod_lt _ (by omega)⟩) (P₂.verts.dropLast.map (fun u ↦ u.1.1)) :=
    dirPath_to_altChain_bicBoth hdegW hdegU u₂ (wC ⟨p % n, Nat.mod_lt _ (by omega)⟩) P₂ hP2_len hP2_dl_ne
      (fun u hu ↦ hfpm_other u (hP2_dl u hu) (fun h ↦ hP12_disj u h hu))
      (by rw [hP2h, Equiv.apply_symm_apply]; exact hx_j)
      (by rw [hP2l, hpm_face])
      (fun h ↦ (hwC_ne ⟨p % n, Nat.mod_lt _ (by omega)⟩ (by
        dsimp; by_cases hpe : p = n
        · rw [hpe, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega)).2.1 (by rw [hP2l, hpm_face] at h; exact congrArg (fun z ↦ z.1.1) h))
  exact not_pfaffian_bicBoth_H36a hpf u₀ u₁ u₂ w₀ w₁.1 w₂.1 hu01 hu₀ hu12 hadj10 hadj20 hadj01 hadj02
    n hn t ht2 htn uC wC hx_w1 huC_inj hwC_inj huC_ne hwC_ne q p hq1 hqt htp hpn
    pmG hfpm_adj hfpm_0 hfpm_1
    (fun r hr1 hrq ↦ by
      have := hfpm_uC r hr1
      simpa [pmG, hr1, hrq] using this)
    (fun r hrq hrt ↦ by
      have := hfpm_uC r (by omega)
      have hnot1 : ¬(1 ≤ r.val ∧ r.val < q) := by omega
      simpa [pmG, hnot1, hrq, hrt] using this)
    (by
      have := hfpm_uC ⟨t - 1, by omega⟩ (by dsimp; omega)
      have hnot1 : ¬(1 ≤ t - 1 ∧ t - 1 < q) := by omega
      have hnot2 : ¬(q ≤ t - 1 ∧ t - 1 + 1 < t) := by omega
      simpa [pmG, hnot1, hnot2] using this)
    (by
      have := hfpm_uC ⟨t, htn⟩ (by dsimp; omega)
      have hnot1 : ¬(1 ≤ t ∧ t < q) := by omega
      have hnot2 : ¬(q ≤ t ∧ t + 1 < t) := by omega
      have hnot3 : t ≠ t - 1 := by omega
      simpa [pmG, hnot1, hnot2, hnot3] using this)
    (fun r hrt ↦ by
      have := hfpm_uC r (by omega)
      have hnot1 : ¬(1 ≤ r.val ∧ r.val < q) := by omega
      have hnot2 : ¬(q ≤ r.val ∧ r.val + 1 < t) := by omega
      have hnot3 : r.val ≠ t - 1 := by omega
      have hnot4 : r.val ≠ t := by omega
      simpa [pmG, hnot1, hnot2, hnot3, hnot4] using this)
    (fun r hr1 hrq ↦ by
      have hnext := hG_adj_of_H (uF r) (wF ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩)
        (fun h ↦ (huC_ne r hr1).2.1 (congrArg (fun z ↦ z.1.1) h))
        (fun h ↦ (hwC_ne ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)).2.1
          (congrArg (fun z ↦ z.1.1) h))
        (hadj_F_next r)
      have hmod : (⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨r.val + 1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      simpa [wC, hmod] using hnext)
    (fun r hrq hrt ↦ hG_adj_of_H (uF r) (wF r)
      (fun h ↦ (huC_ne r (by omega)).2.1 (congrArg (fun z ↦ z.1.1) h))
      (fun h ↦ (hwC_ne r (by omega)).2.1 (congrArg (fun z ↦ z.1.1) h))
      (by have h1 := hpm (uF r); rw [hpm_face r] at h1; exact h1))
    (fun r hrt ↦ hG_adj_of_H (uF r) (wF ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩)
      (fun h ↦ (huC_ne r (by omega)).2.1 (congrArg (fun z ↦ z.1.1) h))
      (fun h ↦ (hwC_ne ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ (by
        dsimp; by_cases hlast : r.val + 1 = n
        · rw [hlast, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega)).2.1
        (congrArg (fun z ↦ z.1.1) h))
      (hadj_F_next r))
    (P₁.verts.dropLast.map (fun u ↦ u.1.1)) (P₂.verts.dropLast.map (fun u ↦ u.1.1))
    hM2 hL2
    (by intro u hu; rcases List.mem_map.mp hu with ⟨uH, huH, rfl⟩
        exact ⟨fun h ↦ uH.2 (Subtype.ext h), fun h2 ↦ (hP1_dl_ne uH huH).1 (Subtype.ext (Subtype.ext h2)), uH.1.2⟩)
    (by intro u hu; rcases List.mem_map.mp hu with ⟨uH, huH, rfl⟩
        exact ⟨fun h ↦ uH.2 (Subtype.ext h), fun h2 ↦ (hP2_dl_ne uH huH).1 (Subtype.ext (Subtype.ext h2)), uH.1.2⟩)
    (by intro u hu r hr h; rcases List.mem_map.mp hu with ⟨uH, huH, rfl⟩
        exact hP1_dl uH huH r (Subtype.ext (Subtype.ext h)))
    (by intro u hu r hr h; rcases List.mem_map.mp hu with ⟨uH, huH, rfl⟩
        exact hP2_dl uH huH r (Subtype.ext (Subtype.ext h)))
    (by intro u hu1 hu2
        rcases List.mem_map.mp hu1 with ⟨uH, huH, rfl⟩
        rcases List.mem_map.mp hu2 with ⟨vH, hvH, hEq⟩
        have : uH = vH := Subtype.ext (Subtype.ext hEq.symm)
        exact hP12_disj uH huH (this ▸ hvH))

/-- Case 6 bothShared killer:
When x and y are cofacing on F, BOTH u₁ and u₂ are adjacent to BOTH wF 0 and wF 1,
and y's facial neighbors are opposite colors (uF (t-1) adj w₁, uF t adj w₂),
then G has an explicit K_{3,3} bisubdivision (fU = {u₀, u₁, u₂}, fW = {w₀, wF 0, wF 1}),
contradicting hpf! -/
theorem hbicBoth_case6_bothShared
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (M : SphereBipMap (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (F : M.F) (n : ℕ) (hn : 3 ≤ n) (d₀ : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hd₀_face : M.faceOf d₀ = F) (hd₀_dir : d₀.dir = true)
    (hper : (M.φ^[2 * n]) d₀ = d₀)
    (hmin : ∀ r, 0 < r → r < 2 * n → (M.φ^[r]) d₀ ≠ d₀)
    (hx_eq : d₀.1.1.1 = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩)
    (t : ℕ) (ht2 : 2 ≤ t) (htn : t < n)
    (hy_eq : ((M.φ^[2 * t]) d₀).1.1.2 = ⟨w₁, hdegU.1⟩)
    (hy_tm1 : G.adj ((M.φ^[2 * (t - 1)]) d₀).1.1.1.1.1 w₁.1)
    (hy_t : G.adj ((M.φ^[2 * t]) d₀).1.1.1.1.1 w₂.1)
    (hx_w0_1 : G.adj u₁ d₀.1.1.2.1.1)
    (hx_w0_2 : G.adj u₂ d₀.1.1.2.1.1)
    (hx_w1_1 : G.adj u₁ ((M.φ^[2]) d₀).1.1.2.1.1)
    (hx_w1_2 : G.adj u₂ ((M.φ^[2]) d₀).1.1.2.1.1) :
    False := by
  classical
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  have h4H : 4 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    bicBoth_card_U_ge_four h5 hGbr hpf hadj hdegW hdegU hHbr
  have : Nonempty ({u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ⊕ {w : {w : W // w ≠ w₀} // w ≠ w₂}) :=
    ⟨Sum.inl x⟩
  have hshH : StrictHall H := strictHall_of_isBrace hHbr h4H
  have h2H : IsBip2Connected H := isBip2Connected_of_strictHall hshH (by omega)
  obtain ⟨pm, hpm, hpm_face⟩ := exists_pm_fitting_face M hshH (by omega) F n (by omega) d₀ hd₀_face hd₀_dir hper hmin
  let uF : Fin n → {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := fun r ↦ ((M.φ^[2 * r.val]) d₀).1.1.1
  let wF : Fin n → {w : {w : W // w ≠ w₀} // w ≠ w₂} := fun r ↦ ((M.φ^[2 * r.val]) d₀).1.1.2
  have huF_0 : uF ⟨0, by omega⟩ = x := hx_eq
  have hwF_t : wF ⟨t, htn⟩ = y := hy_eq
  have hdir_φ : ∀ d : Dart H, (M.φ d).dir = !d.dir := fun d ↦ by
    have ht : (M.φ d).tail = d.head := M.tail_φ d
    rcases hfd : M.φ d with ⟨⟨⟨u', w'⟩, b'⟩, _⟩
    rcases hd : d with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [hfd, hd] at ht
    cases b <;> cases b' <;> simp [Dart.tail, Dart.head, Dart.dir] at ht ⊢
  have hdir_even : ∀ k, ((M.φ^[2 * k]) d₀).dir = true := fun k ↦ by
    induction k with
    | zero => exact hd₀_dir
    | succ k ih => rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply',
        hdir_φ, Function.iterate_succ_apply', hdir_φ, ih]; rfl
  have htail_even : ∀ r : Fin n, ((M.φ^[2 * r.val]) d₀).tail = Sum.inr (wF r) := fun r ↦ by
    have hd := hdir_even r.val
    rcases h : (M.φ^[2 * r.val]) d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [h] at hd; simp [Dart.dir] at hd; subst hd; simp [Dart.tail, wF, h]
  have htail_odd : ∀ r : Fin n, ((M.φ^[2 * r.val + 1]) d₀).tail = Sum.inl (uF r) := fun r ↦ by
    rw [Function.iterate_succ_apply', M.tail_φ]
    have hd := hdir_even r.val
    rcases h : (M.φ^[2 * r.val]) d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [h] at hd; simp [Dart.dir] at hd; subst hd; simp [Dart.head, uF, h]
  have hface_iter : ∀ s, M.faceOf ((M.φ^[s]) d₀) = F := fun s ↦ by
    induction s with | zero => exact hd₀_face | succ s ih => rw [Function.iterate_succ_apply', M.faceOf_φ, ih]
  have hface_inj : ∀ a b, a < 2 * n → b < 2 * n → ((M.φ^[a]) d₀).tail = ((M.φ^[b]) d₀).tail → a = b := by
    intro a b ha hb ht
    have hdeq : (M.φ^[a]) d₀ = (M.φ^[b]) d₀ :=
      CaseB2.SphereBipMap.face_simple_tail M h2H _ _ ((hface_iter a).trans (hface_iter b).symm) ht
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (M.φ^[b - a]) d₀ = d₀ := by
        have h2 : (M.φ^[a]) ((M.φ^[b - a]) d₀) = (M.φ^[a]) d₀ := by
          rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]; exact hdeq.symm
        exact (Equiv.Perm.iterate_eq_pow _ _ ▸ (M.φ ^ a).injective) h2
      exact hmin (b - a) (by omega) (by omega) h1
    · have h1 : (M.φ^[a - b]) d₀ = d₀ := by
        have h2 : (M.φ^[b]) ((M.φ^[a - b]) d₀) = (M.φ^[b]) d₀ := by
          rw [← Function.iterate_add_apply, show b + (a - b) = a by omega]; exact hdeq
        exact (Equiv.Perm.iterate_eq_pow _ _ ▸ (M.φ ^ b).injective) h2
      exact hmin (a - b) (by omega) (by omega) h1
  have huF_inj : Function.Injective uF := fun a b h ↦ by
    have := hface_inj (2 * a.val + 1) (2 * b.val + 1) (by omega) (by omega) (by rw [htail_odd, htail_odd, h])
    exact Fin.ext (by omega)
  have hwF_inj : Function.Injective wF := fun a b h ↦ by
    have := hface_inj (2 * a.val) (2 * b.val) (by omega) (by omega) (by rw [htail_even, htail_even, h])
    exact Fin.ext (by omega)
  have hadj_F_next : ∀ r : Fin n, H.adj (uF r) (wF ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro r
    have h1 := htail_odd r
    have h2' : ((M.φ^[2 * r.val + 1]) d₀).head = Sum.inr (wF ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
      rw [← M.tail_φ, ← Function.iterate_succ_apply' M.φ]
      by_cases hlast : r.val + 1 = n
      · rw [show (2 * r.val + 1).succ = 2 * n by omega, hper]
        have h0 : (⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; rw [hlast, Nat.mod_self])
        rw [h0]; exact htail_even ⟨0, by omega⟩
      · have h0 : (⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨r.val + 1, by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [h0, show (2 * r.val + 1).succ = 2 * (r.val + 1) by omega]
        exact htail_even ⟨r.val + 1, by omega⟩
    rcases h : (M.φ^[2 * r.val + 1]) d₀ with ⟨⟨⟨u, w⟩, b⟩, hadj'⟩
    rw [h] at h1 h2'; cases b
    · simp only [Dart.tail, Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq] at h1
      simp only [Dart.head, Bool.false_eq_true, ↓reduceIte, Sum.inr.injEq] at h2'
      exact h1 ▸ h2' ▸ hadj'
    · simp only [Dart.tail, ↓reduceIte] at h1; exact absurd h1 (by simp)
  have hu01 : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
  have hu12 : u₁ ≠ u₂ := hdegW.1
  have hw01 : w₀ ≠ w₁.1 := w₁.2.symm
  have hw02 : w₀ ≠ w₂.1 := w₂.2.symm
  have hw12 : w₁.1 ≠ w₂.1 := fun h ↦ hdegU.1 (Subtype.ext h)
  have hadj10 : G.adj u₁ w₀ := ((hdegW.2 u₁).mpr (Or.inl rfl)).1
  have hadj20 : G.adj u₂ w₀ := ((hdegW.2 u₂).mpr (Or.inr rfl)).1
  have hadj01 : G.adj u₀ w₁.1 := by
    have h1 := (hdegU.2 w₁).mpr (Or.inl rfl)
    simp only [bicontractW, hu01, ↓reduceIte, deleteEdge] at h1; exact h1.1
  have hadj02 : G.adj u₀ w₂.1 := by
    have h1 := (hdegU.2 w₂).mpr (Or.inr rfl)
    simp only [bicontractW, hu01, ↓reduceIte, deleteEdge] at h1; exact h1.1
  let uC : Fin n → U := fun r ↦ (uF r).1.1
  let wC : Fin n → W := fun r ↦ (wF r).1.1
  have huC_inj : Function.Injective uC := fun a b h ↦ huF_inj (Subtype.ext (Subtype.ext h))
  have hwC_inj : Function.Injective wC := fun a b h ↦ hwF_inj (Subtype.ext (Subtype.ext h))
  have huC_ne : ∀ r : Fin n, 1 ≤ r.val → uC r ≠ u₀ ∧ uC r ≠ u₁ ∧ uC r ≠ u₂ := by
    intro r hr
    refine ⟨fun h ↦ (uF r).2 (Subtype.ext h), fun h ↦ ?_, (uF r).1.2⟩
    have : uF r = uF ⟨0, by omega⟩ := Subtype.ext (Subtype.ext (h.trans (congrArg (fun z ↦ z.1.1) huF_0.symm)))
    have := congrArg Fin.val (huF_inj this); dsimp at this; omega
  have hwC_ne : ∀ r : Fin n, r.val ≠ t → wC r ≠ w₀ ∧ wC r ≠ w₁.1 ∧ wC r ≠ w₂.1 := by
    intro r hr
    refine ⟨(wF r).1.2, fun h ↦ ?_, fun h ↦ (wF r).2 (Subtype.ext h)⟩
    have : wF r = wF ⟨t, htn⟩ := Subtype.ext (Subtype.ext (h.trans (congrArg (fun z ↦ z.1.1) hwF_t.symm)))
    exact hr (congrArg Fin.val (hwF_inj this))
  have hG_adj_of_H : ∀ (u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
      (w : {w : {w : W // w ≠ w₀} // w ≠ w₂}), u ≠ x → w ≠ y → H.adj u w → G.adj u.1.1 w.1.1 := by
    intro u w hux hwy h1
    have h2 := (bicBoth_adj_iff hdegW u w).mp h1
    have hu1 : u.1.1 ≠ u₁ := fun h ↦ hux (Subtype.ext (Subtype.ext h))
    have hw1 : w.1 ≠ w₁ := fun h ↦ hwy (Subtype.ext h)
    simp only [hu1, hw1, ↓reduceIte] at h2; exact h2
  let fpm : U → W := fun u ↦
    if u = u₀ then w₀
    else if u = u₁ then wC ⟨0, by omega⟩
    else if u = u₂ then wC ⟨1, by omega⟩
    else if h : ∃ r : Fin n, u = uC r then
      let r := Classical.choose h
      if hr1 : 1 ≤ r.val ∧ r.val + 1 < t then wC ⟨r.val + 1, by omega⟩
      else if r.val = t - 1 then w₁.1
      else if r.val = t then w₂.1
      else wC r
    else
      if hu2 : u ≠ u₂ then
        if hu0 : (⟨u, hu2⟩ : {u : U // u ≠ u₂}) ≠ ⟨u₀, hu₀⟩ then
          (pm ⟨⟨u, hu2⟩, hu0⟩).1.1
        else w₀
      else w₀
  have hfpm_0 : fpm u₀ = w₀ := by simp [fpm]
  have hfpm_1 : fpm u₁ = wC ⟨0, by omega⟩ := by simp [fpm, hu01.symm]
  have hfpm_2 : fpm u₂ = wC ⟨1, by omega⟩ := by simp [fpm, hu₀.symm, hu12.symm]
  have hfpm_uC : ∀ (r : Fin n) (hr : 1 ≤ r.val),
      fpm (uC r) =
        if hr1 : 1 ≤ r.val ∧ r.val + 1 < t then wC ⟨r.val + 1, by omega⟩
        else if r.val = t - 1 then w₁.1
        else if r.val = t then w₂.1
        else wC r := by
    intro r hr
    have hne := huC_ne r hr
    have hex : ∃ s : Fin n, uC r = uC s := ⟨r, rfl⟩
    have hch : Classical.choose hex = r := huC_inj (Classical.choose_spec hex).symm
    simp only [fpm, hne.1, hne.2.1, hne.2.2, ↓reduceIte, hex, ↓reduceDIte, hch]
  have hfpm_other : ∀ (u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}),
      (∀ r : Fin n, u ≠ uF r) → fpm u.1.1 = (pm u).1.1 := by
    intro u hnotF
    have hne0 : u.1.1 ≠ u₀ := fun h ↦ u.2 (Subtype.ext h)
    have hne1 : u.1.1 ≠ u₁ := fun h ↦ hnotF ⟨0, by omega⟩ (Subtype.ext (Subtype.ext (h.trans (congrArg (fun z ↦ z.1.1) huF_0.symm))))
    have hne2 : u.1.1 ≠ u₂ := u.1.2
    have hnoex : ¬ ∃ r : Fin n, u.1.1 = uC r := by rintro ⟨r, hr⟩; exact hnotF r (Subtype.ext (Subtype.ext hr))
    simp only [fpm, hne0, hne1, hne2, hnoex, ↓reduceIte, ↓reduceDIte]
    rw [dif_pos hne2, dif_pos u.2]
  have hfpm_adj : ∀ u : U, G.adj u (fpm u) := by
    intro u
    by_cases h0 : u = u₀
    · subst h0; rw [hfpm_0]; exact hadj
    · by_cases h1 : u = u₁
      · subst h1; rw [hfpm_1]; exact hx_w0_1
      · by_cases h2 : u = u₂
        · subst h2; rw [hfpm_2]; exact hx_w1_2
        · let uH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u, h2⟩, fun h ↦ h0 (congrArg Subtype.val h)⟩
          by_cases hF : ∃ r : Fin n, uH = uF r
          · rcases hF with ⟨r, hr⟩
            have hu_eq : u = uC r := congrArg (fun z ↦ z.1.1) hr
            have hr1 : 1 ≤ r.val := by
              by_contra hlt; have : r = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [this, huF_0] at hr; exact h1 (congrArg (fun z ↦ z.1.1) hr)
            rw [hu_eq, hfpm_uC r hr1]
            split_ifs with hQ htm1 ht
            · have hnext := hG_adj_of_H (uF r) (wF ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩)
                (fun h ↦ (huC_ne r hr1).2.1 (congrArg (fun z ↦ z.1.1) h))
                (fun h ↦ (hwC_ne ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)).2.1
                  (congrArg (fun z ↦ z.1.1) h))
                (hadj_F_next r)
              have hmod : (⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨r.val + 1, by omega⟩ :=
                Fin.ext (Nat.mod_eq_of_lt (by omega))
              simpa [wC, hmod] using hnext
            · have : r = ⟨t - 1, by omega⟩ := Fin.ext htm1; rw [this]; exact hy_tm1
            · have : r = ⟨t, htn⟩ := Fin.ext ht; rw [this]; exact hy_t
            · exact hG_adj_of_H (uF r) (wF r)
                (fun h ↦ (huC_ne r hr1).2.1 (congrArg (fun z ↦ z.1.1) h))
                (fun h ↦ (hwC_ne r (by omega)).2.1 (congrArg (fun z ↦ z.1.1) h))
                (by have h1 := hpm (uF r); rw [hpm_face r] at h1; exact h1)
          · push Not at hF
            rw [hfpm_other uH hF]
            have hne_x : uH ≠ x := fun h ↦ hF ⟨0, by omega⟩ (h.trans huF_0.symm)
            have hne_y : pm uH ≠ y := fun h ↦ by
              have : uH = uF ⟨t, htn⟩ := pm.injective (h.trans (hwF_t.symm.trans (hpm_face ⟨t, htn⟩).symm))
              exact hF ⟨t, htn⟩ this
            exact hG_adj_of_H uH (pm uH) hne_x hne_y (hpm uH)
  have hfpm_inj : Function.Injective fpm := by
    have hother_not : ∀ (u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}),
        (∀ r : Fin n, u ≠ uF r) →
        fpm u.1.1 ≠ w₀ ∧ fpm u.1.1 ≠ w₁.1 ∧ fpm u.1.1 ≠ w₂.1 ∧ ∀ r : Fin n, fpm u.1.1 ≠ wC r := by
      intro u hnotF
      rw [hfpm_other u hnotF]
      refine ⟨(pm u).1.2, fun h ↦ ?_, fun h ↦ (pm u).2 (Subtype.ext h), fun r h ↦ ?_⟩
      · have : pm u = wF ⟨t, htn⟩ := Subtype.ext (Subtype.ext (h.trans (congrArg (fun z ↦ z.1.1) hwF_t.symm)))
        exact hnotF ⟨t, htn⟩ (pm.injective (this.trans (hpm_face ⟨t, htn⟩).symm))
      · have : pm u = wF r := Subtype.ext (Subtype.ext h)
        exact hnotF r (pm.injective (this.trans (hpm_face r).symm))
    let gpm : W → U := fun w ↦
      if w = w₀ then u₀
      else if w = w₁.1 then uC ⟨t - 1, by omega⟩
      else if w = w₂.1 then uC ⟨t, htn⟩
      else if h : ∃ r : Fin n, w = wC r then
        let r := Classical.choose h
        if r.val = 0 then u₁
        else if r.val = 1 then u₂
        else if r.val < t then uC ⟨r.val - 1, by omega⟩
        else uC r
      else
        if hw0 : w ≠ w₀ then
          if hw2 : (⟨w, hw0⟩ : {w : W // w ≠ w₀}) ≠ w₂ then
            (pm.symm ⟨⟨w, hw0⟩, hw2⟩).1.1
          else u₀
        else u₀
    have hleft : Function.LeftInverse gpm fpm := by
      intro u
      by_cases h0 : u = u₀
      · subst h0; simp [gpm, hfpm_0]
      · by_cases h1 : u = u₁
        · subst h1
          have hne := hwC_ne ⟨0, by omega⟩ (by dsimp; omega)
          have hex : ∃ r : Fin n, wC ⟨0, by omega⟩ = wC r := ⟨⟨0, by omega⟩, rfl⟩
          have hch : Classical.choose hex = ⟨0, by omega⟩ := hwC_inj (Classical.choose_spec hex).symm
          simp [gpm, hfpm_1, hne.1, hne.2.1, hne.2.2, hex, hch]
        · by_cases h2 : u = u₂
          · subst h2
            have hne := hwC_ne ⟨1, by omega⟩ (by dsimp; omega)
            have hex : ∃ r : Fin n, wC ⟨1, by omega⟩ = wC r := ⟨⟨1, by omega⟩, rfl⟩
            have hch : Classical.choose hex = ⟨1, by omega⟩ := hwC_inj (Classical.choose_spec hex).symm
            simp [gpm, hfpm_2, hne.1, hne.2.1, hne.2.2, hex, hch]
          · let uH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u, h2⟩, fun h ↦ h0 (congrArg Subtype.val h)⟩
            by_cases hF : ∃ r : Fin n, uH = uF r
            · rcases hF with ⟨r, hr⟩
              have hu_eq : u = uC r := congrArg (fun z ↦ z.1.1) hr
              have hr1 : 1 ≤ r.val := by
                by_contra hlt; have : r = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [this, huF_0] at hr; exact h1 (congrArg (fun z ↦ z.1.1) hr)
              rw [hu_eq, hfpm_uC r hr1]
              by_cases hQ : 1 ≤ r.val ∧ r.val + 1 < t
              · rw [dif_pos hQ]
                have hne := hwC_ne ⟨r.val + 1, by omega⟩ (by dsimp; omega)
                have hex : ∃ s : Fin n, wC ⟨r.val + 1, by omega⟩ = wC s := ⟨⟨r.val + 1, by omega⟩, rfl⟩
                have hch : Classical.choose hex = ⟨r.val + 1, by omega⟩ := hwC_inj (Classical.choose_spec hex).symm
                simp only [gpm, hne.1, hne.2.1, hne.2.2, ↓reduceIte, hex, ↓reduceDIte, hch]
                simp only [show r.val + 1 ≠ 0 by omega, show r.val + 1 ≠ 1 by omega, show r.val + 1 < t by omega, ↓reduceIte]
                exact congrArg uC (Fin.ext (by simp))
              · rw [dif_neg hQ]
                by_cases htm1 : r.val = t - 1
                · simp only [htm1, ↓reduceIte, gpm, hw01.symm]; exact congrArg uC (Fin.ext (by dsimp; omega))
                · simp only [htm1, ↓reduceIte]
                  by_cases ht : r.val = t
                  · simp only [ht, ↓reduceIte, gpm, hw02.symm, hw12.symm]; exact congrArg uC (Fin.ext (by dsimp; omega))
                  · simp only [ht, ↓reduceIte]
                    have hne := hwC_ne r (by omega)
                    have hex : ∃ s : Fin n, wC r = wC s := ⟨r, rfl⟩
                    have hch : Classical.choose hex = r := hwC_inj (Classical.choose_spec hex).symm
                    simp only [gpm, hne.1, hne.2.1, hne.2.2, ↓reduceIte, hex, ↓reduceDIte, hch]
                    simp only [show r.val ≠ 0 by omega, show r.val ≠ 1 by omega, show ¬(r.val < t) by omega, ↓reduceIte]
            · push Not at hF
              have hna := hother_not uH hF
              have hnoex : ¬ ∃ r : Fin n, fpm u = wC r := by rintro ⟨r, hr⟩; exact hna.2.2.2 r hr
              have heq : fpm u = (pm uH).1.1 := hfpm_other uH hF
              have hw2' : (⟨fpm u, hna.1⟩ : {w : W // w ≠ w₀}) ≠ w₂ := fun h ↦ hna.2.2.1 (congrArg Subtype.val h)
              simp only [gpm, hna.1, hna.2.1, hna.2.2.1, hnoex, ↓reduceIte, ↓reduceDIte]
              rw [dif_pos hna.1, dif_pos hw2']
              have hsub : (⟨⟨fpm u, hna.1⟩, hw2'⟩ : {w : {w : W // w ≠ w₀} // w ≠ w₂}) = pm uH := Subtype.ext (Subtype.ext heq)
              rw [hsub, Equiv.symm_apply_apply]
              have hna1 : fpm u ≠ w₀ := hna.1; have hna2 : fpm u ≠ w₁.1 := hna.2.1; have hna3 : fpm u ≠ w₂.1 := hna.2.2.1
              simp [hna1, hna2, hna3, uH]
    exact hleft.injective
  let pmG : U ≃ W := Equiv.ofBijective fpm ((Fintype.bijective_iff_injective_and_card fpm).mpr ⟨hfpm_inj, hGbr.1⟩)
  -- Build K_{3,3}: fU = (u₀, u₁, u₂), fW = (w₀, wC 0, wC 1), M_int = [], L01 along P, L02 along Q!
  let fU : Fin 3 → U := fun a ↦ if a = 0 then u₀ else if a = 1 then u₁ else u₂
  let fW : Fin 3 → W := fun b ↦ if b = 0 then w₀ else if b = 1 then wC ⟨0, by omega⟩ else wC ⟨1, by omega⟩
  have hfU_inj : Function.Injective fU := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [fU] at hab ⊢
    all_goals first | exact absurd hab hu01 | exact absurd hab hu₀ | exact absurd hab hu12
                    | exact absurd hab.symm hu01 | exact absurd hab.symm hu₀ | exact absurd hab.symm hu12
  have hfW_inj : Function.Injective fW := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [fW] at hab ⊢
    all_goals first
      | exact absurd hab.symm (hwC_ne ⟨0, by omega⟩ (by dsimp; omega)).1
      | exact absurd hab.symm (hwC_ne ⟨1, by omega⟩ (by dsimp; omega)).1
      | exact absurd hab (hwC_ne ⟨0, by omega⟩ (by dsimp; omega)).1
      | exact absurd hab (hwC_ne ⟨1, by omega⟩ (by dsimp; omega)).1
      | exact absurd (congrArg Fin.val (hwC_inj hab)) (by dsimp; omega)
  let L01 : List U := (List.finRange (n - t)).map (fun k ↦ uC ⟨t + k.val, by omega⟩)
  let L02 : List U := (List.finRange (t - 1)).map (fun k ↦ uC ⟨t - 1 - k.val, by omega⟩)
  have hL01_mem : ∀ v ∈ L01, ∃ r : Fin n, v = uC r ∧ t ≤ r.val := by
    intro v hv; rcases List.mem_map.mp hv with ⟨k, _, rfl⟩; exact ⟨⟨t + k.val, by omega⟩, rfl, by dsimp; omega⟩
  have hL02_mem : ∀ v ∈ L02, ∃ r : Fin n, v = uC r ∧ 1 ≤ r.val ∧ r.val < t := by
    intro v hv; rcases List.mem_map.mp hv with ⟨k, _, rfl⟩; exact ⟨⟨t - 1 - k.val, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩
  have hL01 : AltChain G pmG u₀ (wC ⟨0, by omega⟩) L01 := by
    refine ⟨(List.nodup_finRange _).map (fun a b h ↦ Fin.ext (by have := congrArg Fin.val (huC_inj h); dsimp at this; omega)),
      fun h0 ↦ False.elim (by have hlen : L01.length = n - t := by simp [L01]
                              rw [h0] at hlen; omega), ?_, ?_, ?_⟩
    · intro hne
      have h0 : L01[0]'hne = uC ⟨t, htn⟩ := by simp [L01]
      rw [h0]; change G.adj u₀ (fpm (uC ⟨t, htn⟩))
      rw [hfpm_uC ⟨t, htn⟩ (by dsimp; omega)]
      simp only [show ¬(1 ≤ t ∧ t + 1 < t) by omega, show t ≠ t - 1 by omega, ↓reduceDIte, ↓reduceIte]
      exact hadj02
    · intro r hr
      have hlen : L01.length = n - t := by simp [L01]
      have ha : L01[r]'(by omega) = uC ⟨t + r, by omega⟩ := by simp [L01]
      have hb : L01[r + 1]'hr = uC ⟨t + (r + 1), by omega⟩ := by simp [L01]
      rw [ha, hb]; change G.adj (uC ⟨t + r, by omega⟩) (fpm (uC ⟨t + (r + 1), by omega⟩))
      rw [hfpm_uC ⟨t + (r + 1), by omega⟩ (by dsimp; omega)]
      simp only [show ¬(1 ≤ t + (r + 1) ∧ t + (r + 1) + 1 < t) by omega,
        show t + (r + 1) ≠ t - 1 by omega, show t + (r + 1) ≠ t by omega, ↓reduceDIte, ↓reduceIte]
      have hnext := hG_adj_of_H (uF ⟨t + r, by omega⟩) (wF ⟨(t + r + 1) % n, Nat.mod_lt _ (by omega)⟩)
        (fun h ↦ (huC_ne ⟨t + r, by omega⟩ (by dsimp; omega)).2.1 (congrArg (fun z ↦ z.1.1) h))
        (fun h ↦ (hwC_ne ⟨(t + r + 1) % n, Nat.mod_lt _ (by omega)⟩ (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)).2.1
          (congrArg (fun z ↦ z.1.1) h))
        (hadj_F_next ⟨t + r, by omega⟩)
      have hmod : (⟨(t + r + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨t + (r + 1), by omega⟩ :=
        Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      simpa [wC, hmod] using hnext
    · intro hne
      have hlen : L01.length = n - t := by simp [L01]
      have hlast : L01[L01.length - 1]'(by rw [hlen]; omega) = uC ⟨n - 1, by omega⟩ := by
        simp only [L01, List.getElem_map, List.getElem_finRange, Fin.val_mk]
        exact congrArg uC (Fin.ext (by dsimp; rw [hlen]; omega))
      rw [hlast]
      have hnext := hG_adj_of_H (uF ⟨n - 1, by omega⟩) (wF ⟨(n - 1 + 1) % n, Nat.mod_lt _ (by omega)⟩)
        (fun h ↦ (huC_ne ⟨n - 1, by omega⟩ (by dsimp; omega)).2.1 (congrArg (fun z ↦ z.1.1) h))
        (fun h ↦ (hwC_ne ⟨(n - 1 + 1) % n, Nat.mod_lt _ (by omega)⟩ (by dsimp; rw [show n - 1 + 1 = n by omega, Nat.mod_self]; omega)).2.1
          (congrArg (fun z ↦ z.1.1) h))
        (hadj_F_next ⟨n - 1, by omega⟩)
      have hmod : (⟨(n - 1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; rw [show n - 1 + 1 = n by omega, Nat.mod_self])
      simpa [wC, hmod] using hnext
  have hL02 : AltChain G pmG u₀ (wC ⟨1, by omega⟩) L02 := by
    refine ⟨(List.nodup_finRange _).map (fun a b h ↦ Fin.ext (by have := congrArg Fin.val (huC_inj h); dsimp at this; omega)),
      fun h0 ↦ False.elim (by have hlen : L02.length = t - 1 := by simp [L02]
                              rw [h0] at hlen; omega), ?_, ?_, ?_⟩
    · intro hne
      have h0 : L02[0]'hne = uC ⟨t - 1, by omega⟩ := by simp [L02]
      rw [h0]; change G.adj u₀ (fpm (uC ⟨t - 1, by omega⟩))
      rw [hfpm_uC ⟨t - 1, by omega⟩ (by dsimp; omega)]
      simp only [show ¬(1 ≤ t - 1 ∧ t - 1 + 1 < t) by omega, ↓reduceDIte, ↓reduceIte]
      exact hadj01
    · intro r hr
      have hlen : L02.length = t - 1 := by simp [L02]
      have ha : L02[r]'(by omega) = uC ⟨t - 1 - r, by omega⟩ := by simp [L02]
      have hb : L02[r + 1]'hr = uC ⟨t - 1 - (r + 1), by omega⟩ := by simp [L02]
      rw [ha, hb]; change G.adj (uC ⟨t - 1 - r, by omega⟩) (fpm (uC ⟨t - 1 - (r + 1), by omega⟩))
      rw [hfpm_uC ⟨t - 1 - (r + 1), by omega⟩ (by dsimp; omega)]
      have hQ : 1 ≤ t - 1 - (r + 1) ∧ t - 1 - (r + 1) + 1 < t := by omega
      simp only [hQ, ↓reduceDIte]
      have heq : (⟨t - 1 - (r + 1) + 1, by omega⟩ : Fin n) = ⟨t - 1 - r, by omega⟩ := Fin.ext (by dsimp; omega)
      have hstep := hG_adj_of_H (uF ⟨t - 1 - r, by omega⟩) (wF ⟨t - 1 - r, by omega⟩)
        (fun h ↦ (huC_ne ⟨t - 1 - r, by omega⟩ (by dsimp; omega)).2.1 (congrArg (fun z ↦ z.1.1) h))
        (fun h ↦ (hwC_ne ⟨t - 1 - r, by omega⟩ (by dsimp; omega)).2.1 (congrArg (fun z ↦ z.1.1) h))
        (by have h1 := hpm (uF ⟨t - 1 - r, by omega⟩); rw [hpm_face] at h1; exact h1)
      simpa [uC, wC, heq] using hstep
    · intro hne
      have hlen : L02.length = t - 1 := by simp [L02]
      have hlast : L02[L02.length - 1]'(by rw [hlen]; omega) = uC ⟨1, by omega⟩ := by
        simp only [L02, List.getElem_map, List.getElem_finRange, Fin.val_mk]
        exact congrArg uC (Fin.ext (by dsimp; rw [hlen]; omega))
      rw [hlast]
      exact hG_adj_of_H (uF ⟨1, by omega⟩) (wF ⟨1, by omega⟩)
        (fun h ↦ (huC_ne ⟨1, by omega⟩ (by dsimp; omega)).2.1 (congrArg (fun z ↦ z.1.1) h))
        (fun h ↦ (hwC_ne ⟨1, by omega⟩ (by dsimp; omega)).2.1 (congrArg (fun z ↦ z.1.1) h))
        (by have h1 := hpm (uF ⟨1, by omega⟩); rw [hpm_face] at h1; exact h1)
  let M_int : Fin 3 → List U := fun _ ↦ []
  let Ls : Fin 3 → Fin 3 → List U := fun i j ↦
    if i = 0 then (if j = 1 then L01 else L02) else []
  have hnot_range_of_ne : ∀ u, (u ≠ u₀ ∧ u ≠ u₁ ∧ u ≠ u₂) → u ∉ Set.range fU := by
    intro u ⟨h0, h1, h2⟩ ⟨a, ha⟩
    fin_cases a <;> simp [fU] at ha
    · exact h0 ha.symm
    · exact h1 ha.symm
    · exact h2 ha.symm
  exact not_pfaffian_of_k33_bisubdivision 0
    hpf pmG hfpm_adj fU fW hfU_inj hfW_inj M_int
    (fun i ↦ by
      fin_cases i
      · change MatchedChain G pmG u₀ w₀ []
        exact ⟨List.nodup_nil, fun _ ↦ hfpm_0, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · change MatchedChain G pmG u₁ (wC ⟨0, by omega⟩) []
        exact ⟨List.nodup_nil, fun _ ↦ hfpm_1, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · change MatchedChain G pmG u₂ (wC ⟨1, by omega⟩) []
        exact ⟨List.nodup_nil, fun _ ↦ hfpm_2, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩)
    Ls
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
      · exact hL01
      · exact hL02
      · change AltChain G pmG u₁ w₀ []
        exact ⟨List.nodup_nil, fun _ ↦ hadj10, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · change AltChain G pmG u₁ (wC ⟨1, by omega⟩) []
        exact ⟨List.nodup_nil, fun _ ↦ hx_w1_1, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · change AltChain G pmG u₂ w₀ []
        exact ⟨List.nodup_nil, fun _ ↦ hadj20, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · change AltChain G pmG u₂ (wC ⟨0, by omega⟩) []
        exact ⟨List.nodup_nil, fun _ ↦ hx_w0_2, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩)
    (fun i u hu ↦ by simp [M_int] at hu)
    (fun i j hij u hu ↦ by
      fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;> simp [Ls] at hu
      · rcases hL01_mem u hu with ⟨r, rfl, hr⟩; exact hnot_range_of_ne _ (huC_ne r (by omega))
      · rcases hL02_mem u hu with ⟨r, rfl, hr, _⟩; exact hnot_range_of_ne _ (huC_ne r hr))
    (fun i j _ u hu ↦ by simp [M_int] at hu)
    (fun i j k _ u hu ↦ by simp [M_int] at hu)
    (fun i j k l hij hkl hne u hu1 hu2 ↦ by
      fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;> simp [Ls] at hu1
      · fin_cases k <;> fin_cases l <;> simp only [ne_eq, not_true_eq_false] at hkl <;> simp [Ls] at hu2
        · exact hne rfl
        · rcases hL01_mem u hu1 with ⟨r1, rfl, hr1⟩
          rcases hL02_mem _ hu2 with ⟨r2, hEq, _, hr2⟩
          have := congrArg Fin.val (huC_inj hEq); omega
      · fin_cases k <;> fin_cases l <;> simp only [ne_eq, not_true_eq_false] at hkl <;> simp [Ls] at hu2
        · rcases hL02_mem u hu1 with ⟨r1, rfl, _, hr1⟩
          rcases hL01_mem _ hu2 with ⟨r2, hEq, hr2⟩
          have := congrArg Fin.val (huC_inj hEq); omega
        · exact hne rfl) rfl

end Case6Close

end MathLean.Erdos151.D5.BicBoth

-- === Merged from hbicBoth_caseB_case6_part2.lean ===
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

set_option maxHeartbeats 800000

open Classical

section Case6Part2

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- Deleting a shared edge (u_s, w₁) at y (where G.adj u_s w₂, and w₁ has at least two other
neighbors u_a ≠ u_b in U  {u₀, u₁, u₂, u_s}) preserves G.IsBrace! -/
lemma isBrace_deleteEdge_sharedW_bicBoth
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (hGbr : G.IsBrace)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (u_s u_a u_b : U)
    (hus_ne : u_s ≠ u₀ ∧ u_s ≠ u₁ ∧ u_s ≠ u₂)
    (hua_ne : u_a ≠ u₀ ∧ u_a ≠ u₁ ∧ u_a ≠ u₂)
    (hub_ne : u_b ≠ u₀ ∧ u_b ≠ u₁ ∧ u_b ≠ u₂)
    (hab : u_a ≠ u_b) (has : u_a ≠ u_s) (hbs : u_b ≠ u_s)
    (hs1 : G.adj u_s w₁.1) (hs2 : G.adj u_s w₂.1)
    (ha1 : G.adj u_a w₁.1) (hb1 : G.adj u_b w₁.1) :
    (deleteEdge G u_s w₁.1).IsBrace := by
  classical
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  have hu01 : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
  have hu12 : u₁ ≠ u₂ := hdegW.1
  have hw01 : w₀ ≠ w₁.1 := w₁.2.symm
  have hw02 : w₀ ≠ w₂.1 := w₂.2.symm
  have hw12 : w₁.1 ≠ w₂.1 := fun h ↦ hdegU.1 (Subtype.ext h)
  have hadj01 : G.adj u₀ w₁.1 := by
    have h1 := (hdegU.2 w₁).mpr (Or.inl rfl)
    simp only [bicontractW, hu01, ↓reduceIte, deleteEdge] at h1; exact h1.1
  have hadj10 : G.adj u₁ w₀ := ((hdegW.2 u₁).mpr (Or.inl rfl)).1
  have hadj20 : G.adj u₂ w₀ := ((hdegW.2 u₂).mpr (Or.inr rfl)).1
  refine ⟨hGbr.1, fun S hSne hSle ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  change (nbrU (deleteEdge G u_s w₁.1) S).card < S.card + 2 at hlt
  have hG_S : S.card + 2 ≤ (nbrU G S).card := hGbr.2 S hSne hSle
  -- nbrU G S ⊆ insert w₁.1 (nbrU (deleteEdge G u_s w₁.1) S)
  have hsub : nbrU G S ⊆ insert w₁.1 (nbrU (deleteEdge G u_s w₁.1) S) := by
    intro w hw
    simp only [nbrU, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hw ⊢
    by_cases hw1 : w = w₁.1
    · exact Or.inl hw1
    · rcases hw with ⟨u, hu, hadju⟩
      exact Or.inr ⟨u, hu, hadju, fun he ↦ hw1 he.2⟩
  have hw1_not : w₁.1 ∉ nbrU (deleteEdge G u_s w₁.1) S := by
    intro hmem
    have hsub2 : nbrU G S ⊆ nbrU (deleteEdge G u_s w₁.1) S := by
      intro w hw; have := hsub hw; rcases Finset.mem_insert.mp this with rfl | h2; exact hmem; exact h2
    have := Finset.card_le_card hsub2; omega
  have hcard_eq : (nbrU G S).card = S.card + 2 := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hw1_not] at h1; omega
  have hus_mem : u_s ∈ S := by
    by_contra hnot
    have hsub2 : nbrU G S ⊆ nbrU (deleteEdge G u_s w₁.1) S := by
      intro w hw; simp only [nbrU, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rcases hw with ⟨u, hu, hadju⟩
      exact ⟨u, hu, hadju, fun he ↦ hnot (he.1 ▸ hu)⟩
    have := Finset.card_le_card hsub2; omega
  -- No other neighbor of w₁.1 is in S:
  have hno_other_w1 : ∀ u ∈ S, G.adj u w₁.1 → u = u_s := by
    intro u hu hadju
    by_contra hne
    exact hw1_not (by simp only [nbrU, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨u, hu, hadju, fun he ↦ hne he.1⟩)
  have hu0_not : u₀ ∉ S := fun h ↦ hus_ne.1 (hno_other_w1 u₀ h hadj01).symm
  have hua_not : u_a ∉ S := fun h ↦ has (hno_other_w1 u_a h ha1)
  have hub_not : u_b ∉ S := fun h ↦ hbs (hno_other_w1 u_b h hb1)
  have hw1_mem : w₁.1 ∈ nbrU G S := by simp only [nbrU, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨u_s, hus_mem, hs1⟩
  have hw2_mem : w₂.1 ∈ nbrU G S := by simp only [nbrU, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨u_s, hus_mem, hs2⟩
  -- Helper: inject W_H into W (w ↦ w.1.1), and bound |nbrU H T| via |nbrU G S|
  let uaH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u_a, hua_ne.2.2⟩, fun h ↦ hua_ne.1 (congrArg Subtype.val h)⟩
  let ubH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u_b, hub_ne.2.2⟩, fun h ↦ hub_ne.1 (congrArg Subtype.val h)⟩
  let usH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u_s, hus_ne.2.2⟩, fun h ↦ hus_ne.1 (congrArg Subtype.val h)⟩
  have huabH : uaH ≠ ubH := fun h ↦ hab (congrArg (fun z ↦ z.1.1) h)
  -- Helper: if T ⊆ U_H has uaH ∉ T, ubH ∉ T, T.Nonempty, and |nbrU H T| ≤ T.card + 1, contradiction!
  have hcontra_H : ∀ (T : Finset {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}),
      T.Nonempty → uaH ∉ T → ubH ∉ T → (nbrU H T).card ≤ T.card + 1 → False := by
    intro T hTne hna hnb hle
    have hTle : T.card + 2 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := by
      have hdisj : Disjoint T ({uaH, ubH} : Finset _) := by
        rw [Finset.disjoint_left]; intro z hz h2
        rcases Finset.mem_insert.mp h2 with rfl | h3
        · exact hna hz
        · exact hnb (Finset.mem_singleton.mp h3 ▸ hz)
      have h1 : (T ∪ {uaH, ubH}).card ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := Finset.card_le_univ _
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair huabH] at h1; exact h1
    have hH2 : T.card + 2 ≤ (nbrU H T).card := hHbr.2 T hTne hTle; omega
  -- Helper to bound |nbrU H T| when every w ∈ nbrU H T maps to w.1.1 ∈ nbrU G S  {w₂.1} (or w = y maps to w₁.1)
  have hmap_W_le : ∀ (T : Finset {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) (K : Finset W),
      (∀ w ∈ nbrU H T, w.1.1 ∈ K) → (nbrU H T).card ≤ K.card := by
    intro T K hK
    have hinj : Function.Injective (fun w : {w : {w : W // w ≠ w₀} // w ≠ w₂} ↦ w.1.1) :=
      fun a b h ↦ Subtype.ext (Subtype.ext h)
    calc (nbrU H T).card = ((nbrU H T).image (fun w ↦ w.1.1)).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ K.card := Finset.card_le_card (fun w hw ↦ by rcases Finset.mem_image.mp hw with ⟨wH, hwH, rfl⟩; exact hK wH hwH)
  by_cases h12 : u₁ ∈ S ∧ u₂ ∈ S
  · -- Case 2: both u₁, u₂ ∈ S. Let T = (S  {u₁, u₂}) ∪ {x} in U_H.
    have hw0_mem : w₀ ∈ nbrU G S := by simp only [nbrU, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨u₁, h12.1, hadj10⟩
    let T : Finset {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
      Finset.univ.filter (fun u ↦ u = x ∨ u.1.1 ∈ S)
    have hTne : T.Nonempty := ⟨x, by simp [T]⟩
    have hna : uaH ∉ T := by simp [T, uaH, x, hua_ne.2.1, hua_not, Subtype.ext_iff]
    have hnb : ubH ∉ T := by simp [T, ubH, x, hub_ne.2.1, hub_not, Subtype.ext_iff]
    have hTcard : T.card = S.card - 1 := by
      -- Map T → S  {u₂} via u ↦ u.1.1
      have hinj : Function.Injective (fun u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ u.1.1) :=
        fun a b h ↦ Subtype.ext (Subtype.ext h)
      have himg : T.image (fun u ↦ u.1.1) = S.erase u₂ := by
        ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, T, Finset.mem_erase]
        constructor
        · rintro ⟨uH, rfl | huS, rfl⟩
          · exact ⟨hu12, h12.1⟩
          · exact ⟨uH.1.2, huS⟩
        · rintro ⟨hu2, huS⟩
          have hu0' : u ≠ u₀ := fun h ↦ hu0_not (h ▸ huS)
          exact ⟨⟨⟨u, hu2⟩, fun h ↦ hu0' (congrArg Subtype.val h)⟩, Or.inr huS, rfl⟩
      rw [← Finset.card_image_of_injective T hinj, himg, Finset.card_erase_of_mem h12.2]
    have hN_le : (nbrU H T).card ≤ (((nbrU G S).erase w₀).erase w₂.1).card := by
      apply hmap_W_le T (((nbrU G S).erase w₀).erase w₂.1)
      intro w hw
      simp only [nbrU, Finset.mem_filter, Finset.mem_univ, true_and, T, Finset.mem_erase] at hw ⊢
      refine ⟨fun h ↦ w.2 (Subtype.ext h), w.1.2, ?_⟩
      rcases hw with ⟨u, hu, hadjH⟩
      have hiff := (bicBoth_adj_iff hdegW u w).mp hadjH
      by_cases hux : u.1.1 = u₁
      · simp only [hux, ↓reduceIte] at hiff
        by_cases hwy : w.1 = w₁
        · rw [hwy]; exact ⟨u_s, hus_mem, hs1⟩
        · simp only [hwy, ↓reduceIte] at hiff
          rcases hiff with h1 | h2
          · exact ⟨u₁, h12.1, h1⟩
          · exact ⟨u₂, h12.2, h2⟩
      · have huS : u.1.1 ∈ S := hu.elim (fun hx ↦ absurd (congrArg (fun z ↦ z.1.1) hx) hux) id
        simp only [hux, ↓reduceIte] at hiff
        by_cases hwy : w.1 = w₁
        · rw [hwy]; exact ⟨u_s, hus_mem, hs1⟩
        · simp only [hwy, ↓reduceIte] at hiff
          exact ⟨u.1.1, huS, hiff⟩
    have hcard_er : (((nbrU G S).erase w₀).erase w₂.1).card = S.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw02.symm, hw2_mem⟩),
          Finset.card_erase_of_mem hw0_mem, hcard_eq]; omega
    exact hcontra_H T hTne hna hnb (by omega)
  · by_cases h1or2 : u₁ ∈ S ∨ u₂ ∈ S
    · -- Case 3: exactly one of u₁, u₂ is in S. Let T = S  {u₁, u₂} in U_H.
      have hw0_mem : w₀ ∈ nbrU G S := by
        simp only [nbrU, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases h1or2 with h1 | h2
        · exact ⟨u₁, h1, hadj10⟩
        · exact ⟨u₂, h2, hadj20⟩
      let T : Finset {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
        Finset.univ.filter (fun u ↦ u.1.1 ∈ S ∧ u ≠ x)
      have hTne : T.Nonempty := ⟨usH, by simp [T, usH, x, hus_mem, hus_ne.2.1, Subtype.ext_iff]⟩
      have hna : uaH ∉ T := by simp [T, uaH, hua_not]
      have hnb : ubH ∉ T := by simp [T, ubH, hub_not]
      have hTcard : T.card = S.card - 1 := by
        have hinj : Function.Injective (fun u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ u.1.1) :=
          fun a b h ↦ Subtype.ext (Subtype.ext h)
        rcases h1or2 with h1 | h2
        · have h2n : u₂ ∉ S := fun h2 ↦ h12 ⟨h1, h2⟩
          have himg : T.image (fun u ↦ u.1.1) = S.erase u₁ := by
            ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, T, Finset.mem_erase]
            constructor
            · rintro ⟨uH, ⟨huS, hux⟩, rfl⟩
              exact ⟨fun h ↦ hux (Subtype.ext (Subtype.ext h)), huS⟩
            · rintro ⟨hu1, huS⟩
              have hu2' : u ≠ u₂ := fun h ↦ h2n (h ▸ huS)
              have hu0' : u ≠ u₀ := fun h ↦ hu0_not (h ▸ huS)
              exact ⟨⟨⟨u, hu2'⟩, fun h ↦ hu0' (congrArg Subtype.val h)⟩, ⟨huS, fun h ↦ hu1 (congrArg (fun z ↦ z.1.1) h)⟩, rfl⟩
          rw [← Finset.card_image_of_injective T hinj, himg, Finset.card_erase_of_mem h1]
        · have h1n : u₁ ∉ S := fun h1 ↦ h12 ⟨h1, h2⟩
          have himg : T.image (fun u ↦ u.1.1) = S.erase u₂ := by
            ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, T, Finset.mem_erase]
            constructor
            · rintro ⟨uH, ⟨huS, _⟩, rfl⟩; exact ⟨uH.1.2, huS⟩
            · rintro ⟨hu2, huS⟩
              have hu1' : u ≠ u₁ := fun h ↦ h1n (h ▸ huS)
              have hu0' : u ≠ u₀ := fun h ↦ hu0_not (h ▸ huS)
              exact ⟨⟨⟨u, hu2⟩, fun h ↦ hu0' (congrArg Subtype.val h)⟩, ⟨huS, fun h ↦ hu1' (congrArg (fun z ↦ z.1.1) h)⟩, rfl⟩
          rw [← Finset.card_image_of_injective T hinj, himg, Finset.card_erase_of_mem h2]
      have hN_le : (nbrU H T).card ≤ (((nbrU G S).erase w₀).erase w₂.1).card := by
        apply hmap_W_le T (((nbrU G S).erase w₀).erase w₂.1)
        intro w hw
        simp only [nbrU, Finset.mem_filter, Finset.mem_univ, true_and, T, Finset.mem_erase] at hw ⊢
        refine ⟨fun h ↦ w.2 (Subtype.ext h), w.1.2, ?_⟩
        rcases hw with ⟨u, ⟨huS, hux⟩, hadjH⟩
        have hux' : u.1.1 ≠ u₁ := fun h ↦ hux (Subtype.ext (Subtype.ext h))
        have hiff := (bicBoth_adj_iff hdegW u w).mp hadjH
        simp only [hux', ↓reduceIte] at hiff
        by_cases hwy : w.1 = w₁
        · rw [hwy]; exact ⟨u_s, hus_mem, hs1⟩
        · simp only [hwy, ↓reduceIte] at hiff
          exact ⟨u.1.1, huS, hiff⟩
      have hcard_er : (((nbrU G S).erase w₀).erase w₂.1).card = S.card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw02.symm, hw2_mem⟩),
            Finset.card_erase_of_mem hw0_mem, hcard_eq]; omega
      exact hcontra_H T hTne hna hnb (by omega)
    · -- Case 1: neither u₁ nor u₂ is in S. Let T = S in U_H.
      push Not at h1or2
      let T : Finset {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
        Finset.univ.filter (fun u ↦ u.1.1 ∈ S)
      have hTne : T.Nonempty := ⟨usH, by simp [T, usH, hus_mem]⟩
      have hna : uaH ∉ T := by simp [T, uaH, hua_not]
      have hnb : ubH ∉ T := by simp [T, ubH, hub_not]
      have hTcard : T.card = S.card := by
        have hinj : Function.Injective (fun u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ u.1.1) :=
          fun a b h ↦ Subtype.ext (Subtype.ext h)
        have himg : T.image (fun u ↦ u.1.1) = S := by
          ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, T]
          constructor
          · rintro ⟨uH, huS, rfl⟩; exact huS
          · intro huS
            have hu2' : u ≠ u₂ := fun h ↦ h1or2.2 (h ▸ huS)
            have hu0' : u ≠ u₀ := fun h ↦ hu0_not (h ▸ huS)
            exact ⟨⟨⟨u, hu2'⟩, fun h ↦ hu0' (congrArg Subtype.val h)⟩, huS, rfl⟩
        rw [← Finset.card_image_of_injective T hinj, himg]
      have hN_le : (nbrU H T).card ≤ ((nbrU G S).erase w₂.1).card := by
        apply hmap_W_le T ((nbrU G S).erase w₂.1)
        intro w hw
        simp only [nbrU, Finset.mem_filter, Finset.mem_univ, true_and, T, Finset.mem_erase] at hw ⊢
        refine ⟨fun h ↦ w.2 (Subtype.ext h), ?_⟩
        rcases hw with ⟨u, huS, hadjH⟩
        have hux' : u.1.1 ≠ u₁ := fun h ↦ h1or2.1 (h ▸ huS)
        have hiff := (bicBoth_adj_iff hdegW u w).mp hadjH
        simp only [hux', ↓reduceIte] at hiff
        by_cases hwy : w.1 = w₁
        · rw [hwy]; exact ⟨u_s, hus_mem, hs1⟩
        · simp only [hwy, ↓reduceIte] at hiff
          exact ⟨u.1.1, huS, hiff⟩
      have hcard_er : ((nbrU G S).erase w₂.1).card = S.card + 1 := by
        rw [Finset.card_erase_of_mem hw2_mem, hcard_eq]; omega
      exact hcontra_H T hTne hna hnb (by omega)

/-- Dual: Deleting a shared edge (u₁, w_s) at x (where G.adj u₂ w_s, and u₁ has at least two other
neighbors w_a ≠ w_b in W \ {w₀, w₁, w₂, w_s}) preserves G.IsBrace! -/
lemma isBrace_deleteEdge_sharedU_bicBoth
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (hGbr : G.IsBrace)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (w_s w_a w_b : W)
    (hws_ne : w_s ≠ w₀ ∧ w_s ≠ w₁.1 ∧ w_s ≠ w₂.1)
    (hwa_ne : w_a ≠ w₀ ∧ w_a ≠ w₁.1 ∧ w_a ≠ w₂.1)
    (hwb_ne : w_b ≠ w₀ ∧ w_b ≠ w₁.1 ∧ w_b ≠ w₂.1)
    (hab : w_a ≠ w_b) (has : w_a ≠ w_s) (hbs : w_b ≠ w_s)
    (hs1 : G.adj u₁ w_s) (hs2 : G.adj u₂ w_s)
    (ha1 : G.adj u₁ w_a) (hb1 : G.adj u₁ w_b) :
    (deleteEdge G u₁ w_s).IsBrace := by
  have hGbr_d : G.dual.IsBrace := isBrace_dual hGbr
  have hdegW_d := hasDegTwoW_dual hadj hdegW hdegU
  have hdegU_d := hasDegTwoU_dual (hu₀ := hu₀) (w₁ := w₁) (w₂ := w₂) hadj hdegW
  have hHbr_d : (bicBothGraph G.dual w₀ w₁.1 w₂.1 u₀ w₂.2.symm ⟨u₁, u0_ne_u1_of_degW hdegW |>.symm⟩ ⟨u₂, hu₀.symm⟩).IsBrace :=
    isBrace_of_iso (bicBoth_dual_iso hadj hdegW hdegU) (isBrace_dual hHbr)
  have hdel_d : (deleteEdge G.dual w_s u₁).IsBrace :=
    isBrace_deleteEdge_sharedW_bicBoth (G := G.dual) (u₀ := w₀) (u₁ := w₁.1) (u₂ := w₂.1) (w₀ := u₀)
      (hu₀ := w₂.2.symm) (w₁ := ⟨u₁, (u0_ne_u1_of_degW hdegW).symm⟩) (w₂ := ⟨u₂, hu₀.symm⟩)
      hGbr_d hadj hdegW_d hdegU_d hHbr_d w_s w_a w_b hws_ne hwa_ne hwb_ne hab has hbs hs1 hs2 ha1 hb1
  have hbr' : (deleteEdge G.dual w_s u₁).dual.IsBrace := isBrace_dual hdel_d
  exact isBrace_of_iso ⟨Equiv.refl _, Equiv.refl _, fun u w ↦ by simp [BipGraph.dual, deleteEdge, and_comm]⟩ hbr'

/-- **Planar no-crossing lemma outside a facial cycle F:**
Given a cycle xC ∈ CycleSpace H supported on the face arc F[a₁..a₂) (0 ≤ a₁ < a₂ < 2 * n)
plus edges whose endpoints lie in A ∪ {v(a₁), v(a₂)} (with A disjoint from F),
no path outside A ∪ F[a₁..a₂] can connect v(b₁) (a₁ < b₁ < a₂) to v(b₂) (b₂ < a₁ ∨ a₂ < b₂ < 2 * n). -/
lemma no_cross_outside_face {H : BipGraph U W} (M : SphereBipMap H)
    (h2H : IsBip2Connected H) [Nonempty (U ⊕ W)] [Nonempty M.F]
    (F : M.F) (n : ℕ) (hn : 3 ≤ n) (d₀ : Dart H)
    (hd₀_face : M.faceOf d₀ = F)
    (hper : (M.φ^[2 * n]) d₀ = d₀)
    (hmin : ∀ r, 0 < r → r < 2 * n → (M.φ^[r]) d₀ ≠ d₀)
    (a₁ a₂ : ℕ) (ha12 : a₁ < a₂) (ha2 : a₂ < 2 * n)
    (xC : SphereMap.Edge H → ZMod 2) (hxC : xC ∈ CycleSpace H)
    (A : Set (U ⊕ W))
    (hA_disj : ∀ k < 2 * n, ((M.φ^[k]) d₀).tail ∉ A)
    (hxC_face : ∀ k < 2 * n, xC ((M.φ^[k]) d₀).edge = if a₁ ≤ k ∧ k < a₂ then 1 else 0)
    (hxC_supp : ∀ d : Dart H, xC d.edge ≠ 0 →
      (∃ k < 2 * n, d.edge = ((M.φ^[k]) d₀).edge) ∨
      (d.tail ∈ A ∪ {((M.φ^[a₁]) d₀).tail, ((M.φ^[a₂]) d₀).tail} ∧
       d.head ∈ A ∪ {((M.φ^[a₁]) d₀).tail, ((M.φ^[a₂]) d₀).tail}))
    (b₁ b₂ : ℕ) (hb1_lo : a₁ < b₁) (hb1_hi : b₁ < a₂)
    (hb2 : b₂ < a₁ ∨ (a₂ < b₂ ∧ b₂ < 2 * n))
    (d_start : Dart H)
    (hd_tail : d_start.tail = ((M.φ^[b₁]) d₀).tail)
    (hd_head_notA : d_start.head ∉ A)
    (hd_head_notF : ∀ k < 2 * n, d_start.head ≠ ((M.φ^[k]) d₀).tail)
    (hreach_path : BipReachAvoiding H
      (A ∪ {v | ∃ k, a₁ ≤ k ∧ k ≤ a₂ ∧ v = ((M.φ^[k]) d₀).tail})
      d_start.head ((M.φ^[b₂]) d₀).tail) :
    False := by
  classical
  have hconn : IsBipConnected H := h2H.1
  obtain ⟨S, hS, hrev, hreach⟩ := sphereBipMap_cycle_separates M hconn xC hxC
  have hface_iter : ∀ s, M.faceOf ((M.φ^[s]) d₀) = F := fun s ↦ by
    induction s with | zero => exact hd₀_face | succ s ih => rw [Function.iterate_succ_apply', M.faceOf_φ, ih]
  have hface_inj : ∀ a b, a < 2 * n → b < 2 * n → ((M.φ^[a]) d₀).tail = ((M.φ^[b]) d₀).tail → a = b := by
    intro a b ha hb ht
    have hdeq : (M.φ^[a]) d₀ = (M.φ^[b]) d₀ :=
      CaseB2.SphereBipMap.face_simple_tail M h2H _ _ ((hface_iter a).trans (hface_iter b).symm) ht
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (M.φ^[b - a]) d₀ = d₀ := by
        have h2 : (M.φ^[a]) ((M.φ^[b - a]) d₀) = (M.φ^[a]) d₀ := by
          rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]; exact hdeq.symm
        exact (Equiv.Perm.iterate_eq_pow _ _ ▸ (M.φ ^ a).injective) h2
      exact hmin (b - a) (by omega) (by omega) h1
    · have h1 : (M.φ^[a - b]) d₀ = d₀ := by
        have h2 : (M.φ^[b]) ((M.φ^[a - b]) d₀) = (M.φ^[b]) d₀ := by
          rw [← Function.iterate_add_apply, show b + (a - b) = a by omega]; exact hdeq
        exact (Equiv.Perm.iterate_eq_pow _ _ ▸ (M.φ ^ b).injective) h2
      exact hmin (a - b) (by omega) (by omega) h1
  have hS_flip : ∀ d : Dart H, xC d.edge = 1 → S (M.faceOf d.rev) = S (M.faceOf d) + 1 := by
    intro d hd
    have he := congrFun hS d.edge
    rw [hd] at he
    change S (M.faceOf ⟨(d.1.1, false), d.2⟩) + S (M.faceOf ⟨(d.1.1, true), d.2⟩) = 1 at he
    have h2 : ∀ x y : ZMod 2, x + y = 1 → y = x + 1 := by decide
    have h2' : ∀ x y : ZMod 2, x + y = 1 → x = y + 1 := by decide
    cases hb : d.1.2 with
    | false =>
      have h1 : (⟨(d.1.1, false), d.2⟩ : Dart H) = d := by ext <;> simp [hb]
      have h1r : (⟨(d.1.1, true), d.2⟩ : Dart H) = d.rev := by ext <;> simp [Dart.rev, hb]
      rw [h1, h1r] at he; exact h2 _ _ he
    | true =>
      have h1 : (⟨(d.1.1, true), d.2⟩ : Dart H) = d := by ext <;> simp [hb]
      have h1r : (⟨(d.1.1, false), d.2⟩ : Dart H) = d.rev := by ext <;> simp [Dart.rev, hb]
      rw [h1, h1r] at he; exact h2' _ _ he
  have hface_σ : ∀ d : Dart H, M.faceOf (M.σ d) = M.faceOf d.rev := fun d ↦ by
    have h1 : M.φ d.rev = M.σ d := by simp [SphereBipMap.φ, Dart.rev_rev]
    rw [← h1, M.faceOf_φ]
  -- At v(b₁): d_in = (M.φ^[b₁]) d₀ has xC = 1, d_prev = ((M.φ^[b₁ - 1]) d₀).rev has M.σ d_prev = d_in.
  let d_in : Dart H := (M.φ^[b₁]) d₀
  let d_prev : Dart H := ((M.φ^[b₁ - 1]) d₀).rev
  have hd_in_tail : d_in.tail = ((M.φ^[b₁]) d₀).tail := rfl
  have hd_prev_σ : M.σ d_prev = d_in := by
    change M.φ ((M.φ^[b₁ - 1]) d₀) = (M.φ^[b₁]) d₀
    rw [← Function.iterate_succ_apply' M.φ, show (b₁ - 1).succ = b₁ by omega]
  have hd_prev_tail : d_prev.tail = d_in.tail := by rw [← hd_prev_σ, M.tail_σ]
  -- Every dart e with e.tail = d_in.tail and e ≠ d_in and e ≠ d_prev has xC e.edge = 0!
  have hxC_other_b1 : ∀ e : Dart H, e.tail = d_in.tail → e ≠ d_in → e ≠ d_prev → xC e.edge = 0 := by
    intro e het he1 he2
    by_contra hne
    rcases hxC_supp e hne with ⟨k, hk, hke⟩ | ⟨htA, _⟩
    · -- e.edge = ((M.φ^[k]) d₀).edge, so e = (M.φ^[k]) d₀ or e = ((M.φ^[k]) d₀).rev
      have hed : e = (M.φ^[k]) d₀ ∨ e = ((M.φ^[k]) d₀).rev := by
        rcases e with ⟨⟨⟨u, w⟩, b⟩, _⟩
        rcases hfk : (M.φ^[k]) d₀ with ⟨⟨⟨u', w'⟩, b'⟩, _⟩
        rw [hfk] at hke
        have huv : (u, w) = (u', w') := by simpa [Dart.edge] using hke
        rcases Prod.mk.inj huv with ⟨rfl, rfl⟩
        cases b <;> cases b'
        · exact Or.inl rfl
        · exact Or.inr (by simp [Dart.rev])
        · exact Or.inr (by simp [Dart.rev])
        · exact Or.inl rfl
      rcases hed with rfl | rfl
      · have hkb : k = b₁ := hface_inj k b₁ hk (by omega) het
        exact he1 (by rw [hkb])
      · have htail_r : ((M.φ^[k]) d₀).rev.tail = ((M.φ^[(k + 1) % (2 * n)]) d₀).tail := by
          rw [Dart.tail_rev, ← M.tail_φ, ← Function.iterate_succ_apply' M.φ]
          by_cases hlast : k + 1 = 2 * n
          · rw [show k.succ = 2 * n by omega, hlast, Nat.mod_self, hper]; rfl
          · rw [Nat.mod_eq_of_lt (by omega)]
        rw [htail_r] at het
        have hkb : (k + 1) % (2 * n) = b₁ := hface_inj _ b₁ (Nat.mod_lt _ (by omega)) (by omega) het
        have hk_eq : k = b₁ - 1 := by
          by_cases hlast : k + 1 = 2 * n
          · rw [hlast, Nat.mod_self] at hkb; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hkb; omega
        exact he2 (by rw [hk_eq])
    · rw [het] at htA
      rcases htA with hA | h1 | h2
      · exact hA_disj b₁ (by omega) hA
      · have := hface_inj b₁ a₁ (by omega) (by omega) h1; omega
      · have := hface_inj b₁ a₂ (by omega) (by omega) h2; omega
  -- S (M.faceOf (M.σ d_in)) = S F + 1
  have hS_σ_in : S (M.faceOf (M.σ d_in)) = S F + 1 := by
    rw [hface_σ, hS_flip d_in (by rw [hxC_face b₁ (by omega)]; simp [show a₁ ≤ b₁ ∧ b₁ < a₂ by omega]), hface_iter]
  -- Walk forward by M.σ from M.σ d_in to d_start!
  have hd_start_ne_in : d_start ≠ d_in := by
    intro heq
    have hh : d_start.head = ((M.φ^[(b₁ + 1) % (2 * n)]) d₀).tail := by
      rw [heq, ← M.tail_φ, ← Function.iterate_succ_apply' M.φ, Nat.mod_eq_of_lt (by omega)]
    exact hd_head_notF ((b₁ + 1) % (2 * n)) (Nat.mod_lt _ (by omega)) hh
  have hS_start : S (M.faceOf d_start) = S F + 1 := by
    have htail_σin : (M.σ d_in).tail = d_start.tail := by rw [M.tail_σ, hd_tail]
    obtain ⟨k, hk⟩ := M.σ_trans (M.σ d_in) d_start htail_σin
    -- Choose minimal k with (M.σ^[k]) (M.σ d_in) = d_start
    let P : ℕ → Prop := fun j ↦ (M.σ^[j]) (M.σ d_in) = d_start
    let k0 := Nat.find (⟨k, hk⟩ : ∃ j, P j)
    have hk0 : (M.σ^[k0]) (M.σ d_in) = d_start := Nat.find_spec (⟨k, hk⟩ : ∃ j, P j)
    have hmin_k0 : ∀ j < k0, (M.σ^[j]) (M.σ d_in) ≠ d_start := fun j hj ↦ Nat.find_min _ hj
    -- Wait: along j = 0..k0-1, could we hit d_prev before d_start? If (M.σ^[j]) (M.σ d_in) = d_prev, then (M.σ^[j+1]) (M.σ d_in) = d_in,
    -- which means we already visited EVERY dart at v(b₁) before j+1 (so d_start was visited at some j' ≤ j)!
    have hno_prev : ∀ j < k0, (M.σ^[j]) (M.σ d_in) ≠ d_prev ∧ (M.σ^[j]) (M.σ d_in) ≠ d_in := by
      intro j hj
      constructor
      · intro hprev
        -- Then (M.σ^[j + 1]) (M.σ d_in) = M.σ d_prev = d_in, so M.σ^[j + 2] d_in = d_in!
        -- Thus the σ-orbit of M.σ d_in has period j + 2, so d_start = (M.σ^[k0 % (j + 2)]) (M.σ d_in) with k0 % (j + 2) < j + 2!
        have hper_in : (M.σ^[j + 2]) (M.σ d_in) = M.σ d_in := by
          rw [show j + 2 = (j + 1) + 1 by omega, Function.iterate_succ_apply',
              Function.iterate_succ_apply', hprev, hd_prev_σ]
        have hmod : ∀ q, (M.σ^[q]) (M.σ d_in) = (M.σ^[q % (j + 2)]) (M.σ d_in) := by
          intro q
          have hdiv : q = (j + 2) * (q / (j + 2)) + q % (j + 2) := (Nat.div_add_mod q (j + 2)).symm
          conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply]
          have hmul : ∀ c, (M.σ^[(j + 2) * c]) (M.σ d_in) = M.σ d_in := fun c ↦ by
            induction c with
            | zero => rfl
            | succ c ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hper_in]
          rw [hmul]
        have hrem_lt : k0 % (j + 2) < j + 2 := Nat.mod_lt k0 (by omega)
        have hrem_eq : (M.σ^[k0 % (j + 2)]) (M.σ d_in) = d_start := (hmod k0).symm.trans hk0
        by_cases hlt : k0 % (j + 2) < k0
        · exact hmin_k0 _ hlt hrem_eq
        · -- Then k0 ≤ k0 % (j + 2) < j + 2, and j < k0, so k0 = j + 1!
          have hk0_eq : k0 = j + 1 := by omega
          rw [hk0_eq, Function.iterate_succ_apply', hprev, hd_prev_σ] at hk0
          exact hd_start_ne_in hk0.symm
      · intro hin
        -- Same: (M.σ^[j + 1]) (M.σ d_in) = M.σ d_in, period j + 1 ≤ j + 1 ≤ k0!
        have hper_in : (M.σ^[j + 1]) (M.σ d_in) = M.σ d_in := by
          rw [Function.iterate_succ_apply', hin]
        have hmod : ∀ q, (M.σ^[q]) (M.σ d_in) = (M.σ^[q % (j + 1)]) (M.σ d_in) := by
          intro q
          have hdiv : q = (j + 1) * (q / (j + 1)) + q % (j + 1) := (Nat.div_add_mod q (j + 1)).symm
          conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply]
          have hmul : ∀ c, (M.σ^[(j + 1) * c]) (M.σ d_in) = M.σ d_in := fun c ↦ by
            induction c with
            | zero => rfl
            | succ c ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hper_in]
          rw [hmul]
        have hrem_lt : k0 % (j + 1) < k0 := lt_of_lt_of_le (Nat.mod_lt k0 (by omega)) (by omega)
        exact hmin_k0 _ hrem_lt ((hmod k0).symm.trans hk0)
    have hind : ∀ j ≤ k0, S (M.faceOf ((M.σ^[j]) (M.σ d_in))) = S F + 1 := by
      intro j; induction j with
      | zero => intro _; exact hS_σ_in
      | succ j ih =>
        intro hj
        rw [Function.iterate_succ_apply', hface_σ]
        have htail_j : ((M.σ^[j]) (M.σ d_in)).tail = d_in.tail := by
          have hiter : ∀ r, ((M.σ^[r]) (M.σ d_in)).tail = (M.σ d_in).tail := fun r ↦ by
            induction r with | zero => rfl | succ r ihr => rw [Function.iterate_succ_apply', M.tail_σ, ihr]
          rw [hiter, M.tail_σ]
        have hnp := hno_prev j (by omega)
        rw [← hrev _ (hxC_other_b1 _ htail_j hnp.2 hnp.1)]
        exact ih (by omega)
    rw [← hk0]; exact hind k0 le_rfl
  -- xC d_start.edge = 0
  have hxC_start : xC d_start.edge = 0 := by
    by_contra hne
    rcases hxC_supp d_start hne with ⟨k, hk, hke⟩ | ⟨_, hhA⟩
    · have hed : d_start = (M.φ^[k]) d₀ ∨ d_start = ((M.φ^[k]) d₀).rev := by
        rcases d_start with ⟨⟨⟨u, w⟩, b⟩, _⟩
        rcases hfk : (M.φ^[k]) d₀ with ⟨⟨⟨u', w'⟩, b'⟩, _⟩
        rw [hfk] at hke
        have huv : (u, w) = (u', w') := by simpa [Dart.edge] using hke
        rcases Prod.mk.inj huv with ⟨rfl, rfl⟩
        cases b <;> cases b'
        · exact Or.inl rfl
        · exact Or.inr (by simp [Dart.rev])
        · exact Or.inr (by simp [Dart.rev])
        · exact Or.inl rfl
      rcases hed with h1 | h1
      · have hh : d_start.head = ((M.φ^[(k + 1) % (2 * n)]) d₀).tail := by
          rw [h1, ← M.tail_φ, ← Function.iterate_succ_apply' M.φ]
          by_cases hlast : k + 1 = 2 * n
          · rw [show k.succ = 2 * n by omega, hlast, Nat.mod_self, hper]; rfl
          · rw [Nat.mod_eq_of_lt (by omega)]
        exact hd_head_notF ((k + 1) % (2 * n)) (Nat.mod_lt _ (by omega)) hh
      · have hh : d_start.head = ((M.φ^[k]) d₀).tail := by rw [h1, Dart.head_rev]
        exact hd_head_notF k hk hh
    · rcases hhA with hA | h1 | h2
      · exact hd_head_notA hA
      · exact hd_head_notF a₁ (by omega) h1
      · exact hd_head_notF a₂ (by omega) h2
  have hS_start_rev : S (M.faceOf d_start.rev) = S F + 1 := by
    rw [← hrev d_start hxC_start]; exact hS_start
  -- Apply hreach with B = A ∪ {v | ∃ k, a₁ ≤ k ∧ k ≤ a₂ ∧ v = ((M.φ^[k]) d₀).tail}!
  let B : Set (U ⊕ W) := A ∪ {v | ∃ k, a₁ ≤ k ∧ k ≤ a₂ ∧ v = ((M.φ^[k]) d₀).tail}
  have hB_supp : ∀ d : Dart H, xC d.edge ≠ 0 → d.tail ∈ B := by
    intro d hne
    rcases hxC_supp d hne with ⟨k, hk, hke⟩ | ⟨htA, _⟩
    · have hka : a₁ ≤ k ∧ k < a₂ := by
        by_contra hnot
        have h0 := hxC_face k hk
        simp only [hnot, ↓reduceIte] at h0
        exact hne (hke ▸ h0)
      have hed : d = (M.φ^[k]) d₀ ∨ d = ((M.φ^[k]) d₀).rev := by
        rcases d with ⟨⟨⟨u, w⟩, b⟩, _⟩
        rcases hfk : (M.φ^[k]) d₀ with ⟨⟨⟨u', w'⟩, b'⟩, _⟩
        rw [hfk] at hke
        have huv : (u, w) = (u', w') := by simpa [Dart.edge] using hke
        rcases Prod.mk.inj huv with ⟨rfl, rfl⟩
        cases b <;> cases b'
        · exact Or.inl rfl
        · exact Or.inr (by simp [Dart.rev])
        · exact Or.inr (by simp [Dart.rev])
        · exact Or.inl rfl
      rcases hed with rfl | rfl
      · exact Or.inr ⟨k, hka.1, by omega, rfl⟩
      · have ht : ((M.φ^[k]) d₀).rev.tail = ((M.φ^[k + 1]) d₀).tail := by
          rw [Dart.tail_rev, ← M.tail_φ, ← Function.iterate_succ_apply' M.φ]
        exact Or.inr ⟨k + 1, by omega, by omega, ht⟩
    · rcases htA with hA | h1 | h2
      · exact Or.inl hA
      · exact Or.inr ⟨a₁, le_rfl, by omega, h1⟩
      · exact Or.inr ⟨a₂, by omega, le_rfl, h2⟩
  have hEq := hreach B hB_supp hreach_path d_start.rev ((M.φ^[b₂]) d₀) (Dart.tail_rev d_start) rfl
  rw [hS_start_rev, hface_iter] at hEq
  have h10 : (1 : ZMod 2) = 0 := by
    have : S F + 1 = S F + 0 := by simpa using hEq
    exact add_left_cancel this
  exact absurd h10 (by decide)

end Case6Part2

end MathLean.Erdos151.D5.BicBoth

-- === Merged from hbicBoth_caseB_case6_part3.lean ===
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

set_option maxHeartbeats 1200000

open Classical

section Case6PureSameColor

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- K_{3,3} killer for H36f (McCuaig Case 6 pure same-color subcase):
Given F = (uC, wC) with u₁ adj to wC 0 and wC 1, w₁ adj to uC (t-1) and uC t,
R : MatchedChain-compatible DirPath from u₂ (via w_i) to u_k (adj w₂) split at index bIdx (w_b = pm b),
S : AltChain from u₂ to wC (p % n) (t < p ≤ n),
T : AltChain from uC q' (1 ≤ q' < t) to w_b,
all mutually disjoint and disjoint from F, then G is not Pfaffian! -/
theorem not_pfaffian_bicBoth_H36f {G : BipGraph U W}
    (hpf : HasBipartitePfaffianSigning G)
    (u₀ u₁ u₂ : U) (w₀ w₁ w₂ : W)
    (hu01 : u₀ ≠ u₁) (hu02 : u₀ ≠ u₂) (hu12 : u₁ ≠ u₂)
    (hadj10 : G.adj u₁ w₀) (hadj20 : G.adj u₂ w₀)
    (hadj01 : G.adj u₀ w₁) (hadj02 : G.adj u₀ w₂)
    (n : ℕ) (hn : 3 ≤ n) (t : ℕ) (ht2 : 2 ≤ t) (htn : t < n)
    (uC : Fin n → U) (wC : Fin n → W)
    (huC_inj : Function.Injective uC) (hwC_inj : Function.Injective wC)
    (huC_ne : ∀ r : Fin n, 1 ≤ r.val → uC r ≠ u₀ ∧ uC r ≠ u₁ ∧ uC r ≠ u₂)
    (hwC_ne : ∀ r : Fin n, r.val ≠ t → wC r ≠ w₀ ∧ wC r ≠ w₁ ∧ wC r ≠ w₂)
    (q' p : ℕ) (hq1 : 1 ≤ q') (hqt : q' < t) (htp : t < p) (hpn : p ≤ n)
    (w_b : W) (hwb_ne0 : w_b ≠ w₀) (hwb_ne1 : w_b ≠ w₁)
    (pmG : U ≃ W) (hpmG : ∀ u, G.adj u (pmG u))
    (hpm0 : pmG u₀ = w₀) (hpm1 : pmG u₁ = wC ⟨1, by omega⟩)
    (hpmQ : ∀ (r : Fin n) (_ : 1 ≤ r.val) (_ : r.val + 1 < t), pmG (uC r) = wC ⟨r.val + 1, by omega⟩)
    (hpmTm1 : pmG (uC ⟨t - 1, by omega⟩) = w₁)
    (hpmP : ∀ (r : Fin n) (_ : t ≤ r.val), pmG (uC r) = wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩)
    (hadjQ : ∀ (r : Fin n) (_ : 1 ≤ r.val) (_ : r.val < t), G.adj (uC r) (wC r))
    (hadjP : ∀ (r : Fin n) (_ : t < r.val), G.adj (uC r) (wC r))
    (hadjPt_w1 : G.adj (uC ⟨t, htn⟩) w₁)
    (R_lo R_hi S_L T_L : List U)
    (hR_lo : MatchedChain G pmG u₂ w_b R_lo)
    (hR_hi : AltChain G pmG u₀ w_b R_hi)
    (hS_L : AltChain G pmG u₂ (wC ⟨p % n, Nat.mod_lt _ (by omega)⟩) S_L)
    (hT_L : AltChain G pmG (uC ⟨q', by omega⟩) w_b T_L)
    (hRlo_ne : ∀ v ∈ R_lo, v ≠ u₀ ∧ v ≠ u₁ ∧ v ≠ u₂)
    (hRhi_ne : ∀ v ∈ R_hi, v ≠ u₀ ∧ v ≠ u₁ ∧ v ≠ u₂)
    (hS_ne : ∀ v ∈ S_L, v ≠ u₀ ∧ v ≠ u₁ ∧ v ≠ u₂)
    (hT_ne : ∀ v ∈ T_L, v ≠ u₀ ∧ v ≠ u₁ ∧ v ≠ u₂)
    (hRlo_notC : ∀ v ∈ R_lo, ∀ r : Fin n, 1 ≤ r.val → v ≠ uC r)
    (hRhi_notC : ∀ v ∈ R_hi, ∀ r : Fin n, 1 ≤ r.val → v ≠ uC r)
    (hS_notC : ∀ v ∈ S_L, ∀ r : Fin n, 1 ≤ r.val → v ≠ uC r)
    (hT_notC : ∀ v ∈ T_L, ∀ r : Fin n, 1 ≤ r.val → v ≠ uC r)
    (hRlo_Rhi : ∀ v ∈ R_lo, v ∉ R_hi)
    (hRlo_S : ∀ v ∈ R_lo, v ∉ S_L)
    (hRlo_T : ∀ v ∈ R_lo, v ∉ T_L)
    (hRhi_S : ∀ v ∈ R_hi, v ∉ S_L)
    (hRhi_T : ∀ v ∈ R_hi, v ∉ T_L)
    (hS_T : ∀ v ∈ S_L, v ∉ T_L) :
    False := by
  classical
  have hw01 : w₀ ≠ w₁ := fun h ↦ by
    have : u₀ = uC ⟨t - 1, by omega⟩ := pmG.injective (hpm0.trans (h.trans hpmTm1.symm))
    exact (huC_ne ⟨t - 1, by omega⟩ (by dsimp; omega)).1 this.symm
  let fU : Fin 3 → U := fun a ↦ if a = 0 then u₀ else if a = 1 then u₂ else uC ⟨q', by omega⟩
  let fW : Fin 3 → W := fun b ↦ if b = 0 then w₀ else if b = 1 then w_b else w₁
  have hfU_inj : Function.Injective fU := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [fU] at hab ⊢
    all_goals first
      | exact absurd hab hu02 | exact absurd hab.symm hu02
      | exact absurd hab.symm (huC_ne ⟨q', by omega⟩ (by dsimp; omega)).1
      | exact absurd hab (huC_ne ⟨q', by omega⟩ (by dsimp; omega)).1
      | exact absurd hab.symm (huC_ne ⟨q', by omega⟩ (by dsimp; omega)).2.2
      | exact absurd hab (huC_ne ⟨q', by omega⟩ (by dsimp; omega)).2.2
  have hfW_inj : Function.Injective fW := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [fW] at hab ⊢
    all_goals first
      | exact absurd hab hw01 | exact absurd hab.symm hw01
      | exact absurd hab hwb_ne0.symm | exact absurd hab.symm hwb_ne0.symm
      | exact absurd hab hwb_ne1 | exact absurd hab.symm hwb_ne1
  -- M_int 2: MatchedChain from uC q' to w₁ along Q[q'+1..t-1]
  let M2 : List U := (List.finRange (t - 1 - q')).map (fun k ↦ uC ⟨q' + 1 + k.val, by omega⟩)
  have hM2_mem : ∀ v ∈ M2, ∃ r : Fin n, v = uC r ∧ q' < r.val ∧ r.val < t := by
    intro v hv; rcases List.mem_map.mp hv with ⟨k, _, rfl⟩
    exact ⟨⟨q' + 1 + k.val, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩
  have hM2 : MatchedChain G pmG (uC ⟨q', by omega⟩) w₁ M2 := by
    refine ⟨(List.nodup_finRange _).map (fun a b h ↦ Fin.ext (by have := congrArg Fin.val (huC_inj h); dsimp at this; omega)),
      ?_, ?_, ?_, ?_⟩
    · intro h0
      have hlen : M2.length = t - 1 - q' := by simp [M2]
      rw [h0] at hlen
      have hqeq : (⟨q', by omega⟩ : Fin n) = ⟨t - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hqeq]; exact hpmTm1
    · intro hne
      have hlen : M2.length = t - 1 - q' := by simp [M2]
      have h0 : M2[0]'hne = uC ⟨q' + 1, by omega⟩ := by simp [M2]
      rw [h0, hpmQ ⟨q', by omega⟩ (by dsimp; omega) (by dsimp; omega)]
      exact hadjQ ⟨q' + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    · intro r hr
      have hlen : M2.length = t - 1 - q' := by simp [M2]
      have ha : M2[r]'(by omega) = uC ⟨q' + 1 + r, by omega⟩ := by simp [M2]
      have hb : M2[r + 1]'hr = uC ⟨q' + 1 + (r + 1), by omega⟩ := by simp [M2]
      rw [ha, hb, hpmQ ⟨q' + 1 + r, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
      have heq : (⟨q' + 1 + r + 1, by omega⟩ : Fin n) = ⟨q' + 1 + (r + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq]; exact hadjQ ⟨q' + 1 + (r + 1), by omega⟩ (by dsimp; omega) (by dsimp; omega)
    · intro hne
      have hlen : M2.length = t - 1 - q' := by simp [M2]
      have hlast : M2[M2.length - 1]'(by omega) = uC ⟨t - 1, by omega⟩ := by
        simp only [M2, List.getElem_map, List.getElem_finRange, Fin.val_mk]
        exact congrArg uC (Fin.ext (by dsimp; rw [hlen]; omega))
      rw [hlast]; exact hpmTm1
  -- L20: AltChain from uC q' to w₀ along [uC (q'-1), ..., uC 1, u₁]
  let Qlo : List U := (List.finRange (q' - 1)).map (fun k ↦ uC ⟨q' - 1 - k.val, by omega⟩)
  let L20 : List U := Qlo ++ [u₁]
  have hL20_mem : ∀ v ∈ L20, v = u₁ ∨ ∃ r : Fin n, v = uC r ∧ 1 ≤ r.val ∧ r.val < q' := by
    intro v hv
    rcases List.mem_append.mp hv with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨k, _, rfl⟩
      exact Or.inr ⟨⟨q' - 1 - k.val, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩
    · exact Or.inl (List.mem_singleton.mp h2)
  have hL20 : AltChain G pmG (uC ⟨q', by omega⟩) w₀ L20 := by
    have hQlo_nd : Qlo.Nodup :=
      (List.nodup_finRange _).map (fun a b h ↦ Fin.ext (by have := congrArg Fin.val (huC_inj h); dsimp at this; omega))
    have hu1_not : u₁ ∉ Qlo := by
      intro h; rcases List.mem_map.mp h with ⟨k, _, hk⟩
      exact (huC_ne ⟨q' - 1 - k.val, by omega⟩ (by dsimp; omega)).2.1 hk
    have hlen : L20.length = q' := by simp [L20, Qlo]; omega
    refine ⟨List.nodup_append.mpr ⟨hQlo_nd, List.nodup_singleton u₁, fun a ha b hb ↦ by
      rw [List.mem_singleton.mp hb]; intro heq; exact hu1_not (heq ▸ ha)⟩,
      fun h0 ↦ False.elim (by rw [h0] at hlen; omega), ?_, ?_, ?_⟩
    · intro hne
      by_cases hq1' : q' = 1
      · have h0 : L20[0]'hne = u₁ := by simp [L20, Qlo, hq1']
        rw [h0, hpm1]
        have hqeq : (⟨q', by omega⟩ : Fin n) = ⟨1, by omega⟩ := Fin.ext hq1'
        rw [hqeq]; exact hadjQ ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      · have h0 : L20[0]'hne = uC ⟨q' - 1, by omega⟩ := by
          have hlt : 0 < Qlo.length := by simp [Qlo]; omega
          simp [L20, List.getElem_append_left hlt, Qlo]
        rw [h0, hpmQ ⟨q' - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
        have heq : (⟨q' - 1 + 1, by omega⟩ : Fin n) = ⟨q', by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact hadjQ ⟨q', by omega⟩ (by dsimp; omega) (by dsimp; omega)
    · intro r hr
      have hQlen : Qlo.length = q' - 1 := by simp [Qlo]
      have ha : L20[r]'(by omega) = uC ⟨q' - 1 - r, by omega⟩ := by
        dsimp only [L20]; rw [List.getElem_append_left (by omega)]
        simp [Qlo]
      by_cases hlast : r + 1 = q' - 1
      · have hb : L20[r + 1]'hr = u₁ := by
          dsimp only [L20]; rw [List.getElem_append_right (by omega)]
          simp [hQlen, hlast]
        rw [ha, hb, hpm1]
        have heq : (⟨q' - 1 - r, by omega⟩ : Fin n) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact hadjQ ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      · have hb : L20[r + 1]'hr = uC ⟨q' - 1 - (r + 1), by omega⟩ := by
          dsimp only [L20]; rw [List.getElem_append_left (by omega)]
          simp [Qlo]
        rw [ha, hb, hpmQ ⟨q' - 1 - (r + 1), by omega⟩ (by dsimp; omega) (by dsimp; omega)]
        have heq : (⟨q' - 1 - (r + 1) + 1, by omega⟩ : Fin n) = ⟨q' - 1 - r, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact hadjQ ⟨q' - 1 - r, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    · intro hne
      have hQlen : Qlo.length = q' - 1 := by simp [Qlo]
      have hlast : L20[L20.length - 1]'(by omega) = u₁ := by
        dsimp only [L20]; rw [List.getElem_append_right (by rw [hlen, hQlen])]
        simp [hlen, hQlen]
      rw [hlast]; exact hadj10
  -- L12: AltChain from u₂ to w₁ = S_L ++ [uC (p-1), ..., uC t]
  let Pseg : List U := (List.finRange (p - t)).map (fun k ↦ uC ⟨p - 1 - k.val, by omega⟩)
  let L12 : List U := S_L ++ Pseg
  have hPseg_mem : ∀ v ∈ Pseg, ∃ r : Fin n, v = uC r ∧ t ≤ r.val ∧ r.val < p := by
    intro v hv; rcases List.mem_map.mp hv with ⟨k, _, rfl⟩
    exact ⟨⟨p - 1 - k.val, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩
  have hL12 : AltChain G pmG u₂ w₁ L12 := by
    have hPseg_nd : Pseg.Nodup :=
      (List.nodup_finRange _).map (fun a b h ↦ Fin.ext (by have := congrArg Fin.val (huC_inj h); dsimp at this; omega))
    have hPseg_len : Pseg.length = p - t := by simp [Pseg]
    have hdisj : ∀ a ∈ S_L, ∀ b ∈ Pseg, a ≠ b := by
      intro a ha b hb heq; rcases hPseg_mem b hb with ⟨r, rfl, hr, _⟩
      exact hS_notC a ha r (by omega) heq
    have hlen : L12.length = S_L.length + (p - t) := by simp [L12, hPseg_len]
    refine ⟨List.nodup_append.mpr ⟨hS_L.nodup, hPseg_nd, hdisj⟩,
      fun h0 ↦ False.elim (by rw [h0] at hlen; omega), ?_, ?_, ?_⟩
    · intro hne
      by_cases hS0 : S_L = []
      · have h0 : L12[0]'hne = uC ⟨p - 1, by omega⟩ := by simp [L12, hS0, Pseg]
        rw [h0, hpmP ⟨p - 1, by omega⟩ (by dsimp; omega)]
        have heq : (⟨(p - 1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨p % n, Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext (by dsimp; congr 1; omega)
        rw [heq]; exact hS_L.empty_adj (by simp [hS0])
      · have hSpos : 0 < S_L.length := List.length_pos_of_ne_nil hS0
        have h0 : L12[0]'hne = S_L[0]'hSpos := by simp [L12, List.getElem_append_left hSpos]
        rw [h0]; exact hS_L.head_adj hSpos
    · intro r hr
      by_cases hr1 : r + 1 < S_L.length
      · have ha : L12[r]'(by omega) = S_L[r]'(by omega) := List.getElem_append_left (by omega)
        have hb : L12[r + 1]'hr = S_L[r + 1]'hr1 := List.getElem_append_left hr1
        rw [ha, hb]; exact hS_L.mid_adj r hr1
      · by_cases hr2 : r < S_L.length
        · have hreq : r = S_L.length - 1 := by omega
          have ha : L12[r]'(by omega) = S_L[S_L.length - 1]'(by omega) := by
            rw [List.getElem_append_left hr2]; congr 1
          have hb : L12[r + 1]'hr = uC ⟨p - 1, by omega⟩ := by
            rw [List.getElem_append_right (by omega)]
            simp [show r + 1 - S_L.length = 0 by omega, Pseg]
          rw [ha, hb, hpmP ⟨p - 1, by omega⟩ (by dsimp; omega)]
          have heq : (⟨(p - 1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨p % n, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (by dsimp; congr 1; omega)
          rw [heq]; exact hS_L.last_adj (by omega)
        · have ha : L12[r]'(by omega) = uC ⟨p - 1 - (r - S_L.length), by omega⟩ := by
            rw [List.getElem_append_right (by omega)]; simp [Pseg]
          have hb : L12[r + 1]'hr = uC ⟨p - 1 - (r + 1 - S_L.length), by omega⟩ := by
            rw [List.getElem_append_right (by omega)]; simp [Pseg]
          rw [ha, hb, hpmP ⟨p - 1 - (r + 1 - S_L.length), by omega⟩ (by dsimp; omega)]
          have hlt_n : p - 1 - (r + 1 - S_L.length) + 1 < n := by omega
          have heq : (⟨(p - 1 - (r + 1 - S_L.length) + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
              ⟨p - 1 - (r - S_L.length), by omega⟩ := Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt hlt_n]; omega)
          rw [heq]; exact hadjP ⟨p - 1 - (r - S_L.length), by omega⟩ (by dsimp; omega)
    · intro hne
      have hlast : L12[L12.length - 1]'(by omega) = uC ⟨t, htn⟩ := by
        dsimp only [L12]; rw [List.getElem_append_right (by rw [hlen]; omega)]
        simp only [Pseg, List.getElem_map, List.getElem_finRange, Fin.val_mk]
        exact congrArg uC (Fin.ext (by dsimp; rw [hlen]; omega))
      rw [hlast]; exact hadjPt_w1
  let M_int : Fin 3 → List U := fun i ↦ if i = 0 then [] else if i = 1 then R_lo else M2
  let Ls : Fin 3 → Fin 3 → List U := fun i j ↦
    if i = 0 then (if j = 1 then R_hi else [])
    else if i = 1 then (if j = 0 then [] else L12)
    else (if j = 0 then L20 else T_L)
  have hnot_range_of_ne : ∀ u, (u ≠ u₀ ∧ u ≠ u₂ ∧ u ≠ uC ⟨q', by omega⟩) → u ∉ Set.range fU := by
    intro u ⟨h0, h2, hq⟩ ⟨a, ha⟩
    fin_cases a <;> simp [fU] at ha
    · exact h0 ha.symm
    · exact h2 ha.symm
    · exact hq ha.symm
  exact not_pfaffian_of_k33_bisubdivision ((M_int 0).length + (M_int 1).length + (M_int 2).length)
    hpf pmG hpmG fU fW hfU_inj hfW_inj M_int
    (fun i ↦ by
      fin_cases i
      · change MatchedChain G pmG u₀ w₀ []
        exact ⟨List.nodup_nil, fun _ ↦ hpm0, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · exact hR_lo
      · exact hM2)
    Ls
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
      · exact hR_hi
      · change AltChain G pmG u₀ w₁ []
        exact ⟨List.nodup_nil, fun _ ↦ hadj01, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · change AltChain G pmG u₂ w₀ []
        exact ⟨List.nodup_nil, fun _ ↦ hadj20, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · exact hL12
      · exact hL20
      · exact hT_L)
    (fun i u hu ↦ by
      fin_cases i <;> simp [M_int] at hu
      · exact hnot_range_of_ne u ⟨(hRlo_ne u hu).1, (hRlo_ne u hu).2.2, hRlo_notC u hu ⟨q', by omega⟩ (by dsimp; omega)⟩
      · rcases hM2_mem u hu with ⟨r, rfl, hrq, _⟩
        exact hnot_range_of_ne (uC r) ⟨(huC_ne r (by omega)).1, (huC_ne r (by omega)).2.2,
          fun h ↦ by have := congrArg Fin.val (huC_inj h); dsimp at this; omega⟩)
    (fun i j hij u hu ↦ by
      fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;> simp [Ls] at hu
      · exact hnot_range_of_ne u ⟨(hRhi_ne u hu).1, (hRhi_ne u hu).2.2, hRhi_notC u hu ⟨q', by omega⟩ (by dsimp; omega)⟩
      · rcases List.mem_append.mp hu with h1 | h2
        · exact hnot_range_of_ne u ⟨(hS_ne u h1).1, (hS_ne u h1).2.2, hS_notC u h1 ⟨q', by omega⟩ (by dsimp; omega)⟩
        · rcases hPseg_mem u h2 with ⟨r, rfl, hrt, _⟩
          exact hnot_range_of_ne (uC r) ⟨(huC_ne r (by omega)).1, (huC_ne r (by omega)).2.2,
            fun h ↦ by have := congrArg Fin.val (huC_inj h); dsimp at this; omega⟩
      · rcases hL20_mem u hu with h1 |  ⟨r, rfl, hr1, hrq⟩
        · rw [h1]; exact hnot_range_of_ne u₁ ⟨hu01.symm, hu12, (huC_ne ⟨q', by omega⟩ (by dsimp; omega)).2.1.symm⟩
        · exact hnot_range_of_ne (uC r) ⟨(huC_ne r hr1).1, (huC_ne r hr1).2.2,
            fun h ↦ by have := congrArg Fin.val (huC_inj h); dsimp at this; omega⟩
      · exact hnot_range_of_ne u ⟨(hT_ne u hu).1, (hT_ne u hu).2.2, hT_notC u hu ⟨q', by omega⟩ (by dsimp; omega)⟩)
    (fun i j hij u hu1 hu2 ↦ by
      fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;> simp [M_int] at hu1 hu2
      · rcases hM2_mem u hu2 with ⟨r, rfl, _, _⟩; exact hRlo_notC _ hu1 r (by omega) rfl
      · rcases hM2_mem u hu1 with ⟨r, rfl, _, _⟩; exact hRlo_notC _ hu2 r (by omega) rfl)
    (fun i j k hjk u hu1 hu2 ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp only [ne_eq, not_true_eq_false] at hjk <;> simp [M_int, Ls] at hu1 hu2
      · exact hRlo_Rhi u hu1 hu2
      · rcases List.mem_append.mp hu2 with h1 | h2
        · exact hRlo_S u hu1 h1
        · rcases hPseg_mem u h2 with ⟨r, rfl, _, _⟩; exact hRlo_notC _ hu1 r (by omega) rfl
      · rcases hL20_mem u hu2 with hEq1 | ⟨r, rfl, hr1, _⟩
        · exact (hRlo_ne u hu1).2.1 hEq1
        · exact hRlo_notC _ hu1 r hr1 rfl
      · exact hRlo_T u hu1 hu2
      · rcases hM2_mem u hu1 with ⟨r, rfl, _, _⟩; exact hRhi_notC _ hu2 r (by omega) rfl
      · rcases hM2_mem u hu1 with ⟨r, rfl, _, hrt⟩
        rcases List.mem_append.mp hu2 with h1 | h2
        · exact hS_notC _ h1 r (by omega) rfl
        · rcases hPseg_mem _ h2 with ⟨r2, heq, hrt2, _⟩; have := congrArg Fin.val (huC_inj heq); omega
      · rcases hM2_mem u hu1 with ⟨r, rfl, hrq, _⟩
        rcases hL20_mem _ hu2 with h1 | ⟨r2, heq, _, hrq2⟩
        · exact (huC_ne r (by omega)).2.1 h1
        · have := congrArg Fin.val (huC_inj heq); omega
      · rcases hM2_mem u hu1 with ⟨r, rfl, _, _⟩; exact hT_notC _ hu2 r (by omega) rfl)
    (fun i j k l hij hkl hne u hu1 hu2 ↦ by
      fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;> simp [Ls] at hu1 <;>
      fin_cases k <;> fin_cases l <;> simp only [ne_eq, not_true_eq_false] at hkl <;> simp [Ls] at hu2
      · exact hne rfl
      · rcases List.mem_append.mp hu2 with h1 | h2
        · exact hRhi_S u hu1 h1
        · rcases hPseg_mem u h2 with ⟨r, rfl, _, _⟩; exact hRhi_notC _ hu1 r (by omega) rfl
      · rcases hL20_mem u hu2 with hEq1 | ⟨r, rfl, hr1, _⟩
        · exact (hRhi_ne u hu1).2.1 hEq1
        · exact hRhi_notC _ hu1 r hr1 rfl
      · exact hRhi_T u hu1 hu2
      · rcases List.mem_append.mp hu1 with h1 | h2
        · exact hRhi_S u hu2 h1
        · rcases hPseg_mem u h2 with ⟨r, rfl, _, _⟩; exact hRhi_notC _ hu2 r (by omega) rfl
      · exact hne rfl
      · rcases List.mem_append.mp hu1 with h1 | h2
        · rcases hL20_mem u hu2 with hEq1 | ⟨r, rfl, hr1, _⟩
          · exact (hS_ne u h1).2.1 hEq1
          · exact hS_notC _ h1 r hr1 rfl
        · rcases hPseg_mem u h2 with ⟨r1, rfl, hrt1, _⟩
          rcases hL20_mem _ hu2 with h3 | ⟨r2, heq, _, hrq2⟩
          · exact (huC_ne r1 (by omega)).2.1 h3
          · have := congrArg Fin.val (huC_inj heq); omega
      · rcases List.mem_append.mp hu1 with h1 | h2
        · exact hS_T u h1 hu2
        · rcases hPseg_mem u h2 with ⟨r, rfl, _, _⟩; exact hT_notC _ hu2 r (by omega) rfl
      · rcases hL20_mem u hu1 with hEq1 | ⟨r, rfl, hr1, _⟩
        · exact (hRhi_ne u hu2).2.1 hEq1
        · exact hRhi_notC _ hu2 r hr1 rfl
      · rcases List.mem_append.mp hu2 with h1 | h2
        · rcases hL20_mem u hu1 with hEq1 | ⟨r, rfl, hr1, _⟩
          · exact (hS_ne u h1).2.1 hEq1
          · exact hS_notC _ h1 r hr1 rfl
        · rcases hPseg_mem u h2 with ⟨r2, rfl, hrt2, _⟩
          rcases hL20_mem _ hu1 with h3 | ⟨r1, heq, _, hrq1⟩
          · exact (huC_ne r2 (by omega)).2.1 h3
          · have := congrArg Fin.val (huC_inj heq); omega
      · exact hne rfl
      · rcases hL20_mem u hu1 with hEq1 | ⟨r, rfl, hr1, _⟩
        · exact (hT_ne u hu2).2.1 hEq1
        · exact hT_notC _ hu2 r hr1 rfl
      · exact hRhi_T u hu2 hu1
      · rcases List.mem_append.mp hu2 with h1 | h2
        · exact hS_T u h1 hu1
        · rcases hPseg_mem u h2 with ⟨r, rfl, _, _⟩; exact hT_notC _ hu1 r (by omega) rfl
      · rcases hL20_mem u hu2 with hEq1 | ⟨r, rfl, hr1, _⟩
        · exact (hT_ne u hu1).2.1 hEq1
        · exact hT_notC _ hu1 r hr1 rfl
      · exact hne rfl)
    rfl

/-- K_{3,3} killer for Case 6 pure same-color when R₁ (from uC s₁ to u_k, q ≤ s₁ < t)
is disjoint from P₁.dropLast and P₂.dropLast! -/
theorem not_pfaffian_bicBoth_case6_R1_disj {G : BipGraph U W}
    (hpf : HasBipartitePfaffianSigning G)
    (u₀ u₁ u₂ : U) (w₀ w₁ w₂ : W)
    (hu01 : u₀ ≠ u₁) (hu02 : u₀ ≠ u₂) (hu12 : u₁ ≠ u₂)
    (hadj10 : G.adj u₁ w₀) (hadj20 : G.adj u₂ w₀)
    (hadj01 : G.adj u₀ w₁) (hadj02 : G.adj u₀ w₂)
    (n : ℕ) (hn : 3 ≤ n) (t : ℕ) (ht2 : 2 ≤ t) (htn : t < n)
    (uC : Fin n → U) (wC : Fin n → W)
    (hadj1w1 : G.adj u₁ (wC ⟨1, by omega⟩))
    (huC_inj : Function.Injective uC) (hwC_inj : Function.Injective wC)
    (huC_ne : ∀ r : Fin n, 1 ≤ r.val → uC r ≠ u₀ ∧ uC r ≠ u₁ ∧ uC r ≠ u₂)
    (hwC_ne : ∀ r : Fin n, r.val ≠ t → wC r ≠ w₀ ∧ wC r ≠ w₁ ∧ wC r ≠ w₂)
    (q s₁ p : ℕ) (hq1 : 1 ≤ q) (hqs : q ≤ s₁) (hst : s₁ < t) (htp : t < p) (hpn : p ≤ n)
    (pmG : U ≃ W) (hpmG : ∀ u, G.adj u (pmG u))
    (hpm0 : pmG u₀ = w₀) (hpm1 : pmG u₁ = wC ⟨0, by omega⟩)
    (hpmQ_lo : ∀ r : Fin n, 1 ≤ r.val → r.val < q → pmG (uC r) = wC r)
    (hpmQ_mid : ∀ (r : Fin n) (_ : q ≤ r.val) (_ : r.val < s₁), pmG (uC r) = wC ⟨r.val + 1, by omega⟩)
    (hpmT : pmG (uC ⟨t, htn⟩) = w₁)
    (hpmP : ∀ r : Fin n, t < r.val → pmG (uC r) = wC r)
    (hadjQ_lo : ∀ (r : Fin n) (_ : 1 ≤ r.val) (_ : r.val < q), G.adj (uC r) (wC ⟨r.val + 1, by omega⟩))
    (hadjQ_mid : ∀ r : Fin n, q ≤ r.val → r.val ≤ s₁ → G.adj (uC r) (wC r))
    (hadjP : ∀ r : Fin n, t ≤ r.val → G.adj (uC r) (wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (M2_L1 L₂ R1_rev : List U)
    (hM2 : MatchedChain G pmG u₂ (wC ⟨q, by omega⟩) M2_L1)
    (hL₂ : AltChain G pmG u₂ (wC ⟨p % n, Nat.mod_lt _ (by omega)⟩) L₂)
    (hR1 : AltChain G pmG u₀ (wC ⟨s₁, by omega⟩) R1_rev)
    (hM2_ne : ∀ v ∈ M2_L1, v ≠ u₀ ∧ v ≠ u₁ ∧ v ≠ u₂)
    (hL₂_ne : ∀ v ∈ L₂, v ≠ u₀ ∧ v ≠ u₁ ∧ v ≠ u₂)
    (hR1_ne : ∀ v ∈ R1_rev, v ≠ u₀ ∧ v ≠ u₁ ∧ v ≠ u₂)
    (hM2_notC : ∀ v ∈ M2_L1, ∀ r : Fin n, 1 ≤ r.val → v ≠ uC r)
    (hL₂_notC : ∀ v ∈ L₂, ∀ r : Fin n, 1 ≤ r.val → v ≠ uC r)
    (hR1_notC : ∀ v ∈ R1_rev, ∀ r : Fin n, 1 ≤ r.val → r.val ≠ s₁ → v ≠ uC r)
    (hM2L2_disj : ∀ v ∈ M2_L1, v ∉ L₂)
    (hM2R1_disj : ∀ v ∈ M2_L1, v ∉ R1_rev)
    (hL2R1_disj : ∀ v ∈ L₂, v ∉ R1_rev) :
    False := by
  classical
  let fq : Fin n := ⟨q, by omega⟩
  let fp : Fin n := ⟨p % n, Nat.mod_lt _ (by omega)⟩
  have hfp_ne_t : fp.val ≠ t := by
    dsimp [fp]; by_cases hpe : p = n
    · rw [hpe, Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hfq_ne_t : fq.val ≠ t := by dsimp [fq]; omega
  have hfp_ne_fq : fp ≠ fq := by
    intro h; have hv := congrArg Fin.val h; dsimp [fp, fq] at hv
    by_cases hpe : p = n
    · rw [hpe, Nat.mod_self] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  let fU : Fin 3 → U := fun a ↦ if a = 0 then u₀ else if a = 1 then u₁ else u₂
  let fW : Fin 3 → W := fun b ↦ if b = 0 then w₀ else if b = 1 then wC fp else wC fq
  have hfU_inj : Function.Injective fU := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [fU] at hab ⊢
    all_goals first | exact absurd hab hu01 | exact absurd hab hu02 | exact absurd hab hu12
                    | exact absurd hab.symm hu01 | exact absurd hab.symm hu02 | exact absurd hab.symm hu12
  have hfW_inj : Function.Injective fW := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [fW] at hab ⊢
    all_goals first
      | exact absurd hab.symm (hwC_ne fp hfp_ne_t).1
      | exact absurd hab.symm (hwC_ne fq hfq_ne_t).1
      | exact absurd hab (hwC_ne fp hfp_ne_t).1
      | exact absurd hab (hwC_ne fq hfq_ne_t).1
      | exact absurd (hwC_inj hab) hfp_ne_fq
      | exact absurd (hwC_inj hab.symm) hfp_ne_fq
  -- M1: MatchedChain from u₁ to wC fp along P[n-1..p]
  let M1 : List U := (List.finRange (n - p)).map (fun k ↦ uC ⟨n - 1 - k.val, by omega⟩)
  have hM1_mem : ∀ v ∈ M1, ∃ r : Fin n, v = uC r ∧ p ≤ r.val := by
    intro v hv; rcases List.mem_map.mp hv with ⟨k, _, rfl⟩
    exact ⟨⟨n - 1 - k.val, by omega⟩, rfl, by dsimp; omega⟩
  have hM1 : MatchedChain G pmG u₁ (wC fp) M1 := by
    refine ⟨(List.nodup_finRange _).map (fun a b h ↦ Fin.ext (by have := congrArg Fin.val (huC_inj h); dsimp at this; omega)),
      ?_, ?_, ?_, ?_⟩
    · intro h0
      have hlen : M1.length = n - p := by simp [M1]
      rw [h0] at hlen
      have hpe : p = n := by omega
      have hfp0 : fp = ⟨0, by omega⟩ := Fin.ext (by dsimp [fp]; rw [hpe, Nat.mod_self])
      rw [hfp0]; exact hpm1
    · intro hne
      have hlen : M1.length = n - p := by simp [M1]
      have h0 : M1[0]'hne = uC ⟨n - 1, by omega⟩ := by simp [M1]
      rw [h0, hpm1]
      have h := hadjP ⟨n - 1, by omega⟩ (by dsimp; omega)
      have hmod : (⟨(n - 1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; rw [show n - 1 + 1 = n by omega, Nat.mod_self])
      simpa [hmod] using h
    · intro r hr
      have hlen : M1.length = n - p := by simp [M1]
      have ha : M1[r]'(by omega) = uC ⟨n - 1 - r, by omega⟩ := by simp [M1]
      have hb : M1[r + 1]'hr = uC ⟨n - 1 - (r + 1), by omega⟩ := by simp [M1]
      rw [ha, hb, hpmP ⟨n - 1 - r, by omega⟩ (by dsimp; omega)]
      have h := hadjP ⟨n - 1 - (r + 1), by omega⟩ (by dsimp; omega)
      have hmod : (⟨(n - 1 - (r + 1) + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨n - 1 - r, by omega⟩ :=
        Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      simpa [hmod] using h
    · intro hne
      have hlen : M1.length = n - p := by simp [M1]
      have hlast : M1[M1.length - 1]'(by omega) = uC ⟨p, by omega⟩ := by
        simp only [M1, List.getElem_map, List.getElem_finRange, Fin.val_mk]
        exact congrArg uC (Fin.ext (by dsimp; rw [hlen]; omega))
      rw [hlast, hpmP ⟨p, by omega⟩ (by dsimp; omega)]
      exact congrArg wC (Fin.ext (by dsimp [fp]; rw [Nat.mod_eq_of_lt (by omega)]))
  -- L01: AltChain from u₀ to wC fp along P[t..p-1]
  let L01 : List U := (List.finRange (p - t)).map (fun k ↦ uC ⟨t + k.val, by omega⟩)
  have hL01_mem : ∀ v ∈ L01, ∃ r : Fin n, v = uC r ∧ t ≤ r.val ∧ r.val < p := by
    intro v hv; rcases List.mem_map.mp hv with ⟨k, _, rfl⟩
    exact ⟨⟨t + k.val, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩
  have hL01 : AltChain G pmG u₀ (wC fp) L01 := by
    have hlen : L01.length = p - t := by simp [L01]
    refine ⟨(List.nodup_finRange _).map (fun a b h ↦ Fin.ext (by have := congrArg Fin.val (huC_inj h); dsimp at this; omega)),
      fun h0 ↦ False.elim (by rw [h0] at hlen; omega), ?_, ?_, ?_⟩
    · intro hne
      have h0 : L01[0]'hne = uC ⟨t, htn⟩ := by simp [L01]
      rw [h0, hpmT]; exact hadj01
    · intro r hr
      have ha : L01[r]'(by omega) = uC ⟨t + r, by omega⟩ := by simp [L01]
      have hb : L01[r + 1]'hr = uC ⟨t + (r + 1), by omega⟩ := by simp [L01]
      rw [ha, hb, hpmP ⟨t + (r + 1), by omega⟩ (by dsimp; omega)]
      have h := hadjP ⟨t + r, by omega⟩ (by dsimp; omega)
      have hmod : (⟨(t + r + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨t + (r + 1), by omega⟩ :=
        Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      simpa [hmod] using h
    · intro hne
      have hlast : L01[L01.length - 1]'(by omega) = uC ⟨p - 1, by omega⟩ := by
        simp only [L01, List.getElem_map, List.getElem_finRange, Fin.val_mk]
        exact congrArg uC (Fin.ext (by dsimp; rw [hlen]; omega))
      rw [hlast]
      have h := hadjP ⟨p - 1, by omega⟩ (by dsimp; omega)
      have hmod : (⟨(p - 1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = fp :=
        Fin.ext (by dsimp [fp]; congr 1; omega)
      simpa [hmod] using h
  -- L02: AltChain from u₀ to wC fq = R1_rev ++ [uC (s₁ - 1), ..., uC q]
  let Qmid : List U := (List.finRange (s₁ - q)).map (fun k ↦ uC ⟨s₁ - 1 - k.val, by omega⟩)
  let L02 : List U := R1_rev ++ Qmid
  have hQmid_mem : ∀ v ∈ Qmid, ∃ r : Fin n, v = uC r ∧ q ≤ r.val ∧ r.val < s₁ := by
    intro v hv; rcases List.mem_map.mp hv with ⟨k, _, rfl⟩
    exact ⟨⟨s₁ - 1 - k.val, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩
  have hL02 : AltChain G pmG u₀ (wC fq) L02 := by
    have hQmid_nd : Qmid.Nodup :=
      (List.nodup_finRange _).map (fun a b h ↦ Fin.ext (by have := congrArg Fin.val (huC_inj h); dsimp at this; omega))
    have hQmid_len : Qmid.length = s₁ - q := by simp [Qmid]
    have hdisj : ∀ a ∈ R1_rev, ∀ b ∈ Qmid, a ≠ b := by
      intro a ha b hb heq; rcases hQmid_mem b hb with ⟨r, rfl, hr1, hr2⟩
      exact hR1_notC a ha r (by omega) (by omega) heq
    have hlen : L02.length = R1_rev.length + (s₁ - q) := by simp [L02, hQmid_len]
    refine ⟨List.nodup_append.mpr ⟨hR1.nodup, hQmid_nd, hdisj⟩, ?_, ?_, ?_, ?_⟩
    · intro h0
      have hR10 : R1_rev = [] := by
        cases hR : R1_rev with | nil => rfl | cons a as => simp [L02, hR] at h0
      rw [h0] at hlen; rw [hR10] at hlen
      have hsq : s₁ = q := by omega
      have hfeq : fq = ⟨s₁, by omega⟩ := Fin.ext hsq.symm
      rw [hfeq]; exact hR1.empty_adj (by simp [hR10])
    · intro hne
      by_cases hR0 : R1_rev = []
      · have hsq_lt : q < s₁ := by rw [hlen, hR0, List.length_nil] at hne; omega
        have h0 : L02[0]'hne = uC ⟨s₁ - 1, by omega⟩ := by simp [L02, hR0, Qmid]
        rw [h0, hpmQ_mid ⟨s₁ - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
        have heq : (⟨s₁ - 1 + 1, by omega⟩ : Fin n) = ⟨s₁, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact hR1.empty_adj (by simp [hR0])
      · have hRpos : 0 < R1_rev.length := List.length_pos_of_ne_nil hR0
        have h0 : L02[0]'hne = R1_rev[0]'hRpos := by simp [L02, List.getElem_append_left hRpos]
        rw [h0]; exact hR1.head_adj hRpos
    · intro r hr
      by_cases hr1 : r + 1 < R1_rev.length
      · have ha : L02[r]'(by omega) = R1_rev[r]'(by omega) := List.getElem_append_left (by omega)
        have hb : L02[r + 1]'hr = R1_rev[r + 1]'hr1 := List.getElem_append_left hr1
        rw [ha, hb]; exact hR1.mid_adj r hr1
      · by_cases hr2 : r < R1_rev.length
        · have hreq : r = R1_rev.length - 1 := by omega
          have ha : L02[r]'(by omega) = R1_rev[R1_rev.length - 1]'(by omega) := by
            rw [List.getElem_append_left hr2]; congr 1
          have hb : L02[r + 1]'hr = uC ⟨s₁ - 1, by omega⟩ := by
            rw [List.getElem_append_right (by omega)]
            simp [show r + 1 - R1_rev.length = 0 by omega, Qmid]
          rw [ha, hb, hpmQ_mid ⟨s₁ - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
          have heq : (⟨s₁ - 1 + 1, by omega⟩ : Fin n) = ⟨s₁, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq]; exact hR1.last_adj (by omega)
        · have ha : L02[r]'(by omega) = uC ⟨s₁ - 1 - (r - R1_rev.length), by omega⟩ := by
            rw [List.getElem_append_right (by omega)]; simp [Qmid]
          have hb : L02[r + 1]'hr = uC ⟨s₁ - 1 - (r + 1 - R1_rev.length), by omega⟩ := by
            rw [List.getElem_append_right (by omega)]; simp [Qmid]
          rw [ha, hb, hpmQ_mid ⟨s₁ - 1 - (r + 1 - R1_rev.length), by omega⟩ (by dsimp; omega) (by dsimp; omega)]
          have heq : (⟨s₁ - 1 - (r + 1 - R1_rev.length) + 1, by omega⟩ : Fin n) =
              ⟨s₁ - 1 - (r - R1_rev.length), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq]; exact hadjQ_mid ⟨s₁ - 1 - (r - R1_rev.length), by omega⟩ (by dsimp; omega) (by dsimp; omega)
    · intro hne
      by_cases hQ0 : s₁ = q
      · have hQnil : Qmid = [] := by simp [Qmid, hQ0]
        have hL02eq : L02 = R1_rev := by simp [L02, hQnil]
        have hfeq : fq = ⟨s₁, by omega⟩ := Fin.ext hQ0.symm
        rw [hfeq]; simpa [hL02eq] using hR1.last_adj (by rw [← hL02eq]; exact hne)
      · have hlast : L02[L02.length - 1]'(by omega) = uC fq := by
          dsimp only [L02]; rw [List.getElem_append_right (by rw [hlen]; omega)]
          simp only [Qmid, List.getElem_map, List.getElem_finRange, Fin.val_mk]
          exact congrArg uC (Fin.ext (by dsimp [fq]; rw [hlen]; omega))
        rw [hlast]; exact hadjQ_mid fq (by dsimp [fq]; omega) (by dsimp [fq]; omega)
  -- L12: AltChain from u₁ to wC fq along Q[1..q-1]
  let L12 : List U := (List.finRange (q - 1)).map (fun k ↦ uC ⟨1 + k.val, by omega⟩)
  have hL12_mem : ∀ v ∈ L12, ∃ r : Fin n, v = uC r ∧ 1 ≤ r.val ∧ r.val < q := by
    intro v hv; rcases List.mem_map.mp hv with ⟨k, _, rfl⟩
    exact ⟨⟨1 + k.val, by omega⟩, rfl, by dsimp; omega, by dsimp; omega⟩
  have hL12 : AltChain G pmG u₁ (wC fq) L12 := by
    have hlen : L12.length = q - 1 := by simp [L12]
    refine ⟨(List.nodup_finRange _).map (fun a b h ↦ Fin.ext (by have := congrArg Fin.val (huC_inj h); dsimp at this; omega)),
      ?_, ?_, ?_, ?_⟩
    · intro h0
      rw [h0] at hlen
      have hfq1 : fq = ⟨1, by omega⟩ := Fin.ext (by dsimp [fq]; omega)
      rw [hfq1]; exact hadj1w1
    · intro hne
      have h0 : L12[0]'hne = uC ⟨1, by omega⟩ := by simp [L12]
      rw [h0, hpmQ_lo ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]; exact hadj1w1
    · intro r hr
      have ha : L12[r]'(by omega) = uC ⟨1 + r, by omega⟩ := by simp [L12]
      have hb : L12[r + 1]'hr = uC ⟨1 + (r + 1), by omega⟩ := by simp [L12]
      rw [ha, hb, hpmQ_lo ⟨1 + (r + 1), by omega⟩ (by dsimp; omega) (by dsimp; omega)]
      have h := hadjQ_lo ⟨1 + r, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      have heq : (⟨1 + r + 1, by omega⟩ : Fin n) = ⟨1 + (r + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      simpa [heq] using h
    · intro hne
      have hlast : L12[L12.length - 1]'(by omega) = uC ⟨q - 1, by omega⟩ := by
        simp only [L12, List.getElem_map, List.getElem_finRange, Fin.val_mk]
        exact congrArg uC (Fin.ext (by dsimp; rw [hlen]; omega))
      rw [hlast]
      have h := hadjQ_lo ⟨q - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      have heq : (⟨q - 1 + 1, by omega⟩ : Fin n) = fq := Fin.ext (by dsimp [fq]; omega)
      simpa [heq] using h
  let M_int : Fin 3 → List U := fun i ↦ if i = 0 then [] else if i = 1 then M1 else M2_L1
  let Ls : Fin 3 → Fin 3 → List U := fun i j ↦
    if i = 0 then (if j = 1 then L01 else L02)
    else if i = 1 then (if j = 0 then [] else L12)
    else (if j = 0 then [] else L₂)
  have hnot_range_of_ne : ∀ u, (u ≠ u₀ ∧ u ≠ u₁ ∧ u ≠ u₂) → u ∉ Set.range fU := by
    intro u ⟨h0, h1, h2⟩ ⟨a, ha⟩
    fin_cases a <;> simp [fU] at ha
    · exact h0 ha.symm
    · exact h1 ha.symm
    · exact h2 ha.symm
  exact not_pfaffian_of_k33_bisubdivision ((M_int 0).length + (M_int 1).length + (M_int 2).length)
    hpf pmG hpmG fU fW hfU_inj hfW_inj M_int
    (fun i ↦ by
      fin_cases i
      · change MatchedChain G pmG u₀ w₀ []
        exact ⟨List.nodup_nil, fun _ ↦ hpm0, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · exact hM1
      · exact hM2)
    Ls
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
      · exact hL01
      · exact hL02
      · change AltChain G pmG u₁ w₀ []
        exact ⟨List.nodup_nil, fun _ ↦ hadj10, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · exact hL12
      · change AltChain G pmG u₂ w₀ []
        exact ⟨List.nodup_nil, fun _ ↦ hadj20, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · exact hL₂)
    (fun i u hu ↦ by
      fin_cases i <;> simp [M_int] at hu
      · rcases hM1_mem u hu with ⟨r, rfl, hr⟩; exact hnot_range_of_ne _ (huC_ne r (by omega))
      · exact hnot_range_of_ne _ (hM2_ne u hu))
    (fun i j hij u hu ↦ by
      fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;> simp [Ls] at hu
      · rcases hL01_mem u hu with ⟨r, rfl, hr, _⟩; exact hnot_range_of_ne _ (huC_ne r (by omega))
      · rcases List.mem_append.mp hu with h1 | h2
        · exact hnot_range_of_ne _ (hR1_ne u h1)
        · rcases hQmid_mem u h2 with ⟨r, rfl, hr, _⟩; exact hnot_range_of_ne _ (huC_ne r (by omega))
      · rcases hL12_mem u hu with ⟨r, rfl, hr, _⟩; exact hnot_range_of_ne _ (huC_ne r hr)
      · exact hnot_range_of_ne _ (hL₂_ne u hu))
    (fun i j hij u hu1 hu2 ↦ by
      fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;> simp [M_int] at hu1 hu2
      · rcases hM1_mem u hu1 with ⟨r, rfl, hr⟩; exact hM2_notC _ hu2 r (by omega) rfl
      · rcases hM1_mem u hu2 with ⟨r, rfl, hr⟩; exact hM2_notC _ hu1 r (by omega) rfl)
    (fun i j k hjk u hu1 hu2 ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp only [ne_eq, not_true_eq_false] at hjk <;> simp [M_int, Ls] at hu1 hu2
      · rcases hM1_mem u hu1 with ⟨r1, rfl, hr1⟩; rcases hL01_mem _ hu2 with ⟨r2, heq, _, hr2⟩
        have := congrArg Fin.val (huC_inj heq); omega
      · rcases hM1_mem u hu1 with ⟨r1, rfl, hr1⟩
        rcases List.mem_append.mp hu2 with h1 | h2
        · exact hR1_notC _ h1 r1 (by omega) (by omega) rfl
        · rcases hQmid_mem _ h2 with ⟨r2, heq, _, hr2⟩; have := congrArg Fin.val (huC_inj heq); omega
      · rcases hM1_mem u hu1 with ⟨r1, rfl, hr1⟩; rcases hL12_mem _ hu2 with ⟨r2, heq, _, hr2⟩
        have := congrArg Fin.val (huC_inj heq); omega
      · rcases hM1_mem u hu1 with ⟨r1, rfl, hr1⟩; exact hL₂_notC _ hu2 r1 (by omega) rfl
      · rcases hL01_mem u hu2 with ⟨r2, rfl, hr2, _⟩; exact hM2_notC _ hu1 r2 (by omega) rfl
      · rcases List.mem_append.mp hu2 with h1 | h2
        · exact hM2R1_disj u hu1 h1
        · rcases hQmid_mem u h2 with ⟨r2, rfl, hr2, _⟩; exact hM2_notC _ hu1 r2 (by omega) rfl
      · rcases hL12_mem u hu2 with ⟨r2, rfl, hr2, _⟩; exact hM2_notC _ hu1 r2 hr2 rfl
      · exact hM2L2_disj u hu1 hu2)
    (fun i j k l hij hkl hne u hu1 hu2 ↦ by
      fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;> simp [Ls] at hu1 <;>
      fin_cases k <;> fin_cases l <;> simp only [ne_eq, not_true_eq_false] at hkl <;> simp [Ls] at hu2
      · exact hne rfl
      · rcases hL01_mem u hu1 with ⟨r1, rfl, hr1, _⟩
        rcases List.mem_append.mp hu2 with h1 | h2
        · exact hR1_notC _ h1 r1 (by omega) (by omega) rfl
        · rcases hQmid_mem _ h2 with ⟨r2, heq, _, hr2⟩; have := congrArg Fin.val (huC_inj heq); omega
      · rcases hL01_mem u hu1 with ⟨r1, rfl, hr1, _⟩; rcases hL12_mem _ hu2 with ⟨r2, heq, _, hr2⟩
        have := congrArg Fin.val (huC_inj heq); omega
      · rcases hL01_mem u hu1 with ⟨r1, rfl, hr1, _⟩; exact hL₂_notC _ hu2 r1 (by omega) rfl
      · rcases hL01_mem u hu2 with ⟨r2, rfl, hr2, _⟩
        rcases List.mem_append.mp hu1 with h1 | h2
        · exact hR1_notC _ h1 r2 (by omega) (by omega) rfl
        · rcases hQmid_mem _ h2 with ⟨r1, heq, _, hr1⟩; have := congrArg Fin.val (huC_inj heq); omega
      · exact hne rfl
      · rcases hL12_mem u hu2 with ⟨r2, rfl, hr2, hr2q⟩
        rcases List.mem_append.mp hu1 with h1 | h2
        · exact hR1_notC _ h1 r2 hr2 (by omega) rfl
        · rcases hQmid_mem _ h2 with ⟨r1, heq, hr1, _⟩; have := congrArg Fin.val (huC_inj heq); omega
      · rcases List.mem_append.mp hu1 with h1 | h2
        · exact hL2R1_disj u hu2 h1
        · rcases hQmid_mem u h2 with ⟨r1, rfl, hr1, _⟩; exact hL₂_notC _ hu2 r1 (by omega) rfl
      · rcases hL12_mem u hu1 with ⟨r1, rfl, _, hr1⟩; rcases hL01_mem _ hu2 with ⟨r2, heq, hr2, _⟩
        have := congrArg Fin.val (huC_inj heq); omega
      · rcases hL12_mem u hu1 with ⟨r1, rfl, hr1, hr1q⟩
        rcases List.mem_append.mp hu2 with h1 | h2
        · exact hR1_notC _ h1 r1 hr1 (by omega) rfl
        · rcases hQmid_mem _ h2 with ⟨r2, heq, hr2, _⟩; have := congrArg Fin.val (huC_inj heq); omega
      · exact hne rfl
      · rcases hL12_mem u hu1 with ⟨r1, rfl, hr1, _⟩; exact hL₂_notC _ hu2 r1 hr1 rfl
      · rcases hL01_mem u hu2 with ⟨r2, rfl, hr2, _⟩; exact hL₂_notC _ hu1 r2 (by omega) rfl
      · rcases List.mem_append.mp hu2 with h1 | h2
        · exact hL2R1_disj u hu1 h1
        · rcases hQmid_mem u h2 with ⟨r2, rfl, hr2, _⟩; exact hL₂_notC _ hu1 r2 (by omega) rfl
      · rcases hL12_mem u hu2 with ⟨r2, rfl, hr2, _⟩; exact hL₂_notC _ hu1 r2 hr2 rfl
      · exact hne rfl)
    rfl

end Case6PureSameColor

end MathLean.Erdos151.D5.BicBoth

-- === Merged from hbicBoth_caseB_case6_part4.lean ===
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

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

section Case6PureSameColor

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- Reversing a `DirPath` in `H.dual` (with `pm.symm`) yields a `DirPath` in `H` (with `pm`). -/
lemma dirPath_rev_dual {H : BipGraph U W} (pm : U ≃ W)
    (P : DirPath H.dual pm.symm) :
    ∃ Q : DirPath H pm,
      Q.verts = (P.verts.map pm.symm).reverse ∧
      Q.head = pm.symm P.last ∧
      Q.last = pm.symm P.head := by
  let vs := (P.verts.map pm.symm).reverse
  have hne : vs ≠ [] := by
    simp only [vs, ne_eq, List.reverse_eq_nil_iff, List.map_eq_nil_iff]
    exact P.hne
  have hnd : vs.Nodup :=
    List.nodup_reverse.mpr (P.hnodup.map pm.symm.injective)
  have hlen : vs.length = P.verts.length := by simp [vs]
  have hget : ∀ (i : ℕ) (hi : i < vs.length),
      vs[i]'hi = pm.symm (P.verts[P.verts.length - 1 - i]'(by omega)) := by
    intro i hi
    simp only [vs, List.getElem_reverse, List.getElem_map, List.length_map]
  have hstep : ∀ (i : ℕ) (hi : i + 1 < vs.length),
      H.adj (vs[i]'(by omega)) (pm (vs[i + 1]'hi)) := by
    intro i hi
    rw [hget i (by omega), hget (i + 1) hi, Equiv.apply_symm_apply]
    have hj : P.verts.length - 1 - (i + 1) + 1 < P.verts.length := by omega
    have hs := P.hstep (P.verts.length - 1 - (i + 1)) hj
    have heq : P.verts[P.verts.length - 1 - (i + 1) + 1]'hj = P.verts[P.verts.length - 1 - i]'(by omega) := by congr 1; omega
    rw [heq] at hs
    exact hs
  refine ⟨⟨vs, hne, hnd, hstep⟩, rfl, ?_, ?_⟩
  · dsimp only [DirPath.head, DirPath.last, vs]
    rw [List.head_reverse, List.getLast_map]
  · dsimp only [DirPath.head, DirPath.last, vs]
    rw [List.getLast_reverse, List.head_map]

/-- Direct-chord variant of `no_cross_outside_face`: no single edge outside `xC` can connect
`((M.φ^[b₁]) d₀).tail` (`a₁ < b₁ < a₂`) directly to `((M.φ^[b₂]) d₀).tail` (`b₂ < a₁ ∨ a₂ < b₂ < 2 * n`). -/
lemma no_chord_outside_face {H : BipGraph U W} (M : SphereBipMap H)
    (h2H : IsBip2Connected H) [Nonempty (U ⊕ W)] [Nonempty M.F]
    (F : M.F) (n : ℕ) (hn : 3 ≤ n) (d₀ : Dart H)
    (hd₀_face : M.faceOf d₀ = F)
    (hper : (M.φ^[2 * n]) d₀ = d₀)
    (hmin : ∀ r, 0 < r → r < 2 * n → (M.φ^[r]) d₀ ≠ d₀)
    (a₁ a₂ : ℕ) (ha12 : a₁ < a₂) (ha2 : a₂ < 2 * n)
    (xC : SphereMap.Edge H → ZMod 2) (hxC : xC ∈ CycleSpace H)
    (hxC_face : ∀ k < 2 * n, xC ((M.φ^[k]) d₀).edge = if a₁ ≤ k ∧ k < a₂ then 1 else 0)
    (b₁ b₂ : ℕ) (hb1_lo : a₁ < b₁) (hb1_hi : b₁ < a₂)
    (hb2 : b₂ < a₁ ∨ (a₂ < b₂ ∧ b₂ < 2 * n))
    (d_chord : Dart H)
    (hd_tail : d_chord.tail = ((M.φ^[b₁]) d₀).tail)
    (hd_head : d_chord.head = ((M.φ^[b₂]) d₀).tail)
    (hd_notC : xC d_chord.edge = 0)
    (hxC_vtx : ∀ d : Dart H, xC d.edge ≠ 0 →
      d.tail ≠ ((M.φ^[b₁]) d₀).tail → d.tail ≠ ((M.φ^[b₂]) d₀).tail → True)
    (hno_other_b1 : ∀ d : Dart H, d.tail = ((M.φ^[b₁]) d₀).tail → xC d.edge ≠ 0 →
      d = (M.φ^[b₁]) d₀ ∨ d = Dart.rev ((M.φ^[b₁ - 1]) d₀))
    (hno_other_b2 : ∀ d : Dart H, d.tail = ((M.φ^[b₂]) d₀).tail → xC d.edge ≠ 0 →
      False) :
    False := by
  classical
  have hconn : IsBipConnected H := h2H.1
  obtain ⟨S, hS, hrev, _⟩ := sphereBipMap_cycle_separates M hconn xC hxC
  have hface_iter : ∀ s, M.faceOf ((M.φ^[s]) d₀) = F := fun s ↦ by
    induction s with | zero => exact hd₀_face | succ s ih => rw [Function.iterate_succ_apply', M.faceOf_φ, ih]
  have hS_flip : ∀ d : Dart H, xC d.edge = 1 → S (M.faceOf d.rev) = S (M.faceOf d) + 1 := by
    intro d hd
    have he := congrFun hS d.edge; rw [hd] at he
    change S (M.faceOf ⟨(d.1.1, false), d.2⟩) + S (M.faceOf ⟨(d.1.1, true), d.2⟩) = 1 at he
    have h2 : ∀ x y : ZMod 2, x + y = 1 → y = x + 1 := by decide
    have h2' : ∀ x y : ZMod 2, x + y = 1 → x = y + 1 := by decide
    cases hb : d.1.2 with
    | false =>
      have h1 : d = ⟨(d.1.1, false), d.2⟩ := Subtype.ext (Prod.ext rfl hb)
      have h3 : d.rev = ⟨(d.1.1, true), d.2⟩ := Subtype.ext (Prod.ext rfl (by simp [Dart.rev, hb]))
      rw [h3, h1]; exact h2 _ _ he
    | true =>
      have h1 : d = ⟨(d.1.1, true), d.2⟩ := Subtype.ext (Prod.ext rfl hb)
      have h3 : d.rev = ⟨(d.1.1, false), d.2⟩ := Subtype.ext (Prod.ext rfl (by simp [Dart.rev, hb]))
      rw [h3, h1]; exact h2' _ _ he
  have hS_σ_eq : ∀ d : Dart H, xC d.edge = 0 → S (M.faceOf (M.σ d)) = S (M.faceOf d) := fun d hd ↦ by
    have h1 : M.φ d.rev = M.σ d := by simp [SphereBipMap.φ, Dart.rev_rev]
    rw [← h1, M.faceOf_φ]; exact (hrev d hd).symm
  -- At b₂: NO incident dart has xC ≠ 0, so S (M.faceOf d) = S F for ALL darts with tail = v(b₂)!
  have hS_b2_all : ∀ d : Dart H, d.tail = ((M.φ^[b₂]) d₀).tail → S (M.faceOf d) = S F := by
    intro d hd
    rcases M.σ_trans ((M.φ^[b₂]) d₀) d hd.symm with ⟨k, hk⟩
    rw [← hk]
    have hinv : ∀ j, S (M.faceOf ((M.σ^[j]) ((M.φ^[b₂]) d₀))) = S F := by
      intro j; induction j with
      | zero => exact congrArg S (hface_iter b₂)
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        have htail : ((M.σ^[j]) ((M.φ^[b₂]) d₀)).tail = ((M.φ^[b₂]) d₀).tail := by
          clear ih; induction j with | zero => rfl | succ j ih' => rw [Function.iterate_succ_apply', M.tail_σ]; exact ih'
        have h0 : xC ((M.σ^[j]) ((M.φ^[b₂]) d₀)).edge = 0 := by
          by_contra hne; exact hno_other_b2 _ htail hne
        rw [hS_σ_eq _ h0, ih]
    exact hinv k
  -- At b₁: ONLY (M.φ^[b₁]) d₀ and Dart.rev ((M.φ^[b₁ - 1]) d₀) have xC ≠ 0.
  -- Since M.σ (Dart.rev ((M.φ^[b₁ - 1]) d₀)) = (M.φ^[b₁]) d₀, every OTHER dart d at v(b₁) has S (M.faceOf d) = S F + 1!
  have hd_not_f1 : d_chord ≠ (M.φ^[b₁]) d₀ := by
    intro h; rw [h, hxC_face b₁ (by omega), if_pos ⟨by omega, by omega⟩] at hd_notC; exact (by decide : (1 : ZMod 2) ≠ 0) hd_notC
  have hd_not_f0 : d_chord ≠ Dart.rev ((M.φ^[b₁ - 1]) d₀) := by
    intro h
    have he : d_chord.edge = ((M.φ^[b₁ - 1]) d₀).edge := by rw [h]; rfl
    rw [he, hxC_face (b₁ - 1) (by omega), if_pos ⟨by omega, by omega⟩] at hd_notC; exact (by decide : (1 : ZMod 2) ≠ 0) hd_notC
  have hS_b1 : S (M.faceOf d_chord) = S F + 1 := by
    have hstep1 : S (M.faceOf (M.σ ((M.φ^[b₁]) d₀))) = S F + 1 := by
      have h1 : M.φ ((M.φ^[b₁]) d₀).rev = M.σ ((M.φ^[b₁]) d₀) := by simp [SphereBipMap.φ, Dart.rev_rev]
      rw [← h1, M.faceOf_φ, hS_flip _ (by rw [hxC_face b₁ (by omega), if_pos ⟨by omega, by omega⟩]), hface_iter b₁]
    rcases M.σ_trans (M.σ ((M.φ^[b₁]) d₀)) d_chord (by rw [M.tail_σ, hd_tail]) with ⟨k, hk⟩
    -- Take minimal k such that (M.σ^[k]) (M.σ ((M.φ^[b₁]) d₀)) = d_chord
    have hex : ∃ m, (M.σ^[m]) (M.σ ((M.φ^[b₁]) d₀)) = d_chord := ⟨k, hk⟩
    let m₀ := Nat.find hex
    have hm₀ : (M.σ^[m₀]) (M.σ ((M.φ^[b₁]) d₀)) = d_chord := Nat.find_spec hex
    rw [← hm₀]
    have hinv : ∀ j ≤ m₀, S (M.faceOf ((M.σ^[j]) (M.σ ((M.φ^[b₁]) d₀)))) = S F + 1 := by
      intro j hj
      induction j with
      | zero => exact hstep1
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        have htail : ((M.σ^[j]) (M.σ ((M.φ^[b₁]) d₀))).tail = ((M.φ^[b₁]) d₀).tail := by
          clear ih hj; induction j with
          | zero => exact M.tail_σ _
          | succ j ih' => rw [Function.iterate_succ_apply', M.tail_σ]; exact ih'
        by_cases hx0 : xC ((M.σ^[j]) (M.σ ((M.φ^[b₁]) d₀))).edge = 0
        · rw [hS_σ_eq _ hx0]; exact ih (by omega)
        · -- Then it must be (M.φ^[b₁]) d₀ or Dart.rev ((M.φ^[b₁ - 1]) d₀).
          -- Wait: if it is Dart.rev ((M.φ^[b₁ - 1]) d₀), then the NEXT dart is M.σ (Dart.rev ((M.φ^[b₁ - 1]) d₀)) = (M.φ^[b₁]) d₀,
          -- and the one AFTER that is M.σ ((M.φ^[b₁]) d₀), which loops back before reaching m₀!
          rcases hno_other_b1 _ htail hx0 with hEq | hEq
          · -- (M.σ^[j + 1]) (M.σ ((M.φ^[b₁]) d₀)) = M.σ ((M.φ^[b₁]) d₀), contradicting minimality of m₀!
            have hloop : (M.σ^[m₀ - (j + 1)]) (M.σ ((M.φ^[b₁]) d₀)) = d_chord := by
              have : (M.σ^[m₀ - (j + 1)]) ((M.σ^[j + 1]) (M.σ ((M.φ^[b₁]) d₀))) = d_chord := by
                rw [← Function.iterate_add_apply, show m₀ - (j + 1) + (j + 1) = m₀ by omega]; exact hm₀
              rw [Function.iterate_succ_apply' M.σ j, hEq] at this; exact this
            exact False.elim (Nat.find_min hex (by omega) hloop)
          · -- M.σ (Dart.rev ((M.φ^[b₁ - 1]) d₀)) = (M.φ^[b₁]) d₀!
            have hnext : M.σ (Dart.rev ((M.φ^[b₁ - 1]) d₀)) = (M.φ^[b₁]) d₀ := by
              have h1 : b₁ - 1 + 1 = b₁ := by omega
              calc M.σ (Dart.rev ((M.φ^[b₁ - 1]) d₀)) = M.φ ((M.φ^[b₁ - 1]) d₀) := rfl
                _ = (M.φ^[b₁ - 1 + 1]) d₀ := (Function.iterate_succ_apply' M.φ (b₁ - 1) d₀).symm
                _ = (M.φ^[b₁]) d₀ := by rw [h1]
            rw [hEq, hnext]
            -- If j + 1 = m₀ then d_chord = (M.φ^[b₁]) d₀, impossible!
            by_cases hjm : j + 1 = m₀
            · exfalso; apply hd_not_f1; rw [← hm₀, ← hjm, Function.iterate_succ_apply', hEq, hnext]
            · -- Then j + 2 ≤ m₀ and (M.σ^[j+2]) (M.σ ((M.φ^[b₁]) d₀)) = M.σ ((M.φ^[b₁]) d₀), contradicting minimality of m₀!
              have hloop : (M.σ^[m₀ - (j + 2)]) (M.σ ((M.φ^[b₁]) d₀)) = d_chord := by
                have : (M.σ^[m₀ - (j + 2)]) ((M.σ^[j + 2]) (M.σ ((M.φ^[b₁]) d₀))) = d_chord := by
                  rw [← Function.iterate_add_apply, show m₀ - (j + 2) + (j + 2) = m₀ by omega]; exact hm₀
                rw [Function.iterate_succ_apply' M.σ (j + 1), Function.iterate_succ_apply' M.σ j, hEq, hnext] at this
                exact this
              exact False.elim (Nat.find_min hex (by omega) hloop)
    exact hinv m₀ (le_refl _)
  have hS_b2 : S (M.faceOf d_chord.rev) = S F := hS_b2_all d_chord.rev (by rw [Dart.tail_rev]; exact hd_head)
  have hEq : S (M.faceOf d_chord) = S (M.faceOf d_chord.rev) := hrev d_chord hd_notC
  rw [hS_b1, hS_b2] at hEq
  have : (1 : ZMod 2) = 0 := by
    have := congrArg (· + S F) hEq
    have hz : ∀ a : ZMod 2, a + 1 + a = 1 := by decide
    have hz2 : ∀ a : ZMod 2, a + a = 0 := by decide
    rw [hz, hz2] at this; exact this
  exact (by decide : (1 : ZMod 2) ≠ 0) this

/-- Brace reachability in `D(H, pm)` from a non-empty subset `U_arc ⊆ U` avoiding `forbidden` (`|U_arc| ≥ 1`, `|U  forbidden| ≥ 2`):
given any `target ⊆ U` disjoint from `U_arc` and a vertex `u_skip ∉ U_arc` (representing `pm.symm y`) such that
`U_arc ∪ target` does not miss everything, wait: for ANY `target` and `u_skip`,
if `U_arc ∩ target = ∅` and `u_skip ∉ U_arc` and `u_skip ∉ target`...
Actually even simpler: let `K` be the set of vertices reachable from `U_arc` in `D(H, pm)` avoiding `target ∪ {u_skip}`.
If `|K| ≤ |U| - 2` (which holds whenever `|target ∪ {u_skip}| ≥ 2`!), then `H.IsBrace` gives a `DirPath H pm`
from some `u₀ ∈ U_arc` to some `b ∈ target` whose tail-dropLast is disjoint from `U_arc ∪ target ∪ {u_skip}`! -/
lemma exists_dirPath_to_target_of_isBrace {H : BipGraph U W}
    (hHbr : H.IsBrace) (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    (U_arc target : Finset U) (u_skip : U)
    (hU_ne : U_arc.Nonempty)
    (hdisj : Disjoint U_arc target)
    (hskip_U : u_skip ∉ U_arc)
    (hskip_t : u_skip ∉ target)
    (htarget_ne : target.Nonempty) :
    ∃ (T : DirPath H pm),
      T.head ∈ U_arc ∧
      T.last ∈ target ∧
      2 ≤ T.verts.length ∧
      (∀ u ∈ T.verts.tail.dropLast, u ∉ U_arc ∧ u ∉ target ∧ u ≠ u_skip) := by
  classical
  -- Inductively define reachability in D(H, pm) from U_arc staying outside target ∪ {u_skip}
  let Avoid : Set U := {u | u ∈ target ∨ u = u_skip}
  let Reach : U → Prop := fun v ↦
    ∃ P : DirPath H pm, P.head ∈ U_arc ∧ P.last = v ∧ ∀ u ∈ P.verts, u ∉ Avoid
  let K : Finset U := Finset.univ.filter Reach
  have hU_sub_K : U_arc ⊆ K := by
    intro u hu
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ⟨[u], List.cons_ne_nil _ _, List.nodup_singleton _, fun i hi ↦ by simp at hi⟩, hu, rfl, ?_⟩
    intro v hv; simp at hv; subst hv
    rintro (ht | rfl)
    · exact Finset.disjoint_left.mp hdisj hu ht
    · exact hskip_U hu
  have hK_disj_Avoid : ∀ u ∈ K, u ∉ Avoid := by
    intro u hu
    rw [Finset.mem_filter] at hu
    rcases hu.2 with ⟨P, _, hPl, hP⟩
    exact hP u (hPl ▸ List.getLast_mem P.hne)
  have hK_ne : K.Nonempty := hU_ne.mono hU_sub_K
  rcases htarget_ne with ⟨t₀, ht₀⟩
  have hK_le : K.card + 2 ≤ Fintype.card U := by
    have h1 : t₀ ∉ K := fun h ↦ hK_disj_Avoid t₀ h (Or.inl ht₀)
    have h2 : u_skip ∉ K := fun h ↦ hK_disj_Avoid u_skip h (Or.inr rfl)
    have hne : t₀ ≠ u_skip := fun h ↦ hskip_t (h ▸ ht₀)
    have hsub : K ∪ {t₀, u_skip} ⊆ Finset.univ := Finset.subset_univ _
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint] at hcard
    · rw [Finset.card_pair hne] at hcard; simpa using hcard
    · rw [Finset.disjoint_right]; intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  -- By H.IsBrace, |N_H(K)| ≥ |K| + 2!
  let NK : Finset W := Finset.univ.filter (fun w : W ↦ ∃ u ∈ K, H.adj u w)
  have hNh : K.card + 2 ≤ NK.card := hHbr.2 K hK_ne hK_le
  -- Meanwhile |pm(K) ∪ {pm u_skip}| ≤ |K| + 1, so there is w ∈ N_H(K)  (pm(K) ∪ {pm u_skip})!
  let BadW : Finset W := insert (pm u_skip) (K.image pm)
  have hBad_card : BadW.card ≤ K.card + 1 := by
    calc BadW.card ≤ (K.image pm).card + 1 := Finset.card_insert_le _ _
      _ ≤ K.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
  have hdiff : (NK \ BadW).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : NK ⊆ BadW := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  rcases hdiff with ⟨w, hw⟩
  rw [Finset.mem_sdiff] at hw
  rcases hw with ⟨hwN, hwNotBad⟩
  have hw_not_K : pm.symm w ∉ K := by
    intro h
    apply hwNotBad
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨pm.symm w, h, Equiv.apply_symm_apply pm w⟩)
  have hw_ne_skip : pm.symm w ≠ u_skip := by
    intro h
    apply hwNotBad
    have hw_eq : w = pm u_skip := by rw [← h, Equiv.apply_symm_apply]
    rw [hw_eq]; exact Finset.mem_insert_self _ _
  -- Unpack w ∈ H.neighborsU K: there is u ∈ K with H.adj u w!
  rw [Finset.mem_filter] at hwN
  rcases hwN.2 with ⟨u, huK, hadj_uw⟩
  rw [Finset.mem_filter] at huK
  rcases huK.2 with ⟨P, hPh, hPl, hPavoid⟩
  -- Extend P by b = pm.symm w!
  let b := pm.symm w
  have hb_not_P : b ∉ P.verts := by
    intro hbP
    -- Take prefix of P up to b: then b ∈ K, contradiction!
    have hidx : ∃ (i : ℕ) (hi : i < P.verts.length), P.verts[i]'hi = b := List.mem_iff_getElem.mp hbP
    rcases hidx with ⟨i, hi, hPi⟩
    let vs := P.verts.take (i + 1)
    have hne : vs ≠ [] := by simp [vs, List.take_eq_nil_iff, P.hne]
    have hnd : vs.Nodup := P.hnodup.take
    have hstep : ∀ (j : ℕ) (hj : j + 1 < vs.length), H.adj (vs[j]'(by omega)) (pm (vs[j + 1]'hj)) := by
      intro j hj
      have hj' : j + 1 < P.verts.length := by have : vs.length ≤ i + 1 := List.length_take_le (i + 1) P.verts; omega
      simp only [vs, List.getElem_take]
      exact P.hstep j hj'
    have hhead : (⟨vs, hne, hnd, hstep⟩ : DirPath H pm).head = P.head := by
      dsimp only [DirPath.head, vs]
      rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero, List.getElem_take]
    have hlast : (⟨vs, hne, hnd, hstep⟩ : DirPath H pm).last = b := by
      dsimp only [DirPath.last, vs]
      rw [List.getLast_eq_getElem, List.getElem_take]
      have hlen : vs.length = i + 1 := List.length_take_of_le (by omega)
      have hidx_eq : min (i + 1) P.verts.length - 1 = i := by omega
      simpa [hidx_eq] using hPi
    have hav : ∀ v ∈ vs, v ∉ Avoid := fun v hv ↦ hPavoid v (List.mem_of_mem_take hv)
    exact hw_not_K (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨vs, hne, hnd, hstep⟩, hhead ▸ hPh, hlast, hav⟩)
  -- Since b ∉ K, b MUST be in Avoid (otherwise P ++ [b] would witness b ∈ K)!
  have hb_avoid : b ∈ Avoid := by
    by_contra hnot
    let vs := P.verts ++ [b]
    have hne : vs ≠ [] := by simp [vs]
    have hnd : vs.Nodup := List.nodup_append.mpr ⟨P.hnodup, List.nodup_singleton _, fun x hx y hy hxy ↦ by
      simp at hy; subst hy; exact hb_not_P (hxy ▸ hx)⟩
    have hstep : ∀ (j : ℕ) (hj : j + 1 < vs.length), H.adj (vs[j]'(by omega)) (pm (vs[j + 1]'hj)) := by
      intro j hj
      have hlen : vs.length = P.verts.length + 1 := by simp [vs]
      by_cases hlt : j + 1 < P.verts.length
      · simp only [vs, List.getElem_append_left (by omega : j < P.verts.length), List.getElem_append_left hlt]
        exact P.hstep j hlt
      · have hj_eq : j = P.verts.length - 1 := by omega
        have h1 : vs[j]'(by omega) = u := by
          simp only [vs, List.getElem_append_left (by omega : j < P.verts.length)]
          rw [← hPl, DirPath.last, List.getLast_eq_getElem]; congr 1
        have h2 : vs[j + 1]'hj = b := by
          simp only [vs, List.getElem_append_right (by omega : P.verts.length ≤ j + 1)]
          have : j + 1 - P.verts.length = 0 := by omega
          simp [this]
        rw [h1, h2, Equiv.apply_symm_apply]; exact hadj_uw
    have hhead : (⟨vs, hne, hnd, hstep⟩ : DirPath H pm).head = P.head := by
      dsimp only [DirPath.head, vs]
      rw [List.head_append_of_ne_nil P.hne]
    have hlast : (⟨vs, hne, hnd, hstep⟩ : DirPath H pm).last = b := by
      dsimp only [DirPath.last, vs]; simp
    have hav : ∀ v ∈ vs, v ∉ Avoid := by
      intro v hv; simp only [vs, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · exact hPavoid v hv
      · exact hnot
    exact hw_not_K (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨vs, hne, hnd, hstep⟩, hhead ▸ hPh, hlast, hav⟩)
  have hb_target : b ∈ target := by
    rcases hb_avoid with h | h
    · exact h
    · exact absurd h hw_ne_skip
  -- Now take the LAST vertex of P that lies in U_arc, and take the suffix of (P ++ [b]) from there!
  have hex_arc : ∃ (i : ℕ) (hi : i < P.verts.length), P.verts[i]'hi ∈ U_arc := by
    refine ⟨0, List.length_pos_of_ne_nil P.hne, ?_⟩
    rw [← List.head_eq_getElem_zero]; exact hPh
  let S_idx : Finset (Fin P.verts.length) := Finset.univ.filter fun i ↦ P.verts[i.val]'i.isLt ∈ U_arc
  have hS_ne : S_idx.Nonempty := by
    rcases hex_arc with ⟨i, hi, hmem⟩
    exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩
  let i₀ : Fin P.verts.length := S_idx.max' hS_ne
  have hi₀_mem : P.verts[i₀.val]'i₀.isLt ∈ U_arc := (Finset.mem_filter.mp (Finset.max'_mem S_idx hS_ne)).2
  have hi₀_max : ∀ (j : ℕ) (hj : j < P.verts.length), i₀.val < j → P.verts[j]'hj ∉ U_arc := by
    intro j hj hlt hmem
    have hle := Finset.le_max' S_idx ⟨j, hj⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
    exact absurd hlt (not_lt.mpr hle)
  let vs := P.verts.drop i₀.val ++ [b]
  have hdrop_ne : P.verts.drop i₀.val ≠ [] := by
    simp [List.drop_eq_nil_iff, i₀.isLt]
  have hne : vs ≠ [] := by simp [vs]
  have hnd : vs.Nodup := List.nodup_append.mpr ⟨P.hnodup.drop, List.nodup_singleton _, fun x hx y hy hxy ↦ by
    simp at hy; subst hy; exact hb_not_P (List.mem_of_mem_drop (hxy ▸ hx))⟩
  have hstep : ∀ (j : ℕ) (hj : j + 1 < vs.length), H.adj (vs[j]'(by omega)) (pm (vs[j + 1]'hj)) := by
    intro j hj
    have hlen : vs.length = (P.verts.length - i₀.val) + 1 := by simp [vs]
    by_cases hlt : j + 1 < P.verts.length - i₀.val
    · simp only [vs, List.getElem_append_left (by simp; omega : j < (P.verts.drop i₀.val).length),
        List.getElem_append_left (by simp; omega : j + 1 < (P.verts.drop i₀.val).length), List.getElem_drop]
      have := P.hstep (i₀.val + j) (by omega)
      simpa [Nat.add_assoc] using this
    · have hj_eq : j = P.verts.length - i₀.val - 1 := by omega
      have h1 : vs[j]'(by omega) = u := by
        simp only [vs, List.getElem_append_left (by simp; omega : j < (P.verts.drop i₀.val).length), List.getElem_drop]
        rw [← hPl, DirPath.last, List.getLast_eq_getElem]; congr 1; omega
      have h2 : vs[j + 1]'hj = b := by
        simp only [vs, List.getElem_append_right (by simp; omega : (P.verts.drop i₀.val).length ≤ j + 1)]
        have : j + 1 - (P.verts.drop i₀.val).length = 0 := by simp; omega
        simp [this]
      rw [h1, h2, Equiv.apply_symm_apply]; exact hadj_uw
  refine ⟨⟨vs, hne, hnd, hstep⟩, ?_, ?_, ?_, ?_⟩
  · dsimp only [DirPath.head, vs]
    rw [List.head_append_of_ne_nil hdrop_ne, List.head_eq_getElem_zero, List.getElem_drop]
    simpa using hi₀_mem
  · dsimp only [DirPath.last, vs]; rw [List.getLast_append_singleton]; exact hb_target
  · simp only [vs, List.length_append, List.length_drop, List.length_singleton]; omega
  · intro v hv
    have hv_idx : ∃ (k : ℕ) (hk : k < vs.tail.dropLast.length), vs.tail.dropLast[k]'hk = v :=
      List.mem_iff_getElem.mp hv
    rcases hv_idx with ⟨k, hk, hvk⟩
    have hlen_td : vs.tail.dropLast.length = P.verts.length - i₀.val - 1 := by
      simp [vs, List.length_dropLast, List.length_tail]; omega
    have hveq : v = P.verts[i₀.val + (k + 1)]'(by omega) := by
      rw [← hvk, List.getElem_dropLast, List.getElem_tail]
      simp only [vs, List.getElem_append_left (by simp; omega : k + 1 < (P.verts.drop i₀.val).length), List.getElem_drop]
    have hnotA := hPavoid v (hveq ▸ List.getElem_mem _)
    refine ⟨?_, fun ht ↦ hnotA (Or.inl ht), fun hsk ↦ hnotA (Or.inr hsk)⟩
    rw [hveq]; exact hi₀_max (i₀.val + (k + 1)) (by omega) (by omega)

end Case6PureSameColor

end MathLean.Erdos151.D5.BicBoth

-- === Merged from hbicBoth_caseB_case6_part5.lean ===
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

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

section Case6PureSameColorMain

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- Dualized `mccuaig_lemma45_strict_xy` at `y = wF t` using `M.dual.mirror` and `pm.symm`:
given two strictly interior neighbors of `y` at `M.σ`-indices `1 ≤ k < l < m_y - 1` (starting from `d_y = (M.φ^[2 * t]) d₀`),
yields a `DirPath H pm` `R₁` from `uF s₁` (`1 ≤ s₁ < t`) to `((M.σ^[l]) d_y).1.1.1`
whose `R₁.verts.tail` is disjoint from `uF` and satisfies `2 ≤ R₁.verts.length`. -/
lemma exists_R1_from_y {H : BipGraph U W}
    (hHbr : H.IsBrace) (h4H : 4 ≤ Fintype.card U)
    (M : SphereBipMap H) (h2H : IsBip2Connected H)
    [Nonempty (U ⊕ W)] [Nonempty M.F]
    (x : U) (y : W) (F : M.F) (n : ℕ) (hn : 3 ≤ n) (d₀ : Dart H)
    (hd₀_face : M.faceOf d₀ = F) (hd₀_dir : d₀.dir = true)
    (hd₀_head : d₀.head = Sum.inl x)
    (hper : (M.φ^[2 * n]) d₀ = d₀)
    (hmin : ∀ r, 0 < r → r < 2 * n → (M.φ^[r]) d₀ ≠ d₀)
    (hsurj : ∀ d, M.faceOf d = F → ∃ r < 2 * n, (M.φ^[r]) d₀ = d)
    (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    (hpm_face : ∀ r : Fin n, pm ((M.φ^[2 * r.val]) d₀).1.1.1 = ((M.φ^[2 * r.val]) d₀).1.1.2)
    (t : ℕ) (ht2 : 2 ≤ t) (htn : t < n)
    (hy_eq : ((M.φ^[2 * t]) d₀).1.1.2 = y)
    (m_y : ℕ) (hm_y : 3 ≤ m_y)
    (hσy_per : (M.σ^[m_y]) ((M.φ^[2 * t]) d₀) = (M.φ^[2 * t]) d₀)
    (hσy_min : ∀ r, 0 < r → r < m_y → (M.σ^[r]) ((M.φ^[2 * t]) d₀) ≠ (M.φ^[2 * t]) d₀)
    (k_y l_y : ℕ) (hk : 1 ≤ k_y) (hkl : k_y < l_y) (hl : l_y + 1 < m_y) :
    ∃ (s₁ : ℕ) (hs1 : 1 ≤ s₁) (hs1_lt : s₁ < t) (R₁ : DirPath H pm),
      R₁.head = ((M.φ^[2 * s₁]) d₀).1.1.1 ∧
      R₁.last = ((M.σ^[l_y]) ((M.φ^[2 * t]) d₀)).1.1.1 ∧
      (∀ u ∈ R₁.verts.tail, ∀ r : Fin n, u ≠ ((M.φ^[2 * r.val]) d₀).1.1.1) := by
  classical
  let d_t : Dart H := (M.φ^[2 * t]) d₀
  have hdir_φ : ∀ d : Dart H, (M.φ d).dir = !d.dir := fun d ↦ by
    have ht : (M.φ d).tail = d.head := M.tail_φ d
    rcases hfd : M.φ d with ⟨⟨⟨u', w'⟩, b'⟩, _⟩
    rcases hd : d with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [hfd, hd] at ht
    cases b <;> cases b' <;> simp [Dart.tail, Dart.head, Dart.dir] at ht ⊢
  have hdir_iter : ∀ s : ℕ, ((M.φ^[s]) d₀).dir = if s % 2 = 0 then true else false := fun s ↦ by
    induction s with
    | zero => simp [hd₀_dir]
    | succ s ih =>
      rw [Function.iterate_succ_apply', hdir_φ, ih]
      by_cases h : s % 2 = 0
      · simp [h, Nat.add_mod]
      · have h1 : s % 2 = 1 := by omega
        simp [h, h1, Nat.add_mod]
  have hdt_dir : d_t.dir = true := by
    dsimp only [d_t]; rw [hdir_iter (2 * t)]; simp
  have hdt_face : M.faceOf d_t = F := by
    have hfi : ∀ s, M.faceOf ((M.φ^[s]) d₀) = F := fun s ↦ by
      induction s with | zero => exact hd₀_face | succ s ih => rw [Function.iterate_succ_apply', M.faceOf_φ, ih]
    exact hfi (2 * t)
  -- Build M' = M.dual.mirror on H.dual
  let dartEquiv : Dart H ≃ Dart H.dual :=
    { toFun := fun d ↦ ⟨((d.1.1.2, d.1.1.1), !d.1.2), d.2⟩
      invFun := fun d ↦ ⟨((d.1.1.2, d.1.1.1), !d.1.2), d.2⟩
      left_inv := fun d ↦ by ext <;> simp
      right_inv := fun d ↦ by ext <;> simp }
  let M' : SphereBipMap H.dual := BicWCaseB.SphereBipMap.mirror M.dual
  let d₀' : Dart H.dual := dartEquiv (Dart.rev d_t)
  have hd₀'_dir : d₀'.dir = true := by
    change !(!d_t.dir) = true; rw [hdt_dir]; rfl
  have hd₀'_head : d₀'.head = Sum.inl y := by
    have h1 : d₀'.1.1.1 = y := hy_eq
    rcases h : d₀' with ⟨⟨⟨w', u'⟩, b'⟩, _⟩
    rw [h] at hd₀'_dir h1
    simp [Dart.dir] at hd₀'_dir; subst hd₀'_dir
    simpa [Dart.head] using h1
  -- M.dual properties
  have hdual_σ : ∀ d : Dart H, M.dual.σ (dartEquiv d) = dartEquiv (M.σ d) := fun d ↦ by simp [SphereBipMap.dual, dartEquiv]
  have hdual_σ_symm : ∀ d : Dart H, M.dual.σ.symm (dartEquiv d) = dartEquiv (M.σ.symm d) := fun d ↦ by
    apply M.dual.σ.injective
    rw [Equiv.apply_symm_apply, hdual_σ, Equiv.apply_symm_apply]
  have hdual_rev : ∀ d : Dart H, Dart.rev (dartEquiv d) = dartEquiv (Dart.rev d) := fun d ↦ by
    ext <;> simp [dartEquiv, Dart.rev]
  have hdual_φ : ∀ d : Dart H, M.dual.φ (dartEquiv d) = dartEquiv (M.φ d) := fun d ↦ by
    change M.dual.σ (Dart.rev (dartEquiv d)) = dartEquiv (M.σ (Dart.rev d))
    rw [hdual_rev, hdual_σ]
  have hdual_φ_symm : ∀ d : Dart H, M.dual.φ.symm (dartEquiv d) = dartEquiv (M.φ.symm d) := fun d ↦ by
    apply M.dual.φ.injective
    rw [Equiv.apply_symm_apply, hdual_φ, Equiv.apply_symm_apply]
  have hM'_φ : ∀ d : Dart H, M'.φ (dartEquiv (Dart.rev d)) = dartEquiv (Dart.rev (M.φ.symm d)) := fun d ↦ by
    change M.dual.σ.symm (Dart.rev (dartEquiv (Dart.rev d))) = dartEquiv (Dart.rev (M.φ.symm d))
    rw [hdual_rev, Dart.rev_rev, hdual_σ_symm]
    -- M.σ.symm d = Dart.rev (M.φ.symm d) since M.φ (Dart.rev (M.σ.symm d)) = M.σ (M.σ.symm d) = d!
    have h1 : M.σ.symm d = Dart.rev (M.φ.symm d) := by
      have h2 : M.φ (Dart.rev (M.σ.symm d)) = d := by
        change M.σ (Dart.rev (Dart.rev (M.σ.symm d))) = d
        rw [Dart.rev_rev, Equiv.apply_symm_apply]
      have h3 : M.φ.symm d = Dart.rev (M.σ.symm d) := by
        apply M.φ.injective; rw [Equiv.apply_symm_apply, h2]
      rw [h3, Dart.rev_rev]
    rw [h1]
  have hM'_φ_iter : ∀ k : ℕ, ∀ d : Dart H,
      (M'.φ^[k]) (dartEquiv (Dart.rev d)) = dartEquiv (Dart.rev ((M.φ.symm^[k]) d)) := by
    intro k; induction k with
    | zero => intro d; rfl
    | succ k ih => intro d; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hM'_φ]
  have hφ_symm_iter : ∀ k : ℕ, k ≤ 2 * n → (M.φ.symm^[k]) d_t = (M.φ^[(2 * n + 2 * t - k) % (2 * n)]) d₀ := by
    intro k hk
    have hmod : ∀ a : ℕ, (M.φ^[a]) d₀ = (M.φ^[a % (2 * n)]) d₀ := by
      intro a
      have hdiv := Nat.div_add_mod a (2 * n)
      conv_lhs => rw [← hdiv]
      rw [Nat.add_comm, Function.iterate_add_apply]
      have hmul : ∀ q : ℕ, (M.φ^[2 * n * q]) d₀ = d₀ := fun q ↦ by
        induction q with
        | zero => rfl
        | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hper, ih]
      rw [hmul]
    have hinv : ∀ j : ℕ, (M.φ^[j]) ((M.φ.symm^[j]) d_t) = d_t := fun j ↦ by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply M.φ j, Function.iterate_succ_apply' M.φ.symm j, Equiv.apply_symm_apply, ih]
    apply (Equiv.Perm.iterate_eq_pow M.φ k ▸ (M.φ ^ k).injective)
    rw [hinv k, ← Function.iterate_add_apply]
    rw [hmod (k + (2 * n + 2 * t - k) % (2 * n))]
    have h1 : (k + (2 * n + 2 * t - k) % (2 * n)) % (2 * n) = (2 * t) % (2 * n) := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show k + (2 * n + 2 * t - k) = 2 * n + 2 * t by omega]
      rw [Nat.add_mod_left]
    rw [h1, ← hmod (2 * t)]
  have hM'_per : (M'.φ^[2 * n]) d₀' = d₀' := by
    dsimp only [d₀']
    rw [hM'_φ_iter (2 * n) d_t, hφ_symm_iter (2 * n) (le_refl _)]
    have : (2 * n + 2 * t - 2 * n) % (2 * n) = 2 * t := by rw [show 2 * n + 2 * t - 2 * n = 2 * t by omega]; exact Nat.mod_eq_of_lt (by omega)
    rw [this]
  have hM'_min : ∀ r, 0 < r → r < 2 * n → (M'.φ^[r]) d₀' ≠ d₀' := by
    intro r hr1 hr2 hEq
    dsimp only [d₀'] at hEq
    rw [hM'_φ_iter r d_t, hφ_symm_iter r (by omega)] at hEq
    have hEq' : (M.φ^[(2 * n + 2 * t - r) % (2 * n)]) d₀ = (M.φ^[2 * t]) d₀ :=
      by have h0 := congrArg Dart.rev (dartEquiv.injective hEq); simpa [Dart.rev_rev] using h0
    have hinv_r : (M.φ^[r]) ((M.φ^[(2 * n + 2 * t - r) % (2 * n)]) d₀) = (M.φ^[r]) ((M.φ^[2 * t]) d₀) :=
      congrArg (M.φ^[r]) hEq'
    -- Use hper + hmin
    have hmod : ∀ a : ℕ, (M.φ^[a]) d₀ = (M.φ^[a % (2 * n)]) d₀ := by
      intro a; conv_lhs => rw [← Nat.div_add_mod a (2 * n)]
      rw [Nat.add_comm, Function.iterate_add_apply]
      have hmul : ∀ q : ℕ, (M.φ^[2 * n * q]) d₀ = d₀ := fun q ↦ by
        induction q with | zero => rfl | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hper, ih]
      rw [hmul]
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at hinv_r
    rw [hmod] at hinv_r
    have h1 : (r + (2 * n + 2 * t - r) % (2 * n)) % (2 * n) = 2 * t := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show r + (2 * n + 2 * t - r) = 2 * n + 2 * t by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [h1] at hinv_r
    have h2 : (M.φ^[2 * t]) d₀ = (M.φ^[2 * t]) ((M.φ^[r]) d₀) := by
      rw [← Function.iterate_add_apply, Nat.add_comm]; exact hinv_r
    exact hmin r hr1 hr2 ((Equiv.Perm.iterate_eq_pow M.φ (2 * t) ▸ (M.φ ^ (2 * t)).injective) h2.symm)
  have hM'_face : M'.faceOf d₀' = F := by
    change M.faceOf (dartEquiv.symm (Dart.rev (dartEquiv (Dart.rev d_t)))) = F
    rw [hdual_rev, Dart.rev_rev, Equiv.symm_apply_apply]; exact hdt_face
  have hM'_surj : ∀ d, M'.faceOf d = F → ∃ r < 2 * n, (M'.φ^[r]) d₀' = d := by
    intro d hd
    have hface : M.faceOf (dartEquiv.symm (Dart.rev d)) = F := hd
    rcases hsurj _ hface with ⟨k, hk, hk_eq⟩
    let r := (2 * n + 2 * t - k) % (2 * n)
    refine ⟨r, Nat.mod_lt _ (by omega), ?_⟩
    dsimp only [d₀']
    rw [hM'_φ_iter r d_t, hφ_symm_iter r (le_of_lt (Nat.mod_lt _ (by omega)))]
    have h1 : (2 * n + 2 * t - r) % (2 * n) = k := by
      have hr_lt : r < 2 * n := Nat.mod_lt _ (by omega)
      have hsum : (r + k) % (2 * n) = (2 * t) % (2 * n) := by
        dsimp only [r]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show 2 * n + 2 * t - k + k = 2 * n + 2 * t by omega, Nat.add_mod_left]
      have h2 : (2 * n + 2 * t - r) % (2 * n) = (2 * n + 2 * t - r) % (2 * n) := rfl
      -- Compute directly by cases on k ≤ 2 * t
      by_cases hkt : k ≤ 2 * t
      · have hr_val : r = 2 * t - k := by
          dsimp only [r]; rw [show 2 * n + 2 * t - k = 2 * n + (2 * t - k) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hr_val, show 2 * n + 2 * t - (2 * t - k) = 2 * n + k by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt hk]
      · have hr_val : r = 2 * n + 2 * t - k := by
          dsimp only [r]; exact Nat.mod_eq_of_lt (by omega)
        rw [hr_val, show 2 * n + 2 * t - (2 * n + 2 * t - k) = k by omega, Nat.mod_eq_of_lt hk]
    rw [h1, hk_eq, ← hdual_rev, Equiv.apply_symm_apply, Dart.rev_rev]
  -- Check pm.symm fits F in M'!
  have hpm_dual : ∀ w, H.dual.adj w (pm.symm w) := fun w ↦ by
    change H.adj (pm.symm w) w; simpa [Equiv.apply_symm_apply] using hpm (pm.symm w)
  have hpm_face' : ∀ r : Fin n, pm.symm ((M'.φ^[2 * r.val]) d₀').1.1.1 = ((M'.φ^[2 * r.val]) d₀').1.1.2 := by
    intro r
    dsimp only [d₀']
    rw [hM'_φ_iter (2 * r.val) d_t, hφ_symm_iter (2 * r.val) (by omega)]
    have heven : (2 * n + 2 * t - 2 * r.val) % (2 * n) = 2 * ((n + t - r.val) % n) := by
      have : 2 * n + 2 * t - 2 * r.val = 2 * (n + t - r.val) := by omega
      rw [this, Nat.mul_mod_mul_left]
    rw [heven]
    let r' : Fin n := ⟨(n + t - r.val) % n, Nat.mod_lt _ (by omega)⟩
    have h1 := hpm_face r'
    change pm.symm ((M.φ^[2 * r'.val]) d₀).1.1.2 = ((M.φ^[2 * r'.val]) d₀).1.1.1
    rw [← h1, Equiv.symm_apply_apply]
  -- M'.σ orbit at y starting from M'.φ d₀':
  -- Note M'.σ = M.dual.σ.symm, and M'.φ d₀' = dartEquiv (Dart.rev (M.φ.symm d_t)) = dartEquiv (M.σ.symm d_t)!
  have hM'_φ_d0 : M'.φ d₀' = dartEquiv (M.σ.symm d_t) := by
    dsimp only [d₀']; rw [hM'_φ]
    have h1 : Dart.rev (M.φ.symm d_t) = M.σ.symm d_t := by
      have h2 : M.φ (Dart.rev (M.σ.symm d_t)) = d_t := by
        change M.σ (Dart.rev (Dart.rev (M.σ.symm d_t))) = d_t
        rw [Dart.rev_rev, Equiv.apply_symm_apply]
      have h3 : M.φ.symm d_t = Dart.rev (M.σ.symm d_t) := by
        apply M.φ.injective; rw [Equiv.apply_symm_apply, h2]
      rw [h3, Dart.rev_rev]
    rw [h1]
  have hM'_σ_iter : ∀ r : ℕ, (M'.σ^[r]) (M'.φ d₀') = dartEquiv ((M.σ.symm^[r + 1]) d_t) := by
    intro r; induction r with
    | zero => simpa using hM'_φ_d0
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih]
      change M.dual.σ.symm (dartEquiv ((M.σ.symm^[r + 1]) d_t)) = dartEquiv ((M.σ.symm^[r + 2]) d_t)
      rw [hdual_σ_symm, ← Function.iterate_succ_apply' M.σ.symm (r + 1) d_t]
  have hσ_symm_eq : ∀ r ≤ m_y, (M.σ.symm^[r]) d_t = (M.σ^[m_y - r]) d_t := by
    intro r hr
    have hinv : ∀ j, (M.σ^[j]) ((M.σ.symm^[j]) d_t) = d_t := fun j ↦ by
      induction j with | zero => rfl | succ j ih => rw [Function.iterate_succ_apply M.σ j, Function.iterate_succ_apply' M.σ.symm j, Equiv.apply_symm_apply, ih]
    apply (Equiv.Perm.iterate_eq_pow M.σ r ▸ (M.σ ^ r).injective)
    rw [hinv r, ← Function.iterate_add_apply, show r + (m_y - r) = m_y by omega, hσy_per]
  have hM'_σ_per : (M'.σ^[m_y]) (M'.φ d₀') = M'.φ d₀' := by
    rw [hM'_σ_iter m_y, hM'_φ_d0]
    congr 1
    rw [Function.iterate_succ_apply' M.σ.symm m_y d_t, hσ_symm_eq m_y (le_refl _)]
    simp
  have hM'_σ_min : ∀ r, 0 < r → r < m_y → (M'.σ^[r]) (M'.φ d₀') ≠ M'.φ d₀' := by
    intro r hr1 hr2 hEq
    rw [hM'_σ_iter r, hM'_φ_d0] at hEq
    have h1 := dartEquiv.injective hEq
    rw [Function.iterate_succ_apply' M.σ.symm r d_t] at h1
    have h2 : (M.σ.symm^[r]) d_t = d_t := M.σ.symm.injective h1
    rw [hσ_symm_eq r (by omega)] at h2
    exact hσy_min (m_y - r) (by omega) (by omega) h2
  -- Dual graph properties
  have hHbr_d : H.dual.IsBrace := isBrace_dual hHbr
  have h4H_d : 4 ≤ Fintype.card W := by rw [← hHbr.1]; exact h4H
  have hsh_d : StrictHall H.dual := strictHall_of_isBrace hHbr_d h4H_d
  have h2H_d : IsBip2Connected H.dual := isBip2Connected_of_strictHall hsh_d (by omega)
  haveI : Nonempty (W ⊕ U) := ⟨Sum.inl y⟩
  haveI : Nonempty M'.F := ⟨F⟩
  -- Apply mccuaig_lemma45_strict_xy on M' with i' = m_y - 1 - l_y, j' = m_y - 1 - k_y!
  let i' := m_y - 1 - l_y
  let j' := m_y - 1 - k_y
  obtain ⟨q_y, p_y, hqy1, hqyt, _, _, P1_d, _, hP1h, hP1l, _, _, hP1_dl, _, _⟩ :=
    mccuaig_lemma45_strict_xy hHbr_d h4H_d M' h2H_d y F n hn d₀' hM'_face hd₀'_dir hd₀'_head
      hM'_per hM'_min hM'_surj m_y hm_y hM'_σ_per hM'_σ_min pm.symm hpm_dual hpm_face'
      t ht2 htn i' j' (by omega) (by omega) (by omega)
  -- Reverse P1_d into R₁ : DirPath H pm!
  obtain ⟨R₁, hR1_vs, hR1_h, hR1_l⟩ := dirPath_rev_dual pm P1_d
  -- Compute R₁.head and R₁.last:
  have hP1l_eq : pm.symm P1_d.last = ((M.φ^[2 * (t - q_y)]) d₀).1.1.1 := by
    rw [hP1l]
    dsimp only [d₀']
    rw [hM'_φ_iter (2 * q_y) d_t, hφ_symm_iter (2 * q_y) (by omega)]
    have h1 : (2 * n + 2 * t - 2 * q_y) % (2 * n) = 2 * (t - q_y) := by
      rw [show 2 * n + 2 * t - 2 * q_y = 2 * n + 2 * (t - q_y) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    change pm.symm ((M.φ^[2 * (t - q_y)]) d₀).1.1.2 = ((M.φ^[2 * (t - q_y)]) d₀).1.1.1
    have hf := hpm_face ⟨t - q_y, by omega⟩
    dsimp only at hf; rw [← hf, Equiv.symm_apply_apply]
  have hP1h_eq : pm.symm P1_d.head = ((M.σ^[l_y]) d_t).1.1.1 := by
    rw [hP1h]; simp only [Equiv.symm_symm, Equiv.symm_apply_apply]; rw [hM'_σ_iter i', hσ_symm_eq (i' + 1) (by omega)]
    have : m_y - (i' + 1) = l_y := by omega
    rw [this]; rfl
  -- Check R₁.verts.tail disjoint from uF:
  -- R₁.verts.tail = ((P1_d.verts.map pm.symm).reverse).tail = (P1_d.verts.dropLast.map pm.symm).reverse!
  have hR1_tail_eq : R₁.verts.tail = (P1_d.verts.dropLast.map pm.symm).reverse := by
    rw [hR1_vs, List.tail_reverse, List.map_dropLast]
  have hR1_disj : ∀ u ∈ R₁.verts.tail, ∀ r : Fin n, u ≠ ((M.φ^[2 * r.val]) d₀).1.1.1 := by
    intro u hu r heq
    rw [hR1_tail_eq, List.mem_reverse, List.mem_map] at hu
    rcases hu with ⟨w, hw_dl, rfl⟩
    let r' : Fin n := ⟨(n + t - r.val) % n, Nat.mod_lt _ (by omega)⟩
    have hcontra := hP1_dl w hw_dl r'
    apply hcontra
    dsimp only [d₀']
    rw [hM'_φ_iter (2 * r'.val) d_t, hφ_symm_iter (2 * r'.val) (by omega)]
    have hmod_r : (2 * n + 2 * t - 2 * r'.val) % (2 * n) = 2 * r.val := by
      have : (n + t - r'.val) % n = r.val := by
        dsimp only [r']
        by_cases hrt : r.val ≤ t
        · have hr' : (n + t - r.val) % n = t - r.val := by
            rw [show n + t - r.val = n + (t - r.val) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hr', show n + t - (t - r.val) = n + r.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt r.isLt]
        · have hr' : (n + t - r.val) % n = n + t - r.val := Nat.mod_eq_of_lt (by omega)
          rw [hr', show n + t - (n + t - r.val) = r.val by omega, Nat.mod_eq_of_lt r.isLt]
      rw [show 2 * n + 2 * t - 2 * r'.val = 2 * (n + t - r'.val) by omega,
        Nat.mul_mod_mul_left, this]
    rw [hmod_r]
    change w = ((M.φ^[2 * r.val]) d₀).1.1.2
    have hf := hpm_face r
    rw [← hf, ← heq, Equiv.apply_symm_apply]
  exact ⟨t - q_y, by omega, by omega, R₁, hR1_h.trans hP1l_eq, hR1_l.trans hP1h_eq, hR1_disj⟩

end Case6PureSameColorMain

end MathLean.Erdos151.D5.BicBoth
