module

public import MathLean.Erdos151.D5.BicBoth_Case7_Part1

@[expose] public section
-- === Merged from hbicBoth_caseB_case7_part6.lean ===
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000

/-!
# D5 Case B — Case 7 Part 6: Subcase 7.4 Connected Case (McCuaig p. 71, Fig 39c)

This module proves:
1. `exists_pm_with_two_edges`: 2-extendibility of a brace (`4 ≤ |U|`).
2. `strictHall_K_of_case7_unique`: `K = H - {z_i, x, y, w_k}` satisfies `StrictHall K`
   when `K` is connected (or else `G` has an `H37c`, contradicting `hpf`).
3. `hbicBoth_case7_unique_connected`: McCuaig p. 71 (minimal `(pm_K, R, S)` → `case7_obs1`
   or `not_pfaffian_bicBoth_H37c` → `False`).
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

section Case7Part6

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-! ### Part 1: 2-Extendibility of a Brace & `StrictHall K` -/

lemma exists_pm_with_two_edges {H : BipGraph U W} (hHbr : H.IsBrace) (h4 : 4 ≤ Fintype.card U)
    (u₁ u₂ : U) (w₁ w₂ : W) (hu : u₁ ≠ u₂) (hw : w₁ ≠ w₂)
    (h1 : H.adj u₁ w₁) (h2 : H.adj u₂ w₂) :
    ∃ pm : U ≃ W, (∀ u, H.adj u (pm u)) ∧ pm u₁ = w₁ ∧ pm u₂ = w₂ := by
  classical
  let U' := {u : U // u ≠ u₁ ∧ u ≠ u₂}
  let W' := {w : W // w ≠ w₁ ∧ w ≠ w₂}
  have hcard : Fintype.card U' = Fintype.card W' := by
    have hU' : Fintype.card U' = Fintype.card U - 2 := by
      have h1' : (Finset.univ.filter (fun u : U ↦ u ≠ u₁ ∧ u ≠ u₂)) = Finset.univ \ {u₁, u₂} := by
        ext u; simp [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      rw [Fintype.card_subtype, h1', Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Finset.card_pair hu]
    have hW' : Fintype.card W' = Fintype.card W - 2 := by
      have h1' : (Finset.univ.filter (fun w : W ↦ w ≠ w₁ ∧ w ≠ w₂)) = Finset.univ \ {w₁, w₂} := by
        ext w; simp [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      rw [Fintype.card_subtype, h1', Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Finset.card_pair hw]
    have hUW := hHbr.1
    omega
  -- Hall's marriage condition on H - {u₁, u₂, w₁, w₂}
  let t : U' → Finset W' := fun u ↦ Finset.univ.filter (fun w : W' ↦ H.adj u.1 w.1)
  have hhall : ∀ s : Finset U', s.card ≤ (s.biUnion t).card := by
    intro s
    by_cases hs : s.Nonempty
    · let sU : Finset U := s.image Subtype.val
      have hsU_card : sU.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
      have hsU_ne : sU.Nonempty := hs.image _
      have hsU_le : sU.card + 2 ≤ Fintype.card U := by
        have hdisj : Disjoint sU {u₁, u₂} := Finset.disjoint_left.mpr fun u hu huS ↦ by
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at huS
          rcases huS with h | h; exact a.2.1 h; exact a.2.2 h
        have hle := Finset.card_le_univ (sU ∪ {u₁, u₂})
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hu] at hle
        exact hle
      have hN : sU.card + 2 ≤ (nbrU H sU).card := hHbr.2 sU hsU_ne hsU_le
      have hsub : nbrU H sU ⊆ (s.biUnion t).image Subtype.val ∪ {w₁, w₂} := by
        intro w hw
        simp only [nbrU, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        obtain ⟨u, hu, hadj⟩ := hw
        obtain ⟨a, has, rfl⟩ := Finset.mem_image.mp hu
        rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        by_cases hw1 : w = w₁
        · exact Or.inr (Or.inl hw1)
        · by_cases hw2 : w = w₂
          · exact Or.inr (Or.inr hw2)
          · left
            refine Finset.mem_image.mpr ⟨⟨w, hw1, hw2⟩, Finset.mem_biUnion.mpr ⟨a, has, ?_⟩, rfl⟩
            simp [t, hadj]
      have hle2 : (nbrU H sU).card ≤ (s.biUnion t).card + 2 := by
        calc (nbrU H sU).card
            ≤ ((s.biUnion t).image Subtype.val ∪ {w₁, w₂}).card := Finset.card_le_card hsub
          _ ≤ ((s.biUnion t).image Subtype.val).card + ({w₁, w₂} : Finset W).card :=
              Finset.card_union_le _ _
          _ = (s.biUnion t).card + 2 := by
              rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_pair hw]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp
  obtain ⟨f, hfinj, hfad⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard⟩
  let e' : U' ≃ W' := Equiv.ofBijective f hf_bij
  let pmU : U → W := fun u ↦
    if h1' : u = u₁ then w₁
    else if h2' : u = u₂ then w₂
    else (e' ⟨u, h1', h2'⟩).1
  let pmW : W → U := fun w ↦
    if h1' : w = w₁ then u₁
    else if h2' : w = w₂ then u₂
    else (e'.symm ⟨w, h1', h2'⟩).1
  have hleft : ∀ u, pmW (pmU u) = u := by
    intro u; dsimp only [pmU, pmW]
    by_cases h1' : u = u₁
    · simp [h1']
    · by_cases h2' : u = u₂
      · rw [dite_eq_right h1', dite_eq_left h2', dite_eq_right hw.symm, dite_eq_left rfl]; exact h2'.symm
      · have he := (e' ⟨u, h1', h2'⟩).2
        simp [h1', h2', he.1, he.2]
  have hright : ∀ w, pmU (pmW w) = w := by
    intro w; dsimp only [pmU, pmW]
    by_cases h1' : w = w₁
    · simp [h1']
    · by_cases h2' : w = w₂
      · rw [dite_eq_right h1', dite_eq_left h2', dite_eq_right hu.symm, dite_eq_left rfl]; exact h2'.symm
      · have he := (e'.symm ⟨w, h1', h2'⟩).2
        simp [h1', h2', he.1, he.2]
  refine ⟨⟨pmU, pmW, hleft, hright⟩, fun u ↦ ?_, by simp [pmU], by simp [pmU, hu.symm]⟩
  change H.adj u (pmU u)
  dsimp only [pmU]
  by_cases h1' : u = u₁
  · subst h1'; rw [dite_eq_left rfl]; exact h1
  · by_cases h2' : u = u₂
    · subst h2'; rw [dite_eq_right h1', dite_eq_left rfl]; exact h2
    · rw [dite_eq_right h1', dite_eq_right h2']
      have := hfad ⟨u, h1', h2'⟩
      simpa [t, e'] using this

/-- **McCuaig p. 71 (1-extendibility / `StrictHall` of `K = H - {z_i, x, y, w_k}`):**
If `K` is connected and `z_i` (resp. `w_k`) is the unique `x₁`-neighbor (resp. `y₁`-neighbor),
then `StrictHall K` holds! -/
theorem strictHall_K_of_case7_unique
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
    (hK_conn : IsBipConnected (case7SubgraphK hdegW hdegU z_i w_k)) :
    StrictHall (case7SubgraphK hdegW hdegU z_i w_k) := by
  classical
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  let K := case7SubgraphK hdegW hdegU z_i w_k
  have h4H : 4 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    bicBoth_card_U_ge_four h5 hGbr hpf hadj hdegW hdegU hHbr
  have hxy_H : H.adj x y := by
    have h1 : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj x.1 w₁ := by
      simp only [bicontractW, deleteEdge, x, ↓reduceIte]; left; exact ⟨hu1w1, fun h ↦ w₁.2 h.2⟩
    simpa [H, bicBothGraph, bicontractU, bicontractW, BipGraph.dual, y] using Or.inl h1
  have hxzi_H : H.adj x z_i := by
    have h1 : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj x.1 z_i.1 := by
      simp only [bicontractW, deleteEdge, x, ↓reduceIte]; left; exact ⟨hzi_adj, fun h ↦ z_i.1.2 h.2⟩
    have hne : z_i.1 ≠ w₁ := fun h ↦ hzi_ne (Subtype.ext h)
    simpa [H, bicBothGraph, bicontractU, bicontractW, BipGraph.dual, hne] using h1
  have hwky_H : H.adj w_k y := by
    have hu1_ne : w_k.1.1 ≠ u₁ := fun h ↦ hwk_ne (Subtype.ext (Subtype.ext h))
    have h1 : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj w_k.1 w₁ := by
      simp only [bicontractW, deleteEdge, hu1_ne, ↓reduceIte]; exact ⟨hwk_adj, fun h ↦ w₁.2 h.2⟩
    simpa [H, bicBothGraph, bicontractU, bicontractW, BipGraph.dual, y] using Or.inl h1
  -- Helper: any x-neighbor w ≠ y, z_i is an x₂-neighbor; any y-neighbor u ≠ x, w_k is a y₂-neighbor
  have hx_col2 : ∀ w : {w : {w : W // w ≠ w₀} // w ≠ w₂}, w ≠ y → w ≠ z_i → H.adj x w → G.adj u₂ w.1.1 := by
    intro w hwy hwzi hxw
    have hw1 : w.1 ≠ w₁ := fun h ↦ hwy (Subtype.ext h)
    simp only [H, bicontractU, bicontractW, BipGraph.dual, deleteEdge, x, hw1, ↓reduceIte] at hxw
    rcases hxw with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact absurd h1 (hzi_unique w hwy hwzi)
    · exact h2
  have hy_col2 : ∀ u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}, u ≠ x → u ≠ w_k → H.adj u y → G.adj u.1.1 w₂.1 := by
    intro u hux huwk huy
    have hu1 : u.1.1 ≠ u₁ := fun h ↦ hux (Subtype.ext (Subtype.ext h))
    simp only [H, bicontractU, bicontractW, BipGraph.dual, deleteEdge, y, hu1, ↓reduceIte] at huy
    rcases huy with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact absurd h1 (hwk_unique u hux huwk)
    · exact h2
  -- Step 1: Every edge (w_e, z_e) of K lies in a perfect matching of K!
  have hedge_pm : ∀ (w_e : {u // u ≠ x ∧ u ≠ w_k}) (z_e : {w // w ≠ y ∧ w ≠ z_i}),
      K.adj w_e z_e → ∃ pmK : {u // u ≠ x ∧ u ≠ w_k} ≃ {w // w ≠ y ∧ w ≠ z_i},
        (∀ u, K.adj u (pmK u)) ∧ pmK w_e = z_e := by
    intro w_e z_e hadj_e
    -- Helper: restrict any PM M of H with M x = z_i, M w_k = y, M w_e.1 = z_e.1 to K!
    have hrestrict : ∀ (M : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ≃ {w : {w : W // w ≠ w₀} // w ≠ w₂}),
        (∀ u, H.adj u (M u)) → M x = z_i → M w_k = y → M w_e.1 = z_e.1 →
        ∃ pmK : {u // u ≠ x ∧ u ≠ w_k} ≃ {w // w ≠ y ∧ w ≠ z_i},
          (∀ u, K.adj u (pmK u)) ∧ pmK w_e = z_e := by
      intro M hM hMx hMwk hMe
      have hM_mem : ∀ u : {u // u ≠ x ∧ u ≠ w_k}, M u.1 ≠ y ∧ M u.1 ≠ z_i := fun u ↦
        ⟨fun h ↦ u.2.2 (M.injective (h.trans hMwk.symm)), fun h ↦ u.2.1 (M.injective (h.trans hMx.symm))⟩
      have hMsym_mem : ∀ w : {w // w ≠ y ∧ w ≠ z_i}, M.symm w.1 ≠ x ∧ M.symm w.1 ≠ w_k := fun w ↦
        ⟨fun h ↦ w.2.2 (by rw [← M.apply_symm_apply w.1, h, hMx]),
         fun h ↦ w.2.1 (by rw [← M.apply_symm_apply w.1, h, hMwk])⟩
      refine ⟨⟨fun u ↦ ⟨M u.1, hM_mem u⟩, fun w ↦ ⟨M.symm w.1, hMsym_mem w⟩,
        fun u ↦ Subtype.ext (M.symm_apply_apply u.1), fun w ↦ Subtype.ext (M.apply_symm_apply w.1)⟩,
        fun u ↦ hM u.1, Subtype.ext hMe⟩
    obtain ⟨M₁, hM₁, hM₁e, hM₁x⟩ :=
      exists_pm_with_two_edges hHbr h4H w_e.1 x z_e.1 z_i w_e.2.1 z_e.2.2 hadj_e hxzi_H
    obtain ⟨M₂, hM₂, hM₂e, hM₂wk⟩ :=
      exists_pm_with_two_edges hHbr h4H w_e.1 w_k z_e.1 y w_e.2.2 z_e.2.1 hadj_e hwky_H
    by_cases h1 : M₁ w_k = y
    · exact hrestrict M₁ hM₁ hM₁x h1 hM₁e
    by_cases h2 : M₂ x = z_i
    · exact hrestrict M₂ hM₂ h2 hM₂wk hM₂e
    let π : Equiv.Perm {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := M₁.trans M₂.symm
    have hπ_we : π w_e.1 = w_e.1 := by simp [π, hM₁e, ← hM₂e]
    by_cases horb : ∃ t : ℕ, (π^[t]) x = w_k
    · -- x and w_k are in the same cycle of π → build H37c → False!
      exfalso
      obtain ⟨L, hL_pos, hL_per, hL_min⟩ := exists_min_period_perm π x
      have hpow : ∀ m, (π^[m]) x = (π^[m % L]) x := by
        intro m
        have hdiv := Nat.div_add_mod m L
        conv_lhs => rw [← hdiv, Nat.add_comm, Function.iterate_add_apply]
        clear hdiv
        suffices h : (π^[L * (m / L)]) x = x by rw [h]
        induction (m / L) with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hL_per]; exact ih
      obtain ⟨t₀, ht₀⟩ := horb
      let t := t₀ % L
      have ht_lt : t < L := Nat.mod_lt t₀ hL_pos
      have ht_eq : (π^[t]) x = w_k := by rw [← hpow t₀, ht₀]
      have ht_pos : 0 < t := by
        by_contra h0
        have : t = 0 := by omega
        rw [this] at ht_eq; exact hwk_ne.symm ht_eq
      have ht_ge2 : 2 ≤ t := by
        by_contra hlt
        have ht1 : t = 1 := by omega
        rw [ht1] at ht_eq
        have : M₁ x = M₂ w_k := by
          have := congrArg M₂ ht_eq
          simpa [π] using this
        rw [hM₁x, hM₂wk] at this
        exact hzi_ne this
      let uC : ℕ → {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := fun r ↦ (π^[r]) x
      have huC_inj : ∀ a b, a < L → b < L → uC a = uC b → a = b := by
        intro a b ha hb hab
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · apply hL_min (b - a) (by omega) (by omega)
          apply (π ^ a).injective
          change (π^[a]) ((π^[b - a]) x) = (π^[a]) x
          rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]; exact hab.symm
        · apply hL_min (a - b) (by omega) (by omega)
          apply (π ^ b).injective
          change (π^[b]) ((π^[a - b]) x) = (π^[b]) x
          rw [← Function.iterate_add_apply, show b + (a - b) = a by omega]; exact hab
      have hM12_step : ∀ r, M₁ (uC r) = M₂ (uC (r + 1)) := fun r ↦ by
        dsimp only [uC]; rw [Function.iterate_succ_apply']
        simp [π]
      -- Define pm on H: pm x = y, pm (uC r) = M₂ (uC r) for 1 ≤ r < t, pm u = M₁ u otherwise!
      let inArc1 : Finset {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
        Finset.univ.filter (fun u ↦ ∃ r, 1 ≤ r ∧ r < t ∧ u = uC r)
      let pmU : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} → {w : {w : W // w ≠ w₀} // w ≠ w₂} := fun u ↦
        if u = x then y
        else if u ∈ inArc1 then M₂ u
        else M₁ u
      have hpm_adj : ∀ u, H.adj u (pmU u) := fun u ↦ by
        dsimp only [pmU]
        split_ifs with hux huA
        · rw [hux]; exact hxy_H
        · exact hM₂ u
        · exact hM₁ u
      have hpm_inj : Function.Injective pmU := by
        intro a b hab
        dsimp only [pmU] at hab
        have hM1_not_y : ∀ u, u ∉ inArc1 → u ≠ x → M₁ u ≠ y := fun u huA hux hMy ↦ by
          have : M₂ (π u) = y := by simpa [π] using hMy
          have hπu : π u = w_k := M₂.injective (this.trans hM₂wk.symm)
          have hπeq : π u = π (uC (t - 1)) := by
            rw [hπu]; dsimp only [uC]
            rw [← Function.iterate_succ_apply' π (t - 1), show (t - 1).succ = t by omega, ht_eq]
          have hu_eq : u = uC (t - 1) := π.injective hπeq
          exact huA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, t - 1, by omega, by omega, hu_eq⟩)
        have hM2_not_y : ∀ u ∈ inArc1, M₂ u ≠ y := fun u huA hMy ↦ by
          obtain ⟨r, hr1, hr2, rfl⟩ := (Finset.mem_filter.mp huA).2
          have : uC r = uC t := (M₂.injective (hMy.trans hM₂wk.symm)).trans ht_eq.symm
          exact absurd (huC_inj r t (by omega) ht_lt this) (by omega)
        have hM2_ne_M1 : ∀ u ∈ inArc1, ∀ v, v ≠ x → v ∉ inArc1 → M₂ u ≠ M₁ v := fun u huA v hvx hvA hEq ↦ by
          obtain ⟨r, hr1, hr2, rfl⟩ := (Finset.mem_filter.mp huA).2
          have hπv : π v = uC r := by
            have := congrArg M₂.symm hEq
            simpa [π] using this.symm
          have hπeq : π v = π (uC (r - 1)) := by
            rw [hπv]; dsimp only [uC]
            rw [← Function.iterate_succ_apply' π (r - 1), show (r - 1).succ = r by omega]
          have hv_eq : v = uC (r - 1) := π.injective hπeq
          by_cases hr1' : r = 1
          · rw [hr1'] at hv_eq; exact hvx hv_eq
          · exact hvA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r - 1, by omega, by omega, hv_eq⟩)
        by_cases hax : a = x
        · rw [ite_eq_left hax] at hab
          by_cases hbx : b = x
          · exact hax.trans hbx.symm
          · rw [ite_eq_right hbx] at hab
            by_cases hbA : b ∈ inArc1
            · rw [ite_eq_left hbA] at hab; exact absurd hab.symm (hM2_not_y b hbA)
            · rw [ite_eq_right hbA] at hab; exact absurd hab.symm (hM1_not_y b hbA hbx)
        · rw [ite_eq_right hax] at hab
          by_cases hbx : b = x
          · rw [ite_eq_left hbx] at hab
            by_cases haA : a ∈ inArc1
            · rw [ite_eq_left haA] at hab; exact absurd hab (hM2_not_y a haA)
            · rw [ite_eq_right haA] at hab; exact absurd hab (hM1_not_y a haA hax)
          · rw [ite_eq_right hbx] at hab
            by_cases haA : a ∈ inArc1 <;> by_cases hbA : b ∈ inArc1
            · rw [ite_eq_left haA, ite_eq_left hbA] at hab; exact M₂.injective hab
            · rw [ite_eq_left haA, ite_eq_right hbA] at hab; exact absurd hab (hM2_ne_M1 a haA b hbx hbA)
            · rw [ite_eq_right haA, ite_eq_left hbA] at hab; exact absurd hab.symm (hM2_ne_M1 b hbA a hax haA)
            · rw [ite_eq_right haA, ite_eq_right hbA] at hab; exact M₁.injective hab
      have hpm_bij : Function.Bijective pmU :=
        (Fintype.bijective_iff_injective_and_card pmU).mpr ⟨hpm_inj, hHbr.1⟩
      let pm := Equiv.ofBijective pmU hpm_bij
      have hpm_xy : pm x = y := by simp [pm, pmU]
      -- Build P = [uC 1, ..., uC (t - 1)] (x1 → y2) and Q = [uC (L - 1), ..., uC t] (x2 → y1)!
      let P_verts := (List.range (t - 1)).map (fun r ↦ uC (r + 1))
      have hP_len : P_verts.length = t - 1 := by simp [P_verts]
      have hP_ne : P_verts ≠ [] := by
        intro h; have h1 : P_verts.length = 0 := by rw [h]; rfl
        rw [hP_len] at h1; omega
      have hP_nd : P_verts.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro ⟨a, ha⟩ ⟨b, hb⟩ hab
        dsimp only at hab; simp only [P_verts, List.getElem_map, List.getElem_range] at hab
        have heq : a + 1 = b + 1 := huC_inj (a + 1) (b + 1) (by rw [hP_len] at ha; omega) (by rw [hP_len] at hb; omega) hab
        exact Fin.ext (show a = b by omega)
      have hP_inArc1 : ∀ r, 1 ≤ r → r < t → pm (uC r) = M₂ (uC r) := fun r hr1 hr2 ↦ by
        have hne : uC r ≠ x := fun h ↦ absurd (huC_inj r 0 (by omega) hL_pos h) (by omega)
        have hmem : uC r ∈ inArc1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hr1, hr2, rfl⟩
        simp [pm, pmU, hne, hmem]
      have hP_step : ∀ i (hi : i + 1 < P_verts.length),
          H.adj (P_verts[i]'(by omega)) (pm (P_verts[i + 1]'hi)) := by
        intro i hi
        simp only [P_verts, List.getElem_map, List.getElem_range]
        rw [hP_inArc1 (i + 1 + 1) (by omega) (by rw [hP_len] at hi; omega), ← hM12_step (i + 1)]
        exact hM₁ (uC (i + 1))
      let P : DirPath H pm := ⟨P_verts, hP_ne, hP_nd, hP_step⟩
      let Q_verts := (List.range (L - t)).map (fun r ↦ uC (L - 1 - r))
      have hQ_len : Q_verts.length = L - t := by simp [Q_verts]
      have hQ_ne : Q_verts ≠ [] := by
        intro h; have h1 : Q_verts.length = 0 := by rw [h]; rfl
        rw [hQ_len] at h1; omega
      have hQ_nd : Q_verts.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro ⟨a, ha⟩ ⟨b, hb⟩ hab
        dsimp only at hab; simp only [Q_verts, List.getElem_map, List.getElem_range] at hab
        have heq : L - 1 - a = L - 1 - b := huC_inj (L - 1 - a) (L - 1 - b) (by rw [hQ_len] at ha; omega) (by rw [hQ_len] at hb; omega) hab
        exact Fin.ext (show a = b by rw [hQ_len] at ha hb; omega)
      have hQ_notArc1 : ∀ r, t ≤ r → r < L → pm (uC r) = M₁ (uC r) := fun r hr1 hr2 ↦ by
        have hne : uC r ≠ x := fun h ↦ absurd (huC_inj r 0 hr2 hL_pos h) (by omega)
        have hnot : uC r ∉ inArc1 := fun hm ↦ by
          obtain ⟨s, hs1, hs2, hs⟩ := (Finset.mem_filter.mp hm).2
          exact absurd (huC_inj r s hr2 (by omega) hs) (by omega)
        simp [pm, pmU, hne, hnot]
      have hQ_step : ∀ i (hi : i + 1 < Q_verts.length),
          H.adj (Q_verts[i]'(by omega)) (pm (Q_verts[i + 1]'hi)) := by
        intro i hi
        simp only [Q_verts, List.getElem_map, List.getElem_range]
        rw [hQ_notArc1 (L - 1 - (i + 1)) (by rw [hQ_len] at hi; omega) (by omega), hM12_step (L - 1 - (i + 1))]
        rw [show L - 1 - (i + 1) + 1 = L - 1 - i by rw [hQ_len] at hi; omega]
        exact hM₂ (uC (L - 1 - i))
      let Q : DirPath H pm := ⟨Q_verts, hQ_ne, hQ_nd, hQ_step⟩
      have hP_nox : x ∉ P.verts := by
        intro hx; obtain ⟨r, hr, hrx⟩ := List.mem_map.mp hx
        rw [List.mem_range] at hr
        exact absurd (huC_inj (r + 1) 0 (by omega) hL_pos hrx) (by omega)
      have hQ_nox : x ∉ Q.verts := by
        intro hx; obtain ⟨r, hr, hrx⟩ := List.mem_map.mp hx
        rw [List.mem_range] at hr
        exact absurd (huC_inj (L - 1 - r) 0 (by omega) hL_pos hrx) (by omega)
      have hPQ_disj : ∀ u, u ∈ P.verts → u ∉ Q.verts := by
        intro u huP huQ
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp huP
        obtain ⟨b, hb, hab⟩ := List.mem_map.mp huQ
        rw [List.mem_range] at ha hb
        have := huC_inj (L - 1 - b) (a + 1) (by omega) (by omega) hab
        omega
      have hPh : pm P.head = z_i := by
        have h0 : P.head = uC 1 := by
          change P_verts.head hP_ne = uC 1
          rw [List.head_eq_getElem_zero]; simp [P_verts]
        rw [h0, hP_inArc1 1 (by omega) (by omega), ← hM12_step 0, show uC 0 = x from rfl, hM₁x]
      have hPl_adj : H.adj P.last y := by
        have hl : P.last = uC (t - 1) := by
          change P_verts.getLast hP_ne = uC (t - 1)
          rw [List.getLast_eq_getElem]; simp only [P_verts, List.getElem_map, List.getElem_range, List.length_map,
            List.length_range]; congr 1; omega
        rw [hl, ← hM₂wk, ← ht_eq, show t = (t - 1) + 1 by omega, ← hM12_step (t - 1)]
        exact hM₁ (uC (t - 1))
      have hPl_ne_x : P.last ≠ x := fun h ↦ hP_nox (h ▸ List.getLast_mem hP_ne)
      have hPl_ne_wk : P.last ≠ w_k := by
        have hl : P.last = uC (t - 1) := by
          change P_verts.getLast hP_ne = uC (t - 1)
          rw [List.getLast_eq_getElem]; simp only [P_verts, List.getElem_map, List.getElem_range, List.length_map,
            List.length_range]; congr 1; omega
        rw [hl, ← ht_eq]
        intro h; exact absurd (huC_inj (t - 1) t (by omega) ht_lt h) (by omega)
      have hQh : pm Q.head = M₂ x := by
        have h0 : Q.head = uC (L - 1) := by
          change Q_verts.head hQ_ne = uC (L - 1)
          rw [List.head_eq_getElem_zero]; simp [Q_verts]
        rw [h0, hQ_notArc1 (L - 1) (by omega) (by omega), hM12_step (L - 1),
          show L - 1 + 1 = L by omega, show uC L = x from hL_per]
      have hQh_ne_y : M₂ x ≠ y := fun h ↦ hwk_ne.symm (M₂.injective (h.trans hM₂wk.symm))
      have hQl : Q.last = w_k := by
        change Q_verts.getLast hQ_ne = w_k
        rw [List.getLast_eq_getElem]; simp only [Q_verts, List.getElem_map, List.getElem_range, List.length_map,
          List.length_range]
        rw [show L - 1 - (L - t - 1) = t by omega]; exact ht_eq
      exact not_pfaffian_bicBoth_H37c hpf hadj hdegW hdegU hHbr hu1w1 pm hpm_adj hpm_xy
        P Q hP_nox hQ_nox hPQ_disj (by rw [hPh]; exact hzi_adj)
        (hy_col2 P.last hPl_ne_x hPl_ne_wk hPl_adj)
        (by rw [hQh]; exact hx_col2 (M₂ x) hQh_ne_y h2 (hM₂ x))
        (by rw [hQl]; exact hwk_adj)
    · -- x and w_k are in DIFFERENT cycles of π → combine M₁ (on orbit of x) and M₂ (elsewhere)!
      let orbX : Finset {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
        Finset.univ.filter (fun u ↦ ∃ t : ℕ, (π^[t]) x = u)
      have hx_orb : x ∈ orbX := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl⟩
      have hwk_not_orb : w_k ∉ orbX := fun hm ↦ horb (Finset.mem_filter.mp hm).2
      have hwe_not_orb : w_e.1 ∉ orbX := fun hm ↦ by
        obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hm).2
        have hfix : ∀ k, (π^[k]) w_e.1 = w_e.1 := fun k ↦ by
          induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih, hπ_we]
        have : x = w_e.1 := (π ^ t).injective (ht.trans (hfix t).symm)
        exact w_e.2.1 this.symm
      have horb_closed : ∀ u, u ∈ orbX ↔ π u ∈ orbX := by
        intro u; constructor
        · intro hu; obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hu).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t + 1, by rw [Function.iterate_succ_apply', ht]⟩
        · intro hπu; obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hπu).2
          obtain ⟨L, hL_pos, hL_per, _⟩ := exists_min_period_perm π x
          cases t with
          | zero =>
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, L - 1, ?_⟩
            apply π.injective
            rw [← Function.iterate_succ_apply' π (L - 1), show (L - 1).succ = L by omega, hL_per]
            exact ht
          | succ t' =>
            rw [Function.iterate_succ_apply'] at ht
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t', π.injective ht⟩
      let MU : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} → {w : {w : W // w ≠ w₀} // w ≠ w₂} :=
        fun u ↦ if u ∈ orbX then M₁ u else M₂ u
      have hM_inj : Function.Injective MU := by
        intro a b hab
        dsimp only [MU] at hab
        split_ifs at hab with ha hb hb'
        · exact M₁.injective hab
        · exfalso
          have hπa : π a = b := by have := congrArg M₂.symm hab; simpa [π] using this
          exact hb (hπa ▸ (horb_closed a).mp ha)
        · exfalso
          have hπb : π b = a := by have := congrArg M₂.symm hab; simpa [π] using this.symm
          exact ha (hπb ▸ (horb_closed b).mp hb')
        · exact M₂.injective hab
      let M := Equiv.ofBijective MU ((Fintype.bijective_iff_injective_and_card MU).mpr ⟨hM_inj, hHbr.1⟩)
      exact hrestrict M (fun u ↦ by change H.adj u (MU u); dsimp only [MU]; split_ifs; exact hM₁ u; exact hM₂ u)
        (by simp [M, MU, hx_orb, hM₁x]) (by simp [M, MU, hwk_not_orb, hM₂wk])
        (by simp [M, MU, hwe_not_orb, hM₂e])
  -- Step 2: K is connected + |U(K)| ≥ 2 + every edge of K lies in a PM of K → StrictHall K!
  have hcardKU : Fintype.card {u // u ≠ x ∧ u ≠ w_k} = Fintype.card {w // w ≠ y ∧ w ≠ z_i} := by
    have hU' : Fintype.card {u // u ≠ x ∧ u ≠ w_k} = Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} - 2 := by
      have h1 : (Finset.univ.filter (fun u ↦ u ≠ x ∧ u ≠ w_k)) = Finset.univ \ {x, w_k} := by
        ext u; simp [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      rw [Fintype.card_subtype, h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Finset.card_pair hwk_ne.symm]
    have hW' : Fintype.card {w // w ≠ y ∧ w ≠ z_i} = Fintype.card {w : {w : W // w ≠ w₀} // w ≠ w₂} - 2 := by
      have h1 : (Finset.univ.filter (fun w ↦ w ≠ y ∧ w ≠ z_i)) = Finset.univ \ {y, z_i} := by
        ext w; simp [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      rw [Fintype.card_subtype, h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Finset.card_pair hzi_ne.symm]
    have hUW := hHbr.1
    omega
  have hKU_ge2 : 2 ≤ Fintype.card {u // u ≠ x ∧ u ≠ w_k} := by
    have h1 : (Finset.univ.filter (fun u ↦ u ≠ x ∧ u ≠ w_k)) = Finset.univ \ {x, w_k} := by
      ext u; simp [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    rw [Fintype.card_subtype, h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Finset.card_pair hwk_ne.symm]
    omega
  -- K has at least one edge (since K is connected and |U(K)| ≥ 2), hence has a PM pm₀!
  obtain ⟨u₀K⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card {u // u ≠ x ∧ u ≠ w_k})
  obtain ⟨w₀K⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card {w // w ≠ y ∧ w ≠ z_i})
  have hex_edge_K : ∃ u w, K.adj u w := by
    have haux : ∀ v, BipReach K (Sum.inl u₀K) v → v ≠ Sum.inl u₀K → ∃ u w, K.adj u w := by
      intro v hr
      induction hr with
      | refl => intro h; exact absurd rfl h
      | stepUW _ hadj' _ => intro _; exact ⟨_, _, hadj'⟩
      | stepWU _ hadj' _ => intro _; exact ⟨_, _, hadj'⟩
    exact haux (Sum.inr w₀K) (hK_conn (Sum.inl u₀K) (Sum.inr w₀K)) (by simp)
  obtain ⟨u_e0, w_e0, he0⟩ := hex_edge_K
  obtain ⟨pm₀, hpm₀, _⟩ := hedge_pm u_e0 w_e0 he0
  refine ⟨hcardKU, fun A hAne hAlt ↦ ?_, fun B hBne hBlt ↦ ?_⟩
  · -- StrictHall on U-side: A nonempty proper subset of U(K)
    change A.card < (nbrU K A).card
    have hsub_pm : A.image pm₀ ⊆ nbrU K A := fun w hw ↦ by
      obtain ⟨u, huA, rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huA, hpm₀ u⟩
    have hcard_ge : A.card ≤ (nbrU K A).card := by
      calc A.card = (A.image pm₀).card := (Finset.card_image_of_injective A pm₀.injective).symm
        _ ≤ (nbrU K A).card := Finset.card_le_card hsub_pm
    by_contra hle
    have heq : (nbrU K A).card = A.card := by omega
    have hNB_eq : nbrU K A = A.image pm₀ :=
      (Finset.eq_of_subset_of_card_le hsub_pm (by rw [Finset.card_image_of_injective A pm₀.injective, heq])).symm
    -- Since K is connected and A is nonempty proper, there is an edge between U(K)A and A.image pm₀!
    obtain ⟨u_in, hu_in⟩ := hAne
    obtain ⟨u_out, hu_out⟩ : ∃ u, u ∉ A := by
      by_contra hall; push Not at hall
      have : A = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      rw [this, Finset.card_univ] at hAlt; omega
    have hcross : ∃ u w, u ∉ A ∧ w ∈ A.image pm₀ ∧ K.adj u w := by
      have hreach := hK_conn (Sum.inl u_in) (Sum.inl u_out)
      have hstep : ∀ v, BipReach K (Sum.inl u_in) v →
          (match v with | Sum.inl u => u ∉ A | Sum.inr w => w ∉ A.image pm₀) →
          ∃ u w, u ∉ A ∧ w ∈ A.image pm₀ ∧ K.adj u w := by
        intro v hr
        induction hr with
        | refl => intro h; exact absurd hu_in h
        | @stepUW u w hr' hadj' ih =>
          intro hw_out
          by_cases hu' : u ∈ A
          · exfalso
            have : w ∈ nbrU K A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu', hadj'⟩
            rw [hNB_eq] at this; exact hw_out this
          · exact ih hu'
        | @stepWU u w hr' hadj' ih =>
          intro hu'_out
          by_cases hw' : w ∈ A.image pm₀
          · exact ⟨u, w, hu'_out, hw', hadj'⟩
          · exact ih hw'
      exact hstep (Sum.inl u_out) hreach hu_out
    obtain ⟨u_c, w_c, huc_notA, hwc_in, hcadj⟩ := hcross
    obtain ⟨pm', hpm', hpm'c⟩ := hedge_pm u_c w_c hcadj
    have hsub' : A.image pm' ⊆ (A.image pm₀).erase w_c := by
      intro w hw
      obtain ⟨u, huA, rfl⟩ := Finset.mem_image.mp hw
      refine Finset.mem_erase.mpr ⟨fun h ↦ huc_notA (pm'.injective (h.trans hpm'c.symm) ▸ huA), ?_⟩
      rw [← hNB_eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huA, hpm' u⟩
    have hle' := Finset.card_le_card hsub'
    rw [Finset.card_image_of_injective A pm'.injective, Finset.card_erase_of_mem hwc_in,
      Finset.card_image_of_injective A pm₀.injective] at hle'
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨u_in, hu_in⟩
    omega
  · -- StrictHall on W-side (symmetric!)
    change B.card < (nbrW K B).card
    have hsub_pm : B.image pm₀.symm ⊆ nbrW K B := fun u hu ↦ by
      obtain ⟨w, hwB, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hwB, by simpa using hpm₀ (pm₀.symm w)⟩
    have hcard_ge : B.card ≤ (nbrW K B).card := by
      calc B.card = (B.image pm₀.symm).card := (Finset.card_image_of_injective B pm₀.symm.injective).symm
        _ ≤ (nbrW K B).card := Finset.card_le_card hsub_pm
    by_contra hle
    have heq : (nbrW K B).card = B.card := by omega
    have hNA_eq : nbrW K B = B.image pm₀.symm :=
      (Finset.eq_of_subset_of_card_le hsub_pm (by rw [Finset.card_image_of_injective B pm₀.symm.injective, heq])).symm
    obtain ⟨w_in, hw_in⟩ := hBne
    obtain ⟨w_out, hw_out⟩ : ∃ w, w ∉ B := by
      by_contra hall; push Not at hall
      have : B = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      rw [this, Finset.card_univ] at hBlt; omega
    have hcross : ∃ u w, u ∈ B.image pm₀.symm ∧ w ∉ B ∧ K.adj u w := by
      have hreach := hK_conn (Sum.inr w_in) (Sum.inr w_out)
      have hstep : ∀ v, BipReach K (Sum.inr w_in) v →
          (match v with | Sum.inl u => u ∉ B.image pm₀.symm | Sum.inr w => w ∉ B) →
          ∃ u w, u ∈ B.image pm₀.symm ∧ w ∉ B ∧ K.adj u w := by
        intro v hr
        induction hr with
        | refl => intro h; exact absurd hw_in h
        | @stepUW u w hr' hadj' ih =>
          intro hw'_out
          by_cases hu' : u ∈ B.image pm₀.symm
          · exact ⟨u, w, hu', hw'_out, hadj'⟩
          · exact ih hu'
        | @stepWU u w hr' hadj' ih =>
          intro hu'_out
          by_cases hw' : w ∈ B
          · exfalso
            have : u ∈ nbrW K B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hw', hadj'⟩
            rw [hNA_eq] at this; exact hu'_out this
          · exact ih hw'
      exact hstep (Sum.inr w_out) hreach hw_out
    obtain ⟨u_c, w_c, huc_in, hwc_notB, hcadj⟩ := hcross
    obtain ⟨pm', hpm', hpm'c⟩ := hedge_pm u_c w_c hcadj
    have hsub' : B.image pm'.symm ⊆ (B.image pm₀.symm).erase u_c := by
      intro u hu
      obtain ⟨w, hwB, rfl⟩ := Finset.mem_image.mp hu
      refine Finset.mem_erase.mpr ⟨fun h ↦ hwc_notB (by
        have := congrArg pm' h; rw [pm'.apply_symm_apply, hpm'c] at this; exact this ▸ hwB), ?_⟩
      rw [← hNA_eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hwB, by simpa using hpm' (pm'.symm w)⟩
    have hle' := Finset.card_le_card hsub'
    rw [Finset.card_image_of_injective B pm'.symm.injective, Finset.card_erase_of_mem huc_in,
      Finset.card_image_of_injective B pm₀.symm.injective] at hle'
    have hpos : 0 < B.card := Finset.card_pos.mpr ⟨w_in, hw_in⟩
    omega

end Case7Part6

end MathLean.Erdos151.D5.BicBoth

-- === Merged from hbicBoth_caseB_case7_part7.lean ===
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000

/-!
# D5 Case B — Case 7 Part 7: Subcase 7.4 Connected + Full Unconditional hbicBoth_case7
-/

namespace MathLean.Erdos151.D5.BicBoth

open Finset MathLean.Erdos151.C4 MathLean.Erdos151.D1 MathLean.Erdos151.D2
  MathLean.Erdos151.D3 MathLean.Erdos151.D4 MathLean.Erdos151.D5
  MathLean.Erdos151.D5.SphereMap MathLean.Erdos151.D5.CaseA MathLean.Erdos151.D5.CaseB2
  MathLean.Erdos151.D5.BicW MathLean.Erdos151.D5.BicWCaseB

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-! ### Part 1: Subcase 7.4 Connected Case (McCuaig p. 71, Fig 39c) -/

theorem hbicBoth_case7_unique_connected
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
    (i k : ℕ) (hi1 : 2 ≤ i) (hi2 : i < m_x) (hk1 : 2 ≤ k) (hk2 : k < m_y)
    (hz1_x2 : G.adj u₂ ((M.σ^[1]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2.1.1)
    (hw1_y2 : G.adj ((M.σ^[1]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1.1.1 w₂.1)
    (hzi_x1 : G.adj u₁ ((M.σ^[i]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2.1.1)
    (hwk_y1 : G.adj ((M.σ^[k]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1.1.1 w₁.1)
    (hzi_unique : ∀ w : {w : {w : W // w ≠ w₀} // w ≠ w₂},
      w ≠ ⟨w₁, hdegU.1⟩ →
      w ≠ ((M.σ^[i]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2 →
      ¬ G.adj u₁ w.1.1)
    (hwk_unique : ∀ u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩},
      u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ →
      u ≠ ((M.σ^[k]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1 →
      ¬ G.adj u.1.1 w₁.1)
    (hK_conn : IsBipConnected (case7SubgraphK hdegW hdegU
      ((M.σ^[i]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2
      ((M.σ^[k]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1)) :
    False := by
  classical
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  let d_x : Dart H := ⟨((x, y), false), hxy⟩
  let d_y : Dart H := ⟨((x, y), true), hxy⟩
  let z_1 := ((M.σ^[1]) d_x).1.1.2
  let z_i := ((M.σ^[i]) d_x).1.1.2
  let w_1 := ((M.σ^[1]) d_y).1.1.1
  let w_k := ((M.σ^[k]) d_y).1.1.1
  let K := case7SubgraphK hdegW hdegU z_i w_k
  have h4H : 4 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    bicBoth_card_U_ge_four h5 hGbr hpf hadj hdegW hdegU hHbr
  have hdx_tail : ∀ r, ((M.σ^[r]) d_x).tail = Sum.inl x := fun r ↦ by
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
  have hdy_tail : ∀ r, ((M.σ^[r]) d_y).tail = Sum.inr y := fun r ↦ by
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
  have hdx_u : ∀ r, ((M.σ^[r]) d_x).1.1.1 = x ∧ ((M.σ^[r]) d_x).1.2 = false := fun r ↦ by
    have ht := hdx_tail r
    rcases hd : (M.σ^[r]) d_x with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [hd] at ht; cases b <;> simp [Dart.tail] at ht ⊢; exact ht
  have hdy_w : ∀ r, ((M.σ^[r]) d_y).1.1.2 = y ∧ ((M.σ^[r]) d_y).1.2 = true := fun r ↦ by
    have ht := hdy_tail r
    rcases hd : (M.σ^[r]) d_y with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [hd] at ht; cases b <;> simp [Dart.tail] at ht ⊢; exact ht
  have hdx_inj : ∀ r₁ r₂, r₁ < m_x → r₂ < m_x → ((M.σ^[r₁]) d_x).1.1.2 = ((M.σ^[r₂]) d_x).1.1.2 → r₁ = r₂ := by
    intro r₁ r₂ h1 h2 heq
    have hdeq : (M.σ^[r₁]) d_x = (M.σ^[r₂]) d_x := by
      apply Subtype.ext; apply Prod.ext
      · exact Prod.ext ((hdx_u r₁).1.trans (hdx_u r₂).1.symm) heq
      · rw [(hdx_u r₁).2, (hdx_u r₂).2]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0 : (M.σ^[r₂ - r₁]) d_x = d_x := by
        apply M.σ.injective.iterate r₁; rw [← Function.iterate_add_apply, show r₁ + (r₂ - r₁) = r₂ by omega]; exact hdeq.symm
      exact hσx_min (r₂ - r₁) (by omega) (by omega) h0
    · have h0 : (M.σ^[r₁ - r₂]) d_x = d_x := by
        apply M.σ.injective.iterate r₂; rw [← Function.iterate_add_apply, show r₂ + (r₁ - r₂) = r₁ by omega]; exact hdeq
      exact hσx_min (r₁ - r₂) (by omega) (by omega) h0
  have hdy_inj : ∀ r₁ r₂, r₁ < m_y → r₂ < m_y → ((M.σ^[r₁]) d_y).1.1.1 = ((M.σ^[r₂]) d_y).1.1.1 → r₁ = r₂ := by
    intro r₁ r₂ h1 h2 heq
    have hdeq : (M.σ^[r₁]) d_y = (M.σ^[r₂]) d_y := by
      apply Subtype.ext; apply Prod.ext
      · exact Prod.ext heq ((hdy_w r₁).1.trans (hdy_w r₂).1.symm)
      · rw [(hdy_w r₁).2, (hdy_w r₂).2]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0 : (M.σ^[r₂ - r₁]) d_y = d_y := by
        apply M.σ.injective.iterate r₁; rw [← Function.iterate_add_apply, show r₁ + (r₂ - r₁) = r₂ by omega]; exact hdeq.symm
      exact hσy_min (r₂ - r₁) (by omega) (by omega) h0
    · have h0 : (M.σ^[r₁ - r₂]) d_y = d_y := by
        apply M.σ.injective.iterate r₂; rw [← Function.iterate_add_apply, show r₂ + (r₁ - r₂) = r₁ by omega]; exact hdeq
      exact hσy_min (r₁ - r₂) (by omega) (by omega) h0
  have hzi_ne_y : z_i ≠ y := fun h ↦ by have := hdx_inj i 0 hi2 (by omega) h; omega
  have hz1_ne_y : z_1 ≠ y := fun h ↦ by have := hdx_inj 1 0 (by omega) (by omega) h; omega
  have hz1_ne_zi : z_1 ≠ z_i := fun h ↦ by have := hdx_inj 1 i (by omega) hi2 h; omega
  have hwk_ne_x : w_k ≠ x := fun h ↦ by have := hdy_inj k 0 hk2 (by omega) h; omega
  have hw1_ne_x : w_1 ≠ x := fun h ↦ by have := hdy_inj 1 0 (by omega) (by omega) h; omega
  have hw1_ne_wk : w_1 ≠ w_k := fun h ↦ by have := hdy_inj 1 k (by omega) hk2 h; omega
  have hxzi_H : H.adj x z_i := by have := ((M.σ^[i]) d_x).2; rwa [(hdx_u i).1] at this
  have hwky_H : H.adj w_k y := by have := ((M.σ^[k]) d_y).2; rwa [(hdy_w k).1] at this
  have hK_sh : StrictHall K :=
    strictHall_K_of_case7_unique h5 hGbr hpf hadj hdegW hdegU hHbr hu1w1 z_i w_k
      hzi_ne_y hwk_ne_x hzi_x1 hwk_y1 hzi_unique hwk_unique hK_conn
  have hwk_deg : 3 ≤ (Finset.univ.filter (fun w ↦ H.adj w_k w)).card := by
    have h1 := hHbr.2 {w_k} (Finset.singleton_nonempty w_k) (by simp; omega)
    simpa [nbrU, Finset.card_singleton] using h1
  have hex_ww : ∃ w_w : {w : {w : {w : W // w ≠ w₀} // w ≠ w₂} // w ≠ y ∧ w ≠ z_i}, H.adj w_k w_w.1 := by
    have hsub : ¬ Finset.univ.filter (fun w ↦ H.adj w_k w) ⊆ ({y, z_i} : Finset _) := by
      intro h; have hle := (Finset.card_le_card h).trans (Finset.card_le_two); omega
    rw [Finset.not_subset] at hsub
    rcases hsub with ⟨w, hw_mem, hw_not⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw_mem
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not
    exact ⟨⟨w, hw_not.1, hw_not.2⟩, hw_mem⟩
  have hzi_deg : 3 ≤ (Finset.univ.filter (fun u ↦ H.adj u z_i)).card := by
    have hHbr_d := isBrace_dual hHbr
    have h1 := hHbr_d.2 {z_i} (Finset.singleton_nonempty z_i) (by
      rw [Finset.card_singleton]; change 1 + 2 ≤ Fintype.card {w : {w : W // w ≠ w₀} // w ≠ w₂}; rw [← hHbr.1]; omega)
    simpa [nbrU, BipGraph.dual, Finset.card_singleton] using h1
  have hex_uz : ∃ u_z : {u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} // u ≠ x ∧ u ≠ w_k}, H.adj u_z.1 z_i := by
    have hsub : ¬ Finset.univ.filter (fun u ↦ H.adj u z_i) ⊆ ({x, w_k} : Finset _) := by
      intro h; have hle := (Finset.card_le_card h).trans (Finset.card_le_two); omega
    rw [Finset.not_subset] at hsub
    rcases hsub with ⟨u, hu_mem, hu_not⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu_mem
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_not
    exact ⟨⟨u, hu_not.1, hu_not.2⟩, hu_mem⟩
  obtain ⟨pm₀, hpm₀, hpm₀_x, hpm₀_wk⟩ :=
    exists_pm_with_two_edges hHbr h4H x w_k z_i y hwk_ne_x.symm hzi_ne_y hxzi_H hwky_H
  let pmK₀_to : {u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} // u ≠ x ∧ u ≠ w_k} →
      {w : {w : {w : W // w ≠ w₀} // w ≠ w₂} // w ≠ y ∧ w ≠ z_i} :=
    fun u ↦ ⟨pm₀ u.1,
      fun h ↦ u.2.2 (pm₀.injective (h.trans hpm₀_wk.symm)),
      fun h ↦ u.2.1 (pm₀.injective (h.trans hpm₀_x.symm))⟩
  have hpmK₀_bij : Function.Bijective pmK₀_to :=
    (Fintype.bijective_iff_injective_and_card pmK₀_to).mpr
      ⟨fun a b hab ↦ Subtype.ext (pm₀.injective (congrArg Subtype.val hab)), hK_sh.1⟩
  let pmK₀ := Equiv.ofBijective pmK₀_to hpmK₀_bij
  have hpmK₀ : ∀ u, K.adj u (pmK₀ u) := fun u ↦ hpm₀ u.1
  let z1K : {w : {w : {w : W // w ≠ w₀} // w ≠ w₂} // w ≠ y ∧ w ≠ z_i} := ⟨z_1, hz1_ne_y, hz1_ne_zi⟩
  let w1K : {u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} // u ≠ x ∧ u ≠ w_k} := ⟨w_1, hw1_ne_x, hw1_ne_wk⟩
  let Adm : ℕ → Prop := fun s ↦
    ∃ (pmK : {u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} // u ≠ x ∧ u ≠ w_k} ≃
        {w : {w : {w : W // w ≠ w₀} // w ≠ w₂} // w ≠ y ∧ w ≠ z_i}),
      (∀ u, K.adj u (pmK u)) ∧
      ∃ (R S : DirPath K pmK),
        pmK R.head = z1K ∧ R.last = w1K ∧
        H.adj w_k (pmK S.head).1 ∧ H.adj S.last.1 z_i ∧
        R.verts.length + S.verts.length = s
  have hAdm_ex : ∃ s, Adm s := by
    rcases hex_ww with ⟨w_w, hww_adj⟩
    rcases hex_uz with ⟨u_z, huz_adj⟩
    obtain ⟨R₀, hR₀h, hR₀l⟩ := exists_dirPath_of_strictHall hK_sh pmK₀ hpmK₀ (pmK₀.symm z1K) w1K
    obtain ⟨S₀, hS₀h, hS₀l⟩ := exists_dirPath_of_strictHall hK_sh pmK₀ hpmK₀ (pmK₀.symm w_w) u_z
    refine ⟨R₀.verts.length + S₀.verts.length, pmK₀, hpmK₀, R₀, S₀, ?_, hR₀l, ?_, ?_, rfl⟩
    · rw [hR₀h, pmK₀.apply_symm_apply]
    · rw [hS₀h, pmK₀.apply_symm_apply]; exact hww_adj
    · rw [hS₀l]; exact huz_adj
  let s_min := Nat.find hAdm_ex
  have hs_spec : Adm s_min := Nat.find_spec hAdm_ex
  have hs_min : ∀ s < s_min, ¬ Adm s := fun s hs ↦ Nat.find_min hAdm_ex hs
  rcases hs_spec with ⟨pmK, hpmK, R, S, hR_hd, hR_last, hS_hd, hS_last, hlen_eq⟩
  let pmH_to : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} → {w : {w : W // w ≠ w₀} // w ≠ w₂} :=
    fun u ↦ if h1 : u = x then z_i else if h2 : u = w_k then y else (pmK ⟨u, h1, h2⟩).1
  have hpmH_inj : Function.Injective pmH_to := by
    intro a b hab
    by_cases ha1 : a = x <;> by_cases hb1 : b = x
    · rw [ha1, hb1]
    · by_cases hb2 : b = w_k
      · simp [pmH_to, ha1, hb1, hb2, hwk_ne_x] at hab; exact absurd hab hzi_ne_y
      · simp [pmH_to, ha1, hb1, hb2, hwk_ne_x] at hab; exact absurd hab.symm (pmK ⟨b, hb1, hb2⟩).2.2
    · by_cases ha2 : a = w_k
      · simp [pmH_to, ha1, ha2, hb1, hwk_ne_x] at hab; exact absurd hab.symm hzi_ne_y
      · simp [pmH_to, ha1, ha2, hb1, hwk_ne_x] at hab; exact absurd hab (pmK ⟨a, ha1, ha2⟩).2.2
    · by_cases ha2 : a = w_k <;> by_cases hb2 : b = w_k
      · rw [ha2, hb2]
      · simp [pmH_to, ha1, ha2, hb1, hb2, hwk_ne_x] at hab; exact absurd hab.symm (pmK ⟨b, hb1, hb2⟩).2.1
      · simp [pmH_to, ha1, ha2, hb1, hb2, hwk_ne_x] at hab; exact absurd hab (pmK ⟨a, ha1, ha2⟩).2.1
      · simp [pmH_to, ha1, ha2, hb1, hb2, hwk_ne_x] at hab
        exact congrArg Subtype.val (pmK.injective (Subtype.ext hab))
  let pmH := Equiv.ofBijective pmH_to ((Fintype.bijective_iff_injective_and_card pmH_to).mpr ⟨hpmH_inj, hHbr.1⟩)
  have hpmH_x : pmH x = z_i := by simp [pmH, pmH_to]
  have hpmH_wk : pmH w_k = y := by simp [pmH, pmH_to, hwk_ne_x]
  have hpmH_K : ∀ u : {u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} // u ≠ x ∧ u ≠ w_k},
      pmH u.1 = (pmK u).1 := fun u ↦ by simp [pmH, pmH_to, u.2.1, u.2.2]
  let CS : List {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := w_k :: (S.verts.map Subtype.val ++ [x])
  have hCS_ne : CS ≠ [] := List.cons_ne_nil _ _
  have hCS_nd : CS.Nodup := by
    rw [List.nodup_cons]; refine ⟨?_, ?_⟩
    · simp only [List.mem_append, List.mem_map, List.mem_singleton, not_or]
      exact ⟨fun ⟨u, _, hu⟩ ↦ u.2.2 hu, hwk_ne_x⟩
    · rw [List.nodup_append]
      refine ⟨S.hnodup.map Subtype.val_injective, List.nodup_singleton x, fun a ha b hb ↦ ?_⟩
      simp only [List.mem_map] at ha; simp only [List.mem_singleton] at hb
      rcases ha with ⟨u, _, rfl⟩; subst hb; exact u.2.1
  have hCS_len : CS.length = S.verts.length + 2 := by simp [CS]
  have hCS_get0 : CS[0]'(by rw [hCS_len]; omega) = w_k := rfl
  have hCS_getS : ∀ r (hr : r < S.verts.length),
      CS[r + 1]'(by rw [hCS_len]; omega) = (S.verts[r]'hr).1 := fun r hr ↦ by
    simp [CS, List.getElem_append_left, hr]
  have hCS_getLast : CS[S.verts.length + 1]'(by rw [hCS_len]; omega) = x := by
    simp [CS, List.getElem_append_right]
  let pm' : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ≃ {w : {w : W // w ≠ w₀} // w ≠ w₂} :=
    (cycPermList CS hCS_nd hCS_ne).trans pmH
  have hpm'_x : pm' x = y := by
    have h1 : cycPermList CS hCS_nd hCS_ne x = w_k := by
      have h2 := cycPermList_getElem CS hCS_nd hCS_ne (S.verts.length + 1) (by rw [hCS_len]; omega)
      rw [hCS_getLast] at h2; rw [h2]
      have hmod : (S.verts.length + 1 + 1) % CS.length = 0 := by rw [hCS_len]; exact Nat.mod_self _
      simp only [hmod]; exact hCS_get0
    change pmH (cycPermList CS hCS_nd hCS_ne x) = y
    rw [h1, hpmH_wk]
  have hpm'_wk : pm' w_k = (pmK S.head).1 := by
    have hSpos : 0 < S.verts.length := List.length_pos_of_ne_nil S.hne
    have h1 : cycPermList CS hCS_nd hCS_ne w_k = (S.verts[0]'hSpos).1 := by
      have h2 := cycPermList_getElem CS hCS_nd hCS_ne 0 (by rw [hCS_len]; omega)
      rw [hCS_get0] at h2; rw [h2]
      have hmod : (0 + 1) % CS.length = 1 := Nat.mod_eq_of_lt (by rw [hCS_len]; omega)
      simp only [hmod]; exact hCS_getS 0 hSpos
    change pmH (cycPermList CS hCS_nd hCS_ne w_k) = _
    rw [h1, hpmH_K, ← List.head_eq_getElem_zero]; rfl
  have hpm'_S_step : ∀ r (hr : r + 1 < S.verts.length),
      pm' (S.verts[r]'(by omega)).1 = (pmK (S.verts[r + 1]'hr)).1 := fun r hr ↦ by
    have h1 : cycPermList CS hCS_nd hCS_ne (S.verts[r]'(by omega)).1 = (S.verts[r + 1]'hr).1 := by
      have h2 := cycPermList_getElem CS hCS_nd hCS_ne (r + 1) (by rw [hCS_len]; omega)
      rw [hCS_getS r (by omega)] at h2; rw [h2]
      have hmod : (r + 1 + 1) % CS.length = r + 2 := Nat.mod_eq_of_lt (by rw [hCS_len]; omega)
      simp only [hmod]; exact hCS_getS (r + 1) hr
    change pmH (cycPermList CS hCS_nd hCS_ne _) = _
    rw [h1, hpmH_K]
  have hpm'_S_last : pm' S.last.1 = z_i := by
    have hSpos : 0 < S.verts.length := List.length_pos_of_ne_nil S.hne
    have h1 : cycPermList CS hCS_nd hCS_ne S.last.1 = x := by
      have h2 := cycPermList_getElem CS hCS_nd hCS_ne S.verts.length (by rw [hCS_len]; omega)
      have hSl : CS[S.verts.length]'(by rw [hCS_len]; omega) = S.last.1 := by
        have h3 := hCS_getS (S.verts.length - 1) (by omega)
        have h4 : CS[S.verts.length]'(by rw [hCS_len]; omega) = CS[S.verts.length - 1 + 1]'(by rw [hCS_len]; omega) := by congr 1; omega
        rw [h4, h3]; simp [DirPath.last, List.getLast_eq_getElem]
      rw [hSl] at h2; rw [h2]
      have hmod : (S.verts.length + 1) % CS.length = S.verts.length + 1 :=
        Nat.mod_eq_of_lt (by rw [hCS_len]; omega)
      simp only [hmod]; exact hCS_getLast
    change pmH (cycPermList CS hCS_nd hCS_ne _) = _
    rw [h1, hpmH_x]
  have hpm'_notS : ∀ u : {u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} // u ≠ x ∧ u ≠ w_k},
      u ∉ S.verts → pm' u.1 = (pmK u).1 := fun u hu ↦ by
    have hnot : u.1 ∉ CS := by
      simp only [CS, List.mem_cons, List.mem_append, List.mem_map, List.mem_singleton, not_or]
      exact ⟨u.2.2, fun ⟨v, hv, hvu⟩ ↦ hu (Subtype.ext hvu ▸ hv), u.2.1, List.not_mem_nil⟩
    change pmH (cycPermList CS hCS_nd hCS_ne u.1) = _
    rw [cycPermList_notMem CS hCS_nd hCS_ne u.1 hnot, hpmH_K]
  have hpm' : ∀ u, H.adj u (pm' u) := fun u ↦ by
    by_cases hu_x : u = x
    · subst hu_x; rw [hpm'_x]; exact hxy
    · by_cases hu_wk : u = w_k
      · subst hu_wk; rw [hpm'_wk]; exact hS_hd
      · let uK : {u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} // u ≠ x ∧ u ≠ w_k} := ⟨u, hu_x, hu_wk⟩
        by_cases huS : uK ∈ S.verts
        · obtain ⟨r, hr, hru⟩ := List.getElem_of_mem huS
          by_cases hlast : r + 1 < S.verts.length
          · have h1 := hpm'_S_step r hlast
            rw [hru] at h1; change H.adj uK.1 (pm' uK.1); rw [h1]
            have hstep := S.hstep r hlast; rwa [hru] at hstep
          · have hr_eq : r = S.verts.length - 1 := by omega
            have hu_last : uK = S.last := by
              rw [← hru]; simp [DirPath.last, List.getLast_eq_getElem, hr_eq]
            change H.adj uK.1 (pm' uK.1); rw [hu_last, hpm'_S_last]; exact hS_last
        · change H.adj uK.1 (pm' uK.1); rw [hpm'_notS uK huS]; exact hpmK uK
  by_cases hdisj : ∀ u ∈ R.verts, u ∉ S.verts
  · let P_R : DirPath H pm' :=
      { verts := R.verts.map Subtype.val
        hne := fun h ↦ R.hne (List.map_eq_nil_iff.mp h)
        hnodup := R.hnodup.map Subtype.val_injective
        hstep := fun r hr ↦ by
          simp only [List.length_map] at hr
          simp only [List.getElem_map]
          rw [hpm'_notS (R.verts[r + 1]'hr) (hdisj _ (List.getElem_mem hr))]
          exact R.hstep r hr }
    let Q_S : DirPath H pm' :=
      { verts := S.verts.reverse.map Subtype.val ++ [w_k]
        hne := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
        hnodup := by
          rw [List.nodup_append]
          refine ⟨(List.nodup_reverse.mpr S.hnodup).map Subtype.val_injective, List.nodup_singleton w_k, fun a ha b hb ↦ ?_⟩
          simp only [List.mem_map] at ha; simp only [List.mem_singleton] at hb
          rcases ha with ⟨u, _, rfl⟩; subst hb; exact u.2.2
        hstep := fun r hr ↦ by
          simp only [List.length_append, List.length_map, List.length_reverse, List.length_singleton] at hr
          have hSlen := List.length_pos_of_ne_nil S.hne
          by_cases h1 : r + 1 < S.verts.length
          · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
            simp only [List.getElem_map, List.getElem_reverse]
            have hidx : S.verts.length - 1 - (r + 1) + 1 = S.verts.length - 1 - r := by omega
            have hstep' := hpm'_S_step (S.verts.length - 1 - (r + 1)) (by omega)
            simp only [hidx] at hstep'; rw [hstep']; exact hpmK _
          · have hr_eq : r = S.verts.length - 1 := by omega
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
            simp only [List.getElem_map, List.getElem_reverse, List.length_map, List.length_reverse,
              show r + 1 - S.verts.length = 0 by omega, List.getElem_singleton, hpm'_wk,
              show S.verts.length - 1 - r = 0 by omega]
            simpa [DirPath.head, List.head_eq_getElem_zero] using hpmK S.head }
    have hPR_hd : pm' P_R.head = z_1 := by
      have h0 : P_R.head = R.head.1 := by simp [P_R, DirPath.head, List.head_map]
      rw [h0, hpm'_notS R.head (hdisj R.head (List.head_mem R.hne)), hR_hd]
    have hPR_last : P_R.last = w_1 := by
      have h0 : P_R.last = R.last.1 := by simp [P_R, DirPath.last, List.getLast_map]
      rw [h0, hR_last]
    have hQS_hd : pm' Q_S.head = z_i := by
      have h0 : Q_S.head = S.last.1 := by
        have hne : (S.verts.reverse.map Subtype.val) ≠ [] :=
          fun h ↦ S.hne (List.reverse_eq_nil_iff.mp (List.map_eq_nil_iff.mp h))
        simp only [Q_S, DirPath.head, List.head_append_of_ne_nil hne, List.head_map, List.head_reverse, DirPath.last]
      rw [h0, hpm'_S_last]
    have hQS_last : Q_S.last = w_k := by simp [Q_S, DirPath.last, List.getLast_append_singleton]
    have hPR_nox : x ∉ P_R.verts := by
      simp only [P_R, List.mem_map]; rintro ⟨u, _, hu⟩; exact u.2.1 hu
    have hQS_nox : x ∉ Q_S.verts := by
      simp only [Q_S, List.mem_append, List.mem_map, List.mem_singleton]
      rintro (⟨u, _, hu⟩ | h)
      · exact u.2.1 hu
      · exact hwk_ne_x h.symm
    have hPQ_disj : ∀ u ∈ P_R.verts, u ∉ Q_S.verts := by
      intro u huP huQ
      simp only [P_R, List.mem_map] at huP; rcases huP with ⟨v, hvR, rfl⟩
      simp only [Q_S, List.mem_append, List.mem_map, List.mem_reverse, List.mem_singleton] at huQ
      rcases huQ with ⟨w, hwS, hvw⟩ | h
      · exact hdisj v hvR (Subtype.ext hvw ▸ hwS)
      · exact v.2.2 h
    let : Nonempty ({u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ⊕ {w : {w : W // w ≠ w₀} // w ≠ w₂}) := ⟨Sum.inl x⟩
    let : Nonempty M.F := ⟨M.faceOf d_x⟩
    have hH_conn : IsBipConnected H := (isBip2Connected_of_strictHall (strictHall_of_isBrace hHbr h4H) (by omega)).1
    have hlt := case7_obs1 M hH_conn x y hxy m_x m_y hσx_per hσx_min hσy_per hσy_min
      pm' hpm' hpm'_x P_R Q_S hPR_nox hQS_nox hPQ_disj 1 i k 1 (by omega) (by omega) hi2
      (by omega) hk2 (by omega) (by omega) hPR_hd hPR_last hQS_hd hQS_last
    omega
  · push Not at hdisj
    rcases hdisj with ⟨u_int, hu_R, hu_S⟩
    have hex_p : ∃ p, ∃ hp : p < R.verts.length, R.verts[p]'hp ∈ S.verts := by
      obtain ⟨p, hp, hpu⟩ := List.getElem_of_mem hu_R; exact ⟨p, hp, hpu ▸ hu_S⟩
    let p_a := Nat.find hex_p
    have hpa_spec := Nat.find_spec hex_p
    have hpa_lt : p_a < R.verts.length := hpa_spec.1
    have hpa_mem : R.verts[p_a]'hpa_lt ∈ S.verts := hpa_spec.2
    have hpa_min : ∀ p (hp : p < p_a), R.verts[p]'(by omega) ∉ S.verts := fun p hp hmem ↦
      Nat.find_min hex_p hp ⟨by omega, hmem⟩
    have hex_pb : ∃ d, ∃ hd : d < R.verts.length, R.verts[R.verts.length - 1 - d]'(by omega) ∈ S.verts := by
      obtain ⟨p, hp, hpu⟩ := List.getElem_of_mem hu_R
      exact ⟨R.verts.length - 1 - p, by omega, by simpa [show R.verts.length - 1 - (R.verts.length - 1 - p) = p by omega] using hpu ▸ hu_S⟩
    let d_b := Nat.find hex_pb
    have hdb_spec := Nat.find_spec hex_pb
    let p_b := R.verts.length - 1 - d_b
    have hpb_lt : p_b < R.verts.length := by have := hdb_spec.1; omega
    have hpb_mem : R.verts[p_b]'hpb_lt ∈ S.verts := hdb_spec.2
    have hpb_max : ∀ p (hp : p < R.verts.length), p_b < p → R.verts[p]'hp ∉ S.verts := fun p hp hgt hmem ↦ by
      have hd_lt : R.verts.length - 1 - p < d_b := by have := hdb_spec.1; omega
      exact Nat.find_min hex_pb hd_lt ⟨by omega, by simpa [show R.verts.length - 1 - (R.verts.length - 1 - p) = p by omega] using hmem⟩
    have hpa_le_pb : p_a ≤ p_b := by
      by_contra hgt; exact hpb_max p_a hpa_lt (by omega) hpa_mem
    obtain ⟨q_a, hqa_lt, hqa_eq⟩ := List.getElem_of_mem hpa_mem
    obtain ⟨q_b, hqb_lt, hqb_eq⟩ := List.getElem_of_mem hpb_mem
    by_cases hq_le : q_a ≤ q_b
    · let P_S : List {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
        ((S.verts.drop q_b).reverse).map Subtype.val
      let P_Rtail : List {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
        (R.verts.drop (p_b + 1)).map Subtype.val
      let P_verts := P_S ++ P_Rtail
      have hPS_len : P_S.length = S.verts.length - q_b := by simp [P_S]
      have hPRt_len : P_Rtail.length = R.verts.length - (p_b + 1) := by simp [P_Rtail]
      have hPS_ne : P_S ≠ [] := by intro h; have := congrArg List.length h; simp only [List.length_nil] at this; rw [hPS_len] at this; omega
      have hP_ne : P_verts ≠ [] := List.append_ne_nil_of_left_ne_nil hPS_ne _
      have hP_nd : P_verts.Nodup := by
        rw [List.nodup_append]
        refine ⟨(List.nodup_reverse.mpr S.hnodup.drop).map Subtype.val_injective,
          List.Nodup.map Subtype.val_injective R.hnodup.drop, fun a ha b hb hab ↦ ?_⟩
        simp only [P_S, List.mem_map, List.mem_reverse] at ha
        simp only [P_Rtail, List.mem_map] at hb
        rcases ha with ⟨uS, huS, rfl⟩; rcases hb with ⟨uR, huR, rfl⟩
        have hu_eq : uS = uR := Subtype.ext hab; subst hu_eq
        obtain ⟨r, hr, hru⟩ := List.getElem_of_mem huR
        simp only [List.length_drop] at hr; simp only [List.getElem_drop] at hru
        exact hpb_max (p_b + 1 + r) (by omega) (by omega) (hru ▸ List.mem_of_mem_drop huS)
      have hP_step : ∀ r (hr : r + 1 < P_verts.length),
          H.adj (P_verts[r]'(by omega)) (pm' (P_verts[r + 1]'hr)) := by
        intro r hr
        simp only [P_verts, List.length_append, hPS_len, hPRt_len] at hr
        by_cases h1 : r + 1 < S.verts.length - q_b
        · rw [List.getElem_append_left (by rw [hPS_len]; omega), List.getElem_append_left (by rw [hPS_len]; omega)]
          simp only [P_S, List.getElem_map, List.getElem_reverse, List.getElem_drop, List.length_drop]
          have hidx1 : q_b + (S.verts.length - q_b - 1 - (r + 1)) + 1 = q_b + (S.verts.length - q_b - 1 - r) := by omega
          have hst := hpm'_S_step (q_b + (S.verts.length - q_b - 1 - (r + 1))) (by omega)
          simp only [hidx1] at hst; rw [hst]; exact hpmK _
        · by_cases h2 : r < S.verts.length - q_b
          · have hr_eq : r = S.verts.length - q_b - 1 := by omega
            rw [List.getElem_append_left (by rw [hPS_len]; omega), List.getElem_append_right (by rw [hPS_len]; omega)]
            simp only [P_S, P_Rtail, hPS_len, List.getElem_map, List.getElem_reverse, List.getElem_drop, List.length_drop,
              show S.verts.length - q_b - 1 - r = 0 by omega, Nat.add_zero,
              show r + 1 - (S.verts.length - q_b) = 0 by omega]
            rw [hqb_eq, hpm'_notS (R.verts[p_b + 1]'(by omega)) (hpb_max (p_b + 1) (by omega) (by omega))]
            exact R.hstep p_b (by omega)
          · rw [List.getElem_append_right (by rw [hPS_len]; omega), List.getElem_append_right (by rw [hPS_len]; omega)]
            simp only [P_Rtail, hPS_len, List.getElem_map, List.getElem_drop]
            have hidx2 : p_b + 1 + (r + 1 - (S.verts.length - q_b)) = p_b + 1 + (r - (S.verts.length - q_b)) + 1 := by omega
            simp only [hidx2]
            rw [hpm'_notS _ (hpb_max _ (by omega) (by omega))]
            exact R.hstep (p_b + 1 + (r - (S.verts.length - q_b))) (by omega)
      let P_new : DirPath H pm' := ⟨P_verts, hP_ne, hP_nd, hP_step⟩
      let Q_Rhead : List {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := (R.verts.take p_a).map Subtype.val
      let Q_Shead : List {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ((S.verts.take q_a).reverse).map Subtype.val
      let Q_verts := Q_Rhead ++ (Q_Shead ++ [w_k])
      have hQRh_len : Q_Rhead.length = p_a := by simp [Q_Rhead, Nat.min_eq_left (Nat.le_of_lt hpa_lt)]
      have hQSh_len : Q_Shead.length = q_a := by simp [Q_Shead, Nat.min_eq_left (Nat.le_of_lt hqa_lt)]
      have hQ_ne : Q_verts ≠ [] :=
        List.append_ne_nil_of_right_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
      have hQ_nd : Q_verts.Nodup := by
        rw [List.nodup_append, List.nodup_append]
        refine ⟨List.Nodup.map Subtype.val_injective R.hnodup.take,
          ⟨(List.nodup_reverse.mpr S.hnodup.take).map Subtype.val_injective, List.nodup_singleton w_k, fun a ha b hb ↦ ?_⟩,
          fun a ha b hb hab ↦ ?_⟩
        · simp only [Q_Shead, List.mem_map] at ha; simp only [List.mem_singleton] at hb
          rcases ha with ⟨u, _, rfl⟩; subst hb; exact u.2.2
        · simp only [Q_Rhead, List.mem_map] at ha
          simp only [Q_Shead, List.mem_append, List.mem_map, List.mem_reverse, List.mem_singleton] at hb
          rcases ha with ⟨uR, huR, rfl⟩
          rcases hb with ⟨uS, huS, rfl⟩ | rfl
          · have hu_eq : uR = uS := Subtype.ext hab; subst hu_eq
            obtain ⟨r, hr, hru⟩ := List.getElem_of_mem huR
            simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hpa_lt)] at hr
            simp only [List.getElem_take] at hru
            exact hpa_min r hr (hru ▸ List.mem_of_mem_take huS)
          · exact uR.2.2 hab
      have hQ_step : ∀ r (hr : r + 1 < Q_verts.length),
          H.adj (Q_verts[r]'(by omega)) (pm' (Q_verts[r + 1]'hr)) := by
        intro r hr
        simp only [Q_verts, List.length_append, hQRh_len, hQSh_len, List.length_singleton] at hr
        by_cases h1 : r + 1 < p_a
        · rw [List.getElem_append_left (by rw [hQRh_len]; omega), List.getElem_append_left (by rw [hQRh_len]; omega)]
          simp only [Q_Rhead, List.getElem_map, List.getElem_take]
          rw [hpm'_notS _ (hpa_min (r + 1) h1)]
          exact R.hstep r (by omega)
        · by_cases h2 : r < p_a
          · have hr_eq : r = p_a - 1 := by omega
            rw [List.getElem_append_left (by rw [hQRh_len]; omega), List.getElem_append_right (by rw [hQRh_len]; omega)]
            simp only [Q_Rhead, hQRh_len, List.getElem_map, List.getElem_take,
              show r + 1 - p_a = 0 by omega]
            by_cases hqa0 : q_a = 0
            · rw [List.getElem_append_right (by rw [hQSh_len]; omega)]
              simp only [hQSh_len, hqa0, Nat.sub_zero, List.getElem_singleton, hpm'_wk]
              have hS0 : S.head = R.verts[p_a]'hpa_lt := by
                rw [← hqa_eq]; simp [DirPath.head, List.head_eq_getElem_zero, hqa0]
              rw [hS0]
              have h1' : R.verts[p_a]'hpa_lt = R.verts[r + 1]'(by omega) := by congr 1; omega
              rw [h1']; exact R.hstep r (by omega)
            · rw [List.getElem_append_left (by rw [hQSh_len]; omega)]
              simp only [Q_Shead, List.getElem_map, List.getElem_reverse, List.getElem_take,
                List.length_take, Nat.min_eq_left (Nat.le_of_lt hqa_lt), Nat.sub_zero]
              have hst' := hpm'_S_step (q_a - 1) (by omega)
              simp only [show q_a - 1 + 1 = q_a by omega, hqa_eq] at hst'
              rw [hst']
              have h1' : R.verts[p_a]'hpa_lt = R.verts[r + 1]'(by omega) := by congr 1; omega
              rw [h1']; exact R.hstep r (by omega)
          · have hle1 : Q_Rhead.length ≤ r := by rw [hQRh_len]; omega
            have hle2 : Q_Rhead.length ≤ r + 1 := by rw [hQRh_len]; omega
            rw [List.getElem_append_right hle1, List.getElem_append_right hle2]
            simp only [hQRh_len]
            let r' := r - p_a
            have hr' : r + 1 - p_a = r' + 1 := by omega
            simp only [hr']
            by_cases h3 : r' + 1 < q_a
            · rw [List.getElem_append_left (by rw [hQSh_len]; omega), List.getElem_append_left (by rw [hQSh_len]; omega)]
              simp only [Q_Shead, List.getElem_map, List.getElem_reverse, List.getElem_take,
                List.length_take, Nat.min_eq_left (Nat.le_of_lt hqa_lt)]
              have hst' := hpm'_S_step (q_a - 1 - (r' + 1)) (by omega)
              simp only [show q_a - 1 - (r' + 1) + 1 = q_a - 1 - r' by omega] at hst'
              rw [hst']; exact hpmK _
            · have hr'_eq : r' = q_a - 1 := by omega
              rw [List.getElem_append_left (by rw [hQSh_len]; omega), List.getElem_append_right (by rw [hQSh_len]; omega)]
              simp only [Q_Shead, hQSh_len, List.getElem_map, List.getElem_reverse, List.getElem_take,
                List.length_take, Nat.min_eq_left (Nat.le_of_lt hqa_lt),
                show r' + 1 - q_a = 0 by omega, List.getElem_singleton, hpm'_wk,
                show q_a - 1 - (r - p_a) = 0 by omega]
              simpa [DirPath.head, List.head_eq_getElem_zero] using hpmK S.head
      let Q_new : DirPath H pm' := ⟨Q_verts, hQ_ne, hQ_nd, hQ_step⟩
      have hP_hd : pm' P_new.head = z_i := by
        have h0 : P_new.head = S.last.1 := by
          simp only [P_new, P_verts, DirPath.head, List.head_append_of_ne_nil hPS_ne, P_S,
            List.head_map, List.head_reverse, DirPath.last]
          congr 1; exact List.getLast_drop _
        rw [h0, hpm'_S_last]
      have hP_last : P_new.last = w_1 := by
        by_cases hPRt : P_Rtail = []
        · have hpb_end : p_b = R.verts.length - 1 := by
            have := congrArg List.length hPRt; simp only [List.length_nil] at this; rw [hPRt_len] at this; omega
          have h0 : P_new.last = (S.verts[q_b]'hqb_lt).1 := by
            simp only [P_new, P_verts, hPRt, List.append_nil, DirPath.last, P_S,
              List.getLast_map, List.getLast_reverse]
            congr 1; rw [List.head_eq_getElem_zero]; simp [List.getElem_drop]
          rw [h0, hqb_eq]; change (R.verts[p_b]'hpb_lt).1 = w1K.1; rw [← hR_last]; simp [DirPath.last, List.getLast_eq_getElem, hpb_end]
        · have h0 : P_new.last = R.last.1 := by
            simp only [P_new, P_verts, DirPath.last, List.getLast_append_of_ne_nil _ hPRt, P_Rtail,
              List.getLast_map]
            congr 1; exact List.getLast_drop _
          rw [h0, hR_last]
      have hQ_hd : pm' Q_new.head = z_1 := by
        by_cases hpa0 : p_a = 0
        · have hQRh_nil : Q_Rhead = [] := by simp [Q_Rhead, hpa0]
          by_cases hqa0 : q_a = 0
          · have hQSh_nil : Q_Shead = [] := by simp [Q_Shead, hqa0]
            have h0 : Q_new.head = w_k := by simp [Q_new, Q_verts, hQRh_nil, hQSh_nil, DirPath.head]
            rw [h0, hpm'_wk]
            have hS0 : S.head = R.head := by
              rw [DirPath.head, DirPath.head, List.head_eq_getElem_zero, List.head_eq_getElem_zero]
              simpa [hpa0, hqa0] using hqa_eq
            rw [hS0, hR_hd]
          · have hQSh_ne : Q_Shead ≠ [] := by intro h; have := congrArg List.length h; simp only [List.length_nil] at this; rw [hQSh_len] at this; omega
            have h0 : Q_new.head = (S.verts[q_a - 1]'(by omega)).1 := by
              simp only [Q_new, Q_verts, hQRh_nil, List.nil_append, DirPath.head,
                List.head_append_of_ne_nil hQSh_ne, Q_Shead, List.head_map, List.head_reverse]
              congr 1; rw [List.getLast_eq_getElem]; simp [List.getElem_take, Nat.min_eq_left (Nat.le_of_lt hqa_lt)]
            rw [h0]
            have hst' := hpm'_S_step (q_a - 1) (by omega)
            simp only [show q_a - 1 + 1 = q_a by omega, hqa_eq] at hst'
            rw [hst']
            have hR0 : R.verts[p_a]'hpa_lt = R.head := by simp [DirPath.head, List.head_eq_getElem_zero, hpa0]
            rw [hR0, hR_hd]
        · have hQRh_ne : Q_Rhead ≠ [] := by intro h; have := congrArg List.length h; simp only [List.length_nil] at this; rw [hQRh_len] at this; omega
          have h0 : Q_new.head = R.head.1 := by
            simp only [Q_new, Q_verts, DirPath.head, List.head_append_of_ne_nil hQRh_ne, Q_Rhead, List.head_map]
            congr 1; rw [List.head_eq_getElem_zero]; simp [List.getElem_take, List.head_eq_getElem_zero]
          rw [h0, hpm'_notS R.head (by simpa [DirPath.head, List.head_eq_getElem_zero] using hpa_min 0 (by omega)), hR_hd]
      have hQ_last : Q_new.last = w_k := by simp [Q_new, Q_verts, DirPath.last, List.getLast_append_of_ne_nil]
      have hP_nox : x ∉ P_new.verts := by
        simp only [P_new, P_verts, P_S, P_Rtail, List.mem_append, List.mem_map]
        rintro (⟨u, _, hu⟩ | ⟨u, _, hu⟩) <;> exact u.2.1 hu
      have hQ_nox : x ∉ Q_new.verts := by
        simp only [Q_new, Q_verts, Q_Rhead, Q_Shead, List.mem_append, List.mem_map, List.mem_singleton]
        rintro (⟨u, _, hu⟩ | ⟨u, _, hu⟩ | h)
        · exact u.2.1 hu
        · exact u.2.1 hu
        · exact hwk_ne_x h.symm
      have hPQ_disj : ∀ u ∈ P_new.verts, u ∉ Q_new.verts := by
        intro u huP huQ
        simp only [P_new, P_verts, P_S, P_Rtail, List.mem_append, List.mem_map, List.mem_reverse] at huP
        simp only [Q_new, Q_verts, Q_Rhead, Q_Shead, List.mem_append, List.mem_map, List.mem_reverse, List.mem_singleton] at huQ
        rcases huP with ⟨uS, huS, rfl⟩ | ⟨uR, huR, rfl⟩
        · rcases huQ with ⟨vR, hvR, hvu⟩ | ⟨vS, hvS, hvu⟩ | hwk_eq
          · have : uS = vR := Subtype.ext hvu.symm; subst this
            obtain ⟨r, hr, hru⟩ := List.getElem_of_mem hvR
            simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hpa_lt)] at hr
            simp only [List.getElem_take] at hru
            exact hpa_min r hr (hru ▸ List.mem_of_mem_drop huS)
          · have : uS = vS := Subtype.ext hvu.symm; subst this
            obtain ⟨r1, hr1, hr1u⟩ := List.getElem_of_mem huS
            obtain ⟨r2, hr2, hr2u⟩ := List.getElem_of_mem hvS
            simp only [List.length_drop] at hr1; simp only [List.getElem_drop] at hr1u
            simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hqa_lt)] at hr2
            simp only [List.getElem_take] at hr2u
            have heq := (List.nodup_iff_injective_getElem.mp S.hnodup)
              (a₁ := ⟨q_b + r1, by omega⟩) (a₂ := ⟨r2, by omega⟩) (hr1u.trans hr2u.symm)
            have : q_b + r1 = r2 := congrArg Fin.val heq; omega
          · exact uS.2.2 hwk_eq
        · rcases huQ with ⟨vR, hvR, hvu⟩ | ⟨vS, hvS, hvu⟩ | hwk_eq
          · have : uR = vR := Subtype.ext hvu.symm; subst this
            obtain ⟨r1, hr1, hr1u⟩ := List.getElem_of_mem huR
            obtain ⟨r2, hr2, hr2u⟩ := List.getElem_of_mem hvR
            simp only [List.length_drop] at hr1; simp only [List.getElem_drop] at hr1u
            simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hpa_lt)] at hr2
            simp only [List.getElem_take] at hr2u
            have heq := (List.nodup_iff_injective_getElem.mp R.hnodup)
              (a₁ := ⟨p_b + 1 + r1, by omega⟩) (a₂ := ⟨r2, by omega⟩) (hr1u.trans hr2u.symm)
            have : p_b + 1 + r1 = r2 := congrArg Fin.val heq; omega
          · have : uR = vS := Subtype.ext hvu.symm; subst this
            obtain ⟨r1, hr1, hr1u⟩ := List.getElem_of_mem huR
            simp only [List.length_drop] at hr1; simp only [List.getElem_drop] at hr1u
            exact hpb_max (p_b + 1 + r1) (by omega) (by omega) (hr1u ▸ List.mem_of_mem_take hvS)
          · exact uR.2.2 hwk_eq
      exact not_pfaffian_bicBoth_H37c hpf hadj hdegW hdegU hHbr hu1w1 pm' hpm' hpm'_x
        P_new Q_new hP_nox hQ_nox hPQ_disj (hP_hd ▸ hzi_x1) (hP_last ▸ hw1_y2)
        (hQ_hd ▸ hz1_x2) (hQ_last ▸ hwk_y1)
    · have hqb_lt_qa : q_b < q_a := by omega
      have hpa_lt_pb : p_a < p_b := by
        by_contra hge
        have hpeq : p_a = p_b := by omega
        have hSeq : S.verts[q_a]'hqa_lt = S.verts[q_b]'hqb_lt := by rw [hqa_eq, hqb_eq]; simp only [hpeq]
        have hqeq : q_a = q_b := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp S.hnodup)
          (a₁ := ⟨q_a, hqa_lt⟩) (a₂ := ⟨q_b, hqb_lt⟩) hSeq)
        omega
      have hex_p2 : ∃ d, ∃ hlt : p_a + 1 + d < R.verts.length,
          ∃ q, ∃ hq : q < q_a, R.verts[p_a + 1 + d]'hlt = S.verts[q]'(by omega) :=
        ⟨p_b - (p_a + 1), by omega, q_b, hqb_lt_qa, by
          simp only [show p_a + 1 + (p_b - (p_a + 1)) = p_b by omega]; exact hqb_eq.symm⟩
      let d₂ := Nat.find hex_p2
      have hd2_spec := Nat.find_spec hex_p2
      let p₂ := p_a + 1 + d₂
      have hp2_lt : p₂ < R.verts.length := hd2_spec.1
      rcases hd2_spec.2 with ⟨q₂, hq2_lt_qa, hp2_eq⟩
      have hq2_lt : q₂ < S.verts.length := by omega
      have hp2_min : ∀ p (hp : p < p₂), ∀ q (hq : q < q_a),
          R.verts[p]'(by omega) ≠ S.verts[q]'(by omega) := by
        intro p hp q hq heq
        by_cases h1 : p < p_a
        · exact hpa_min p h1 (heq ▸ List.getElem_mem (by omega))
        · by_cases h2 : p = p_a
          · subst h2
            have hSeq : S.verts[q_a]'hqa_lt = S.verts[q]'(by omega) := hqa_eq.trans heq
            have hidx_eq : _ = _ := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp S.hnodup)
              (a₁ := ⟨q_a, hqa_lt⟩) (a₂ := ⟨q, by omega⟩) hSeq)
            dsimp only at *; omega
          · have hd_lt : p - (p_a + 1) < d₂ := by omega
            exact Nat.find_min hex_p2 hd_lt ⟨by omega, q, hq, by
              simpa [show p_a + 1 + (p - (p_a + 1)) = p by omega] using heq⟩
      let C_R := (R.verts.drop p_a).take (p₂ - p_a)
      let C_S := (S.verts.drop q₂).take (q_a - q₂)
      let C := C_R ++ C_S
      have hCR_len : C_R.length = p₂ - p_a := by simp [C_R, Nat.min_eq_left (show p₂ - p_a ≤ R.verts.length - p_a by omega)]
      have hCS_len' : C_S.length = q_a - q₂ := by simp [C_S, Nat.min_eq_left (show q_a - q₂ ≤ S.verts.length - q₂ by omega)]
      have hC_len : C.length = (p₂ - p_a) + (q_a - q₂) := by simp [C, hCR_len, hCS_len']
      have hC_ne : C ≠ [] := by intro h; have := congrArg List.length h; simp only [List.length_nil] at this; rw [hC_len] at this; omega
      have hC_nd : C.Nodup := by
        rw [List.nodup_append]
        refine ⟨R.hnodup.drop.take, S.hnodup.drop.take, fun a ha b hb hab ↦ ?_⟩
        subst hab
        obtain ⟨r1, hr1, hr1a⟩ := List.getElem_of_mem ha
        obtain ⟨r2, hr2, hr2a⟩ := List.getElem_of_mem hb
        rw [hCR_len] at hr1; rw [hCS_len'] at hr2
        simp only [C_R, List.getElem_take, List.getElem_drop] at hr1a
        simp only [C_S, List.getElem_take, List.getElem_drop] at hr2a
        exact hp2_min (p_a + r1) (by omega) (q₂ + r2) (by omega) (hr1a.trans hr2a.symm)
      have hC_getR : ∀ r (hr : r < p₂ - p_a), C[r]'(by rw [hC_len]; omega) = R.verts[p_a + r]'(by omega) := fun r hr ↦ by
        rw [List.getElem_append_left (by rw [hCR_len]; omega)]; simp [C_R]
      have hC_getS : ∀ r (hr : r < q_a - q₂),
          C[p₂ - p_a + r]'(by rw [hC_len]; omega) = S.verts[q₂ + r]'(by omega) := fun r hr ↦ by
        rw [List.getElem_append_right (by rw [hCR_len]; omega)]; simp [C_S, hCR_len]
      let pmK' := (cycPermList C hC_nd hC_ne).trans pmK
      have hpmK'_R : ∀ r (hr : r + 1 < p₂ - p_a),
          pmK' (R.verts[p_a + r]'(by omega)) = pmK (R.verts[p_a + r + 1]'(by omega)) := fun r hr ↦ by
        have h1 := cycPermList_getElem C hC_nd hC_ne r (by rw [hC_len]; omega)
        rw [hC_getR r (by omega)] at h1
        have hmod : (r + 1) % C.length = r + 1 := Nat.mod_eq_of_lt (by rw [hC_len]; omega)
        simp only [hmod, hC_getR (r + 1) hr] at h1
        change pmK (cycPermList C hC_nd hC_ne _) = _; rw [h1]; congr 1
      have hpmK'_R_end : pmK' (R.verts[p₂ - 1]'(by omega)) = pmK (S.verts[q₂]'hq2_lt) := by
        have h1 := cycPermList_getElem C hC_nd hC_ne (p₂ - p_a - 1) (by rw [hC_len]; omega)
        have h2 := hC_getR (p₂ - p_a - 1) (by omega)
        simp only [show p_a + (p₂ - p_a - 1) = p₂ - 1 by omega] at h2; rw [h2] at h1
        have hmod : (p₂ - p_a - 1 + 1) % C.length = p₂ - p_a := by
          rw [show p₂ - p_a - 1 + 1 = p₂ - p_a by omega]; exact Nat.mod_eq_of_lt (by rw [hC_len]; omega)
        simp only [hmod] at h1
        have h3 := hC_getS 0 (by omega); simp only [Nat.add_zero] at h3; rw [h3] at h1
        change pmK (cycPermList C hC_nd hC_ne _) = _; rw [h1]
      have hpmK'_S : ∀ r (hr : r + 1 < q_a - q₂),
          pmK' (S.verts[q₂ + r]'(by omega)) = pmK (S.verts[q₂ + r + 1]'(by omega)) := fun r hr ↦ by
        have h1 := cycPermList_getElem C hC_nd hC_ne (p₂ - p_a + r) (by rw [hC_len]; omega)
        rw [hC_getS r (by omega)] at h1
        have hmod : (p₂ - p_a + r + 1) % C.length = p₂ - p_a + (r + 1) := by
          rw [show p₂ - p_a + r + 1 = p₂ - p_a + (r + 1) by omega]; exact Nat.mod_eq_of_lt (by rw [hC_len]; omega)
        simp only [hmod, hC_getS (r + 1) hr] at h1
        change pmK (cycPermList C hC_nd hC_ne _) = _; rw [h1]; congr 1
      have hpmK'_S_end : pmK' (S.verts[q_a - 1]'(by omega)) = pmK (R.verts[p_a]'hpa_lt) := by
        have h1 := cycPermList_getElem C hC_nd hC_ne (p₂ - p_a + (q_a - q₂ - 1)) (by rw [hC_len]; omega)
        have h2 := hC_getS (q_a - q₂ - 1) (by omega)
        simp only [show q₂ + (q_a - q₂ - 1) = q_a - 1 by omega] at h2; rw [h2] at h1
        have hmod : (p₂ - p_a + (q_a - q₂ - 1) + 1) % C.length = 0 := by
          rw [show p₂ - p_a + (q_a - q₂ - 1) + 1 = C.length by rw [hC_len]; omega]; exact Nat.mod_self _
        simp only [hmod] at h1
        have h3 := hC_getR 0 (by omega); simp only [Nat.add_zero] at h3; rw [h3] at h1
        change pmK (cycPermList C hC_nd hC_ne _) = _; rw [h1]
      have hpmK'_notC : ∀ u, u ∉ C → pmK' u = pmK u := fun u hu ↦ by
        change pmK (cycPermList C hC_nd hC_ne u) = pmK u; rw [cycPermList_notMem C hC_nd hC_ne u hu]
      have hpmK' : ∀ u, K.adj u (pmK' u) := fun u ↦ by
        by_cases huC : u ∈ C
        · obtain ⟨idx, hidx, hidxu⟩ := List.getElem_of_mem huC
          rw [hC_len] at hidx
          by_cases h1 : idx < p₂ - p_a
          · have hu_eq : u = R.verts[p_a + idx]'(by omega) := by rw [← hidxu, hC_getR idx h1]
            rw [hu_eq]
            by_cases h2 : idx + 1 < p₂ - p_a
            · rw [hpmK'_R idx h2]; exact R.hstep (p_a + idx) (by omega)
            · have he : p_a + idx = p₂ - 1 := by omega
              simp only [he, hpmK'_R_end, ← hp2_eq]
              have h1' : R.verts[p₂]'hp2_lt = R.verts[p₂ - 1 + 1]'(by omega) := by congr 1; omega
              rw [h1']; exact R.hstep (p₂ - 1) (by omega)
          · let r := idx - (p₂ - p_a)
            have hr : r < q_a - q₂ := by omega
            have hu_eq : u = S.verts[q₂ + r]'(by omega) := by
              have hidx' : C[idx]'(by rw [hC_len]; omega) = C[p₂ - p_a + r]'(by rw [hC_len]; omega) := by congr 1; omega
              rw [← hidxu, hidx', hC_getS r hr]
            rw [hu_eq]
            by_cases h2 : r + 1 < q_a - q₂
            · rw [hpmK'_S r h2]; exact S.hstep (q₂ + r) (by omega)
            · have he : q₂ + r = q_a - 1 := by omega
              simp only [he, hpmK'_S_end, ← hqa_eq]
              have h1' : S.verts[q_a]'hqa_lt = S.verts[q_a - 1 + 1]'(by omega) := by congr 1; omega
              rw [h1']; exact S.hstep (q_a - 1) (by omega)
        · rw [hpmK'_notC u huC]; exact hpmK u
      have hRp2_memC : R.verts[p₂]'hp2_lt ∈ C := by
        have h := hC_getS 0 (by omega); simp only [Nat.add_zero] at h
        rw [hp2_eq, ← h]; exact List.getElem_mem _
      have hSqa_memC : S.verts[q_a]'hqa_lt ∈ C := by
        have h := hC_getR 0 (by omega); simp only [Nat.add_zero] at h
        rw [hqa_eq, ← h]; exact List.getElem_mem _
      have hex_pL : ∃ d, ∃ hd : d < R.verts.length, R.verts[R.verts.length - 1 - d]'(by omega) ∈ C :=
        ⟨R.verts.length - 1 - p₂, by omega, by simpa [show R.verts.length - 1 - (R.verts.length - 1 - p₂) = p₂ by omega] using hRp2_memC⟩
      let d_pL := Nat.find hex_pL
      have hdpL_spec := Nat.find_spec hex_pL
      let p_L := R.verts.length - 1 - d_pL
      have hpL_lt : p_L < R.verts.length := by have := hdpL_spec.1; omega
      have hpL_memC : R.verts[p_L]'hpL_lt ∈ C := hdpL_spec.2
      have hpL_max : ∀ p (hp : p < R.verts.length), p_L < p → R.verts[p]'hp ∉ C := fun p hp hgt hmem ↦ by
        have hd_lt : R.verts.length - 1 - p < d_pL := by have := hdpL_spec.1; omega
        exact Nat.find_min hex_pL hd_lt ⟨by omega, by simpa [show R.verts.length - 1 - (R.verts.length - 1 - p) = p by omega] using hmem⟩
      have hp2_le_pL : p₂ ≤ p_L := by by_contra hgt; exact hpL_max p₂ hp2_lt (by omega) hRp2_memC
      have hpL_in_CS : R.verts[p_L]'hpL_lt ∈ C_S := by
        rcases List.mem_append.mp hpL_memC with hCR | hCS
        · exfalso
          obtain ⟨r, hr, hru⟩ := List.getElem_of_mem hCR
          rw [hCR_len] at hr; simp only [C_R, List.getElem_take, List.getElem_drop] at hru
          have hidx_eq : _ = _ := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp R.hnodup)
            (a₁ := ⟨p_a + r, by omega⟩) (a₂ := ⟨p_L, hpL_lt⟩) hru)
          dsimp only at *; omega
        · exact hCS
      obtain ⟨r_qL, hr_qL, hr_qL_eq⟩ := List.getElem_of_mem hpL_in_CS
      rw [hCS_len'] at hr_qL; simp only [C_S, List.getElem_take, List.getElem_drop] at hr_qL_eq
      let q_L := q₂ + r_qL
      have hqL_ge : q₂ ≤ q_L := Nat.le_add_right q₂ r_qL
      have hqL_lt_qa : q_L < q_a := by omega
      have hqL_eq : S.verts[q_L]'(by omega) = R.verts[p_L]'hpL_lt := hr_qL_eq
      have hex_qL : ∃ d, ∃ hd : d < S.verts.length, S.verts[S.verts.length - 1 - d]'(by omega) ∈ C :=
        ⟨S.verts.length - 1 - q_a, by omega, by simpa [show S.verts.length - 1 - (S.verts.length - 1 - q_a) = q_a by omega] using hSqa_memC⟩
      let d_qLS := Nat.find hex_qL
      have hdqLS_spec := Nat.find_spec hex_qL
      let q_LS := S.verts.length - 1 - d_qLS
      have hqLS_lt : q_LS < S.verts.length := by have := hdqLS_spec.1; omega
      have hqLS_memC : S.verts[q_LS]'hqLS_lt ∈ C := hdqLS_spec.2
      have hqLS_max : ∀ q (hq : q < S.verts.length), q_LS < q → S.verts[q]'hq ∉ C := fun q hq hgt hmem ↦ by
        have hd_lt : S.verts.length - 1 - q < d_qLS := by have := hdqLS_spec.1; omega
        exact Nat.find_min hex_qL hd_lt ⟨by omega, by simpa [show S.verts.length - 1 - (S.verts.length - 1 - q) = q by omega] using hmem⟩
      have hqa_le_qLS : q_a ≤ q_LS := by by_contra hgt; exact hqLS_max q_a hqa_lt (by omega) hSqa_memC
      have hqLS_in_CR : S.verts[q_LS]'hqLS_lt ∈ C_R := by
        rcases List.mem_append.mp hqLS_memC with hCR | hCS
        · exact hCR
        · exfalso
          obtain ⟨r, hr, hru⟩ := List.getElem_of_mem hCS
          rw [hCS_len'] at hr; simp only [C_S, List.getElem_take, List.getElem_drop] at hru
          have hidx_eq : _ = _ := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp S.hnodup)
            (a₁ := ⟨q₂ + r, by omega⟩) (a₂ := ⟨q_LS, hqLS_lt⟩) hru)
          dsimp only at *; omega
      obtain ⟨r_pLS, hr_pLS, hr_pLS_eq⟩ := List.getElem_of_mem hqLS_in_CR
      rw [hCR_len] at hr_pLS; simp only [C_R, List.getElem_take, List.getElem_drop] at hr_pLS_eq
      let p_LS := p_a + r_pLS
      have hpLS_ge : p_a ≤ p_LS := Nat.le_add_right p_a r_pLS
      have hpLS_lt_p2 : p_LS < p₂ := by omega
      have hpLS_eq : R.verts[p_LS]'(by omega) = S.verts[q_LS]'hqLS_lt := hr_pLS_eq
      have hR_pre_notC : ∀ p (hp : p < p_a), R.verts[p]'(by omega) ∉ C := fun p hp hmem ↦ by
        rcases List.mem_append.mp hmem with hCR | hCS
        · obtain ⟨r, hr, hru⟩ := List.getElem_of_mem hCR
          rw [hCR_len] at hr; simp only [C_R, List.getElem_take, List.getElem_drop] at hru
          have hidx_eq : _ = _ := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp R.hnodup)
            (a₁ := ⟨p_a + r, by omega⟩) (a₂ := ⟨p, by omega⟩) hru)
          dsimp only at *; omega
        · exact hpa_min p hp (List.mem_of_mem_drop (List.mem_of_mem_take hCS))
      have hS_pre_notC : ∀ q (hq : q < q₂), S.verts[q]'(by omega) ∉ C := fun q hq hmem ↦ by
        rcases List.mem_append.mp hmem with hCR | hCS
        · obtain ⟨r, hr, hru⟩ := List.getElem_of_mem hCR
          rw [hCR_len] at hr; simp only [C_R, List.getElem_take, List.getElem_drop] at hru
          exact hp2_min (p_a + r) (by omega) q (by omega) hru
        · obtain ⟨r, hr, hru⟩ := List.getElem_of_mem hCS
          rw [hCS_len'] at hr; simp only [C_S, List.getElem_take, List.getElem_drop] at hru
          have hidx_eq : _ = _ := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp S.hnodup)
            (a₁ := ⟨q₂ + r, by omega⟩) (a₂ := ⟨q, by omega⟩) hru)
          dsimp only at *; omega
      let R1 := R.verts.take p_a
      let R2 := ((S.verts.drop q_L).take (q_a - q_L)).reverse
      let R3 := R.verts.drop (p_L + 1)
      let R_new_v := R1 ++ (R2 ++ R3)
      have hR1_len : R1.length = p_a := by simp [R1, Nat.min_eq_left (Nat.le_of_lt hpa_lt)]
      have hR2_len : R2.length = q_a - q_L := by simp [R2, Nat.min_eq_left (show q_a - q_L ≤ S.verts.length - q_L by omega)]
      have hR3_len : R3.length = R.verts.length - (p_L + 1) := by simp [R3]
      have hR2_ne : R2 ≠ [] := by intro h; have := congrArg List.length h; simp only [List.length_nil] at this; rw [hR2_len] at this; omega
      have hRnew_ne : R_new_v ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.append_ne_nil_of_left_ne_nil hR2_ne _)
      have hR2_sub_C : ∀ u ∈ R2, u ∈ C := fun u hu ↦ by
        simp only [R2, List.mem_reverse] at hu
        obtain ⟨r, hr, hru⟩ := List.getElem_of_mem hu
        simp only [List.length_take, List.length_drop, Nat.min_eq_left (show q_a - q_L ≤ S.verts.length - q_L by omega)] at hr
        simp only [List.getElem_take, List.getElem_drop] at hru
        have h1 := hC_getS (q_L - q₂ + r) (by omega)
        simp only [show q₂ + (q_L - q₂ + r) = q_L + r by omega] at h1
        rw [← hru, ← h1]; exact List.getElem_mem _
      have hRnew_nd : R_new_v.Nodup := by
        rw [List.nodup_append, List.nodup_append]
        refine ⟨R.hnodup.take, ⟨List.nodup_reverse.mpr S.hnodup.drop.take, R.hnodup.drop, fun a ha b hb hab ↦ ?_⟩,
          fun a ha b hb hab ↦ ?_⟩
        · subst hab
          obtain ⟨r, hr, hru⟩ := List.getElem_of_mem hb
          simp only [R3, List.length_drop] at hr; simp only [R3, List.getElem_drop] at hru
          exact hpL_max (p_L + 1 + r) (by omega) (by omega) (hru ▸ hR2_sub_C _ ha)
        · subst hab
          obtain ⟨r1, hr1, hr1a⟩ := List.getElem_of_mem ha
          rw [hR1_len] at hr1; simp only [R1, List.getElem_take] at hr1a
          rcases List.mem_append.mp hb with h2 | h3
          · exact hR_pre_notC r1 hr1 (hr1a ▸ hR2_sub_C _ h2)
          · obtain ⟨r3, hr3, hr3a⟩ := List.getElem_of_mem h3
            simp only [R3, List.length_drop] at hr3; simp only [R3, List.getElem_drop] at hr3a
            have hidx_eq : _ = _ := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp R.hnodup)
              (a₁ := ⟨r1, by omega⟩) (a₂ := ⟨p_L + 1 + r3, by omega⟩) (hr1a.trans hr3a.symm))
            dsimp only at *; omega
      have hRnew_step : ∀ r (hr : r + 1 < R_new_v.length),
          K.adj (R_new_v[r]'(by omega)) (pmK' (R_new_v[r + 1]'hr)) := by
        intro r hr
        simp only [R_new_v, List.length_append, hR1_len, hR2_len, hR3_len] at hr
        by_cases h1 : r + 1 < p_a
        · rw [List.getElem_append_left (by rw [hR1_len]; omega), List.getElem_append_left (by rw [hR1_len]; omega)]
          simp only [R1, List.getElem_take]
          rw [hpmK'_notC _ (hR_pre_notC (r + 1) h1)]; exact R.hstep r (by omega)
        · by_cases h2 : r < p_a
          · have hr_eq : r = p_a - 1 := by omega
            rw [List.getElem_append_left (by rw [hR1_len]; omega), List.getElem_append_right (by rw [hR1_len]; omega)]
            simp only [R1, hR1_len, List.getElem_take, show r + 1 - p_a = 0 by omega]
            rw [List.getElem_append_left (by rw [hR2_len]; omega)]
            simp only [R2, List.getElem_reverse, List.getElem_take, List.getElem_drop,
              List.length_take, List.length_drop, Nat.min_eq_left (show q_a - q_L ≤ S.verts.length - q_L by omega),
              Nat.sub_zero, show q_L + (q_a - q_L - 1) = q_a - 1 by omega, hpmK'_S_end]
            have h1' : R.verts[p_a]'hpa_lt = R.verts[r + 1]'(by omega) := by congr 1; omega
            rw [h1']; exact R.hstep r (by omega)
          · have hle1 : R1.length ≤ r := by rw [hR1_len]; omega
            have hle2 : R1.length ≤ r + 1 := by rw [hR1_len]; omega
            rw [List.getElem_append_right hle1, List.getElem_append_right hle2]
            simp only [hR1_len]
            let r' := r - p_a
            have hr' : r + 1 - p_a = r' + 1 := by omega
            simp only [hr']
            by_cases h3 : r' + 1 < q_a - q_L
            · rw [List.getElem_append_left (by rw [hR2_len]; omega), List.getElem_append_left (by rw [hR2_len]; omega)]
              simp only [R2, List.getElem_reverse, List.getElem_take, List.getElem_drop,
                List.length_take, List.length_drop, Nat.min_eq_left (show q_a - q_L ≤ S.verts.length - q_L by omega)]
              have hst' := hpmK'_S (q_L - q₂ + (q_a - q_L - 1 - (r' + 1))) (by omega)
              simp only [show q₂ + (q_L - q₂ + (q_a - q_L - 1 - (r' + 1))) = q_L + (q_a - q_L - 1 - (r' + 1)) by omega,
                show q_L + (q_a - q_L - 1 - (r' + 1)) + 1 = q_L + (q_a - q_L - 1 - r') by omega] at hst'
              rw [hst']; exact hpmK _
            · by_cases h4 : r' < q_a - q_L
              · have hr'_eq : r' = q_a - q_L - 1 := by omega
                rw [List.getElem_append_left (by rw [hR2_len]; omega), List.getElem_append_right (by rw [hR2_len]; omega)]
                simp only [R2, R3, hR2_len, List.getElem_reverse, List.getElem_take, List.getElem_drop,
                  List.length_take, List.length_drop, Nat.min_eq_left (show q_a - q_L ≤ S.verts.length - q_L by omega),
                  show q_a - q_L - 1 - (r - p_a) = 0 by omega, show r' + 1 - (q_a - q_L) = 0 by omega, Nat.add_zero]
                rw [hqL_eq, hpmK'_notC _ (hpL_max (p_L + 1) (by omega) (by omega))]
                exact R.hstep p_L (by omega)
              · rw [List.getElem_append_right (by rw [hR2_len]; omega), List.getElem_append_right (by rw [hR2_len]; omega)]
                simp only [R3, hR2_len, List.getElem_drop]
                have hidx : p_L + 1 + (r' + 1 - (q_a - q_L)) = p_L + 1 + (r' - (q_a - q_L)) + 1 := by omega
                simp only [hidx]
                rw [hpmK'_notC _ (hpL_max _ (by omega) (by omega))]
                exact R.hstep (p_L + 1 + (r' - (q_a - q_L))) (by omega)
      let R_new : DirPath K pmK' := ⟨R_new_v, hRnew_ne, hRnew_nd, hRnew_step⟩
      let S1 := S.verts.take q₂
      let S2 := ((R.verts.drop p_LS).take (p₂ - p_LS)).reverse
      let S3 := S.verts.drop (q_LS + 1)
      let S_new_v := S1 ++ (S2 ++ S3)
      have hS1_len : S1.length = q₂ := by simp [S1, Nat.min_eq_left (Nat.le_of_lt hq2_lt)]
      have hS2_len : S2.length = p₂ - p_LS := by simp [S2, Nat.min_eq_left (show p₂ - p_LS ≤ R.verts.length - p_LS by omega)]
      have hS3_len : S3.length = S.verts.length - (q_LS + 1) := by simp [S3]
      have hS2_ne : S2 ≠ [] := by intro h; have := congrArg List.length h; simp only [List.length_nil] at this; rw [hS2_len] at this; omega
      have hSnew_ne : S_new_v ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.append_ne_nil_of_left_ne_nil hS2_ne _)
      have hS2_sub_C : ∀ u ∈ S2, u ∈ C := fun u hu ↦ by
        simp only [S2, List.mem_reverse] at hu
        obtain ⟨r, hr, hru⟩ := List.getElem_of_mem hu
        simp only [List.length_take, List.length_drop, Nat.min_eq_left (show p₂ - p_LS ≤ R.verts.length - p_LS by omega)] at hr
        simp only [List.getElem_take, List.getElem_drop] at hru
        have h1 := hC_getR (p_LS - p_a + r) (by omega)
        simp only [show p_a + (p_LS - p_a + r) = p_LS + r by omega] at h1
        rw [← hru, ← h1]; exact List.getElem_mem _
      have hSnew_nd : S_new_v.Nodup := by
        rw [List.nodup_append, List.nodup_append]
        refine ⟨S.hnodup.take, ⟨List.nodup_reverse.mpr R.hnodup.drop.take, S.hnodup.drop, fun a ha b hb hab ↦ ?_⟩,
          fun a ha b hb hab ↦ ?_⟩
        · subst hab
          obtain ⟨r, hr, hru⟩ := List.getElem_of_mem hb
          simp only [S3, List.length_drop] at hr; simp only [S3, List.getElem_drop] at hru
          exact hqLS_max (q_LS + 1 + r) (by omega) (by omega) (hru ▸ hS2_sub_C _ ha)
        · subst hab
          obtain ⟨r1, hr1, hr1a⟩ := List.getElem_of_mem ha
          rw [hS1_len] at hr1; simp only [S1, List.getElem_take] at hr1a
          rcases List.mem_append.mp hb with h2 | h3
          · exact hS_pre_notC r1 hr1 (hr1a ▸ hS2_sub_C _ h2)
          · obtain ⟨r3, hr3, hr3a⟩ := List.getElem_of_mem h3
            simp only [S3, List.length_drop] at hr3; simp only [S3, List.getElem_drop] at hr3a
            have hidx_eq : _ = _ := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp S.hnodup)
              (a₁ := ⟨r1, by omega⟩) (a₂ := ⟨q_LS + 1 + r3, by omega⟩) (hr1a.trans hr3a.symm))
            dsimp only at *; omega
      have hSnew_step : ∀ r (hr : r + 1 < S_new_v.length),
          K.adj (S_new_v[r]'(by omega)) (pmK' (S_new_v[r + 1]'hr)) := by
        intro r hr
        simp only [S_new_v, List.length_append, hS1_len, hS2_len, hS3_len] at hr
        by_cases h1 : r + 1 < q₂
        · rw [List.getElem_append_left (by rw [hS1_len]; omega), List.getElem_append_left (by rw [hS1_len]; omega)]
          simp only [S1, List.getElem_take]
          rw [hpmK'_notC _ (hS_pre_notC (r + 1) h1)]; exact S.hstep r (by omega)
        · by_cases h2 : r < q₂
          · have hr_eq : r = q₂ - 1 := by omega
            rw [List.getElem_append_left (by rw [hS1_len]; omega), List.getElem_append_right (by rw [hS1_len]; omega)]
            simp only [S1, hS1_len, List.getElem_take, show r + 1 - q₂ = 0 by omega]
            rw [List.getElem_append_left (by rw [hS2_len]; omega)]
            simp only [S2, List.getElem_reverse, List.getElem_take, List.getElem_drop,
              List.length_take, List.length_drop, Nat.min_eq_left (show p₂ - p_LS ≤ R.verts.length - p_LS by omega),
              Nat.sub_zero, show p_LS + (p₂ - p_LS - 1) = p₂ - 1 by omega, hpmK'_R_end]
            have h1' : S.verts[q₂]'hq2_lt = S.verts[r + 1]'(by omega) := by congr 1; omega
            rw [h1']; exact S.hstep r (by omega)
          · have hle1 : S1.length ≤ r := by rw [hS1_len]; omega
            have hle2 : S1.length ≤ r + 1 := by rw [hS1_len]; omega
            rw [List.getElem_append_right hle1, List.getElem_append_right hle2]
            simp only [hS1_len]
            let r' := r - q₂
            have hr' : r + 1 - q₂ = r' + 1 := by omega
            simp only [hr']
            by_cases h3 : r' + 1 < p₂ - p_LS
            · rw [List.getElem_append_left (by rw [hS2_len]; omega), List.getElem_append_left (by rw [hS2_len]; omega)]
              simp only [S2, List.getElem_reverse, List.getElem_take, List.getElem_drop,
                List.length_take, List.length_drop, Nat.min_eq_left (show p₂ - p_LS ≤ R.verts.length - p_LS by omega)]
              have hst' := hpmK'_R (p_LS - p_a + (p₂ - p_LS - 1 - (r' + 1))) (by omega)
              simp only [show p_a + (p_LS - p_a + (p₂ - p_LS - 1 - (r' + 1))) = p_LS + (p₂ - p_LS - 1 - (r' + 1)) by omega,
                show p_LS + (p₂ - p_LS - 1 - (r' + 1)) + 1 = p_LS + (p₂ - p_LS - 1 - r') by omega] at hst'
              rw [hst']; exact hpmK _
            · by_cases h4 : r' < p₂ - p_LS
              · have hr'_eq : r' = p₂ - p_LS - 1 := by omega
                rw [List.getElem_append_left (by rw [hS2_len]; omega), List.getElem_append_right (by rw [hS2_len]; omega)]
                simp only [S2, S3, hS2_len, List.getElem_reverse, List.getElem_take, List.getElem_drop,
                  List.length_take, List.length_drop, Nat.min_eq_left (show p₂ - p_LS ≤ R.verts.length - p_LS by omega),
                  show p₂ - p_LS - 1 - (r - q₂) = 0 by omega, show r' + 1 - (p₂ - p_LS) = 0 by omega, Nat.add_zero]
                rw [hpLS_eq, hpmK'_notC _ (hqLS_max (q_LS + 1) (by omega) (by omega))]
                exact S.hstep q_LS (by omega)
              · rw [List.getElem_append_right (by rw [hS2_len]; omega), List.getElem_append_right (by rw [hS2_len]; omega)]
                simp only [S3, hS2_len, List.getElem_drop]
                have hidx : q_LS + 1 + (r' + 1 - (p₂ - p_LS)) = q_LS + 1 + (r' - (p₂ - p_LS)) + 1 := by omega
                simp only [hidx]
                rw [hpmK'_notC _ (hqLS_max _ (by omega) (by omega))]
                exact S.hstep (q_LS + 1 + (r' - (p₂ - p_LS))) (by omega)
      let S_new : DirPath K pmK' := ⟨S_new_v, hSnew_ne, hSnew_nd, hSnew_step⟩
      have hRnew_hd : pmK' R_new.head = z1K := by
        by_cases hpa0 : p_a = 0
        · have hR1_nil : R1 = [] := by simp [R1, hpa0]
          have h0 : R_new.head = S.verts[q_a - 1]'(by omega) := by
            simp only [R_new, R_new_v, hR1_nil, List.nil_append, DirPath.head,
              List.head_append_of_ne_nil hR2_ne, R2, List.head_reverse]
            rw [List.getLast_eq_getElem]
            simp [List.getElem_take, List.getElem_drop, Nat.min_eq_left (show q_a - q_L ≤ S.verts.length - q_L by omega),
              show q_L + (q_a - q_L - 1) = q_a - 1 by omega]
          rw [h0, hpmK'_S_end]
          have : R.verts[p_a]'hpa_lt = R.head := by simp [DirPath.head, List.head_eq_getElem_zero, hpa0]
          rw [this, hR_hd]
        · have hR1_ne : R1 ≠ [] := by intro h; have := congrArg List.length h; simp only [List.length_nil] at this; rw [hR1_len] at this; omega
          have h0 : R_new.head = R.head := by
            simp only [R_new, R_new_v, DirPath.head, List.head_append_of_ne_nil hR1_ne, R1]
            rw [List.head_eq_getElem_zero]; simp [List.getElem_take, List.head_eq_getElem_zero]
          rw [h0, hpmK'_notC R.head (by simpa [DirPath.head, List.head_eq_getElem_zero] using hR_pre_notC 0 (by omega)), hR_hd]
      have hRnew_last : R_new.last = w1K := by
        by_cases hR3 : R3 = []
        · have hpL_end : p_L = R.verts.length - 1 := by
            have := congrArg List.length hR3; simp only [List.length_nil] at this; rw [hR3_len] at this; omega
          have h0 : R_new.last = S.verts[q_L]'(by omega) := by
            simp only [R_new, R_new_v, hR3, List.append_nil, DirPath.last,
              List.getLast_append_of_ne_nil _ hR2_ne, R2, List.getLast_reverse]
            rw [List.head_eq_getElem_zero]; simp [List.getElem_take, List.getElem_drop]
          rw [h0, hqL_eq, ← hR_last]; simp [DirPath.last, List.getLast_eq_getElem, hpL_end]
        · have h0 : R_new.last = R.last := by
            simp only [R_new, R_new_v, DirPath.last,
              List.getLast_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ hR3),
              List.getLast_append_of_ne_nil _ hR3, R3]
            exact List.getLast_drop _
          rw [h0, hR_last]
      have hSnew_hd : H.adj w_k (pmK' S_new.head).1 := by
        by_cases hq20 : q₂ = 0
        · have hS1_nil : S1 = [] := by simp [S1, hq20]
          have h0 : S_new.head = R.verts[p₂ - 1]'(by omega) := by
            simp only [S_new, S_new_v, hS1_nil, List.nil_append, DirPath.head,
              List.head_append_of_ne_nil hS2_ne, S2, List.head_reverse]
            rw [List.getLast_eq_getElem]
            simp [List.getElem_take, List.getElem_drop, Nat.min_eq_left (show p₂ - p_LS ≤ R.verts.length - p_LS by omega),
              show p_LS + (p₂ - p_LS - 1) = p₂ - 1 by omega]
          rw [h0, hpmK'_R_end]
          have : S.verts[q₂]'hq2_lt = S.head := by simp [DirPath.head, List.head_eq_getElem_zero, hq20]
          rw [this]; exact hS_hd
        · have hS1_ne : S1 ≠ [] := by intro h; have := congrArg List.length h; simp only [List.length_nil] at this; rw [hS1_len] at this; omega
          have h0 : S_new.head = S.head := by
            simp only [S_new, S_new_v, DirPath.head, List.head_append_of_ne_nil hS1_ne, S1]
            rw [List.head_eq_getElem_zero]; simp [List.getElem_take, List.head_eq_getElem_zero]
          rw [h0, hpmK'_notC S.head (by simpa [DirPath.head, List.head_eq_getElem_zero] using hS_pre_notC 0 (by omega))]
          exact hS_hd
      have hSnew_last : H.adj S_new.last.1 z_i := by
        by_cases hS3 : S3 = []
        · have hqLS_end : q_LS = S.verts.length - 1 := by
            have := congrArg List.length hS3; simp only [List.length_nil] at this; rw [hS3_len] at this; omega
          have h0 : S_new.last = R.verts[p_LS]'(by omega) := by
            simp only [S_new, S_new_v, hS3, List.append_nil, DirPath.last,
              List.getLast_append_of_ne_nil _ hS2_ne, S2, List.getLast_reverse]
            rw [List.head_eq_getElem_zero]; simp [List.getElem_take, List.getElem_drop]
          rw [h0, hpLS_eq]
          have : S.verts[q_LS]'hqLS_lt = S.last := by simp [DirPath.last, List.getLast_eq_getElem, hqLS_end]
          rw [this]; exact hS_last
        · have h0 : S_new.last = S.last := by
            simp only [S_new, S_new_v, DirPath.last,
              List.getLast_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ hS3),
              List.getLast_append_of_ne_nil _ hS3, S3]
            exact List.getLast_drop _
          rw [h0]; exact hS_last
      have hlt_len : R_new.verts.length + S_new.verts.length < s_min := by
        rw [← hlen_eq]
        simp only [R_new, S_new, R_new_v, S_new_v, List.length_append, hR1_len, hR2_len, hR3_len,
          hS1_len, hS2_len, hS3_len]
        omega
      exact hs_min (R_new.verts.length + S_new.verts.length) hlt_len
        ⟨pmK', hpmK', R_new, S_new, hRnew_hd, hRnew_last, hSnew_hd, hSnew_last, rfl⟩


/-! ### Part 2: Peeling Shared Edges & Subcase 7.2a Planar Expansion -/

/-- Deleting a shared edge `(u₁, z_s)` at `x` (where `G.adj u₁ w₁`, `G.adj u₂ z_s`, and `u₁` has
at least one other neighbor `z_a ∉ {w₀, w₁, w₂, z_s}`) preserves `G.IsBrace`. -/
lemma isBrace_deleteEdge_sharedU_case7
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (hu1w1 : G.adj u₁ w₁.1)
    (z_s z_a : W)
    (hzs_ne : z_s ≠ w₀ ∧ z_s ≠ w₁.1 ∧ z_s ≠ w₂.1)
    (hza_ne : z_a ≠ w₀ ∧ z_a ≠ w₁.1 ∧ z_a ≠ w₂.1)
    (hza_s : z_a ≠ z_s)
    (hs1 : G.adj u₁ z_s) (hs2 : G.adj u₂ z_s) (ha1 : G.adj u₁ z_a) :
    (deleteEdge G u₁ z_s).IsBrace := by
  classical
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let G' := deleteEdge G u₁ z_s
  have hu01 : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
  have hu12 : u₁ ≠ u₂ := hdegW.1
  have hw12 : w₁.1 ≠ w₂.1 := fun h ↦ hdegU.1 (Subtype.ext h)
  have hdegU_del := hasDegTwoU_del_of_bicW' hdegW hdegU
  have hu1w0 : G.adj u₁ w₀ := ((hdegW.2 u₁).mpr (Or.inl rfl)).1
  have hu0w1 : G.adj u₀ w₁.1 := ((hdegU_del.2 w₁.1).mpr (Or.inl rfl)).1
  have hu0w2 : G.adj u₀ w₂.1 := ((hdegU_del.2 w₂.1).mpr (Or.inr rfl)).1
  have hcardH : Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} = Fintype.card U - 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
  refine ⟨hGbr.1, fun S hSne hSle ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  change (nbrU G' S).card < S.card + 2 at hlt
  have hG_S : S.card + 2 ≤ (nbrU G S).card := hGbr.2 S hSne hSle
  have hsub : nbrU G S ⊆ insert z_s (nbrU G' S) := by
    intro w hw
    simp only [nbrU, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hw ⊢
    by_cases hws : w = z_s
    · exact Or.inl hws
    · rcases hw with ⟨u, hu, hadju⟩; exact Or.inr ⟨u, hu, hadju, fun he ↦ hws he.2⟩
  have hzs_not : z_s ∉ nbrU G' S := by
    intro hmem
    have hsub2 : nbrU G S ⊆ nbrU G' S := by
      intro w hw; rcases Finset.mem_insert.mp (hsub hw) with rfl | h2; exact hmem; exact h2
    have := Finset.card_le_card hsub2; omega
  have hu1_mem : u₁ ∈ S := by
    by_contra hnot
    have hsub2 : nbrU G S ⊆ nbrU G' S := by
      intro w hw; simp only [nbrU, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rcases hw with ⟨u, hu, hadju⟩; exact ⟨u, hu, hadju, fun he ↦ hnot (he.1 ▸ hu)⟩
    have := Finset.card_le_card hsub2; omega
  have hu2_not : u₂ ∉ S := fun hu2 ↦ hzs_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₂, hu2, hs2, fun he ↦ hu12 he.1.symm⟩)
  have hw0_mem : w₀ ∈ nbrU G' S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₁, hu1_mem, hu1w0, fun he ↦ hzs_ne.1 he.2.symm⟩
  have hw1_mem : w₁.1 ∈ nbrU G' S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₁, hu1_mem, hu1w1, fun he ↦ hzs_ne.2.1 he.2.symm⟩
  have hza_mem : z_a ∈ nbrU G' S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₁, hu1_mem, ha1, fun he ↦ hza_s he.2⟩
  -- Split on whether u₀ ∈ S!
  by_cases hu0_mem : u₀ ∈ S
  · have hw2_mem : w₂.1 ∈ nbrU G' S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₀, hu0_mem, hu0w2, fun he ↦ hu01 he.1⟩
    let S₀ := (S.erase u₀).erase u₁
    have hS0_card : S₀.card = S.card - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu01.symm, hu1_mem⟩), Finset.card_erase_of_mem hu0_mem]; omega
    by_cases hS0_emp : S₀ = ∅
    · have hScard : S.card = 2 := by
        have h1 : S₀.card = 0 := by rw [hS0_emp]; rfl
        have h2 : 2 ≤ S.card := by
          have hsub' : ({u₀, u₁} : Finset U) ⊆ S := by intro u hu; simp at hu; rcases hu with rfl | rfl <;> assumption
          simpa [Finset.card_pair hu01] using Finset.card_le_card hsub'
        omega
      have h4 : 4 ≤ (nbrU G' S).card := by
        have hsub' : ({w₀, w₁.1, w₂.1, z_a} : Finset W) ⊆ nbrU G' S := by
          intro w hw; simp at hw; rcases hw with rfl | rfl | rfl | rfl <;> assumption
        have hc : ({w₀, w₁.1, w₂.1, z_a} : Finset W).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hza_ne.2.2.symm]
          · simp [hw12, hza_ne.2.1.symm]
          · simp [w₁.2.symm, w₂.2.symm, hza_ne.1.symm]
        have := Finset.card_le_card hsub'; omega
      omega
    · have hS0_ne : S₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS0_emp
      let S_H : Finset {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
        Finset.univ.filter (fun u ↦ u.1.1 ∈ S₀)
      have hSH_card : S_H.card = S₀.card := by
        refine Finset.card_bij (fun u _ ↦ u.1.1) (fun u hu ↦ (Finset.mem_filter.mp hu).2)
          (fun a _ b _ h ↦ Subtype.ext (Subtype.ext h)) (fun u hu ↦ ?_)
        have hu1 : u ≠ u₁ := (Finset.mem_erase.mp hu).1
        have hu0 : u ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
        have hu2 : u ≠ u₂ := fun h ↦ hu2_not (h ▸ (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2)
        exact ⟨⟨⟨u, hu2⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
      have hSH_ne : S_H.Nonempty := Finset.card_pos.mp (by rw [hSH_card]; exact hS0_ne.card_pos)
      have hSH_le : S_H.card + 2 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := by
        rw [hSH_card, hS0_card, hcardH]; omega
      have hH_nbr : S_H.card + 2 ≤ (nbrU H S_H).card := hHbr.2 S_H hSH_ne hSH_le
      -- Every w ∈ nbrU H S_H with w ≠ y maps to nbrU G' S \ {w₀, w₁, w₂}!
      let yH : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
      have hinj_nbr : ((nbrU H S_H).erase yH).card ≤ ((nbrU G' S) \ ({w₀, w₁.1, w₂.1} : Finset W)).card := by
        refine Finset.card_le_card_of_injOn (fun w ↦ w.1.1) (fun w hw ↦ ?_) (fun a _ b _ h ↦ Subtype.ext (Subtype.ext h))
        have hw' := Finset.mem_erase.mp (Finset.mem_coe.mp hw)
        rcases (Finset.mem_filter.mp (show w ∈ Finset.univ.filter (fun w ↦ ∃ u ∈ S_H, H.adj u w) from hw'.2)).2 with ⟨uH, huH, hadjH⟩
        have huS0 : uH.1.1 ∈ S₀ := (Finset.mem_filter.mp huH).2
        have hu1 : uH.1.1 ≠ u₁ := (Finset.mem_erase.mp huS0).1
        have huS : uH.1.1 ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp huS0).2).2
        have hw1 : w.1 ≠ w₁ := fun h ↦ hw'.1 (Subtype.ext h)
        have hGw : G.adj uH.1.1 w.1.1 := by
          simp only [H, bicBothGraph, bicontractU, bicontractW, BipGraph.dual, deleteEdge, hw1, hu1, ↓reduceIte] at hadjH
          exact hadjH.1
        rw [Finset.mem_coe, Finset.mem_sdiff]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, uH.1.1, huS, hGw, fun he ↦ hu1 he.1⟩, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨w.1.2, fun h ↦ hw1 (Subtype.ext h), fun h ↦ w.2 (Subtype.ext h)⟩
      have h3sub : ({w₀, w₁.1, w₂.1} : Finset W) ⊆ nbrU G' S := by
        intro w hw; simp at hw; rcases hw with rfl | rfl | rfl <;> assumption
      have h3card : ({w₀, w₁.1, w₂.1} : Finset W).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hw12]; simp [w₁.2.symm, w₂.2.symm]
      have h3le : 3 ≤ (nbrU G' S).card := by simpa [h3card] using Finset.card_le_card h3sub
      have hsdiff_card : ((nbrU G' S) \ ({w₀, w₁.1, w₂.1} : Finset W)).card = (nbrU G' S).card - 3 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h3sub, h3card]
      have herase_card : (nbrU H S_H).card - 1 ≤ ((nbrU H S_H).erase yH).card := Finset.pred_card_le_card_erase
      omega
  · -- u₀ ∉ S: let S₀ = S.erase u₁
    let S₀ := S.erase u₁
    have hS0_card : S₀.card = S.card - 1 := Finset.card_erase_of_mem hu1_mem
    by_cases hS0_emp : S₀ = ∅
    · have hScard : S.card = 1 := by
        have h1 : S₀.card = 0 := by rw [hS0_emp]; rfl
        have h2 := hSne.card_pos; omega
      have h3 : 3 ≤ (nbrU G' S).card := by
        have hsub' : ({w₀, w₁.1, z_a} : Finset W) ⊆ nbrU G' S := by
          intro w hw; simp at hw; rcases hw with rfl | rfl | rfl <;> assumption
        have hc : ({w₀, w₁.1, z_a} : Finset W).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hza_ne.2.1.symm]; simp [w₁.2.symm, hza_ne.1.symm]
        have := Finset.card_le_card hsub'; omega
      omega
    · have hS0_ne : S₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS0_emp
      by_cases hbig : S.card = Fintype.card U - 2
      · -- |S| = |U| - 2, so U \ S = {u₀, u₂}; hence nbrW G {z_s} ⊆ {u₁, u₂}, contradicting deg_G(z_s) ≥ 3!
        have hzs_deg : 3 ≤ (Finset.univ.filter (fun u ↦ G.adj u z_s)).card := by
          have hGd := isBrace_dual hGbr
          have h1 := hGd.2 {z_s} (Finset.singleton_nonempty z_s) (by
            rw [Finset.card_singleton]; change 1 + 2 ≤ Fintype.card W; rw [← hGbr.1]; omega)
          simpa [nbrU, BipGraph.dual, Finset.card_singleton] using h1
        have hzs_sub : Finset.univ.filter (fun u ↦ G.adj u z_s) ⊆ ({u₁, u₂} : Finset U) := by
          intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases h1 : u = u₁; · exact Or.inl h1
          by_cases h2 : u = u₂; · exact Or.inr h2
          by_cases h0 : u = u₀
          · rw [h0] at hu
            have h0' : (deleteEdge G u₀ w₀).adj u₀ z_s := ⟨hu, fun he ↦ hzs_ne.1 he.2⟩
            rcases (hdegU_del.2 z_s).mp h0' with h | h
            · exact absurd h hzs_ne.2.1
            · exact absurd h hzs_ne.2.2
          · exfalso
            have huS : u ∈ S := by
              have hcomp : (Finset.univ \ S).card = 2 := by
                rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]; omega
              have hsub2 : ({u₀, u₂} : Finset U) ⊆ Finset.univ \ S := by
                intro v hv; simp at hv; rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, ?_⟩
                rcases hv with rfl | rfl <;> assumption
              have heq2 : ({u₀, u₂} : Finset U) = Finset.univ \ S :=
                Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair hu₀, hcomp])
              by_contra hnot
              have : u ∈ ({u₀, u₂} : Finset U) := heq2 ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
              simp [h0, h2] at this
            exact hzs_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huS, hu, fun he ↦ h1 he.1⟩)
        have := (Finset.card_le_card hzs_sub).trans Finset.card_le_two; omega
      · -- |S₀| + 2 ≤ |U_H|: apply hHbr.2 to S_H!
        let S_H : Finset {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
          Finset.univ.filter (fun u ↦ u.1.1 ∈ S₀)
        have hSH_card : S_H.card = S₀.card := by
          refine Finset.card_bij (fun u _ ↦ u.1.1) (fun u hu ↦ (Finset.mem_filter.mp hu).2)
            (fun a _ b _ h ↦ Subtype.ext (Subtype.ext h)) (fun u hu ↦ ?_)
          have huS : u ∈ S := (Finset.mem_erase.mp hu).2
          have hu0 : u ≠ u₀ := fun h ↦ hu0_mem (h ▸ huS)
          have hu2 : u ≠ u₂ := fun h ↦ hu2_not (h ▸ huS)
          exact ⟨⟨⟨u, hu2⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
        have hSH_ne : S_H.Nonempty := Finset.card_pos.mp (by rw [hSH_card]; exact hS0_ne.card_pos)
        have hSH_le : S_H.card + 2 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := by
          rw [hSH_card, hS0_card, hcardH]; omega
        have hH_nbr : S_H.card + 2 ≤ (nbrU H S_H).card := hHbr.2 S_H hSH_ne hSH_le
        let yH : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
        have hinj_nbr : ((nbrU H S_H).erase yH).card ≤ ((nbrU G' S) \ ({w₀, w₁.1} : Finset W)).card := by
          refine Finset.card_le_card_of_injOn (fun w ↦ w.1.1) (fun w hw ↦ ?_) (fun a _ b _ h ↦ Subtype.ext (Subtype.ext h))
          have hw' := Finset.mem_erase.mp (Finset.mem_coe.mp hw)
          rcases (Finset.mem_filter.mp (show w ∈ Finset.univ.filter (fun w ↦ ∃ u ∈ S_H, H.adj u w) from hw'.2)).2 with ⟨uH, huH, hadjH⟩
          have huS0 : uH.1.1 ∈ S₀ := (Finset.mem_filter.mp huH).2
          have hu1 : uH.1.1 ≠ u₁ := (Finset.mem_erase.mp huS0).1
          have huS : uH.1.1 ∈ S := (Finset.mem_erase.mp huS0).2
          have hw1 : w.1 ≠ w₁ := fun h ↦ hw'.1 (Subtype.ext h)
          have hGw : G.adj uH.1.1 w.1.1 := by
            simp only [H, bicBothGraph, bicontractU, bicontractW, BipGraph.dual, deleteEdge, hw1, hu1, ↓reduceIte] at hadjH
            exact hadjH.1
          rw [Finset.mem_coe, Finset.mem_sdiff]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, uH.1.1, huS, hGw, fun he ↦ hu1 he.1⟩, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨w.1.2, fun h ↦ hw1 (Subtype.ext h)⟩
        have h2sub : ({w₀, w₁.1} : Finset W) ⊆ nbrU G' S := by
          intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption
        have h2le : 2 ≤ (nbrU G' S).card := by simpa [Finset.card_pair w₁.2.symm] using Finset.card_le_card h2sub
        have hsdiff_card : ((nbrU G' S) \ ({w₀, w₁.1} : Finset W)).card = (nbrU G' S).card - 2 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h2sub, Finset.card_pair w₁.2.symm]
        have herase_card : (nbrU H S_H).card - 1 ≤ ((nbrU H S_H).erase yH).card := Finset.pred_card_le_card_erase
        omega

/-- Dual: Deleting a shared edge `(w_s, w₁)` at `y` (where `G.adj u₁ w₁`, `G.adj w_s w₂`, and `w₁`
has at least one other neighbor `w_a ∉ {u₀, u₁, u₂, w_s}`) preserves `G.IsBrace`. -/
lemma isBrace_deleteEdge_sharedW_case7
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (hu1w1 : G.adj u₁ w₁.1)
    (w_s w_a : U)
    (hws_ne : w_s ≠ u₀ ∧ w_s ≠ u₁ ∧ w_s ≠ u₂)
    (hwa_ne : w_a ≠ u₀ ∧ w_a ≠ u₁ ∧ w_a ≠ u₂)
    (hwa_s : w_a ≠ w_s)
    (hs1 : G.adj w_s w₁.1) (hs2 : G.adj w_s w₂.1) (ha1 : G.adj w_a w₁.1) :
    (deleteEdge G w_s w₁.1).IsBrace := by
  have hGbr_d : G.dual.IsBrace := isBrace_dual hGbr
  have h5d : 5 ≤ Fintype.card W := hGbr.1 ▸ h5
  have hdegW_d := hasDegTwoW_dual hadj hdegW hdegU
  have hdegU_d := hasDegTwoU_dual (hu₀ := hu₀) (w₁ := w₁) (w₂ := w₂) hadj hdegW
  have hHbr_d : (bicBothGraph G.dual w₀ w₁.1 w₂.1 u₀ w₂.2.symm ⟨u₁, (u0_ne_u1_of_degW hdegW).symm⟩ ⟨u₂, hu₀.symm⟩).IsBrace :=
    isBrace_of_iso (bicBoth_dual_iso hadj hdegW hdegU) (isBrace_dual hHbr)
  have hdel_d : (deleteEdge G.dual w₁.1 w_s).IsBrace :=
    isBrace_deleteEdge_sharedU_case7 (G := G.dual) (u₀ := w₀) (u₁ := w₁.1) (u₂ := w₂.1) (w₀ := u₀)
      (hu₀ := w₂.2.symm) (w₁ := ⟨u₁, (u0_ne_u1_of_degW hdegW).symm⟩) (w₂ := ⟨u₂, hu₀.symm⟩)
      h5d hGbr_d hadj hdegW_d hdegU_d hHbr_d hu1w1 w_s w_a hws_ne hwa_ne hwa_s hs1 hs2 ha1
  have hbr' : (deleteEdge G.dual w₁.1 w_s).dual.IsBrace := isBrace_dual hdel_d
  exact isBrace_of_iso ⟨Equiv.refl _, Equiv.refl _, fun u w ↦ by simp [BipGraph.dual, deleteEdge, and_comm]⟩ hbr'


/-- If `M : SphereBipMap K` has `w₀` of degree 2 (`u₁, u₂`) and `u₂` of degree 3 (`w₀, z₁, z₂`),
then `u₁` and `z₁` are cofacial in `M`. -/
lemma cofacing_of_deg2W_deg3U {K : BipGraph U W} (M : SphereBipMap K)
    {w₀ z₁ z₂ : W} {u₁ u₂ : U}
    (hdegW : HasDegTwoW K w₀ u₁ u₂)
    (hz1 : z₁ ≠ w₀) (hz2 : z₂ ≠ w₀) (hz12 : z₁ ≠ z₂)
    (hu2_nbrs : ∀ w, K.adj u₂ w ↔ w = w₀ ∨ w = z₁ ∨ w = z₂) :
    ∃ d_u d_w : Dart K, M.faceOf d_u = M.faceOf d_w ∧ d_u.head = Sum.inl u₁ ∧ d_w.head = Sum.inr z₁ := by
  have hu1w0 : K.adj u₁ w₀ := (hdegW.2 u₁).mpr (Or.inl rfl)
  have hu2w0 : K.adj u₂ w₀ := (hdegW.2 u₂).mpr (Or.inr rfl)
  have hu2z1 : K.adj u₂ z₁ := (hu2_nbrs z₁).mpr (Or.inr (Or.inl rfl))
  have hu2z2 : K.adj u₂ z₂ := (hu2_nbrs z₂).mpr (Or.inr (Or.inr rfl))
  let d_u1w0 : Dart K := ⟨((u₁, w₀), false), hu1w0⟩
  let d_w0u1 : Dart K := ⟨((u₁, w₀), true), hu1w0⟩
  let d_u2w0 : Dart K := ⟨((u₂, w₀), false), hu2w0⟩
  let d_w0u2 : Dart K := ⟨((u₂, w₀), true), hu2w0⟩
  let d_u2z1 : Dart K := ⟨((u₂, z₁), false), hu2z1⟩
  let d_z1u2 : Dart K := ⟨((u₂, z₁), true), hu2z1⟩
  let d_u2z2 : Dart K := ⟨((u₂, z₂), false), hu2z2⟩
  -- Around w₀ (deg 2): M.σ d_w0u1 = d_w0u2 and M.σ d_w0u2 = d_w0u1!
  have hσ_w0_1 : M.σ d_w0u1 = d_w0u2 := by
    have ht : (M.σ d_w0u1).tail = Sum.inr w₀ := by rw [M.tail_σ]; rfl
    have hne : M.σ d_w0u1 ≠ d_w0u1 := fun h ↦ by
      have h1 := M.σ_trans d_w0u1 d_w0u2 (by rfl)
      rcases h1 with ⟨k, hk⟩
      have hfix : ∀ n, (M.σ^[n]) d_w0u1 = d_w0u1 := fun n ↦ by
        induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply', ih, h]
      rw [hfix k] at hk; exact hdegW.1 (congrArg (fun d : Dart K ↦ d.1.1.1) hk)
    rcases hd : M.σ d_w0u1 with ⟨⟨⟨u, w⟩, b⟩, hadj⟩
    rw [hd] at ht hne; cases b
    · simp [Dart.tail] at ht
    · simp [Dart.tail] at ht; subst ht
      rcases (hdegW.2 u).mp hadj with rfl | rfl
      · exact False.elim (hne rfl)
      · rfl
  have hσ_w0_2 : M.σ d_w0u2 = d_w0u1 := by
    have ht : (M.σ d_w0u2).tail = Sum.inr w₀ := by rw [M.tail_σ]; rfl
    have hne : M.σ d_w0u2 ≠ d_w0u2 := fun h ↦ by
      have := M.σ.injective (hσ_w0_1.trans h.symm); exact hdegW.1 (congrArg (fun d : Dart K ↦ d.1.1.1) this)
    rcases hd : M.σ d_w0u2 with ⟨⟨⟨u, w⟩, b⟩, hadj⟩
    rw [hd] at ht hne; cases b
    · simp [Dart.tail] at ht
    · simp [Dart.tail] at ht; subst ht
      rcases (hdegW.2 u).mp hadj with rfl | rfl
      · rfl
      · exact False.elim (hne rfl)
  -- Around u₂ (deg 3): M.σ d_u2w0 is either d_u2z1 or d_u2z2!
  have hσ_u2_ne : ∀ d : Dart K, d.tail = Sum.inl u₂ → M.σ d ≠ d := by
    intro d hd hfix
    have hex : ∃ d' : Dart K, d'.tail = Sum.inl u₂ ∧ d' ≠ d := by
      by_cases h0 : d = d_u2w0
      · exact ⟨d_u2z1, rfl, fun h ↦ hz1 (congrArg (fun z : Dart K ↦ z.1.1.2) (h.trans h0))⟩
      · exact ⟨d_u2w0, rfl, fun h ↦ h0 h.symm⟩
    rcases hex with ⟨d', hd', hne'⟩
    rcases M.σ_trans d d' (hd.trans hd'.symm) with ⟨k, hk⟩
    have hiter : ∀ n, (M.σ^[n]) d = d := fun n ↦ by
      induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply', ih, hfix]
    rw [hiter k] at hk; exact hne' hk.symm
  have hσ_u2_mem : ∀ d : Dart K, d.tail = Sum.inl u₂ → d = d_u2w0 ∨ d = d_u2z1 ∨ d = d_u2z2 := by
    intro d hd
    rcases d with ⟨⟨⟨u, w⟩, b⟩, hadj⟩; cases b
    · simp [Dart.tail] at hd; subst hd
      rcases (hu2_nbrs w).mp hadj with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · simp [Dart.tail] at hd
  have hσ_u2_w0 : M.σ d_u2w0 = d_u2z1 ∨ M.σ d_u2w0 = d_u2z2 := by
    rcases hσ_u2_mem (M.σ d_u2w0) (by rw [M.tail_σ]; rfl) with h | h | h
    · exact False.elim (hσ_u2_ne d_u2w0 rfl h)
    · exact Or.inl h
    · exact Or.inr h
  rcases hσ_u2_w0 with h1 | h2
  · -- M.φ d_u1w0 = d_w0u2, M.φ d_w0u2 = M.σ d_u2w0 = d_u2z1 → M.φ.symm d_u1w0 (head u₁) and d_u2z1 (head z₁) share a face!
    refine ⟨M.φ.symm d_u1w0, d_u2z1, ?_, ?_, rfl⟩
    · have hf1 : M.faceOf (M.φ.symm d_u1w0) = M.faceOf d_u1w0 := by
        rw [← M.faceOf_φ (M.φ.symm d_u1w0), Equiv.apply_symm_apply]
      have hf2 : M.φ d_u1w0 = d_w0u2 := by change M.σ d_w0u1 = d_w0u2; exact hσ_w0_1
      have hf3 : M.φ d_w0u2 = d_u2z1 := by change M.σ d_u2w0 = d_u2z1; exact h1
      rw [hf1, ← M.faceOf_φ d_u1w0, hf2, ← M.faceOf_φ d_w0u2, hf3]
    · have ht := M.tail_φ (M.φ.symm d_u1w0)
      rw [Equiv.apply_symm_apply] at ht; exact ht.symm
  · -- M.σ d_u2w0 = d_u2z2, so M.σ d_u2z1 = d_u2w0!
    have hσ_z1 : M.σ d_u2z1 = d_u2w0 := by
      rcases hσ_u2_mem (M.σ d_u2z1) (by rw [M.tail_σ]; rfl) with h | h | h
      · exact h
      · exact False.elim (hσ_u2_ne d_u2z1 rfl h)
      · exact False.elim (hz1 (congrArg (fun z : Dart K ↦ z.1.1.2) (M.σ.injective (h.trans h2.symm))))
    -- M.φ d_z1u2 = M.σ d_u2z1 = d_u2w0, M.φ d_u2w0 = M.σ d_w0u2 = d_w0u1 → d_w0u1 (head u₁) and M.φ.symm d_z1u2 (head z₁)!
    refine ⟨d_w0u1, M.φ.symm d_z1u2, ?_, rfl, ?_⟩
    · have hf1 : M.faceOf (M.φ.symm d_z1u2) = M.faceOf d_z1u2 := by
        rw [← M.faceOf_φ (M.φ.symm d_z1u2), Equiv.apply_symm_apply]
      have hf2 : M.φ d_z1u2 = d_u2w0 := by change M.σ d_u2z1 = d_u2w0; exact hσ_z1
      have hf3 : M.φ d_u2w0 = d_w0u1 := by change M.σ d_w0u2 = d_w0u1; exact hσ_w0_2
      rw [hf1, ← M.faceOf_φ d_z1u2, hf2, ← M.faceOf_φ d_u2w0, hf3]
    · have ht := M.tail_φ (M.φ.symm d_z1u2)
      rw [Equiv.apply_symm_apply] at ht; exact ht.symm


end MathLean.Erdos151.D5.BicBoth

-- === Merged from hbicBoth_caseB_case7_assemble.lean ===
set_option linter.unusedVariables false
set_option maxHeartbeats 2400000

/-!
# D5 Case B — Case 7 Assembly: Full Unconditional `hbicBoth_case7`
-/

namespace MathLean.Erdos151.D5.BicBoth

open Finset MathLean.Erdos151.C4 MathLean.Erdos151.D1 MathLean.Erdos151.D2
  MathLean.Erdos151.D3 MathLean.Erdos151.D4 MathLean.Erdos151.D5
  MathLean.Erdos151.D5.SphereMap MathLean.Erdos151.D5.CaseA MathLean.Erdos151.D5.CaseB2
  MathLean.Erdos151.D5.BicW MathLean.Erdos151.D5.BicWCaseB

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

section Case7Assemble

private def mapDartOfIso {H₁ : BipGraph U W} {U' W' : Type} [Fintype U'] [Fintype W']
    [DecidableEq U'] [DecidableEq W'] {H₂ : BipGraph U' W'} (e : BipGraph.Iso H₁ H₂) :
    Dart H₁ ≃ Dart H₂ where
  toFun d := ⟨((e.eU d.1.1.1, e.eW d.1.1.2), d.1.2), (e.map_adj _ _).mpr d.2⟩
  invFun d := ⟨((e.eU.symm d.1.1.1, e.eW.symm d.1.1.2), d.1.2), (e.map_adj _ _).mp (by simpa using d.2)⟩
  left_inv d := Subtype.ext (Prod.ext (Prod.ext (e.eU.symm_apply_apply _) (e.eW.symm_apply_apply _)) rfl)
  right_inv d := Subtype.ext (Prod.ext (Prod.ext (e.eU.apply_symm_apply _) (e.eW.apply_symm_apply _)) rfl)

private lemma mapDartOfIso_σ {H₁ : BipGraph U W} {U' W' : Type} [Fintype U'] [Fintype W']
    [DecidableEq U'] [DecidableEq W'] {H₂ : BipGraph U' W'}
    (e : BipGraph.Iso H₁ H₂) (M : SphereBipMap H₁) (d : Dart H₁) :
    (SphereBipMap.ofIso e M).σ (mapDartOfIso e d) = mapDartOfIso e (M.σ d) := by
  apply Subtype.ext; apply Prod.ext <;> [apply Prod.ext; skip] <;> simp [SphereBipMap.ofIso, mapDartOfIso]

private lemma mapDartOfIso_σ_iter {H₁ : BipGraph U W} {U' W' : Type} [Fintype U'] [Fintype W']
    [DecidableEq U'] [DecidableEq W'] {H₂ : BipGraph U' W'}
    (e : BipGraph.Iso H₁ H₂) (M : SphereBipMap H₁) (k : ℕ) (d : Dart H₁) :
    ((SphereBipMap.ofIso e M).σ^[k]) (mapDartOfIso e d) = mapDartOfIso e ((M.σ^[k]) d) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; exact mapDartOfIso_σ e M _

/-! ### Part 1: Basic Brace Degree & Cyclic Orbit Helpers -/

private lemma case7_exists_x_nbr {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂}
    {w₁ w₂ : {w : W // w ≠ w₀}}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (u : U) (hu : u = u₁ ∨ u = u₂) :
    ∃ w : W, w ≠ w₀ ∧ w ≠ w₁.1 ∧ w ≠ w₂.1 ∧ G.adj u w := by
  by_contra hno; push Not at hno
  have hu0_ne : u₀ ≠ u := by
    rcases hu with rfl | rfl
    · exact u0_ne_u1_of_degW hdegW
    · exact hu₀
  let S : Finset U := {u₀, u}
  have hS_card : S.card = 2 := Finset.card_pair hu0_ne
  have hS_le : S.card ≤ Fintype.card U - 2 := by omega
  have hS_pos : 0 < S.card := by omega
  have hbr := hGbr.2 S (Finset.card_pos.mp hS_pos) (by omega)
  have hsub : (Finset.univ.filter fun w ↦ ∃ u ∈ S, G.adj u w) ⊆ {w₀, w₁.1, w₂.1} := by
    intro w hw
    rw [Finset.mem_filter] at hw; replace hw := hw.2
    rcases hw with ⟨v, hv, hvw⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    rcases hv with hvu | hvu
    · rw [hvu] at hvw
      by_cases hw0 : w = w₀
      · exact Or.inl hw0
      · have h1 : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj ⟨u₀, hu₀⟩ ⟨w, hw0⟩ := by
          simp only [bicontractW, deleteEdge]
          have hne_u1 : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
          simp [hne_u1, hvw, hw0]
        rcases (hdegU.2 ⟨w, hw0⟩).mp h1 with h1 | h2
        · exact Or.inr (Or.inl (congrArg Subtype.val h1))
        · exact Or.inr (Or.inr (congrArg Subtype.val h2))
    · rw [hvu] at hvw
      by_contra hnot
      push Not at hnot
      exact hno w hnot.1 hnot.2.1 hnot.2.2 hvw
  have hcard_le : (Finset.univ.filter fun w ↦ ∃ u ∈ S, G.adj u w).card ≤ 3 :=
    (Finset.card_le_card hsub).trans (by
      calc ({w₀, w₁.1, w₂.1} : Finset W).card ≤ ({w₁.1, w₂.1} : Finset W).card + 1 := Finset.card_insert_le _ _
      _ ≤ 2 + 1 := Nat.add_le_add_right (Finset.card_le_two) 1
      _ = 3 := rfl)
  omega

private lemma case7_exists_y_nbr {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂}
    {w₁ w₂ : {w : W // w ≠ w₀}}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (w : W) (hw : w = w₁.1 ∨ w = w₂.1) :
    ∃ u : U, u ≠ u₀ ∧ u ≠ u₁ ∧ u ≠ u₂ ∧ G.adj u w := by
  have hcardUW : Fintype.card W = Fintype.card U := hGbr.1.symm
  have hGbr_d : G.dual.IsBrace := isBrace_dual hGbr
  have hdegW_d := hasDegTwoW_dual hadj hdegW hdegU
  have hdegU_d := hasDegTwoU_dual (hu₀ := hu₀) (w₁ := w₁) (w₂ := w₂) hadj hdegW
  exact case7_exists_x_nbr (G := G.dual) (u₀ := w₀) (u₁ := w₁.1) (u₂ := w₂.1) (w₀ := u₀)
    (hu₀ := w₂.2.symm) (w₁ := ⟨u₁, (u0_ne_u1_of_degW hdegW).symm⟩) (w₂ := ⟨u₂, hu₀.symm⟩)
    (by omega) hGbr_d hadj hdegW_d hdegU_d w hw

private lemma case7_inCyclicArc_of_iter {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (d₀ : α) (m : ℕ) (hm : 2 ≤ m)
    (hper : (π^[m]) d₀ = d₀)
    (hmin : ∀ r, 0 < r → r < m → (π^[r]) d₀ ≠ d₀)
    (a b k : ℕ) (ha : a < m) (hb : b < m) (hk : k < m) :
    (a < b → a ≤ k → k < b → inCyclicArc π ((π^[a]) d₀) ((π^[b]) d₀) ((π^[k]) d₀)) ∧
    (b < a → (a ≤ k ∨ k < b) → inCyclicArc π ((π^[a]) d₀) ((π^[b]) d₀) ((π^[k]) d₀)) := by
  have hinj : ∀ i j, i < m → j < m → (π^[i]) d₀ = (π^[j]) d₀ → i = j := by
    intro i j hi hj heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (π^[j - i]) d₀ = d₀ := by
        apply π.injective.iterate i
        rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]; exact heq.symm
      exact hmin (j - i) (by omega) (by omega) h1
    · have h1 : (π^[i - j]) d₀ = d₀ := by
        apply π.injective.iterate j
        rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]; exact heq
      exact hmin (i - j) (by omega) (by omega) h1
  constructor
  · intro hab hak hkb
    refine ⟨k - a, ?_, ?_⟩
    · rw [← Function.iterate_add_apply, show k - a + a = k by omega]
    · intro j hj
      rw [← Function.iterate_add_apply]
      intro heq
      have := hinj (j + a) b (by omega) hb heq
      omega
  · intro hba hcase
    rcases hcase with hak | hkb
    · refine ⟨k - a, ?_, ?_⟩
      · rw [← Function.iterate_add_apply, show k - a + a = k by omega]
      · intro j hj
        rw [← Function.iterate_add_apply]
        intro heq
        have := hinj (j + a) b (by omega) hb heq
        omega
    · refine ⟨m - a + k, ?_, ?_⟩
      · rw [← Function.iterate_add_apply, show m - a + k + a = k + m by omega,
          Function.iterate_add_apply, hper]
      · intro j hj
        rw [← Function.iterate_add_apply]
        intro heq
        by_cases hja : j + a < m
        · have := hinj (j + a) b hja hb heq; omega
        · have hmod : (π^[j + a]) d₀ = (π^[j + a - m]) d₀ := by
            have hja_eq : j + a = (j + a - m) + m := by omega
            conv_lhs => rw [hja_eq]
            rw [Function.iterate_add_apply, hper]
          rw [hmod] at heq
          have := hinj (j + a - m) b (by omega) hb heq; omega

/-! ### Part 2: Dualized `same_two` and `crossing` at `y` -/

private lemma case7_dual_same_two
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
    (hσx_surj : ∀ d : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂),
      d.tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ →
      ∃ r < m_x, (M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩ = d)
    (hσy_per : (M.σ^[m_y]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩ =
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩)
    (hσy_min : ∀ r, 0 < r → r < m_y → (M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩ ≠
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩)
    (hσy_surj : ∀ d : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂), d.tail = Sum.inr ⟨w₁, hdegU.1⟩ →
      ∃ r < m_y, (M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩ = d)
    (k l : ℕ) (hk : 1 ≤ k) (hkl : k < l) (hl : l < m_y)
    (hcolors :
      (G.adj ((M.σ^[1]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1.1.1 w₁.1 ∧
       G.adj ((M.σ^[m_y - 1]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1.1.1 w₁.1 ∧
       G.adj ((M.σ^[k]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1.1.1 w₂.1 ∧
       G.adj ((M.σ^[l]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1.1.1 w₂.1) ∨
      (G.adj ((M.σ^[1]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1.1.1 w₂.1 ∧
       G.adj ((M.σ^[m_y - 1]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1.1.1 w₂.1 ∧
       G.adj ((M.σ^[k]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1.1.1 w₁.1 ∧
       G.adj ((M.σ^[l]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1.1.1 w₁.1)) :
    False := by
  have hcardUW : Fintype.card W = Fintype.card U := hGbr.1.symm
  let u₁' : {u : U // u ≠ u₀} := ⟨u₁, (u0_ne_u1_of_degW hdegW).symm⟩
  let u₂' : {u : U // u ≠ u₀} := ⟨u₂, hu₀.symm⟩
  have hGbr_d : G.dual.IsBrace := isBrace_dual hGbr
  have hpf_d : HasBipartitePfaffianSigning G.dual := hasBipartitePfaffianSigning_dual.mp hpf
  have hdegW_d := hasDegTwoW_dual hadj hdegW hdegU
  have hdegU_d := hasDegTwoU_dual (hu₀ := hu₀) (w₁ := w₁) (w₂ := w₂) hadj hdegW
  let iso := bicBoth_dual_iso hadj hdegW hdegU
  have hHbr_d := isBrace_of_iso iso (isBrace_dual hHbr)
  let M_d := SphereBipMap.ofIso iso M.dual
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let H_d := bicBothGraph G.dual w₀ w₁.1 w₂.1 u₀ w₂.2.symm u₁' u₂'
  let d_xy : Dart H := ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩
  let d_yx : Dart H := ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩
  have hxy_d : H_d.adj ⟨⟨w₁.1, hdegW_d.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW_d (congrArg Subtype.val h).symm⟩ ⟨u₁', hdegU_d.1⟩ := by
    have := (iso.map_adj ⟨w₁, hdegU.1⟩ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩).mpr hxy
    simpa [iso, bicBoth_dual_iso] using this
  let d_xy_d : Dart H_d := ⟨((⟨⟨w₁.1, hdegW_d.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW_d (congrArg Subtype.val h).symm⟩, ⟨u₁', hdegU_d.1⟩), false), hxy_d⟩
  let d_yx_d : Dart H_d := ⟨((⟨⟨w₁.1, hdegW_d.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW_d (congrArg Subtype.val h).symm⟩, ⟨u₁', hdegU_d.1⟩), true), hxy_d⟩
  let toD : Dart H → Dart H_d := fun d ↦ mapDartOfIso iso ⟨((d.1.1.2, d.1.1.1), !d.1.2), d.2⟩
  have htoD_inj : Function.Injective toD := by
    intro a b hab
    have h1 := (mapDartOfIso iso).injective hab
    apply Subtype.ext; apply Prod.ext
    · exact Prod.ext (congrArg (fun x : Dart H.dual ↦ x.1.1.2) h1) (congrArg (fun x : Dart H.dual ↦ x.1.1.1) h1)
    · have := congrArg (fun x : Dart H.dual ↦ x.1.2) h1; simpa using this
  have htoD_σ : ∀ d : Dart H, M_d.σ (toD d) = toD (M.σ d) := fun d ↦ by
    change (SphereBipMap.ofIso iso M.dual).σ (mapDartOfIso iso _) = mapDartOfIso iso _
    rw [mapDartOfIso_σ]; congr 1; apply Subtype.ext; apply Prod.ext <;> [apply Prod.ext; skip] <;> simp [SphereBipMap.dual]
  have htoD_iter : ∀ (r : ℕ) (d : Dart H), (M_d.σ^[r]) (toD d) = toD ((M.σ^[r]) d) := fun r ↦ by
    induction r with
    | zero => intro d; rfl
    | succ r ih => intro d; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, htoD_σ]
  have htoD_yx : toD d_yx = d_xy_d := rfl
  have htoD_xy : toD d_xy = d_yx_d := rfl
  have hval_u : ∀ (r : ℕ), ((M_d.σ^[r]) d_xy_d).1.1.2.1.1 = ((M.σ^[r]) d_yx).1.1.1.1.1 := fun r ↦ by
    rw [← htoD_yx, htoD_iter]; rfl
  refine hbicBoth_case7_same_two (G := G.dual) (u₀ := w₀) (u₁ := w₁.1) (u₂ := w₂.1) (w₀ := u₀)
    (hu₀ := w₂.2.symm) (w₁ := u₁') (w₂ := u₂')
    (by omega) hGbr_d hpf_d hadj hdegW_d hdegU_d hHbr_d M_d hu1w1 hxy_d
    m_y m_x hm_y hm_x ?_ ?_ ?_ ?_ ?_ k l hk hkl hl ?_
  · change (M_d.σ^[m_y]) d_xy_d = d_xy_d; rw [← htoD_yx, htoD_iter, hσy_per]
  · intro r hr1 hr2 h; change (M_d.σ^[r]) d_xy_d = d_xy_d at h; rw [← htoD_yx, htoD_iter] at h; exact hσy_min r hr1 hr2 (htoD_inj h)
  · change (M_d.σ^[m_x]) d_yx_d = d_yx_d; rw [← htoD_xy, htoD_iter, hσx_per]
  · intro r hr1 hr2 h; change (M_d.σ^[r]) d_yx_d = d_yx_d at h; rw [← htoD_xy, htoD_iter] at h; exact hσx_min r hr1 hr2 (htoD_inj h)
  · intro d hd
    let d0_dual : Dart H.dual := (mapDartOfIso iso).symm d
    let d0 : Dart H := ⟨((d0_dual.1.1.2, d0_dual.1.1.1), !d0_dual.1.2), d0_dual.2⟩
    have hd0_toD : toD d0 = d := by simp [toD, d0, d0_dual]
    have hd0_tail : d0.tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ := by
      rcases hd0_eq : d0 with ⟨⟨⟨u, w⟩, b⟩, ha⟩
      rw [← hd0_toD, hd0_eq] at hd
      cases b <;> simp [toD, mapDartOfIso, Dart.tail, iso, bicBoth_dual_iso, u₁'] at hd ⊢
      exact Subtype.ext (Subtype.ext hd)
    rcases hσx_surj d0 hd0_tail with ⟨r, hr, hreq⟩
    exact ⟨r, hr, by change (M_d.σ^[r]) d_yx_d = d; rw [← htoD_xy, htoD_iter, hreq, hd0_toD]⟩
  · rcases hcolors with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · left; exact ⟨by rw [show _ = _ from hval_u 1]; exact h1,
                   by rw [show _ = _ from hval_u (m_y - 1)]; exact h2,
                   by rw [show _ = _ from hval_u k]; exact h3,
                   by rw [show _ = _ from hval_u l]; exact h4⟩
    · right; exact ⟨by rw [show _ = _ from hval_u 1]; exact h1,
                    by rw [show _ = _ from hval_u (m_y - 1)]; exact h2,
                    by rw [show _ = _ from hval_u k]; exact h3,
                    by rw [show _ = _ from hval_u l]; exact h4⟩

private lemma case7_dual_crossing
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
    (hσx_surj : ∀ d : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂),
      d.tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ →
      ∃ r < m_x, (M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩ = d)
    (hσy_per : (M.σ^[m_y]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩ =
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩)
    (hσy_min : ∀ r, 0 < r → r < m_y → (M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩ ≠
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩)
    (hz1_x1 : G.adj u₁ ((M.σ^[1]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2.1.1)
    (hzm_x2 : G.adj u₂ ((M.σ^[m_x - 1]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2.1.1)
    (k l : ℕ) (hk : 1 ≤ k) (hkl : k < l) (hl : l < m_y)
    (hwk_y1 : G.adj ((M.σ^[k]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1.1.1 w₁.1)
    (hwl_y2 : G.adj ((M.σ^[l]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1.1.1 w₂.1) :
    False := by
  have hcardUW : Fintype.card W = Fintype.card U := hGbr.1.symm
  let u₁' : {u : U // u ≠ u₀} := ⟨u₁, (u0_ne_u1_of_degW hdegW).symm⟩
  let u₂' : {u : U // u ≠ u₀} := ⟨u₂, hu₀.symm⟩
  have hGbr_d : G.dual.IsBrace := isBrace_dual hGbr
  have hpf_d : HasBipartitePfaffianSigning G.dual := hasBipartitePfaffianSigning_dual.mp hpf
  have hdegW_d := hasDegTwoW_dual hadj hdegW hdegU
  have hdegU_d := hasDegTwoU_dual (hu₀ := hu₀) (w₁ := w₁) (w₂ := w₂) hadj hdegW
  let iso := bicBoth_dual_iso hadj hdegW hdegU
  have hHbr_d := isBrace_of_iso iso (isBrace_dual hHbr)
  let M_d := SphereBipMap.ofIso iso M.dual
  let M_dm := mirrorSphereBipMap M_d
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let H_d := bicBothGraph G.dual w₀ w₁.1 w₂.1 u₀ w₂.2.symm u₁' u₂'
  let d_xy : Dart H := ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩
  let d_yx : Dart H := ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩
  have hxy_d : H_d.adj ⟨⟨w₁.1, hdegW_d.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW_d (congrArg Subtype.val h).symm⟩ ⟨u₁', hdegU_d.1⟩ := by
    have := (iso.map_adj ⟨w₁, hdegU.1⟩ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩).mpr hxy
    simpa [iso, bicBoth_dual_iso] using this
  let d_xy_d : Dart H_d := ⟨((⟨⟨w₁.1, hdegW_d.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW_d (congrArg Subtype.val h).symm⟩, ⟨u₁', hdegU_d.1⟩), false), hxy_d⟩
  let d_yx_d : Dart H_d := ⟨((⟨⟨w₁.1, hdegW_d.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW_d (congrArg Subtype.val h).symm⟩, ⟨u₁', hdegU_d.1⟩), true), hxy_d⟩
  let toD : Dart H → Dart H_d := fun d ↦ mapDartOfIso iso ⟨((d.1.1.2, d.1.1.1), !d.1.2), d.2⟩
  have htoD_inj : Function.Injective toD := by
    intro a b hab
    have h1 := (mapDartOfIso iso).injective hab
    apply Subtype.ext; apply Prod.ext
    · exact Prod.ext (congrArg (fun x : Dart H.dual ↦ x.1.1.2) h1) (congrArg (fun x : Dart H.dual ↦ x.1.1.1) h1)
    · have := congrArg (fun x : Dart H.dual ↦ x.1.2) h1; simpa using this
  have htoD_σ : ∀ d : Dart H, M_d.σ (toD d) = toD (M.σ d) := fun d ↦ by
    change (SphereBipMap.ofIso iso M.dual).σ (mapDartOfIso iso _) = mapDartOfIso iso _
    rw [mapDartOfIso_σ]; congr 1; apply Subtype.ext; apply Prod.ext <;> [apply Prod.ext; skip] <;> simp [SphereBipMap.dual]
  have htoD_iter : ∀ (r : ℕ) (d : Dart H), (M_d.σ^[r]) (toD d) = toD ((M.σ^[r]) d) := fun r ↦ by
    induction r with
    | zero => intro d; rfl
    | succ r ih => intro d; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, htoD_σ]
  have htoD_yx : toD d_yx = d_xy_d := rfl
  have htoD_xy : toD d_xy = d_yx_d := rfl
  have hMd_x_per : (M_d.σ^[m_y]) d_xy_d = d_xy_d := by rw [← htoD_yx, htoD_iter, hσy_per]
  have hMd_y_per : (M_d.σ^[m_x]) d_yx_d = d_yx_d := by rw [← htoD_xy, htoD_iter, hσx_per]
  refine hbicBoth_case7_crossing (G := G.dual) (u₀ := w₀) (u₁ := w₁.1) (u₂ := w₂.1) (w₀ := u₀)
    (hu₀ := w₂.2.symm) (w₁ := u₁') (w₂ := u₂')
    (by omega) hGbr_d hpf_d hadj hdegW_d hdegU_d hHbr_d M_dm hu1w1 hxy_d
    m_y m_x hm_y hm_x ?_ ?_ ?_ ?_ ?_ ?_ ?_ (m_y - l) (m_y - k) (by omega) (by omega) (by omega) ?_ ?_
  · change ((mirrorSphereBipMap M_d).σ^[m_y]) d_xy_d = d_xy_d
    rw [mirrorSphereBipMap_σ_iter M_d d_xy_d m_y hMd_x_per m_y le_rfl]; simp
  · intro r hr1 hr2 h
    rw [mirrorSphereBipMap_σ_iter M_d d_xy_d m_y hMd_x_per r (le_of_lt hr2), ← htoD_yx, htoD_iter] at h
    exact hσy_min (m_y - r) (by omega) (by omega) (htoD_inj h)
  · change ((mirrorSphereBipMap M_d).σ^[m_x]) d_yx_d = d_yx_d
    rw [mirrorSphereBipMap_σ_iter M_d d_yx_d m_x hMd_y_per m_x le_rfl]; simp
  · intro r hr1 hr2 h
    rw [mirrorSphereBipMap_σ_iter M_d d_yx_d m_x hMd_y_per r (le_of_lt hr2), ← htoD_xy, htoD_iter] at h
    exact hσx_min (m_x - r) (by omega) (by omega) (htoD_inj h)
  · intro d hd
    let d0_dual : Dart H.dual := (mapDartOfIso iso).symm d
    let d0 : Dart H := ⟨((d0_dual.1.1.2, d0_dual.1.1.1), !d0_dual.1.2), d0_dual.2⟩
    have hd0_toD : toD d0 = d := by simp [toD, d0, d0_dual]
    have hd0_tail : d0.tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ := by
      rcases hd0_eq : d0 with ⟨⟨⟨u, w⟩, b⟩, ha⟩
      rw [← hd0_toD, hd0_eq] at hd
      cases b <;> simp [toD, mapDartOfIso, Dart.tail, iso, bicBoth_dual_iso, u₁'] at hd ⊢
      exact Subtype.ext (Subtype.ext hd)
    rcases hσx_surj d0 hd0_tail with ⟨r, hr, hreq⟩
    by_cases hr0 : r = 0
    · refine ⟨0, by omega, ?_⟩; subst hr0; change d_yx_d = d; rw [← htoD_xy, ← hd0_toD]; exact congrArg toD hreq
    · refine ⟨m_x - r, by omega, ?_⟩
      rw [mirrorSphereBipMap_σ_iter M_d d_yx_d m_x hMd_y_per (m_x - r) (by omega),
        show m_x - (m_x - r) = r by omega, ← htoD_xy, htoD_iter, hreq, hd0_toD]
  · rw [mirrorSphereBipMap_σ_iter M_d d_yx_d m_x hMd_y_per 1 (by omega), ← htoD_xy, htoD_iter]
    exact hzm_x2
  · rw [mirrorSphereBipMap_σ_iter M_d d_yx_d m_x hMd_y_per (m_x - 1) (by omega),
      show m_x - (m_x - 1) = 1 by omega, ← htoD_xy, htoD_iter]
    exact hz1_x1
  · rw [mirrorSphereBipMap_σ_iter M_d d_xy_d m_y hMd_x_per (m_y - l) (by omega),
      show m_y - (m_y - l) = l by omega, ← htoD_yx, htoD_iter]
    exact hwl_y2
  · rw [mirrorSphereBipMap_σ_iter M_d d_xy_d m_y hMd_x_per (m_y - k) (by omega),
      show m_y - (m_y - k) = k by omega, ← htoD_yx, htoD_iter]
    exact hwk_y1

/-! ### Part 3: Possibility A (`hbicBoth_case7_subcase72a`) -/

private lemma case7_subcase72a_no_extra_cross
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (M : SphereBipMap (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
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
    (hz1_x1 : G.adj u₁ ((M.σ^[1]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2.1.1)
    (hzm_x2 : G.adj u₂ ((M.σ^[m_x - 1]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2.1.1)
    (hw1_y2 : G.adj ((M.σ^[1]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1.1.1 w₂.1)
    (hwm_y1 : G.adj ((M.σ^[m_y - 1]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1.1.1 w₁.1) :
    ¬ G.adj u₁ w₂.1 ∧ ¬ G.adj u₂ w₁.1 := by
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let d_xy : Dart H := ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩
  let d_yx : Dart H := ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩
  constructor
  · intro hu1w2
    let isoW := bicBoth_swapW_iso hdegW hdegU
    have hdegU' : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₂ w₁ :=
      ⟨hdegU.1.symm, fun w ↦ by rw [hdegU.2 w]; exact or_comm⟩
    have hHbr' := isBrace_of_iso isoW hHbr
    let M' := SphereBipMap.ofIso isoW M
    have hxy' : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₂ w₁).adj
        ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₂, hdegU'.1⟩ := by
      have := (isoW.map_adj ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩).mpr hxy
      simpa [isoW, bicBoth_swapW_iso] using this
    let d_xy' : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₂ w₁) :=
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₂, hdegU'.1⟩), false), hxy'⟩
    let d_yx' : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₂ w₁) :=
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₂, hdegU'.1⟩), true), hxy'⟩
    have hmap_xy : mapDartOfIso isoW d_xy = d_xy' := by ext <;> simp [mapDartOfIso, isoW, bicBoth_swapW_iso, d_xy, d_xy']
    have hmap_yx : mapDartOfIso isoW d_yx = d_yx' := by ext <;> simp [mapDartOfIso, isoW, bicBoth_swapW_iso, d_yx, d_yx']
    have hiter : ∀ (r : ℕ) (d : Dart H), (M'.σ^[r]) (mapDartOfIso isoW d) = mapDartOfIso isoW ((M.σ^[r]) d) :=
      mapDartOfIso_σ_iter isoW M
    have hval_z : ∀ r, 0 < r → r < m_x → ((M'.σ^[r]) d_xy').1.1.2.1.1 = ((M.σ^[r]) d_xy).1.1.2.1.1 := by
      intro r hr1 hr2
      rw [← hmap_xy, hiter]
      have hne_y : ((M.σ^[r]) d_xy).1.1.2 ≠ ⟨w₁, hdegU.1⟩ := by
        intro heq
        have ht : ((M.σ^[r]) d_xy).tail = d_xy.tail := by
          generalize hr_eq : r = n; clear hr_eq hr1 hr2 heq
          induction n with
          | zero => rfl
          | succ k ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
        rcases h1 : (M.σ^[r]) d_xy with ⟨⟨⟨u, w⟩, b⟩, ha⟩
        rw [h1] at ht heq
        cases b
        · simp only [Dart.tail, d_xy] at ht
          have hu : u = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ := Sum.inl.inj ht
          exact hσx_min r hr1 hr2 (by rw [h1]; exact Subtype.ext (Prod.ext (Prod.ext hu heq) rfl))
        · simp [Dart.tail, d_xy] at ht
      simp only [mapDartOfIso, isoW, bicBoth_swapW_iso]
      have hne1 : ((M.σ^[r]) d_xy).1.1.2.1 ≠ w₁ := fun h ↦ hne_y (Subtype.ext h)
      simp [hne1]
    have hval_w : ∀ r, ((M'.σ^[r]) d_yx').1.1.1.1.1 = ((M.σ^[r]) d_yx).1.1.1.1.1 := by
      intro r; rw [← hmap_yx, hiter]; rfl
    refine hbicBoth_case7_opp_face h5 hGbr hpf hadj hdegW hdegU' hHbr' M' hu1w2 hxy'
      m_x m_y hm_x hm_y ?_ ?_ ?_ ?_ (m_x - 1) 1 (by omega) (by omega) (by omega) (by omega) ?_
    · change (M'.σ^[m_x]) d_xy' = d_xy'; rw [← hmap_xy, hiter, hσx_per]
    · intro r hr1 hr2 h; change (M'.σ^[r]) d_xy' = d_xy' at h; rw [← hmap_xy, hiter] at h; exact hσx_min r hr1 hr2 ((mapDartOfIso isoW).injective h)
    · change (M'.σ^[m_y]) d_yx' = d_yx'; rw [← hmap_yx, hiter, hσy_per]
    · intro r hr1 hr2 h; change (M'.σ^[r]) d_yx' = d_yx' at h; rw [← hmap_yx, hiter] at h; exact hσy_min r hr1 hr2 ((mapDartOfIso isoW).injective h)
    · left
      exact ⟨by rw [show _ = _ from hval_z 1 (by omega) (by omega)]; exact hz1_x1,
             by rw [show _ = _ from hval_w (m_y - 1)]; exact hwm_y1,
             by rw [show _ = _ from hval_z (m_x - 1) (by omega) (by omega)]; exact hzm_x2,
             by rw [show _ = _ from hval_w 1]; exact hw1_y2⟩
  · intro hu2w1
    let isoU := bicBoth_swapU_iso (hu₀ := hu₀) (w₁ := w₁) (w₂ := w₂) hdegW
    have hu₀' : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
    have hdegW' : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₂ u₁ :=
      ⟨hdegW.1.symm, fun u ↦ by rw [hdegW.2 u]; exact or_comm⟩
    have hdegU' : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₂ u₁) ⟨u₀, hu₀'⟩ w₁ w₂ := by
      refine ⟨hdegU.1, fun w ↦ ?_⟩
      have h1 := hdegU.2 w
      simpa [bicontractW, deleteEdge, hu₀, hu₀', u0_ne_u1_of_degW hdegW] using h1
    have hHbr' := isBrace_of_iso isoU hHbr
    let M' := SphereBipMap.ofIso isoU M
    have hxy' : (bicBothGraph G u₀ u₂ u₁ w₀ hu₀' w₁ w₂).adj
        ⟨⟨u₂, hdegW'.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW' (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU'.1⟩ := by
      have := (isoU.map_adj ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩).mpr hxy
      simpa [isoU, bicBoth_swapU_iso] using this
    let d_xy' : Dart (bicBothGraph G u₀ u₂ u₁ w₀ hu₀' w₁ w₂) :=
      ⟨((⟨⟨u₂, hdegW'.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW' (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU'.1⟩), false), hxy'⟩
    let d_yx' : Dart (bicBothGraph G u₀ u₂ u₁ w₀ hu₀' w₁ w₂) :=
      ⟨((⟨⟨u₂, hdegW'.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW' (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU'.1⟩), true), hxy'⟩
    have hmap_xy : mapDartOfIso isoU d_xy = d_xy' := by ext <;> simp [mapDartOfIso, isoU, bicBoth_swapU_iso, d_xy, d_xy']
    have hmap_yx : mapDartOfIso isoU d_yx = d_yx' := by ext <;> simp [mapDartOfIso, isoU, bicBoth_swapU_iso, d_yx, d_yx']
    have hiter : ∀ (r : ℕ) (d : Dart H), (M'.σ^[r]) (mapDartOfIso isoU d) = mapDartOfIso isoU ((M.σ^[r]) d) :=
      mapDartOfIso_σ_iter isoU M
    have hval_z : ∀ r, ((M'.σ^[r]) d_xy').1.1.2.1.1 = ((M.σ^[r]) d_xy).1.1.2.1.1 := by
      intro r; rw [← hmap_xy, hiter]; rfl
    have hval_w : ∀ r, 0 < r → r < m_y → ((M'.σ^[r]) d_yx').1.1.1.1.1 = ((M.σ^[r]) d_yx).1.1.1.1.1 := by
      intro r hr1 hr2
      rw [← hmap_yx, hiter]
      have hne_x : ((M.σ^[r]) d_yx).1.1.1 ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ := by
        intro heq
        have ht : ((M.σ^[r]) d_yx).tail = d_yx.tail := by
          generalize hr_eq : r = n; clear hr_eq hr1 hr2 heq
          induction n with
          | zero => rfl
          | succ k ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
        rcases h1 : (M.σ^[r]) d_yx with ⟨⟨⟨u, w⟩, b⟩, ha⟩
        rw [h1] at ht heq
        cases b
        · simp [Dart.tail, d_yx] at ht
        · simp only [Dart.tail, d_yx] at ht
          have hw : w = ⟨w₁, hdegU.1⟩ := Sum.inr.inj ht
          exact hσy_min r hr1 hr2 (by rw [h1]; exact Subtype.ext (Prod.ext (Prod.ext heq hw) rfl))
      simp only [mapDartOfIso, isoU, bicBoth_swapU_iso]
      have hne1 : ((M.σ^[r]) d_yx).1.1.1.1.1 ≠ u₁ := fun h ↦ hne_x (Subtype.ext (Subtype.ext h))
      simp [hne1]
    refine hbicBoth_case7_opp_face h5 hGbr hpf hadj hdegW' hdegU' hHbr' M' hu2w1 hxy'
      m_x m_y hm_x hm_y ?_ ?_ ?_ ?_ (m_x - 1) 1 (by omega) (by omega) (by omega) (by omega) ?_
    · change (M'.σ^[m_x]) d_xy' = d_xy'; rw [← hmap_xy, hiter, hσx_per]
    · intro r hr1 hr2 h; change (M'.σ^[r]) d_xy' = d_xy' at h; rw [← hmap_xy, hiter] at h; exact hσx_min r hr1 hr2 ((mapDartOfIso isoU).injective h)
    · change (M'.σ^[m_y]) d_yx' = d_yx'; rw [← hmap_yx, hiter, hσy_per]
    · intro r hr1 hr2 h; change (M'.σ^[r]) d_yx' = d_yx' at h; rw [← hmap_yx, hiter] at h; exact hσy_min r hr1 hr2 ((mapDartOfIso isoU).injective h)
    · right
      exact ⟨by rw [show _ = _ from hval_z 1]; exact hz1_x1,
             by rw [show _ = _ from hval_w (m_y - 1) (by omega) (by omega)]; exact hwm_y1,
             by rw [show _ = _ from hval_z (m_x - 1)]; exact hzm_x2,
             by rw [show _ = _ from hval_w 1 (by omega) (by omega)]; exact hw1_y2⟩

private lemma case7_subcase72a_clean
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
    (hσx_surj : ∀ d : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂),
      d.tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ →
      ∃ r < m_x, (M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩ = d)
    (hσy_per : (M.σ^[m_y]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩ =
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩)
    (hσy_min : ∀ r, 0 < r → r < m_y → (M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩ ≠
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩)
    (hσy_surj : ∀ d : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂), d.tail = Sum.inr ⟨w₁, hdegU.1⟩ →
      ∃ r < m_y, (M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩ = d)
    (r_x : ℕ) (hrx1 : 2 ≤ r_x) (hrx2 : r_x < m_x)
    (hx_pure1 : ∀ r, 1 ≤ r → r < r_x →
      G.adj u₁ ((M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2.1.1 ∧
      ¬ G.adj u₂ ((M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2.1.1)
    (hx_pure2 : ∀ r, r_x ≤ r → r < m_x →
      G.adj u₂ ((M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2.1.1 ∧
      ¬ G.adj u₁ ((M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2.1.1)
    (s_y : ℕ) (hsy1 : 2 ≤ s_y) (hsy2 : s_y < m_y)
    (hy_pure2 : ∀ r, 1 ≤ r → r < s_y →
      G.adj ((M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1.1.1 w₂.1 ∧
      ¬ G.adj ((M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1.1.1 w₁.1)
    (hy_pure1 : ∀ r, s_y ≤ r → r < m_y →
      G.adj ((M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1.1.1 w₁.1 ∧
      ¬ G.adj ((M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1.1.1 w₂.1) :
    Nonempty (SphereBipMap G) := by
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let xV : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let yV : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  let d_xy : Dart H := ⟨((xV, yV), false), hxy⟩
  let d_yx : Dart H := ⟨((xV, yV), true), hxy⟩
  let d₁y := (M.σ^[1]) d_yx
  let d₂y := (M.σ^[s_y]) d_yx
  let d₁x := (M.σ^[r_x]) d_xy
  let d₂x := d_xy
  have htail_x : ∀ r, ((M.σ^[r]) d_xy).tail = Sum.inl xV := fun r ↦ by
    induction r with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
  have htail_y : ∀ r, ((M.σ^[r]) d_yx).tail = Sum.inr yV := fun r ↦ by
    induction r with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
  have hσ_symm_y : M.σ.symm d₂y = (M.σ^[s_y - 1]) d_yx := by
    apply M.σ.injective
    rw [Equiv.apply_symm_apply]
    change (M.σ^[s_y]) d_yx = M.σ ((M.σ^[s_y - 1]) d_yx)
    rw [← Function.iterate_succ_apply' M.σ (s_y - 1) d_yx, show (s_y - 1).succ = s_y by omega]
  have hσ_symm_x : M.σ.symm d₂x = (M.σ^[m_x - 1]) d_xy := by
    apply M.σ.injective
    rw [Equiv.apply_symm_apply]
    change d_xy = M.σ ((M.σ^[m_x - 1]) d_xy)
    rw [← Function.iterate_succ_apply' M.σ (m_x - 1) d_xy, show (m_x - 1).succ = m_x by omega, hσx_per]
  refine expandBoth_adj_planar h5 hGbr hpf hadj hdegW hdegU hHbr M hu1w1
    d₁y d₂y (htail_y 1) (htail_y s_y) ?_ ?_ ?_ ?_ ?_
    d₁x d₂x (htail_x r_x) (htail_x 0) ?_ ?_ ?_ ?_ ?_ ?_ rfl
  · intro heq
    have : (M.σ^[s_y - 1]) d_yx = d_yx := by
      apply M.σ.injective
      rw [← Function.iterate_succ_apply' M.σ (s_y - 1) d_yx, show (s_y - 1).succ = s_y by omega]
      exact heq.symm
    exact hσy_min (s_y - 1) (by omega) (by omega) this
  · rw [hσ_symm_y]; exact (hy_pure2 (s_y - 1) (by omega) (by omega)).1
  · rw [hσ_symm_y]; exact (hy_pure2 (s_y - 1) (by omega) (by omega)).2
  · intro u hu2 hu0 hu1 huw2
    let uV : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u, hu2⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩
    have ha : H.adj uV yV := by
      rw [bicBoth_adj_iff hdegW]
      simp [uV, yV, hu1, huw2]
    refine ⟨ha, ?_⟩
    rcases hσy_surj ⟨((uV, yV), true), ha⟩ rfl with ⟨r, hr, hreq⟩
    have hr0 : r ≠ 0 := by
      intro h0; subst h0; exact hu1 (congrArg (fun d : Dart H ↦ d.1.1.1.1.1) hreq.symm)
    have hr_lt : r < s_y := by
      by_contra hge; push Not at hge
      have := (hy_pure1 r hge hr).2
      rw [hreq] at this; exact this huw2
    rw [← hreq]
    exact (case7_inCyclicArc_of_iter M.σ d_yx m_y (by omega) hσy_per hσy_min 1 s_y r (by omega) hsy2 hr).1
      (by omega) (by omega) hr_lt
  · intro u hu2 hu0 huw1 hu_ne
    let uV : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u, hu2⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩
    have ha : H.adj uV yV := by
      rw [bicBoth_adj_iff hdegW]
      by_cases hu1 : u = u₁
      · simp [uV, yV, hu1, hu1w1]
      · simp [uV, yV, hu1, huw1]
    refine ⟨ha, ?_⟩
    rcases hσy_surj ⟨((uV, yV), true), ha⟩ rfl with ⟨r, hr, hreq⟩
    have hr_ok : s_y ≤ r ∨ r < 1 := by
      by_cases hr0 : r = 0
      · exact Or.inr (by omega)
      · left; by_contra hlt; push Not at hlt
        have := (hy_pure2 r (by omega) hlt).2
        rw [hreq] at this; exact this huw1
    rw [← hreq]
    exact (case7_inCyclicArc_of_iter M.σ d_yx m_y (by omega) hσy_per hσy_min s_y 1 r hsy2 (by omega) hr).2
      (by omega) hr_ok
  · exact hσx_min r_x (by omega) hrx2
  · rw [hσ_symm_x]; exact (hx_pure2 (m_x - 1) (by omega) (by omega)).1
  · rw [hσ_symm_x]; exact (hx_pure2 (m_x - 1) (by omega) (by omega)).2
  · intro w hw0 hw2 hw1 hu2w
    let wV : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨⟨w, hw0⟩, hw2⟩
    have ha : H.adj xV wV := by
      rw [bicBoth_adj_iff hdegW]
      have hne : wV.1 ≠ w₁ := fun h ↦ hw1 (congrArg Subtype.val h)
      simp [xV, wV, hne, hu2w]
    refine ⟨ha, ?_⟩
    rcases hσx_surj ⟨((xV, wV), false), ha⟩ rfl with ⟨r, hr, hreq⟩
    have hr0 : r ≠ 0 := by
      intro h0; subst h0; exact hw1 (congrArg (fun d : Dart H ↦ d.1.1.2.1.1) hreq.symm)
    have hr_ge : r_x ≤ r := by
      by_contra hlt; push Not at hlt
      have := (hx_pure1 r (by omega) hlt).2
      rw [hreq] at this; exact this hu2w
    rw [← hreq]
    exact (case7_inCyclicArc_of_iter M.σ d_xy m_x (by omega) hσx_per hσx_min r_x 0 r hrx2 (by omega) hr).2
      (by omega) (Or.inl hr_ge)
  · intro w hw0 hw2 hu1w hw_ne
    let wV : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨⟨w, hw0⟩, hw2⟩
    have ha : H.adj xV wV := by
      rw [bicBoth_adj_iff hdegW]
      by_cases hw1 : (⟨w, hw0⟩ : {w : W // w ≠ w₀}) = w₁
      · simp [xV, wV, hw1, hu1w1]
      · simp [xV, wV, hw1, hu1w]
    refine ⟨ha, ?_⟩
    rcases hσx_surj ⟨((xV, wV), false), ha⟩ rfl with ⟨r, hr, hreq⟩
    have hr_lt : r < r_x := by
      by_contra hge; push Not at hge
      have := (hx_pure2 r hge hr).2
      rw [hreq] at this; exact this hu1w
    rw [← hreq]
    exact (case7_inCyclicArc_of_iter M.σ d_xy m_x (by omega) hσx_per hσx_min 0 r_x r (by omega) hrx2 hr).1
      (by omega) (by omega) hr_lt
  · have hφ : M.φ d₂x = d₁y := rfl
    rw [← hφ, M.faceOf_φ]

private lemma case7_deleteEdge_bicBoth_eq
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    {u_s : U} {w_s : W}
    (hshared :
      ((u_s = u₁ ∨ u_s = u₂) ∧ w_s ≠ w₀ ∧ w_s ≠ w₁.1 ∧ w_s ≠ w₂.1 ∧ G.adj u₁ w_s ∧ G.adj u₂ w_s) ∨
      ((w_s = w₁.1 ∨ w_s = w₂.1) ∧ u_s ≠ u₀ ∧ u_s ≠ u₁ ∧ u_s ≠ u₂ ∧ G.adj u_s w₁.1 ∧ G.adj u_s w₂.1)) :
    (deleteEdge G u_s w_s).adj u₀ w₀ ∧
    HasDegTwoW (deleteEdge (deleteEdge G u_s w_s) u₀ w₀) w₀ u₁ u₂ ∧
    HasDegTwoU (bicontractW (deleteEdge (deleteEdge G u_s w_s) u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂ ∧
    bicBothGraph (deleteEdge G u_s w_s) u₀ u₁ u₂ w₀ hu₀ w₁ w₂ = bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂ := by
  have hu01 : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
  have hus_ne_u0 : u_s ≠ u₀ := by
    rcases hshared with ⟨hu | hu, _⟩ | ⟨_, hne, _⟩
    · exact hu ▸ hu01.symm
    · exact hu ▸ hu₀.symm
    · exact hne
  have hws_ne_w0 : w_s ≠ w₀ := by
    rcases hshared with ⟨_, hne, _⟩ | ⟨hw | hw, _⟩
    · exact hne
    · exact hw ▸ w₁.2
    · exact hw ▸ w₂.2
  have hadj' : (deleteEdge G u_s w_s).adj u₀ w₀ := ⟨hadj, fun ⟨h, _⟩ ↦ hus_ne_u0 h.symm⟩
  have hdegW' : HasDegTwoW (deleteEdge (deleteEdge G u_s w_s) u₀ w₀) w₀ u₁ u₂ := by
    refine ⟨hdegW.1, fun u ↦ ?_⟩
    have h1 : (deleteEdge (deleteEdge G u_s w_s) u₀ w₀).adj u w₀ ↔ (deleteEdge G u₀ w₀).adj u w₀ := by
      simp only [deleteEdge]
      exact ⟨fun ⟨⟨a, _⟩, b⟩ ↦ ⟨a, b⟩, fun ⟨a, b⟩ ↦ ⟨⟨a, fun ⟨_, hw⟩ ↦ hws_ne_w0 hw.symm⟩, b⟩⟩
    exact h1.trans (hdegW.2 u)
  have hdegU' : HasDegTwoU (bicontractW (deleteEdge (deleteEdge G u_s w_s) u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂ := by
    refine ⟨hdegU.1, fun w ↦ ?_⟩
    have h1 : (bicontractW (deleteEdge (deleteEdge G u_s w_s) u₀ w₀) w₀ u₁ u₂).adj ⟨u₀, hu₀⟩ w ↔
        (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj ⟨u₀, hu₀⟩ w := by
      simp only [bicontractW, deleteEdge, hu01, ↓reduceIte]
      exact ⟨fun ⟨⟨a, _⟩, b⟩ ↦ ⟨a, b⟩, fun ⟨a, b⟩ ↦ ⟨⟨a, fun ⟨hu, _⟩ ↦ hus_ne_u0 hu.symm⟩, b⟩⟩
    exact h1.trans (hdegU.2 w)
  refine ⟨hadj', hdegW', hdegU', ?_⟩
  have hadj_eq : ∀ u w, (bicBothGraph (deleteEdge G u_s w_s) u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj u w ↔
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj u w := by
    intro u w
    rw [bicBoth_adj_iff hdegW', bicBoth_adj_iff hdegW]
    by_cases hu1 : u.1.1 = u₁ <;> by_cases hw1 : w.1 = w₁
    · simp only [hu1, hw1, ↓reduceIte, deleteEdge]
      have hne : ∀ u' w', (u' = u₁ ∨ u' = u₂) → (w' = w₁.1 ∨ w' = w₂.1) → ¬ (u' = u_s ∧ w' = w_s) := by
        intro u' w' hu' hw' ⟨h1, h2⟩
        rcases hshared with ⟨_, _, hne1, hne2, _⟩ | ⟨_, _, hne1, hne2, _⟩
        · rcases hw' with rfl | rfl <;> [exact hne1 h2.symm; exact hne2 h2.symm]
        · rcases hu' with rfl | rfl <;> [exact hne1 h1.symm; exact hne2 h1.symm]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ | ⟨h, _⟩) <;> simp [h]
      · rintro ((h | h) | h | h)
        · exact Or.inl (Or.inl ⟨h, hne u₁ w₁.1 (Or.inl rfl) (Or.inl rfl)⟩)
        · exact Or.inl (Or.inr ⟨h, hne u₂ w₁.1 (Or.inr rfl) (Or.inl rfl)⟩)
        · exact Or.inr (Or.inl ⟨h, hne u₁ w₂.1 (Or.inl rfl) (Or.inr rfl)⟩)
        · exact Or.inr (Or.inr ⟨h, hne u₂ w₂.1 (Or.inr rfl) (Or.inr rfl)⟩)
    · simp only [hu1, hw1, ↓reduceIte, deleteEdge]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> [exact Or.inl h; exact Or.inr h]
      · intro h
        by_cases hws : w.1.1 = w_s
        · rcases hshared with ⟨_, _, _, _, hs1, hs2⟩ | ⟨hwe | hwe, _⟩
          · by_cases hus : u_s = u₁
            · exact Or.inr ⟨hws ▸ hs2, fun ⟨h1, _⟩ ↦ hdegW.1 (hus ▸ h1.symm)⟩
            · exact Or.inl ⟨hws ▸ hs1, fun ⟨h1, _⟩ ↦ hus h1.symm⟩
          · exact absurd (Subtype.ext (hws.trans hwe)) hw1
          · exact absurd (Subtype.ext (hws.trans hwe)) w.2
        · rcases h with h | h
          · exact Or.inl ⟨h, fun ⟨_, hw'⟩ ↦ hws hw'⟩
          · exact Or.inr ⟨h, fun ⟨_, hw'⟩ ↦ hws hw'⟩
    · simp only [hu1, hw1, ↓reduceIte, deleteEdge]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> [exact Or.inl h; exact Or.inr h]
      · intro h
        by_cases hus : u.1.1 = u_s
        · rcases hshared with ⟨hue | hue, _⟩ | ⟨_, _, _, _, hs1, hs2⟩
          · exact absurd (hus.trans hue) hu1
          · exact absurd (hus.trans hue) u.1.2
          · by_cases hws : w_s = w₁.1
            · exact Or.inr ⟨hus ▸ hs2, fun ⟨_, h2⟩ ↦ hdegU.1 (Subtype.ext (hws ▸ h2.symm))⟩
            · exact Or.inl ⟨hus ▸ hs1, fun ⟨_, h2⟩ ↦ hws h2.symm⟩
        · rcases h with h | h
          · exact Or.inl ⟨h, fun ⟨hu', _⟩ ↦ hus hu'⟩
          · exact Or.inr ⟨h, fun ⟨hu', _⟩ ↦ hus hu'⟩
    · simp only [hu1, hw1, ↓reduceIte, deleteEdge]
      have hne : ¬ (u.1.1 = u_s ∧ w.1.1 = w_s) := by
        rintro ⟨h1, h2⟩
        rcases hshared with ⟨hue | hue, _⟩ | ⟨hwe | hwe, _⟩
        · exact hu1 (h1.trans hue)
        · exact u.1.2 (h1.trans hue)
        · exact hw1 (Subtype.ext (h2.trans hwe))
        · exact w.2 (Subtype.ext (h2.trans hwe))
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hne⟩⟩
  rcases h1 : bicBothGraph (deleteEdge G u_s w_s) u₀ u₁ u₂ w₀ hu₀ w₁ w₂ with ⟨a1, d1⟩
  rcases h2 : bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂ with ⟨a2, d2⟩
  have ha : a1 = a2 := funext fun u ↦ funext fun w ↦ propext (by
    have := hadj_eq u w; rwa [h1, h2] at this)
  subst ha; congr 1; exact Subsingleton.elim _ _

private lemma case7_subcase72a_core_del
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (h6 : 6 ≤ Fintype.card U)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (M : SphereBipMap (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hu1w1 : G.adj u₁ w₁.1)
    (hnot12 : ¬ G.adj u₁ w₂.1) (hnot21 : ¬ G.adj u₂ w₁.1) (hnot22 : ¬ G.adj u₂ w₂.1)
    (hxy : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩)
    (m_x m_y : ℕ) (hm_x : 3 ≤ m_x) (hm_y : 3 ≤ m_y)
    (hσx_per : (M.σ^[m_x]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩ =
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩)
    (hσx_min : ∀ r, 0 < r → r < m_x → (M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩ ≠
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩)
    (hσx_surj : ∀ d : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂),
      d.tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ →
      ∃ r < m_x, (M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩ = d)
    (hσy_per : (M.σ^[m_y]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩ =
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩)
    (hσy_min : ∀ r, 0 < r → r < m_y → (M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩ ≠
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩)
    (hσy_surj : ∀ d : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂), d.tail = Sum.inr ⟨w₁, hdegU.1⟩ →
      ∃ r < m_y, (M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩ = d)
    (r_x : ℕ) (hrx1 : 1 ≤ r_x) (hrx2 : r_x < m_x)
    (hx_pure1 : ∀ r, 1 ≤ r → r < r_x →
      G.adj u₁ ((M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2.1.1 ∧
      ¬ G.adj u₂ ((M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2.1.1)
    (hx_pure2 : ∀ r, r_x ≤ r → r < m_x →
      G.adj u₂ ((M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2.1.1 ∧
      ¬ G.adj u₁ ((M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2.1.1)
    (s_y : ℕ) (hsy1 : 2 ≤ s_y) (hsy2 : s_y ≤ m_y)
    (hy_pure2 : ∀ r, 1 ≤ r → r < s_y →
      G.adj ((M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1.1.1 w₂.1 ∧
      ¬ G.adj ((M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1.1.1 w₁.1)
    (hy_pure1 : ∀ r, s_y ≤ r → r < m_y →
      G.adj ((M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1.1.1 w₁.1 ∧
      ¬ G.adj ((M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1.1.1 w₂.1) :
    Nonempty (SphereBipMap (deleteEdge G u₀ w₀)) := by
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let xV : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let yV : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  let d_xy : Dart H := ⟨((xV, yV), false), hxy⟩
  let d_yx : Dart H := ⟨((xV, yV), true), hxy⟩
  let s_y' : ℕ := if s_y = m_y then 0 else s_y
  let d₁y := (M.σ^[1]) d_yx
  let d₂y := (M.σ^[s_y']) d_yx
  let d₁x := (M.σ^[r_x]) d_xy
  let d₂x := d_xy
  have htail_x : ∀ r, ((M.σ^[r]) d_xy).tail = Sum.inl xV := fun r ↦ by
    induction r with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
  have htail_y : ∀ r, ((M.σ^[r]) d_yx).tail = Sum.inr yV := fun r ↦ by
    induction r with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
  have hσ_symm_y : M.σ.symm d₂y = (M.σ^[s_y - 1]) d_yx := by
    apply M.σ.injective
    rw [Equiv.apply_symm_apply]
    by_cases hs : s_y = m_y
    · change (M.σ^[s_y']) d_yx = M.σ ((M.σ^[s_y - 1]) d_yx)
      rw [← Function.iterate_succ_apply' M.σ (s_y - 1) d_yx, show (s_y - 1).succ = m_y by omega, hσy_per]
      simp only [s_y', hs, ↓reduceIte, Function.iterate_zero, id_eq]; rfl
    · change (M.σ^[s_y']) d_yx = M.σ ((M.σ^[s_y - 1]) d_yx)
      rw [← Function.iterate_succ_apply' M.σ (s_y - 1) d_yx, show (s_y - 1).succ = s_y by omega]
      simp only [s_y', hs, ↓reduceIte]
  have hσ_symm_x : M.σ.symm d₂x = (M.σ^[m_x - 1]) d_xy := by
    apply M.σ.injective
    rw [Equiv.apply_symm_apply]
    change d_xy = M.σ ((M.σ^[m_x - 1]) d_xy)
    rw [← Function.iterate_succ_apply' M.σ (m_x - 1) d_xy, show (m_x - 1).succ = m_x by omega, hσx_per]
  have hcore := expandBoth_adj_planar_core h6 hadj hdegW hdegU hHbr M hu1w1 hnot12 hnot21 hnot22
    d₁y d₂y (htail_y 1) (htail_y s_y') ?_ ?_ ?_ ?_
    d₁x d₂x (htail_x r_x) (htail_x 0) ?_ ?_ ?_ ?_
  · exact ⟨hcore.choose⟩
  · intro heq
    by_cases hs : s_y = m_y
    · have : (M.σ^[1]) d_yx = d_yx := by simpa [d₁y, d₂y, s_y', hs] using heq
      exact hσy_min 1 (by omega) (by omega) this
    · have : (M.σ^[s_y - 1]) d_yx = d_yx := by
        apply M.σ.injective
        rw [← Function.iterate_succ_apply' M.σ (s_y - 1) d_yx, show (s_y - 1).succ = s_y by omega]
        simpa [d₁y, d₂y, s_y', hs] using heq.symm
      exact hσy_min (s_y - 1) (by omega) (by omega) this
  · rw [hσ_symm_y]; exact (hy_pure2 (s_y - 1) (by omega) (by omega)).1
  · intro u hu2 hu0 huw2
    have hu1 : u ≠ u₁ := fun h ↦ hnot12 (h ▸ huw2)
    let uV : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u, hu2⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩
    have ha : H.adj uV yV := by rw [bicBoth_adj_iff hdegW]; simp [uV, yV, hu1, huw2]
    refine ⟨ha, ?_⟩
    rcases hσy_surj ⟨((uV, yV), true), ha⟩ rfl with ⟨r, hr, hreq⟩
    have hr0 : r ≠ 0 := fun h0 ↦ hu1 (congrArg (fun d : Dart H ↦ d.1.1.1.1.1) (h0 ▸ hreq.symm))
    have hr_lt : r < s_y := by
      by_contra hge; push Not at hge
      have := (hy_pure1 r hge hr).2; rw [hreq] at this; exact this huw2
    rw [← hreq]
    by_cases hs : s_y = m_y
    · simp only [d₁y, d₂y, s_y', hs, ↓reduceIte]
      exact (case7_inCyclicArc_of_iter M.σ d_yx m_y (by omega) hσy_per hσy_min 1 0 r (by omega) (by omega) hr).2
        (by omega) (Or.inl (by omega))
    · simp only [d₁y, d₂y, s_y', hs, ↓reduceIte]
      exact (case7_inCyclicArc_of_iter M.σ d_yx m_y (by omega) hσy_per hσy_min 1 s_y r (by omega) (by omega) hr).1
        (by omega) (by omega) hr_lt
  · intro u hu2 hu0 huw1 _
    let uV : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u, hu2⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩
    have ha : H.adj uV yV := by
      rw [bicBoth_adj_iff hdegW]
      by_cases hu1 : u = u₁
      · simp [uV, yV, hu1, hu1w1]
      · simp [uV, yV, hu1, huw1]
    refine ⟨ha, ?_⟩
    rcases hσy_surj ⟨((uV, yV), true), ha⟩ rfl with ⟨r, hr, hreq⟩
    rw [← hreq]
    by_cases hs : s_y = m_y
    · have hr0 : r = 0 := by
        by_contra hne
        have := (hy_pure2 r (by omega) (by omega)).2; rw [hreq] at this; exact this huw1
      simp only [d₁y, d₂y, s_y', hs, ↓reduceIte]
      exact (case7_inCyclicArc_of_iter M.σ d_yx m_y (by omega) hσy_per hσy_min 0 1 r (by omega) (by omega) hr).1
        (by omega) (by omega) (by omega)
    · have hr_ok : s_y ≤ r ∨ r < 1 := by
        by_cases hr0 : r = 0
        · exact Or.inr (by omega)
        · left; by_contra hlt; push Not at hlt
          have := (hy_pure2 r (by omega) hlt).2; rw [hreq] at this; exact this huw1
      simp only [d₁y, d₂y, s_y', hs, ↓reduceIte]
      exact (case7_inCyclicArc_of_iter M.σ d_yx m_y (by omega) hσy_per hσy_min s_y 1 r (by omega) (by omega) hr).2
        (by omega) hr_ok
  · exact hσx_min r_x (by omega) hrx2
  · rw [hσ_symm_x]; exact (hx_pure2 (m_x - 1) (by omega) (by omega)).1
  · intro w hw0 hw2 hu2w
    have hw1 : w ≠ w₁.1 := fun h ↦ hnot21 (h ▸ hu2w)
    let wV : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨⟨w, hw0⟩, hw2⟩
    have ha : H.adj xV wV := by
      rw [bicBoth_adj_iff hdegW]
      have hne : wV.1 ≠ w₁ := fun h ↦ hw1 (congrArg Subtype.val h)
      simp [xV, wV, hne, hu2w]
    refine ⟨ha, ?_⟩
    rcases hσx_surj ⟨((xV, wV), false), ha⟩ rfl with ⟨r, hr, hreq⟩
    have hr0 : r ≠ 0 := fun h0 ↦ hw1 (congrArg (fun d : Dart H ↦ d.1.1.2.1.1) (h0 ▸ hreq.symm))
    have hr_ge : r_x ≤ r := by
      by_contra hlt; push Not at hlt
      have := (hx_pure1 r (by omega) hlt).2; rw [hreq] at this; exact this hu2w
    rw [← hreq]
    exact (case7_inCyclicArc_of_iter M.σ d_xy m_x (by omega) hσx_per hσx_min r_x 0 r hrx2 (by omega) hr).2
      (by omega) (Or.inl hr_ge)
  · intro w hw0 hw2 hu1w _
    let wV : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨⟨w, hw0⟩, hw2⟩
    have ha : H.adj xV wV := by
      rw [bicBoth_adj_iff hdegW]
      by_cases hw1 : (⟨w, hw0⟩ : {w : W // w ≠ w₀}) = w₁
      · simp [xV, wV, hw1, hu1w1]
      · simp [xV, wV, hw1, hu1w]
    refine ⟨ha, ?_⟩
    rcases hσx_surj ⟨((xV, wV), false), ha⟩ rfl with ⟨r, hr, hreq⟩
    have hr_lt : r < r_x := by
      by_contra hge; push Not at hge
      have := (hx_pure2 r hge hr).2; rw [hreq] at this; exact this hu1w
    rw [← hreq]
    exact (case7_inCyclicArc_of_iter M.σ d_xy m_x (by omega) hσx_per hσx_min 0 r_x r (by omega) hrx2 hr).1
      (by omega) (by omega) hr_lt

/-- **Possibility A (`hbicBoth_case7_subcase72a`)**:
`z₁` is `x₁`, `z_{m_x-1}` is `x₂`, `w₁` is `y₂`, `w_{m_y-1}` is `y₁`, no crossing at `x` or `y`. -/
theorem hbicBoth_case7_subcase72a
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
    (hσx_surj : ∀ d : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂),
      d.tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ →
      ∃ r < m_x, (M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩ = d)
    (hσy_per : (M.σ^[m_y]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩ =
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩)
    (hσy_min : ∀ r, 0 < r → r < m_y → (M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩ ≠
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩)
    (hσy_surj : ∀ d : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂), d.tail = Sum.inr ⟨w₁, hdegU.1⟩ →
      ∃ r < m_y, (M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩ = d)
    (hz1_x1 : G.adj u₁ ((M.σ^[1]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2.1.1)
    (hzm_x2 : G.adj u₂ ((M.σ^[m_x - 1]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2.1.1)
    (hw1_y2 : G.adj ((M.σ^[1]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1.1.1 w₂.1)
    (hwm_y1 : G.adj ((M.σ^[m_y - 1]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1.1.1 w₁.1) :
    Nonempty (SphereBipMap G) := by
  classical
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let xV : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let yV : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  let d_xy : Dart H := ⟨((xV, yV), false), hxy⟩
  let d_yx : Dart H := ⟨((xV, yV), true), hxy⟩
  let z : ℕ → W := fun r ↦ ((M.σ^[r]) d_xy).1.1.2.1.1
  let w : ℕ → U := fun r ↦ ((M.σ^[r]) d_yx).1.1.1.1.1
  have h4H : 4 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    bicBoth_card_U_ge_four h5 hGbr hpf hadj hdegW hdegU hHbr
  have h6 : 6 ≤ Fintype.card U := by
    have h1 : Fintype.card {u : U // u ≠ u₂} = Fintype.card U - 1 := Fintype.card_subtype_compl _
    have h2 : Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} = Fintype.card {u : U // u ≠ u₂} - 1 :=
      Fintype.card_subtype_compl _
    omega
  have ⟨hnot12, hnot21⟩ := case7_subcase72a_no_extra_cross h5 hGbr hpf hadj hdegW hdegU hHbr M hxy
    m_x m_y hm_x hm_y hσx_per hσx_min hσy_per hσy_min hz1_x1 hzm_x2 hw1_y2 hwm_y1
  have hno_cross_x : ∀ i j, 1 ≤ i → i < j → j < m_x → G.adj u₂ (z i) → ¬ G.adj u₁ (z j) := fun i j hi hij hj h2 h1 ↦
    hbicBoth_case7_crossing h5 hGbr hpf hadj hdegW hdegU hHbr M hu1w1 hxy
      m_x m_y hm_x hm_y hσx_per hσx_min hσy_per hσy_min hσy_surj hw1_y2 hwm_y1 i j hi hij hj h2 h1
  have hno_cross_y : ∀ k l, 1 ≤ k → k < l → l < m_y → G.adj (w k) w₁.1 → ¬ G.adj (w l) w₂.1 := fun k l hk hkl hl h1 h2 ↦
    case7_dual_crossing h5 hGbr hpf hadj hdegW hdegU hHbr M hu1w1 hxy
      m_x m_y hm_x hm_y hσx_per hσx_min hσx_surj hσy_per hσy_min hz1_x1 hzm_x2 k l hk hkl hl h1 h2
  have htail_x : ∀ r, ((M.σ^[r]) d_xy).tail = Sum.inl xV := fun r ↦ by
    induction r with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
  have htail_y : ∀ r, ((M.σ^[r]) d_yx).tail = Sum.inr yV := fun r ↦ by
    induction r with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
  have hz_ne : ∀ r, 1 ≤ r → r < m_x → z r ≠ w₀ ∧ z r ≠ w₁.1 ∧ z r ≠ w₂.1 := fun r hr1 hr2 ↦ by
    refine ⟨((M.σ^[r]) d_xy).1.1.2.1.2, ?_, fun h ↦ ((M.σ^[r]) d_xy).1.1.2.2 (Subtype.ext h)⟩
    intro h
    have ht := htail_x r
    rcases h1 : (M.σ^[r]) d_xy with ⟨⟨⟨u, ww⟩, b⟩, ha⟩
    rw [h1] at ht; simp only [z, h1] at h
    cases b
    · simp only [Dart.tail] at ht
      have hu : u = xV := Sum.inl.inj ht
      exact hσx_min r (by omega) hr2 (by rw [h1]; exact Subtype.ext (Prod.ext (Prod.ext hu (Subtype.ext (Subtype.ext h))) rfl))
    · simp [Dart.tail] at ht
  have hw_ne : ∀ r, 1 ≤ r → r < m_y → w r ≠ u₀ ∧ w r ≠ u₁ ∧ w r ≠ u₂ := fun r hr1 hr2 ↦ by
    refine ⟨fun h ↦ ((M.σ^[r]) d_yx).1.1.1.2 (Subtype.ext h), ?_, ((M.σ^[r]) d_yx).1.1.1.1.2⟩
    intro h
    have ht := htail_y r
    rcases h1 : (M.σ^[r]) d_yx with ⟨⟨⟨u, ww⟩, b⟩, ha⟩
    rw [h1] at ht; simp only [w, h1] at h
    cases b
    · simp [Dart.tail] at ht
    · simp only [Dart.tail] at ht
      have hww : ww = yV := Sum.inr.inj ht
      exact hσy_min r (by omega) hr2 (by rw [h1]; exact Subtype.ext (Prod.ext (Prod.ext (Subtype.ext (Subtype.ext h)) hww) rfl))
  have hz_inj : ∀ i j, 1 ≤ i → i < m_x → 1 ≤ j → j < m_x → z i = z j → i = j := by
    intro i j hi1 hi2 hj1 hj2 heq
    have hdeq : (M.σ^[i]) d_xy = (M.σ^[j]) d_xy := by
      have hti := htail_x i; have htj := htail_x j
      rcases hi_eq : (M.σ^[i]) d_xy with ⟨⟨⟨ui, wi⟩, bi⟩, hai⟩
      rcases hj_eq : (M.σ^[j]) d_xy with ⟨⟨⟨uj, wj⟩, bj⟩, haj⟩
      rw [hi_eq] at hti; rw [hj_eq] at htj; simp only [z, hi_eq, hj_eq] at heq
      cases bi <;> cases bj <;> simp [Dart.tail] at hti htj
      exact Subtype.ext (Prod.ext (Prod.ext (hti.trans htj.symm) (Subtype.ext (Subtype.ext heq))) rfl)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (M.σ^[j - i]) d_xy = d_xy := by
        apply M.σ.injective.iterate i
        rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]; exact hdeq.symm
      exact hσx_min (j - i) (by omega) (by omega) this
    · have : (M.σ^[i - j]) d_xy = d_xy := by
        apply M.σ.injective.iterate j
        rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]; exact hdeq
      exact hσx_min (i - j) (by omega) (by omega) this
  have hw_inj : ∀ i j, 1 ≤ i → i < m_y → 1 ≤ j → j < m_y → w i = w j → i = j := by
    intro i j hi1 hi2 hj1 hj2 heq
    have hdeq : (M.σ^[i]) d_yx = (M.σ^[j]) d_yx := by
      have hti := htail_y i; have htj := htail_y j
      rcases hi_eq : (M.σ^[i]) d_yx with ⟨⟨⟨ui, wi⟩, bi⟩, hai⟩
      rcases hj_eq : (M.σ^[j]) d_yx with ⟨⟨⟨uj, wj⟩, bj⟩, haj⟩
      rw [hi_eq] at hti; rw [hj_eq] at htj; simp only [w, hi_eq, hj_eq] at heq
      cases bi <;> cases bj <;> simp [Dart.tail] at hti htj
      exact Subtype.ext (Prod.ext (Prod.ext (Subtype.ext (Subtype.ext heq)) (hti.trans htj.symm)) rfl)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (M.σ^[j - i]) d_yx = d_yx := by
        apply M.σ.injective.iterate i
        rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]; exact hdeq.symm
      exact hσy_min (j - i) (by omega) (by omega) this
    · have : (M.σ^[i - j]) d_yx = d_yx := by
        apply M.σ.injective.iterate j
        rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]; exact hdeq
      exact hσy_min (i - j) (by omega) (by omega) this
  have hz_adj : ∀ r, 1 ≤ r → r < m_x → G.adj u₁ (z r) ∨ G.adj u₂ (z r) := fun r hr1 hr2 ↦ by
    have hti := htail_x r
    rcases h1 : (M.σ^[r]) d_xy with ⟨⟨⟨u, ww⟩, b⟩, ha⟩
    rw [h1] at hti; cases b
    · simp only [Dart.tail] at hti
      have hu : u = xV := Sum.inl.inj hti
      rw [hu, bicBoth_adj_iff hdegW] at ha
      have hne1 : ww.1 ≠ w₁ := fun h ↦ (hz_ne r hr1 hr2).2.1 (by simp [z, h1, h])
      simpa [z, h1, xV, hne1] using ha
    · simp [Dart.tail] at hti
  have hw_adj : ∀ r, 1 ≤ r → r < m_y → G.adj (w r) w₁.1 ∨ G.adj (w r) w₂.1 := fun r hr1 hr2 ↦ by
    have hti := htail_y r
    rcases h1 : (M.σ^[r]) d_yx with ⟨⟨⟨u, ww⟩, b⟩, ha⟩
    rw [h1] at hti; cases b
    · simp [Dart.tail] at hti
    · simp only [Dart.tail] at hti
      have hww : ww = yV := Sum.inr.inj hti
      rw [hww, bicBoth_adj_iff hdegW] at ha
      have hne1 : u.1.1 ≠ u₁ := (hw_ne r hr1 hr2).2.1 |> fun h ↦ by simpa [w, h1] using h
      simpa [w, h1, yV, hne1] using ha
  let rx_pred : ℕ → Prop := fun r ↦ 1 ≤ r ∧ r < m_x ∧ G.adj u₂ (z r)
  have hrx_ex : ∃ r, rx_pred r := ⟨m_x - 1, by omega, by omega, hzm_x2⟩
  let r_x := Nat.find hrx_ex
  have hrx_spec : rx_pred r_x := Nat.find_spec hrx_ex
  have hrx_min : ∀ r, 1 ≤ r → r < r_x → ¬ G.adj u₂ (z r) := fun r hr1 hlt h2 ↦
    Nat.find_min hrx_ex hlt ⟨hr1, by omega, h2⟩
  let sy_pred : ℕ → Prop := fun r ↦ 1 ≤ r ∧ r < m_y ∧ G.adj (w r) w₁.1
  have hsy_ex : ∃ r, sy_pred r := ⟨m_y - 1, by omega, by omega, hwm_y1⟩
  let s_y := Nat.find hsy_ex
  have hsy_spec : sy_pred s_y := Nat.find_spec hsy_ex
  have hsy_min : ∀ r, 1 ≤ r → r < s_y → ¬ G.adj (w r) w₁.1 := fun r hr1 hlt h1 ↦
    Nat.find_min hsy_ex hlt ⟨hr1, by omega, h1⟩
  have hfinish_after_peel : ∀ (G' : BipGraph U W)
      (hG'br : G'.IsBrace) (hpf' : HasBipartitePfaffianSigning G')
      (hadj' : G'.adj u₀ w₀)
      (hdegW' : HasDegTwoW (deleteEdge G' u₀ w₀) w₀ u₁ u₂)
      (hdegU' : HasDegTwoU (bicontractW (deleteEdge G' u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
      (hHeq : bicBothGraph G' u₀ u₁ u₂ w₀ hu₀ w₁ w₂ = H)
      (hu1w1' : G'.adj u₁ w₁.1) (hnot12' : ¬ G'.adj u₁ w₂.1) (hnot21' : ¬ G'.adj u₂ w₁.1)
      (hx_ok :
        (∃ rx', 2 ≤ rx' ∧ rx' < m_x ∧
          (∀ r, 1 ≤ r → r < rx' → G'.adj u₁ (z r) ∧ ¬ G'.adj u₂ (z r)) ∧
          (∀ r, rx' ≤ r → r < m_x → G'.adj u₂ (z r) ∧ ¬ G'.adj u₁ (z r))) ∨
        (m_x = 3 ∧ ¬ G'.adj u₂ w₂.1 ∧ G'.adj u₁ (z 1) ∧ G'.adj u₂ (z 1) ∧ G'.adj u₂ (z 2) ∧ ¬ G'.adj u₁ (z 2)))
      (hy_ok :
        (∃ sy', 2 ≤ sy' ∧ sy' < m_y ∧
          (∀ r, 1 ≤ r → r < sy' → G'.adj (w r) w₂.1 ∧ ¬ G'.adj (w r) w₁.1) ∧
          (∀ r, sy' ≤ r → r < m_y → G'.adj (w r) w₁.1 ∧ ¬ G'.adj (w r) w₂.1)) ∨
        (m_y = 3 ∧ ¬ G'.adj u₂ w₂.1 ∧ G'.adj (w 1) w₂.1 ∧ ¬ G'.adj (w 1) w₁.1 ∧ G'.adj (w 2) w₁.1 ∧ G'.adj (w 2) w₂.1)),
      Nonempty (SphereBipMap G') := by
    intro G' hG'br hpf' hadj' hdegW' hdegU' hHeq hu1w1' hnot12' hnot21' hx_ok hy_ok
    have hHbr' : (bicBothGraph G' u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace := hHeq.symm ▸ hHbr
    let M' : SphereBipMap (bicBothGraph G' u₀ u₁ u₂ w₀ hu₀ w₁ w₂) := hHeq.symm ▸ M
    have hxy' : (bicBothGraph G' u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj xV yV := hHeq.symm ▸ hxy
    have htrans : ∀ (H' : BipGraph {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} {w : {w : W // w ≠ w₀} // w ≠ w₂})
        (hE : H' = H),
        let M_t : SphereBipMap H' := hE.symm ▸ M
        let hxy_t : H'.adj xV yV := hE.symm ▸ hxy
        (∀ r, ((M_t.σ^[r]) ⟨((xV, yV), false), hxy_t⟩).1.1.2.1.1 = z r) ∧
        (∀ r, ((M_t.σ^[r]) ⟨((xV, yV), true), hxy_t⟩).1.1.1.1.1 = w r) ∧
        ((M_t.σ^[m_x]) ⟨((xV, yV), false), hxy_t⟩ = ⟨((xV, yV), false), hxy_t⟩) ∧
        (∀ r, 0 < r → r < m_x → (M_t.σ^[r]) ⟨((xV, yV), false), hxy_t⟩ ≠ ⟨((xV, yV), false), hxy_t⟩) ∧
        (∀ d : Dart H', d.tail = Sum.inl xV → ∃ r < m_x, (M_t.σ^[r]) ⟨((xV, yV), false), hxy_t⟩ = d) ∧
        ((M_t.σ^[m_y]) ⟨((xV, yV), true), hxy_t⟩ = ⟨((xV, yV), true), hxy_t⟩) ∧
        (∀ r, 0 < r → r < m_y → (M_t.σ^[r]) ⟨((xV, yV), true), hxy_t⟩ ≠ ⟨((xV, yV), true), hxy_t⟩) ∧
        (∀ d : Dart H', d.tail = Sum.inr yV → ∃ r < m_y, (M_t.σ^[r]) ⟨((xV, yV), true), hxy_t⟩ = d) := by
      intro H' hE; subst hE; exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, hσx_per, hσx_min, hσx_surj, hσy_per, hσy_min, hσy_surj⟩
    have ⟨hM'_iter_x, hM'_iter_y, hσx'_per, hσx'_min, hσx'_surj, hσy'_per, hσy'_min, hσy'_surj⟩ :=
      htrans (bicBothGraph G' u₀ u₁ u₂ w₀ hu₀ w₁ w₂) hHeq
    rcases hx_ok with ⟨rx', hrx1', hrx2', hxp1, hxp2⟩ | ⟨hmx3, hnot22', h1z1, h2z1, h2z2, hnot1z2⟩
    · rcases hy_ok with ⟨sy', hsy1', hsy2', hyp2, hyp1⟩ | ⟨hmy3, hnot22', h2w1, hnot1w1, h1w2, h2w2⟩
      · exact case7_subcase72a_clean h5 hG'br hpf' hadj' hdegW' hdegU' hHbr' M' hu1w1' hxy'
          m_x m_y hm_x hm_y hσx'_per hσx'_min hσx'_surj hσy'_per hσy'_min hσy'_surj
          rx' hrx1' hrx2' (fun r h1 h2 ↦ by rw [hM'_iter_x]; exact hxp1 r h1 h2)
          (fun r h1 h2 ↦ by rw [hM'_iter_x]; exact hxp2 r h1 h2)
          sy' hsy1' hsy2' (fun r h1 h2 ↦ by rw [hM'_iter_y]; exact hyp2 r h1 h2)
          (fun r h1 h2 ↦ by rw [hM'_iter_y]; exact hyp1 r h1 h2)
      · let G1 := deleteEdge G' (w 2) w₁.1
        have hw2_ne := hw_ne 2 (by omega) (by omega)
        have ⟨hadj1, hdegW1, hdegU1, hH1⟩ := case7_deleteEdge_bicBoth_eq hadj' hdegW' hdegU'
          (Or.inr ⟨Or.inl rfl, hw2_ne.1, hw2_ne.2.1, hw2_ne.2.2, h1w2, h2w2⟩)
        have hH1eq : bicBothGraph G1 u₀ u₁ u₂ w₀ hu₀ w₁ w₂ = H := hH1.trans hHeq
        have hHbr1 : (bicBothGraph G1 u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace := hH1eq.symm ▸ hHbr
        let M1 : SphereBipMap (bicBothGraph G1 u₀ u₁ u₂ w₀ hu₀ w₁ w₂) := hH1eq.symm ▸ M
        have hxy1 : (bicBothGraph G1 u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj xV yV := hH1eq.symm ▸ hxy
        have ⟨hM1x, hM1y, h1xp, h1xm, h1xs, h1yp, h1ym, h1ys⟩ := htrans (bicBothGraph G1 u₀ u₁ u₂ w₀ hu₀ w₁ w₂) hH1eq
        have ⟨M_del1⟩ : Nonempty (SphereBipMap (deleteEdge G1 u₀ w₀)) :=
          case7_subcase72a_core_del h6 hadj1 hdegW1 hdegU1 hHbr1 M1
            ⟨hu1w1', fun ⟨h, _⟩ ↦ hw2_ne.2.1 h.symm⟩ (fun h ↦ hnot12' h.1) (fun h ↦ hnot21' h.1) (fun h ↦ hnot22' h.1)
            hxy1 m_x m_y hm_x hm_y h1xp h1xm h1xs h1yp h1ym h1ys rx' (by omega) hrx2'
            (fun r h1 h2 ↦ by rw [hM1x]; exact ⟨⟨(hxp1 r h1 h2).1, fun ⟨_, hw⟩ ↦ (hz_ne r h1 (by omega)).2.1 hw⟩, fun h ↦ (hxp1 r h1 h2).2 h.1⟩)
            (fun r h1 h2 ↦ by rw [hM1x]; exact ⟨⟨(hxp2 r h1 h2).1, fun ⟨_, hw⟩ ↦ (hz_ne r (by omega) h2).2.1 hw⟩, fun h ↦ (hxp2 r h1 h2).2 h.1⟩)
            3 (by omega) (by omega)
            (fun r h1 h2 ↦ by
              rw [hM1y]
              have hr12 : r = 1 ∨ r = 2 := by omega
              rcases hr12 with rfl | rfl
              · exact ⟨⟨h2w1, fun ⟨_, hw⟩ ↦ hdegU.1 (Subtype.ext hw.symm)⟩, fun h ↦ hnot1w1 h.1⟩
              · exact ⟨⟨h2w2, fun ⟨_, hw⟩ ↦ hdegU.1 (Subtype.ext hw.symm)⟩, fun h ↦ h.2 ⟨rfl, rfl⟩⟩)
            (fun r h1 h2 ↦ by omega)
        have hw1_ne := hw_ne 1 (by omega) (by omega)
        have hw12_ne : w 1 ≠ w 2 := fun h ↦ by have := hw_inj 1 2 (by omega) (by omega) (by omega) (by omega) h; omega
        have hdegW_d : HasDegTwoW (deleteEdge G1 u₀ w₀).dual u₀ w₁.1 w₂.1 := by
          refine ⟨fun h ↦ hdegU.1 (Subtype.ext h), fun ww ↦ ?_⟩
          have h1 := hasDegTwoW_dual hadj1 hdegW1 hdegU1
          simpa [BipGraph.dual, G1, deleteEdge] using h1.2 ww
        have hw2_nbrs : ∀ u, (deleteEdge G1 u₀ w₀).dual.adj w₂.1 u ↔ u = u₀ ∨ u = w 2 ∨ u = w 1 := by
          intro u; simp only [BipGraph.dual, G1, deleteEdge]
          constructor
          · rintro ⟨⟨huw2, _⟩, hne0⟩
            by_cases hu0 : u = u₀
            · exact Or.inl hu0
            · have hu2 : u ≠ u₂ := fun h ↦ hnot22' (h ▸ huw2)
              have hu1 : u ≠ u₁ := fun h ↦ hnot12' (h ▸ huw2)
              let uV : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u, hu2⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩
              have ha : H.adj uV yV := by
                rw [← hHeq, bicBoth_adj_iff hdegW']; simp [uV, yV, hu1, huw2]
              rcases hσy_surj ⟨((uV, yV), true), ha⟩ rfl with ⟨r, hr, hreq⟩
              have hr0 : r ≠ 0 := fun h0 ↦ hu1 (congrArg (fun d : Dart H ↦ d.1.1.1.1.1) (h0 ▸ hreq.symm))
              have hu_eq : u = w r := congrArg (fun d : Dart H ↦ d.1.1.1.1.1) hreq.symm
              have hr12 : r = 1 ∨ r = 2 := by omega
              rcases hr12 with rfl | rfl
              · exact Or.inr (Or.inr hu_eq)
              · exact Or.inr (Or.inl hu_eq)
          · rintro (rfl | rfl | rfl)
            · have h1 := (hasDegTwoW_dual hadj' hdegW' hdegU').2 w₂.1 |>.mpr (Or.inr rfl)
              exact ⟨⟨h1.1, fun ⟨h, _⟩ ↦ hw2_ne.1 h.symm⟩, fun ⟨_, hw⟩ ↦ w₂.2 hw⟩
            · exact ⟨⟨h2w2, fun ⟨_, hw⟩ ↦ hdegU.1 (Subtype.ext hw.symm)⟩, fun ⟨_, hw⟩ ↦ w₂.2 hw⟩
            · exact ⟨⟨h2w1, fun ⟨_, hw⟩ ↦ hdegU.1 (Subtype.ext hw.symm)⟩, fun ⟨_, hw⟩ ↦ w₂.2 hw⟩
        obtain ⟨du, dw, hfc, hdu, hdw⟩ := cofacing_of_deg2W_deg3U M_del1.dual hdegW_d
          hw2_ne.1 hw1_ne.1 hw12_ne.symm hw2_nbrs
        have hnot_del : ¬ (deleteEdge G1 u₀ w₀).dual.adj w₁.1 (w 2) := fun h ↦ h.1.2 ⟨rfl, rfl⟩
        let M_add_d := M_del1.dual.addEdge_cofacing hnot_del du dw hfc hdu hdw
        let M_del' : SphereBipMap (deleteEdge G' u₀ w₀) :=
          SphereBipMap.ofIso ⟨Equiv.refl U, Equiv.refl W, fun u ww ↦ by
            simp only [Equiv.refl_apply, BipGraph.dual, addEdge, G1, deleteEdge]
            constructor
            · intro ⟨h1, h2⟩; by_cases heq : u = w 2 ∧ ww = w₁.1
              · exact Or.inr ⟨heq.2, heq.1⟩
              · exact Or.inl ⟨⟨h1, heq⟩, h2⟩
            · rintro (⟨⟨h1, _⟩, h2⟩ | ⟨rfl, rfl⟩)
              · exact ⟨h1, h2⟩
              · exact ⟨h1w2, fun ⟨_, hw⟩ ↦ w₁.2 hw⟩⟩ M_add_d.dual
        exact sphereBipMap_of_deleteEdge_sphereBipMap (by omega) hpf' hadj' hG'br M_del'
    · let G1 := deleteEdge G' u₁ (z 1)
      have hz1_ne := hz_ne 1 (by omega) (by omega)
      have hz2_ne := hz_ne 2 (by omega) (by omega)
      have hz12_ne : z 1 ≠ z 2 := fun h ↦ by have := hz_inj 1 2 (by omega) (by omega) (by omega) (by omega) h; omega
      have ⟨hadj1, hdegW1, hdegU1, hH1⟩ := case7_deleteEdge_bicBoth_eq hadj' hdegW' hdegU'
        (Or.inl ⟨Or.inl rfl, hz1_ne.1, hz1_ne.2.1, hz1_ne.2.2, h1z1, h2z1⟩)
      have hH1eq : bicBothGraph G1 u₀ u₁ u₂ w₀ hu₀ w₁ w₂ = H := hH1.trans hHeq
      have hlift_x : SphereBipMap (deleteEdge G1 u₀ w₀) → Nonempty (SphereBipMap G') := fun M_del1 ↦ by
        have hu2_nbrs : ∀ ww, (deleteEdge G1 u₀ w₀).adj u₂ ww ↔ ww = w₀ ∨ ww = z 1 ∨ ww = z 2 := by
          intro ww; simp only [G1, deleteEdge]
          constructor
          · rintro ⟨⟨hu2w, _⟩, hne0⟩
            by_cases hw0 : ww = w₀
            · exact Or.inl hw0
            · have hw2 : (⟨ww, hw0⟩ : {w : W // w ≠ w₀}) ≠ w₂ := fun h ↦ hnot22' (congrArg Subtype.val h ▸ hu2w)
              have hw1 : ww ≠ w₁.1 := fun h ↦ hnot21' (h ▸ hu2w)
              let wV : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨⟨ww, hw0⟩, hw2⟩
              have ha : H.adj xV wV := by
                rw [← hHeq, bicBoth_adj_iff hdegW']
                have hne : wV.1 ≠ w₁ := fun h ↦ hw1 (congrArg Subtype.val h)
                simp [xV, wV, hne, hu2w]
              rcases hσx_surj ⟨((xV, wV), false), ha⟩ rfl with ⟨r, hr, hreq⟩
              have hr0 : r ≠ 0 := fun h0 ↦ hw1 (congrArg (fun d : Dart H ↦ d.1.1.2.1.1) (h0 ▸ hreq.symm))
              have hw_eq : ww = z r := congrArg (fun d : Dart H ↦ d.1.1.2.1.1) hreq.symm
              have hr12 : r = 1 ∨ r = 2 := by omega
              rcases hr12 with rfl | rfl
              · exact Or.inr (Or.inl hw_eq)
              · exact Or.inr (Or.inr hw_eq)
          · rintro (rfl | rfl | rfl)
            · have h1 := (hdegW'.2 u₂).mpr (Or.inr rfl)
              exact ⟨⟨h1.1, fun ⟨hu, _⟩ ↦ hdegW.1 hu.symm⟩, h1.2⟩
            · exact ⟨⟨h2z1, fun ⟨hu, _⟩ ↦ hdegW.1 hu.symm⟩, fun ⟨hu, _⟩ ↦ hu₀ hu.symm⟩
            · exact ⟨⟨h2z2, fun ⟨hu, _⟩ ↦ hdegW.1 hu.symm⟩, fun ⟨hu, _⟩ ↦ hu₀ hu.symm⟩
        obtain ⟨du, dw, hfc, hdu, hdw⟩ := cofacing_of_deg2W_deg3U M_del1 hdegW1
          hz1_ne.1 hz2_ne.1 hz12_ne hu2_nbrs
        have hnot_del : ¬ (deleteEdge G1 u₀ w₀).adj u₁ (z 1) := fun h ↦ h.1.2 ⟨rfl, rfl⟩
        let M_add := M_del1.addEdge_cofacing hnot_del du dw hfc hdu hdw
        let M_del' : SphereBipMap (deleteEdge G' u₀ w₀) :=
          SphereBipMap.ofIso ⟨Equiv.refl U, Equiv.refl W, fun u ww ↦ by
            simp only [Equiv.refl_apply, addEdge, G1, deleteEdge]
            constructor
            · intro ⟨h1, h2⟩; by_cases heq : u = u₁ ∧ ww = z 1
              · exact Or.inr heq
              · exact Or.inl ⟨⟨h1, heq⟩, h2⟩
            · rintro (⟨⟨h1, _⟩, h2⟩ | ⟨rfl, rfl⟩)
              · exact ⟨h1, h2⟩
              · exact ⟨h1z1, fun ⟨hu, _⟩ ↦ u0_ne_u1_of_degW hdegW hu.symm⟩⟩ M_add
        exact sphereBipMap_of_deleteEdge_sphereBipMap (by omega) hpf' hadj' hG'br M_del'
      rcases hy_ok with ⟨sy', hsy1', hsy2', hyp2, hyp1⟩ | ⟨hmy3, _, h2w1, hnot1w1, h1w2, h2w2⟩
      · have hHbr1 : (bicBothGraph G1 u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace := hH1eq.symm ▸ hHbr
        let M1 : SphereBipMap (bicBothGraph G1 u₀ u₁ u₂ w₀ hu₀ w₁ w₂) := hH1eq.symm ▸ M
        have hxy1 : (bicBothGraph G1 u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj xV yV := hH1eq.symm ▸ hxy
        have ⟨hM1x, hM1y, h1xp, h1xm, h1xs, h1yp, h1ym, h1ys⟩ := htrans (bicBothGraph G1 u₀ u₁ u₂ w₀ hu₀ w₁ w₂) hH1eq
        have ⟨M_del1⟩ : Nonempty (SphereBipMap (deleteEdge G1 u₀ w₀)) :=
          case7_subcase72a_core_del h6 hadj1 hdegW1 hdegU1 hHbr1 M1
            ⟨hu1w1', fun ⟨_, hw⟩ ↦ hz1_ne.2.1 hw.symm⟩ (fun h ↦ hnot12' h.1) (fun h ↦ hnot21' h.1) (fun h ↦ hnot22' h.1)
            hxy1 m_x m_y hm_x hm_y h1xp h1xm h1xs h1yp h1ym h1ys 1 (by omega) (by omega)
            (fun r h1 h2 ↦ by omega)
            (fun r h1 h2 ↦ by
              rw [hM1x]
              have hr12 : r = 1 ∨ r = 2 := by omega
              rcases hr12 with rfl | rfl
              · exact ⟨⟨h2z1, fun ⟨hu, _⟩ ↦ hdegW.1 hu.symm⟩, fun h ↦ h.2 ⟨rfl, rfl⟩⟩
              · exact ⟨⟨h2z2, fun ⟨hu, _⟩ ↦ hdegW.1 hu.symm⟩, fun h ↦ hnot1z2 h.1⟩)
            sy' hsy1' (by omega)
            (fun r h1 h2 ↦ by rw [hM1y]; exact ⟨⟨(hyp2 r h1 h2).1, fun ⟨hu, _⟩ ↦ (hw_ne r h1 (by omega)).2.1 hu⟩, fun h ↦ (hyp2 r h1 h2).2 h.1⟩)
            (fun r h1 h2 ↦ by rw [hM1y]; exact ⟨⟨(hyp1 r h1 h2).1, fun ⟨hu, _⟩ ↦ (hw_ne r (by omega) h2).2.1 hu⟩, fun h ↦ (hyp1 r h1 h2).2 h.1⟩)
        exact hlift_x M_del1
      · let G2 := deleteEdge G1 (w 2) w₁.1
        have hw1_ne := hw_ne 1 (by omega) (by omega)
        have hw2_ne := hw_ne 2 (by omega) (by omega)
        have hw12_ne : w 1 ≠ w 2 := fun h ↦ by have := hw_inj 1 2 (by omega) (by omega) (by omega) (by omega) h; omega
        have h1w2_1 : G1.adj (w 2) w₁.1 := ⟨h1w2, fun ⟨hu, _⟩ ↦ hw2_ne.2.1 hu⟩
        have h2w2_1 : G1.adj (w 2) w₂.1 := ⟨h2w2, fun ⟨hu, _⟩ ↦ hw2_ne.2.1 hu⟩
        have ⟨hadj2, hdegW2, hdegU2, hH2⟩ := case7_deleteEdge_bicBoth_eq hadj1 hdegW1 hdegU1
          (Or.inr ⟨Or.inl rfl, hw2_ne.1, hw2_ne.2.1, hw2_ne.2.2, h1w2_1, h2w2_1⟩)
        have hH2eq : bicBothGraph G2 u₀ u₁ u₂ w₀ hu₀ w₁ w₂ = H := hH2.trans hH1eq
        have hHbr2 : (bicBothGraph G2 u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace := hH2eq.symm ▸ hHbr
        let M2 : SphereBipMap (bicBothGraph G2 u₀ u₁ u₂ w₀ hu₀ w₁ w₂) := hH2eq.symm ▸ M
        have hxy2 : (bicBothGraph G2 u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj xV yV := hH2eq.symm ▸ hxy
        have ⟨hM2x, hM2y, h2xp, h2xm, h2xs, h2yp, h2ym, h2ys⟩ := htrans (bicBothGraph G2 u₀ u₁ u₂ w₀ hu₀ w₁ w₂) hH2eq
        have ⟨M_del2⟩ : Nonempty (SphereBipMap (deleteEdge G2 u₀ w₀)) :=
          case7_subcase72a_core_del h6 hadj2 hdegW2 hdegU2 hHbr2 M2
            ⟨⟨hu1w1', fun ⟨_, hw⟩ ↦ hz1_ne.2.1 hw.symm⟩, fun ⟨hu, _⟩ ↦ hw2_ne.2.1 hu.symm⟩
            (fun h ↦ hnot12' h.1.1) (fun h ↦ hnot21' h.1.1) (fun h ↦ hnot22' h.1.1)
            hxy2 m_x m_y hm_x hm_y h2xp h2xm h2xs h2yp h2ym h2ys 1 (by omega) (by omega)
            (fun r h1 h2 ↦ by omega)
            (fun r h1 h2 ↦ by
              rw [hM2x]
              have hr12 : r = 1 ∨ r = 2 := by omega
              rcases hr12 with rfl | rfl
              · exact ⟨⟨⟨h2z1, fun ⟨hu, _⟩ ↦ hdegW.1 hu.symm⟩, fun ⟨_, hw⟩ ↦ hz1_ne.2.1 hw⟩, fun h ↦ h.1.2 ⟨rfl, rfl⟩⟩
              · exact ⟨⟨⟨h2z2, fun ⟨hu, _⟩ ↦ hdegW.1 hu.symm⟩, fun ⟨_, hw⟩ ↦ hz2_ne.2.1 hw⟩, fun h ↦ hnot1z2 h.1.1⟩)
            3 (by omega) (by omega)
            (fun r h1 h2 ↦ by
              rw [hM2y]
              have hr12 : r = 1 ∨ r = 2 := by omega
              rcases hr12 with rfl | rfl
              · exact ⟨⟨⟨h2w1, fun ⟨hu, _⟩ ↦ hw1_ne.2.1 hu⟩, fun ⟨_, hw⟩ ↦ hdegU.1 (Subtype.ext hw.symm)⟩, fun h ↦ hnot1w1 h.1.1⟩
              · exact ⟨⟨⟨h2w2, fun ⟨hu, _⟩ ↦ hw2_ne.2.1 hu⟩, fun ⟨_, hw⟩ ↦ hdegU.1 (Subtype.ext hw.symm)⟩, fun h ↦ h.2 ⟨rfl, rfl⟩⟩)
            (fun r h1 h2 ↦ by omega)
        have hdegW2_d : HasDegTwoW (deleteEdge G2 u₀ w₀).dual u₀ w₁.1 w₂.1 := by
          refine ⟨fun h ↦ hdegU.1 (Subtype.ext h), fun ww ↦ ?_⟩
          have h1 := hasDegTwoW_dual hadj2 hdegW2 hdegU2
          simpa [BipGraph.dual, G2, G1, deleteEdge] using h1.2 ww
        have hw2_nbrs2 : ∀ u, (deleteEdge G2 u₀ w₀).dual.adj w₂.1 u ↔ u = u₀ ∨ u = w 2 ∨ u = w 1 := by
          intro u; simp only [BipGraph.dual, G2, G1, deleteEdge]
          constructor
          · rintro ⟨⟨⟨huw2, _⟩, _⟩, hne0⟩
            by_cases hu0 : u = u₀
            · exact Or.inl hu0
            · have hu2 : u ≠ u₂ := fun h ↦ hnot22' (h ▸ huw2)
              have hu1 : u ≠ u₁ := fun h ↦ hnot12' (h ▸ huw2)
              let uV : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u, hu2⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩
              have ha : H.adj uV yV := by
                rw [← hHeq, bicBoth_adj_iff hdegW']; simp [uV, yV, hu1, huw2]
              rcases hσy_surj ⟨((uV, yV), true), ha⟩ rfl with ⟨r, hr, hreq⟩
              have hr0 : r ≠ 0 := fun h0 ↦ hu1 (congrArg (fun d : Dart H ↦ d.1.1.1.1.1) (h0 ▸ hreq.symm))
              have hu_eq : u = w r := congrArg (fun d : Dart H ↦ d.1.1.1.1.1) hreq.symm
              have hr12 : r = 1 ∨ r = 2 := by omega
              rcases hr12 with rfl | rfl
              · exact Or.inr (Or.inr hu_eq)
              · exact Or.inr (Or.inl hu_eq)
          · rintro (rfl | rfl | rfl)
            · have h1 := (hasDegTwoW_dual hadj' hdegW' hdegU').2 w₂.1 |>.mpr (Or.inr rfl)
              exact ⟨⟨⟨h1.1, fun ⟨hu, _⟩ ↦ u0_ne_u1_of_degW hdegW hu⟩, fun ⟨hu, _⟩ ↦ hw2_ne.1 hu.symm⟩, fun ⟨_, hw⟩ ↦ w₂.2 hw⟩
            · exact ⟨⟨⟨h2w2, fun ⟨hu, _⟩ ↦ hw2_ne.2.1 hu⟩, fun ⟨_, hw⟩ ↦ hdegU.1 (Subtype.ext hw.symm)⟩, fun ⟨_, hw⟩ ↦ w₂.2 hw⟩
            · exact ⟨⟨⟨h2w1, fun ⟨hu, _⟩ ↦ hw1_ne.2.1 hu⟩, fun ⟨_, hw⟩ ↦ hdegU.1 (Subtype.ext hw.symm)⟩, fun ⟨_, hw⟩ ↦ w₂.2 hw⟩
        obtain ⟨du, dw, hfc, hdu, hdw⟩ := cofacing_of_deg2W_deg3U M_del2.dual hdegW2_d
          hw2_ne.1 hw1_ne.1 hw12_ne.symm hw2_nbrs2
        have hnot_del2 : ¬ (deleteEdge G2 u₀ w₀).dual.adj w₁.1 (w 2) := fun h ↦ h.1.2 ⟨rfl, rfl⟩
        let M_add2_d := M_del2.dual.addEdge_cofacing hnot_del2 du dw hfc hdu hdw
        let M_del1 : SphereBipMap (deleteEdge G1 u₀ w₀) :=
          SphereBipMap.ofIso ⟨Equiv.refl U, Equiv.refl W, fun u ww ↦ by
            simp only [Equiv.refl_apply, BipGraph.dual, addEdge, G2, deleteEdge]
            constructor
            · intro ⟨h1, h2⟩; by_cases heq : u = w 2 ∧ ww = w₁.1
              · exact Or.inr ⟨heq.2, heq.1⟩
              · exact Or.inl ⟨⟨h1, heq⟩, h2⟩
            · rintro (⟨⟨h1, _⟩, h2⟩ | ⟨rfl, rfl⟩)
              · exact ⟨h1, h2⟩
              · exact ⟨h1w2_1, fun ⟨_, hw⟩ ↦ w₁.2 hw⟩⟩ M_add2_d.dual
        exact hlift_x M_del1
  have hpeel_y : ∀ (G_x : BipGraph U W)
      (hGx_br : G_x.IsBrace) (hpf_x : HasBipartitePfaffianSigning G_x)
      (hadj_x : G_x.adj u₀ w₀)
      (hdegW_x : HasDegTwoW (deleteEdge G_x u₀ w₀) w₀ u₁ u₂)
      (hdegU_x : HasDegTwoU (bicontractW (deleteEdge G_x u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
      (hHxeq : bicBothGraph G_x u₀ u₁ u₂ w₀ hu₀ w₁ w₂ = H)
      (hu1w1_x : G_x.adj u₁ w₁.1) (hnot12_x : ¬ G_x.adj u₁ w₂.1) (hnot21_x : ¬ G_x.adj u₂ w₁.1)
      (hy_same : ∀ u ww, u ≠ u₀ → u ≠ u₁ → u ≠ u₂ → (ww = w₁.1 ∨ ww = w₂.1) → (G_x.adj u ww ↔ G.adj u ww))
      (hx_ok :
        (∃ rx', 2 ≤ rx' ∧ rx' < m_x ∧
          (∀ r, 1 ≤ r → r < rx' → G_x.adj u₁ (z r) ∧ ¬ G_x.adj u₂ (z r)) ∧
          (∀ r, rx' ≤ r → r < m_x → G_x.adj u₂ (z r) ∧ ¬ G_x.adj u₁ (z r))) ∨
        (m_x = 3 ∧ ¬ G_x.adj u₂ w₂.1 ∧ G_x.adj u₁ (z 1) ∧ G_x.adj u₂ (z 1) ∧ G_x.adj u₂ (z 2) ∧ ¬ G_x.adj u₁ (z 2))),
      Nonempty (SphereBipMap G_x) := by
    intro G_x hGx_br hpf_x hadj_x hdegW_x hdegU_x hHxeq hu1w1_x hnot12_x hnot21_x hy_same hx_ok
    have hy_w : ∀ r, 1 ≤ r → r < m_y → (G_x.adj (w r) w₁.1 ↔ G.adj (w r) w₁.1) ∧ (G_x.adj (w r) w₂.1 ↔ G.adj (w r) w₂.1) :=
      fun r hr1 hr2 ↦ let hn := hw_ne r hr1 hr2; ⟨hy_same _ _ hn.1 hn.2.1 hn.2.2 (Or.inl rfl), hy_same _ _ hn.1 hn.2.1 hn.2.2 (Or.inr rfl)⟩
    by_cases hsy_sh : G.adj (w s_y) w₂.1
    · have hsy_ne := hw_ne s_y hsy_spec.1 hsy_spec.2.1
      have hsy_1x : G_x.adj (w s_y) w₁.1 := (hy_w s_y hsy_spec.1 hsy_spec.2.1).1.mpr hsy_spec.2.2
      have hsy_2x : G_x.adj (w s_y) w₂.1 := (hy_w s_y hsy_spec.1 hsy_spec.2.1).2.mpr hsy_sh
      have hHbr_x : (bicBothGraph G_x u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace := hHxeq.symm ▸ hHbr
      by_cases hsy_lt : s_y < m_y - 1
      · have hwm_ne := hw_ne (m_y - 1) (by omega) (by omega)
        have hne_ms : w (m_y - 1) ≠ w s_y := fun h ↦ by
          have := hw_inj (m_y - 1) s_y (by omega) (by omega) hsy_spec.1 hsy_spec.2.1 h; omega
        have hwm_1x : G_x.adj (w (m_y - 1)) w₁.1 := (hy_w (m_y - 1) (by omega) (by omega)).1.mpr hwm_y1
        have hbr' := isBrace_deleteEdge_sharedW_case7 h5 hGx_br hadj_x hdegW_x hdegU_x hHbr_x hu1w1_x
          (w s_y) (w (m_y - 1)) hsy_ne hwm_ne hne_ms hsy_1x hsy_2x hwm_1x
        have hpf' := hasBipartitePfaffianSigning_of_matchingMinor (hasMatchingMinor_of_deleteEdge G_x (w s_y) w₁.1) hpf_x
        have ⟨hadj', hdegW', hdegU', hH'⟩ := case7_deleteEdge_bicBoth_eq hadj_x hdegW_x hdegU_x
          (Or.inr ⟨Or.inl rfl, hsy_ne.1, hsy_ne.2.1, hsy_ne.2.2, hsy_1x, hsy_2x⟩)
        have hM' : Nonempty (SphereBipMap (deleteEdge G_x (w s_y) w₁.1)) :=
          hfinish_after_peel (deleteEdge G_x (w s_y) w₁.1) hbr' hpf' hadj' hdegW' hdegU' (hH'.trans hHxeq)
            ⟨hu1w1_x, fun ⟨hu, _⟩ ↦ hsy_ne.2.1 hu.symm⟩ (fun h ↦ hnot12_x h.1) (fun h ↦ hnot21_x h.1)
            (by rcases hx_ok with ⟨rx', h1, h2, hp1, hp2⟩ | ⟨h1, h2, h3, h4, h5', h6'⟩
                · left; refine ⟨rx', h1, h2, fun r ha hb ↦ ?_, fun r ha hb ↦ ?_⟩
                  · exact ⟨⟨(hp1 r ha hb).1, fun ⟨hu, _⟩ ↦ hsy_ne.2.1 hu.symm⟩, fun h ↦ (hp1 r ha hb).2 h.1⟩
                  · exact ⟨⟨(hp2 r ha hb).1, fun ⟨hu, _⟩ ↦ hsy_ne.2.2 hu.symm⟩, fun h ↦ (hp2 r ha hb).2 h.1⟩
                · right; exact ⟨h1, fun h ↦ h2 h.1, ⟨h3, fun ⟨hu, _⟩ ↦ hsy_ne.2.1 hu.symm⟩,
                    ⟨h4, fun ⟨hu, _⟩ ↦ hsy_ne.2.2 hu.symm⟩, ⟨h5', fun ⟨hu, _⟩ ↦ hsy_ne.2.2 hu.symm⟩, fun h ↦ h6' h.1⟩)
            (Or.inl ⟨s_y + 1, by omega, by omega, fun r hr1 hr2 ↦ by
              by_cases hrs : r = s_y
              · subst hrs; exact ⟨⟨hsy_2x, fun ⟨_, hw⟩ ↦ hdegU.1 (Subtype.ext hw.symm)⟩, fun h ↦ h.2 ⟨rfl, rfl⟩⟩
              · have hnot1 := hsy_min r hr1 (by omega)
                have h2 := (hw_adj r hr1 (by omega)).resolve_left hnot1
                exact ⟨⟨(hy_w r hr1 (by omega)).2.mpr h2, fun ⟨_, hw⟩ ↦ hdegU.1 (Subtype.ext hw.symm)⟩,
                  fun h ↦ hnot1 ((hy_w r hr1 (by omega)).1.mp h.1)⟩,
              fun r hr1 hr2 ↦ by
                have hnot2 : ¬ G.adj (w r) w₂.1 := hno_cross_y s_y r hsy_spec.1 (by omega) hr2 hsy_spec.2.2
                have h1 := (hw_adj r (by omega) hr2).resolve_right hnot2
                have hne : w r ≠ w s_y := fun h ↦ by have := hw_inj r s_y (by omega) hr2 hsy_spec.1 hsy_spec.2.1 h; omega
                exact ⟨⟨(hy_w r (by omega) hr2).1.mpr h1, fun ⟨hu, _⟩ ↦ hne hu⟩, fun h ↦ hnot2 ((hy_w r (by omega) hr2).2.mp h.1)⟩⟩)
        rcases hM' with ⟨M_del⟩
        exact sphereBipMap_of_deleteEdge_sphereBipMap (by omega) hpf_x hsy_1x hGx_br M_del
      · have hsy_eq : s_y = m_y - 1 := by omega
        by_cases hmy4 : 4 ≤ m_y
        · have hw1_ne := hw_ne 1 (by omega) (by omega)
          have hw2_ne := hw_ne 2 (by omega) (by omega)
          have h12 : w 1 ≠ w 2 := fun h ↦ by have := hw_inj 1 2 (by omega) (by omega) (by omega) (by omega) h; omega
          have h1s : w 1 ≠ w s_y := fun h ↦ by have := hw_inj 1 s_y (by omega) (by omega) hsy_spec.1 hsy_spec.2.1 h; omega
          have h2s : w 2 ≠ w s_y := fun h ↦ by have := hw_inj 2 s_y (by omega) (by omega) hsy_spec.1 hsy_spec.2.1 h; omega
          have h2w1_x : G_x.adj (w 1) w₂.1 := (hy_w 1 (by omega) (by omega)).2.mpr hw1_y2
          have h2w2_x : G_x.adj (w 2) w₂.1 := (hy_w 2 (by omega) (by omega)).2.mpr
            ((hw_adj 2 (by omega) (by omega)).resolve_left (hsy_min 2 (by omega) (by omega)))
          let isoW := bicBoth_swapW_iso hdegW_x hdegU_x
          have hdegU_x' : HasDegTwoU (bicontractW (deleteEdge G_x u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₂ w₁ :=
            ⟨hdegU_x.1.symm, fun ww ↦ by rw [hdegU_x.2 ww]; exact or_comm⟩
          have hHbr_x' := isBrace_of_iso isoW hHbr_x
          have hbr' := isBrace_deleteEdge_sharedW_bicBoth hGx_br hadj_x hdegW_x hdegU_x' hHbr_x'
            (w s_y) (w 1) (w 2) hsy_ne hw1_ne hw2_ne h12 h1s h2s hsy_2x hsy_1x h2w1_x h2w2_x
          have hpf' := hasBipartitePfaffianSigning_of_matchingMinor (hasMatchingMinor_of_deleteEdge G_x (w s_y) w₂.1) hpf_x
          have ⟨hadj', hdegW', hdegU', hH'⟩ := case7_deleteEdge_bicBoth_eq hadj_x hdegW_x hdegU_x
            (Or.inr ⟨Or.inr rfl, hsy_ne.1, hsy_ne.2.1, hsy_ne.2.2, hsy_1x, hsy_2x⟩)
          have hM' : Nonempty (SphereBipMap (deleteEdge G_x (w s_y) w₂.1)) :=
            hfinish_after_peel (deleteEdge G_x (w s_y) w₂.1) hbr' hpf' hadj' hdegW' hdegU' (hH'.trans hHxeq)
              ⟨hu1w1_x, fun ⟨hu, _⟩ ↦ hsy_ne.2.1 hu.symm⟩ (fun h ↦ hnot12_x h.1) (fun h ↦ hnot21_x h.1)
              (by rcases hx_ok with ⟨rx', h1, h2, hp1, hp2⟩ | ⟨h1, h2, h3, h4, h5', h6'⟩
                  · left; refine ⟨rx', h1, h2, fun r ha hb ↦ ?_, fun r ha hb ↦ ?_⟩
                    · exact ⟨⟨(hp1 r ha hb).1, fun ⟨hu, _⟩ ↦ hsy_ne.2.1 hu.symm⟩, fun h ↦ (hp1 r ha hb).2 h.1⟩
                    · exact ⟨⟨(hp2 r ha hb).1, fun ⟨hu, _⟩ ↦ hsy_ne.2.2 hu.symm⟩, fun h ↦ (hp2 r ha hb).2 h.1⟩
                  · right; exact ⟨h1, fun h ↦ h2 h.1, ⟨h3, fun ⟨hu, _⟩ ↦ hsy_ne.2.1 hu.symm⟩,
                      ⟨h4, fun ⟨hu, _⟩ ↦ hsy_ne.2.2 hu.symm⟩, ⟨h5', fun ⟨hu, _⟩ ↦ hsy_ne.2.2 hu.symm⟩, fun h ↦ h6' h.1⟩)
              (Or.inl ⟨s_y, by omega, by omega, fun r hr1 hr2 ↦ by
                have hnot1 := hsy_min r hr1 hr2
                have h2 := (hw_adj r hr1 (by omega)).resolve_left hnot1
                have hne : w r ≠ w s_y := fun h ↦ by have := hw_inj r s_y hr1 (by omega) hsy_spec.1 hsy_spec.2.1 h; omega
                exact ⟨⟨(hy_w r hr1 (by omega)).2.mpr h2, fun ⟨hu, _⟩ ↦ hne hu⟩, fun h ↦ hnot1 ((hy_w r hr1 (by omega)).1.mp h.1)⟩,
                fun r hr1 hr2 ↦ by
                  have hrs : r = s_y := by omega
                  subst hrs; exact ⟨⟨hsy_1x, fun ⟨_, hw⟩ ↦ hdegU.1 (Subtype.ext hw)⟩, fun h ↦ h.2 ⟨rfl, rfl⟩⟩⟩)
          rcases hM' with ⟨M_del⟩
          exact sphereBipMap_of_deleteEdge_sphereBipMap (by omega) hpf_x hsy_2x hGx_br M_del
        · have hmy3 : m_y = 3 := by omega
          by_cases hu2w2_x : G_x.adj u₂ w₂.1
          · have hw1_ne := hw_ne 1 (by omega) (by omega)
            have h1s : w 1 ≠ w s_y := fun h ↦ by have := hw_inj 1 s_y (by omega) (by omega) hsy_spec.1 hsy_spec.2.1 h; omega
            have h2w1_x : G_x.adj (w 1) w₂.1 := (hy_w 1 (by omega) (by omega)).2.mpr hw1_y2
            let isoU := bicBoth_swapU_iso (hu₀ := hu₀) (w₁ := w₁) (w₂ := w₂) hdegW_x
            have hu₀' : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW_x
            have hdegW_x' : HasDegTwoW (deleteEdge G_x u₀ w₀) w₀ u₂ u₁ :=
              ⟨hdegW_x.1.symm, fun u ↦ by rw [hdegW_x.2 u]; exact or_comm⟩
            have hdegU_xU : HasDegTwoU (bicontractW (deleteEdge G_x u₀ w₀) w₀ u₂ u₁) ⟨u₀, hu₀'⟩ w₁ w₂ := by
              refine ⟨hdegU_x.1, fun ww ↦ ?_⟩
              simpa [bicontractW, deleteEdge, hu₀, hu₀', u0_ne_u1_of_degW hdegW_x] using hdegU_x.2 ww
            have hdegU_xUW : HasDegTwoU (bicontractW (deleteEdge G_x u₀ w₀) w₀ u₂ u₁) ⟨u₀, hu₀'⟩ w₂ w₁ :=
              ⟨hdegU_xU.1.symm, fun ww ↦ by rw [hdegU_xU.2 ww]; exact or_comm⟩
            have hHbr_xUW := isBrace_of_iso (bicBoth_swapW_iso hdegW_x' hdegU_xU) (isBrace_of_iso isoU hHbr_x)
            have hbr' := isBrace_deleteEdge_sharedW_case7 h5 hGx_br hadj_x hdegW_x' hdegU_xUW hHbr_xUW hu2w2_x
              (w s_y) (w 1) ⟨hsy_ne.1, hsy_ne.2.2, hsy_ne.2.1⟩ ⟨hw1_ne.1, hw1_ne.2.2, hw1_ne.2.1⟩ h1s hsy_2x hsy_1x h2w1_x
            have hpf' := hasBipartitePfaffianSigning_of_matchingMinor (hasMatchingMinor_of_deleteEdge G_x (w s_y) w₂.1) hpf_x
            have ⟨hadj', hdegW', hdegU', hH'⟩ := case7_deleteEdge_bicBoth_eq hadj_x hdegW_x hdegU_x
              (Or.inr ⟨Or.inr rfl, hsy_ne.1, hsy_ne.2.1, hsy_ne.2.2, hsy_1x, hsy_2x⟩)
            have hM' : Nonempty (SphereBipMap (deleteEdge G_x (w s_y) w₂.1)) :=
              hfinish_after_peel (deleteEdge G_x (w s_y) w₂.1) hbr' hpf' hadj' hdegW' hdegU' (hH'.trans hHxeq)
                ⟨hu1w1_x, fun ⟨hu, _⟩ ↦ hsy_ne.2.1 hu.symm⟩ (fun h ↦ hnot12_x h.1) (fun h ↦ hnot21_x h.1)
                (by rcases hx_ok with ⟨rx', h1, h2, hp1, hp2⟩ | ⟨_, hnot22, _⟩
                    · left; refine ⟨rx', h1, h2, fun r ha hb ↦ ?_, fun r ha hb ↦ ?_⟩
                      · exact ⟨⟨(hp1 r ha hb).1, fun ⟨hu, _⟩ ↦ hsy_ne.2.1 hu.symm⟩, fun h ↦ (hp1 r ha hb).2 h.1⟩
                      · exact ⟨⟨(hp2 r ha hb).1, fun ⟨hu, _⟩ ↦ hsy_ne.2.2 hu.symm⟩, fun h ↦ (hp2 r ha hb).2 h.1⟩
                    · exact absurd hu2w2_x hnot22)
                (Or.inl ⟨2, by omega, by omega, fun r hr1 hr2 ↦ by
                  have hr1' : r = 1 := by omega
                  subst hr1'
                  have hnot1 := hsy_min 1 (by omega) (by omega)
                  exact ⟨⟨h2w1_x, fun ⟨hu, _⟩ ↦ h1s hu⟩, fun h ↦ hnot1 ((hy_w 1 (by omega) (by omega)).1.mp h.1)⟩,
                  fun r hr1 hr2 ↦ by
                    have hr2' : r = s_y := by omega
                    subst hr2'; exact ⟨⟨hsy_1x, fun ⟨_, hw⟩ ↦ hdegU.1 (Subtype.ext hw)⟩, fun h ↦ h.2 ⟨rfl, rfl⟩⟩⟩)
            rcases hM' with ⟨M_del⟩
            exact sphereBipMap_of_deleteEdge_sphereBipMap (by omega) hpf_x hsy_2x hGx_br M_del
          · exact hfinish_after_peel G_x hGx_br hpf_x hadj_x hdegW_x hdegU_x hHxeq hu1w1_x hnot12_x hnot21_x hx_ok
              (Or.inr ⟨hmy3, hu2w2_x, (hy_w 1 (by omega) (by omega)).2.mpr hw1_y2,
                fun h ↦ hsy_min 1 (by omega) (by omega) ((hy_w 1 (by omega) (by omega)).1.mp h),
                by rw [show (2 : ℕ) = s_y by omega]; exact hsy_1x,
                by rw [show (2 : ℕ) = s_y by omega]; exact hsy_2x⟩)
    · have hsy_ge2 : 2 ≤ s_y := by
        by_contra hlt; have h1 : s_y = 1 := by omega
        exact hsy_sh (h1 ▸ hw1_y2)
      exact hfinish_after_peel G_x hGx_br hpf_x hadj_x hdegW_x hdegU_x hHxeq hu1w1_x hnot12_x hnot21_x hx_ok
        (Or.inl ⟨s_y, hsy_ge2, hsy_spec.2.1, fun r hr1 hr2 ↦ by
          have hnot1 := hsy_min r hr1 hr2
          exact ⟨(hy_w r hr1 (by omega)).2.mpr ((hw_adj r hr1 (by omega)).resolve_left hnot1),
            fun h ↦ hnot1 ((hy_w r hr1 (by omega)).1.mp h)⟩,
          fun r hr1 hr2 ↦ by
            have hnot2 : ¬ G.adj (w r) w₂.1 := by
              by_cases hrs : r = s_y
              · exact hrs ▸ hsy_sh
              · exact hno_cross_y s_y r hsy_spec.1 (by omega) hr2 hsy_spec.2.2
            exact ⟨(hy_w r (by omega) hr2).1.mpr ((hw_adj r (by omega) hr2).resolve_right hnot2),
              fun h ↦ hnot2 ((hy_w r (by omega) hr2).2.mp h)⟩⟩)
  by_cases hrx_sh : G.adj u₁ (z r_x)
  · have hrx_ne := hz_ne r_x hrx_spec.1 hrx_spec.2.1
    by_cases hrx_ge2 : 2 ≤ r_x
    · have hz1_ne := hz_ne 1 (by omega) (by omega)
      have h1r : z 1 ≠ z r_x := fun h ↦ by have := hz_inj 1 r_x (by omega) (by omega) hrx_spec.1 hrx_spec.2.1 h; omega
      have hbr' := isBrace_deleteEdge_sharedU_case7 h5 hGbr hadj hdegW hdegU hHbr hu1w1
        (z r_x) (z 1) hrx_ne hz1_ne h1r hrx_sh hrx_spec.2.2 hz1_x1
      have hpf' := hasBipartitePfaffianSigning_of_matchingMinor (hasMatchingMinor_of_deleteEdge G u₁ (z r_x)) hpf
      have ⟨hadj', hdegW', hdegU', hH'⟩ := case7_deleteEdge_bicBoth_eq hadj hdegW hdegU
        (Or.inl ⟨Or.inl rfl, hrx_ne.1, hrx_ne.2.1, hrx_ne.2.2, hrx_sh, hrx_spec.2.2⟩)
      have ⟨M_del⟩ := hpeel_y (deleteEdge G u₁ (z r_x)) hbr' hpf' hadj' hdegW' hdegU' hH'
        ⟨hu1w1, fun ⟨_, hw⟩ ↦ hrx_ne.2.1 hw.symm⟩ (fun h ↦ hnot12 h.1) (fun h ↦ hnot21 h.1)
        (fun u ww _ hu1 _ _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun ⟨hu, _⟩ ↦ hu1 hu⟩⟩)
        (Or.inl ⟨r_x, hrx_ge2, hrx_spec.2.1, fun r hr1 hr2 ↦ by
          have hnot2 := hrx_min r hr1 hr2
          have h1 := (hz_adj r hr1 (by omega)).resolve_right hnot2
          have hne : z r ≠ z r_x := fun h ↦ by have := hz_inj r r_x hr1 (by omega) hrx_spec.1 hrx_spec.2.1 h; omega
          exact ⟨⟨h1, fun ⟨_, hw⟩ ↦ hne hw⟩, fun h ↦ hnot2 h.1⟩,
          fun r hr1 hr2 ↦ by
            by_cases hrr : r = r_x
            · subst hrr; exact ⟨⟨hrx_spec.2.2, fun ⟨hu, _⟩ ↦ hdegW.1 hu.symm⟩, fun h ↦ h.2 ⟨rfl, rfl⟩⟩
            · have hnot1 := hno_cross_x r_x r hrx_spec.1 (by omega) hr2 hrx_spec.2.2
              have h2 := (hz_adj r (by omega) hr2).resolve_left hnot1
              exact ⟨⟨h2, fun ⟨hu, _⟩ ↦ hdegW.1 hu.symm⟩, fun h ↦ hnot1 h.1⟩⟩)
      exact sphereBipMap_of_deleteEdge_sphereBipMap (by omega) hpf hrx_sh hGbr M_del
    · have hrx1 : r_x = 1 := by omega
      by_cases hmx4 : 4 ≤ m_x
      · have hz2_ne := hz_ne 2 (by omega) (by omega)
        have hz3_ne := hz_ne 3 (by omega) (by omega)
        have h23 : z 2 ≠ z 3 := fun h ↦ by have := hz_inj 2 3 (by omega) (by omega) (by omega) (by omega) h; omega
        have h2r : z 2 ≠ z r_x := fun h ↦ by have := hz_inj 2 r_x (by omega) (by omega) hrx_spec.1 hrx_spec.2.1 h; omega
        have h3r : z 3 ≠ z r_x := fun h ↦ by have := hz_inj 3 r_x (by omega) (by omega) hrx_spec.1 hrx_spec.2.1 h; omega
        have h2z2 := (hz_adj 2 (by omega) (by omega)).resolve_left (hno_cross_x r_x 2 hrx_spec.1 (by omega) (by omega) hrx_spec.2.2)
        have h2z3 := (hz_adj 3 (by omega) (by omega)).resolve_left (hno_cross_x r_x 3 hrx_spec.1 (by omega) (by omega) hrx_spec.2.2)
        let isoU := bicBoth_swapU_iso (hu₀ := hu₀) (w₁ := w₁) (w₂ := w₂) hdegW
        have hu₀' : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
        have hdegW' : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₂ u₁ :=
          ⟨hdegW.1.symm, fun u ↦ by rw [hdegW.2 u]; exact or_comm⟩
        have hdegU' : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₂ u₁) ⟨u₀, hu₀'⟩ w₁ w₂ := by
          refine ⟨hdegU.1, fun ww ↦ ?_⟩
          simpa [bicontractW, deleteEdge, hu₀, hu₀', u0_ne_u1_of_degW hdegW] using hdegU.2 ww
        have hHbr' := isBrace_of_iso isoU hHbr
        have hbr' := isBrace_deleteEdge_sharedU_bicBoth hGbr hadj hdegW' hdegU' hHbr'
          (z r_x) (z 2) (z 3) hrx_ne hz2_ne hz3_ne h23 h2r h3r hrx_spec.2.2 hrx_sh h2z2 h2z3
        have hpf' := hasBipartitePfaffianSigning_of_matchingMinor (hasMatchingMinor_of_deleteEdge G u₂ (z r_x)) hpf
        have ⟨hadj1, hdegW1, hdegU1, hH1⟩ := case7_deleteEdge_bicBoth_eq hadj hdegW hdegU
          (Or.inl ⟨Or.inr rfl, hrx_ne.1, hrx_ne.2.1, hrx_ne.2.2, hrx_sh, hrx_spec.2.2⟩)
        have ⟨M_del⟩ := hpeel_y (deleteEdge G u₂ (z r_x)) hbr' hpf' hadj1 hdegW1 hdegU1 hH1
          ⟨hu1w1, fun ⟨hu, _⟩ ↦ hdegW.1 hu⟩ (fun h ↦ hnot12 h.1) (fun h ↦ hnot21 h.1)
          (fun u ww _ _ hu2 _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun ⟨hu, _⟩ ↦ hu2 hu⟩⟩)
          (Or.inl ⟨2, by omega, by omega, fun r hr1 hr2 ↦ by
            have hr1' : r = r_x := by omega
            subst hr1'; exact ⟨⟨hrx_sh, fun ⟨hu, _⟩ ↦ hdegW.1 hu⟩, fun h ↦ h.2 ⟨rfl, rfl⟩⟩,
            fun r hr1 hr2 ↦ by
              have hnot1 := hno_cross_x r_x r hrx_spec.1 (by omega) hr2 hrx_spec.2.2
              have h2 := (hz_adj r (by omega) hr2).resolve_left hnot1
              have hne : z r ≠ z r_x := fun h ↦ by have := hz_inj r r_x (by omega) hr2 hrx_spec.1 hrx_spec.2.1 h; omega
              exact ⟨⟨h2, fun ⟨_, hw⟩ ↦ hne hw⟩, fun h ↦ hnot1 h.1⟩⟩)
        exact sphereBipMap_of_deleteEdge_sphereBipMap (by omega) hpf hrx_spec.2.2 hGbr M_del
      · have hmx3 : m_x = 3 := by omega
        by_cases hu2w2 : G.adj u₂ w₂.1
        · have hz2_ne := hz_ne 2 (by omega) (by omega)
          have h2r : z 2 ≠ z r_x := fun h ↦ by have := hz_inj 2 r_x (by omega) (by omega) hrx_spec.1 hrx_spec.2.1 h; omega
          have h2z2 : G.adj u₂ (z 2) := by rw [show (2 : ℕ) = m_x - 1 by omega]; exact hzm_x2
          let isoU := bicBoth_swapU_iso (hu₀ := hu₀) (w₁ := w₁) (w₂ := w₂) hdegW
          have hu₀' : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
          have hdegW' : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₂ u₁ :=
            ⟨hdegW.1.symm, fun u ↦ by rw [hdegW.2 u]; exact or_comm⟩
          have hdegU_U : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₂ u₁) ⟨u₀, hu₀'⟩ w₁ w₂ := by
            refine ⟨hdegU.1, fun ww ↦ ?_⟩
            simpa [bicontractW, deleteEdge, hu₀, hu₀', u0_ne_u1_of_degW hdegW] using hdegU.2 ww
          have hdegU_UW : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₂ u₁) ⟨u₀, hu₀'⟩ w₂ w₁ :=
            ⟨hdegU_U.1.symm, fun ww ↦ by rw [hdegU_U.2 ww]; exact or_comm⟩
          have hHbr_UW := isBrace_of_iso (bicBoth_swapW_iso hdegW' hdegU_U) (isBrace_of_iso isoU hHbr)
          have hbr' := isBrace_deleteEdge_sharedU_case7 h5 hGbr hadj hdegW' hdegU_UW hHbr_UW hu2w2
            (z r_x) (z 2) ⟨hrx_ne.1, hrx_ne.2.2, hrx_ne.2.1⟩ ⟨hz2_ne.1, hz2_ne.2.2, hz2_ne.2.1⟩ h2r hrx_spec.2.2 hrx_sh h2z2
          have hpf' := hasBipartitePfaffianSigning_of_matchingMinor (hasMatchingMinor_of_deleteEdge G u₂ (z r_x)) hpf
          have ⟨hadj1, hdegW1, hdegU1, hH1⟩ := case7_deleteEdge_bicBoth_eq hadj hdegW hdegU
            (Or.inl ⟨Or.inr rfl, hrx_ne.1, hrx_ne.2.1, hrx_ne.2.2, hrx_sh, hrx_spec.2.2⟩)
          have ⟨M_del⟩ := hpeel_y (deleteEdge G u₂ (z r_x)) hbr' hpf' hadj1 hdegW1 hdegU1 hH1
            ⟨hu1w1, fun ⟨hu, _⟩ ↦ hdegW.1 hu⟩ (fun h ↦ hnot12 h.1) (fun h ↦ hnot21 h.1)
            (fun u ww _ _ hu2 _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun ⟨hu, _⟩ ↦ hu2 hu⟩⟩)
            (Or.inl ⟨2, by omega, by omega, fun r hr1 hr2 ↦ by
              have hr1' : r = r_x := by omega
              subst hr1'; exact ⟨⟨hrx_sh, fun ⟨hu, _⟩ ↦ hdegW.1 hu⟩, fun h ↦ h.2 ⟨rfl, rfl⟩⟩,
              fun r hr1 hr2 ↦ by
                have hr2' : r = 2 := by omega
                subst hr2'
                have hnot1 := hno_cross_x r_x 2 hrx_spec.1 (by omega) (by omega) hrx_spec.2.2
                exact ⟨⟨h2z2, fun ⟨_, hw⟩ ↦ h2r hw⟩, fun h ↦ hnot1 h.1⟩⟩)
          exact sphereBipMap_of_deleteEdge_sphereBipMap (by omega) hpf hrx_spec.2.2 hGbr M_del
        · exact hpeel_y G hGbr hpf hadj hdegW hdegU rfl hu1w1 hnot12 hnot21 (fun _ _ _ _ _ _ ↦ Iff.rfl)
            (Or.inr ⟨hmx3, hu2w2, hz1_x1, hrx1 ▸ hrx_spec.2.2,
              by rw [show (2 : ℕ) = m_x - 1 by omega]; exact hzm_x2,
              hno_cross_x r_x 2 hrx_spec.1 (by omega) (by omega) hrx_spec.2.2⟩)
  · have hrx_ge2 : 2 ≤ r_x := by
      by_contra hlt; have h1 : r_x = 1 := by omega
      exact hrx_sh (h1 ▸ hz1_x1)
    exact hpeel_y G hGbr hpf hadj hdegW hdegU rfl hu1w1 hnot12 hnot21 (fun _ _ _ _ _ _ ↦ Iff.rfl)
      (Or.inl ⟨r_x, hrx_ge2, hrx_spec.2.1, fun r hr1 hr2 ↦ by
        have hnot2 := hrx_min r hr1 hr2
        exact ⟨(hz_adj r hr1 (by omega)).resolve_right hnot2, hnot2⟩,
        fun r hr1 hr2 ↦ by
          have hnot1 : ¬ G.adj u₁ (z r) := by
            by_cases hrr : r = r_x
            · exact hrr ▸ hrx_sh
            · exact hno_cross_x r_x r hrx_spec.1 (by omega) hr2 hrx_spec.2.2
          exact ⟨(hz_adj r (by omega) hr2).resolve_left hnot1, hnot1⟩⟩)

/-! ### Part 4: Full Unconditional `hbicBoth_case7` -/

private lemma case7_orbit_surj {H : BipGraph U W} (M : SphereBipMap H)
    (d₀ : Dart H) (m : ℕ) (hm : 0 < m) (hper : (M.σ^[m]) d₀ = d₀) :
    ∀ d : Dart H, d.tail = d₀.tail → ∃ r < m, (M.σ^[r]) d₀ = d := by
  intro d hd
  rcases M.σ_trans d₀ d hd.symm with ⟨k, hk⟩
  refine ⟨k % m, Nat.mod_lt k hm, ?_⟩
  have hmod : ∀ n, (M.σ^[n]) d₀ = (M.σ^[n % m]) d₀ := by
    intro n
    have hdiv : n = n % m + m * (n / m) := (Nat.mod_add_div n m).symm
    conv_lhs => rw [hdiv]
    rw [Function.iterate_add_apply]
    have hmul : ∀ q, (M.σ^[m * q]) d₀ = d₀ := fun q ↦ by
      induction q with
      | zero => rfl
      | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hper, ih]
    rw [hmul]
  rw [← hmod k, hk]

private lemma case7_orbit_ge_three_U {H : BipGraph U W} (hHbr : H.IsBrace)
    (h4 : 4 ≤ Fintype.card U) (M : SphereBipMap H)
    (u : U) (d₀ : Dart H) (hd₀ : d₀.tail = Sum.inl u)
    (m : ℕ) (hm : 0 < m) (hper : (M.σ^[m]) d₀ = d₀) : 3 ≤ m := by
  have hsurj := case7_orbit_surj M d₀ m hm hper
  have hbr := hHbr.2 {u} (Finset.singleton_nonempty u) (by simp; omega)
  simp only [Finset.card_singleton] at hbr
  have hsub : (Finset.univ.filter fun w ↦ ∃ v ∈ ({u} : Finset U), H.adj v w) ⊆
      (Finset.range m).image (fun r ↦ ((M.σ^[r]) d₀).1.1.2) := by
    intro w hw
    rw [Finset.mem_filter] at hw
    rcases hw.2 with ⟨v, hv, hvw⟩
    rw [Finset.mem_singleton] at hv; rw [hv] at hvw
    rcases hsurj ⟨((u, w), false), hvw⟩ hd₀.symm with ⟨r, hr, hreq⟩
    exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, by rw [hreq]⟩
  have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_range] at hle
  omega

private lemma case7_orbit_ge_three_W {H : BipGraph U W} (hHbr : H.IsBrace)
    (h4 : 4 ≤ Fintype.card U) (M : SphereBipMap H)
    (w : W) (d₀ : Dart H) (hd₀ : d₀.tail = Sum.inr w)
    (m : ℕ) (hm : 0 < m) (hper : (M.σ^[m]) d₀ = d₀) : 3 ≤ m := by
  have hsurj := case7_orbit_surj M d₀ m hm hper
  have hHbr_d := isBrace_dual hHbr
  have h4W : 4 ≤ Fintype.card W := by rw [← hHbr.1]; exact h4
  have hbr := hHbr_d.2 {w} (Finset.singleton_nonempty w) (by simp; omega)
  simp only [Finset.card_singleton] at hbr
  have hsub : (Finset.univ.filter fun u ↦ ∃ v ∈ ({w} : Finset W), H.dual.adj v u) ⊆
      (Finset.range m).image (fun r ↦ ((M.σ^[r]) d₀).1.1.1) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    rcases hu.2 with ⟨v, hv, hvu⟩
    rw [Finset.mem_singleton] at hv; rw [hv] at hvu
    rcases hsurj ⟨((u, w), true), hvu⟩ hd₀.symm with ⟨r, hr, hreq⟩
    exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, by rw [hreq]⟩
  have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_range] at hle
  omega

private lemma case7_unique_side_finish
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
    (hσx_surj : ∀ d : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂),
      d.tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ →
      ∃ r < m_x, (M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩ = d)
    (hσy_per : (M.σ^[m_y]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩ =
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩)
    (hσy_min : ∀ r, 0 < r → r < m_y → (M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩ ≠
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩)
    (hσy_surj : ∀ d : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂), d.tail = Sum.inr ⟨w₁, hdegU.1⟩ →
      ∃ r < m_y, (M.σ^[r]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩ = d)
    (i k : ℕ) (hi1 : 2 ≤ i) (hi2 : i < m_x) (hk1 : 2 ≤ k) (hk2 : k < m_y)
    (hz1_x2 : G.adj u₂ ((M.σ^[1]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2.1.1)
    (hw1_y2 : G.adj ((M.σ^[1]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1.1.1 w₂.1)
    (hzi_x1 : G.adj u₁ ((M.σ^[i]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2.1.1)
    (hwk_y1 : G.adj ((M.σ^[k]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1.1.1 w₁.1)
    (hzi_uniq : ∀ w : {w : {w : W // w ≠ w₀} // w ≠ w₂}, w ≠ ⟨w₁, hdegU.1⟩ →
      w ≠ ((M.σ^[i]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), false), hxy⟩).1.1.2 →
      ¬ G.adj u₁ w.1.1)
    (hwk_uniq : ∀ u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩},
      u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ →
      u ≠ ((M.σ^[k]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨w₁, hdegU.1⟩), true), hxy⟩).1.1.1 →
      ¬ G.adj u.1.1 w₁.1) :
    Nonempty (SphereBipMap G) ∨
    ∃ T : Trisector G, HasMatchingMinor T.piece1 G ∧ HasMatchingMinor T.piece2 G ∧ HasMatchingMinor T.piece3 G := by
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let xV : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let yV : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  let d_xy : Dart H := ⟨((xV, yV), false), hxy⟩
  let d_yx : Dart H := ⟨((xV, yV), true), hxy⟩
  let z_i := ((M.σ^[i]) d_xy).1.1.2
  let w_k := ((M.σ^[k]) d_yx).1.1.1
  by_cases hconn : IsBipConnected (case7SubgraphK hdegW hdegU z_i w_k)
  · exact False.elim (hbicBoth_case7_unique_connected h5 hGbr hpf hadj hdegW hdegU hHbr M hu1w1 hxy
      m_x m_y hm_x hm_y hσx_per hσx_min hσy_per hσy_min
      i k hi1 hi2 hk1 hk2 hz1_x2 hw1_y2 hzi_x1 hwk_y1 hzi_uniq hwk_uniq hconn)
  · right
    have hzi_ne : z_i ≠ yV := by
      intro heq
      have ht : ((M.σ^[i]) d_xy).tail = Sum.inl xV := by
        generalize hi_eq : i = n; clear hi_eq hi1 hi2 hzi_x1 hzi_uniq hconn z_i heq
        induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
      rcases h1 : (M.σ^[i]) d_xy with ⟨⟨⟨u, ww⟩, b⟩, ha⟩
      rw [h1] at ht; simp only [z_i, h1] at heq
      cases b
      · simp only [Dart.tail] at ht
        exact hσx_min i (by omega) hi2 (by rw [h1]; exact Subtype.ext (Prod.ext (Prod.ext (Sum.inl.inj ht) heq) rfl))
      · simp [Dart.tail] at ht
    have hwk_ne : w_k ≠ xV := by
      intro heq
      have ht : ((M.σ^[k]) d_yx).tail = Sum.inr yV := by
        generalize hk_eq : k = n; clear hk_eq hk1 hk2 hwk_y1 hwk_uniq hconn w_k heq
        induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
      rcases h1 : (M.σ^[k]) d_yx with ⟨⟨⟨u, ww⟩, b⟩, ha⟩
      rw [h1] at ht; simp only [w_k, h1] at heq
      cases b
      · simp [Dart.tail] at ht
      · simp only [Dart.tail] at ht
        exact hσy_min k (by omega) hk2 (by rw [h1]; exact Subtype.ext (Prod.ext (Prod.ext heq (Sum.inr.inj ht)) rfl))
    exact hbicBoth_case7_unique_disconnected h5 hGbr hpf hadj hdegW hdegU hHbr hu1w1 z_i w_k hzi_ne hwk_ne
      hzi_x1 hwk_y1 hzi_uniq hwk_uniq hconn

theorem hbicBoth_case7_of_u1w1
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (M : SphereBipMap (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hu1w1 : G.adj u₁ w₁.1) :
    Nonempty (SphereBipMap G) ∨
    ∃ T : Trisector G, HasMatchingMinor T.piece1 G ∧ HasMatchingMinor T.piece2 G ∧ HasMatchingMinor T.piece3 G := by
  classical
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let xV : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let yV : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  have hxy : H.adj xV yV := by rw [bicBoth_adj_iff hdegW]; simp [xV, yV, hu1w1]
  let d_xy : Dart H := ⟨((xV, yV), false), hxy⟩
  let d_yx : Dart H := ⟨((xV, yV), true), hxy⟩
  obtain ⟨m_x, hmx_pos, hσx_per, hσx_min⟩ := exists_min_period_perm M.σ d_xy
  obtain ⟨m_y, hmy_pos, hσy_per, hσy_min⟩ := exists_min_period_perm M.σ d_yx
  have h4H : 4 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    bicBoth_card_U_ge_four h5 hGbr hpf hadj hdegW hdegU hHbr
  have hm_x : 3 ≤ m_x := case7_orbit_ge_three_U hHbr h4H M xV d_xy rfl m_x hmx_pos hσx_per
  have hm_y : 3 ≤ m_y := case7_orbit_ge_three_W hHbr h4H M yV d_yx rfl m_y hmy_pos hσy_per
  have hσx_surj := case7_orbit_surj M d_xy m_x hmx_pos hσx_per
  have hσy_surj := case7_orbit_surj M d_yx m_y hmy_pos hσy_per
  let z : ℕ → W := fun r ↦ ((M.σ^[r]) d_xy).1.1.2.1.1
  let w : ℕ → U := fun r ↦ ((M.σ^[r]) d_yx).1.1.1.1.1
  have htail_x : ∀ r, ((M.σ^[r]) d_xy).tail = Sum.inl xV := fun r ↦ by
    induction r with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
  have htail_y : ∀ r, ((M.σ^[r]) d_yx).tail = Sum.inr yV := fun r ↦ by
    induction r with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
  have hz_adj : ∀ r, 1 ≤ r → r < m_x → G.adj u₁ (z r) ∨ G.adj u₂ (z r) := fun r hr1 hr2 ↦ by
    have ht := htail_x r
    rcases h1 : (M.σ^[r]) d_xy with ⟨⟨⟨u, ww⟩, b⟩, ha⟩
    rw [h1] at ht; cases b
    · simp only [Dart.tail] at ht
      have hu : u = xV := Sum.inl.inj ht
      have hne1 : ww.1 ≠ w₁ := fun h ↦ hσx_min r (by omega) hr2
        (by rw [h1]; exact Subtype.ext (Prod.ext (Prod.ext hu (Subtype.ext h)) rfl))
      rw [hu, bicBoth_adj_iff hdegW] at ha
      simpa [z, h1, xV, hne1] using ha
    · simp [Dart.tail] at ht
  have hw_adj : ∀ r, 1 ≤ r → r < m_y → G.adj (w r) w₁.1 ∨ G.adj (w r) w₂.1 := fun r hr1 hr2 ↦ by
    have ht := htail_y r
    rcases h1 : (M.σ^[r]) d_yx with ⟨⟨⟨u, ww⟩, b⟩, ha⟩
    rw [h1] at ht; cases b
    · simp [Dart.tail] at ht
    · simp only [Dart.tail] at ht
      have hww : ww = yV := Sum.inr.inj ht
      have hne1 : u.1.1 ≠ u₁ := fun h ↦ hσy_min r (by omega) hr2
        (by rw [h1]; exact Subtype.ext (Prod.ext (Prod.ext (Subtype.ext (Subtype.ext h)) hww) rfl))
      rw [hww, bicBoth_adj_iff hdegW] at ha
      simpa [w, h1, yV, hne1] using ha
  have hex_x : ∀ u, (u = u₁ ∨ u = u₂) → ∃ r, 1 ≤ r ∧ r < m_x ∧ G.adj u (z r) := fun u hu ↦ by
    obtain ⟨ww, hw0, hw1, hw2, huw⟩ := case7_exists_x_nbr h5 hGbr hadj hdegW hdegU u hu
    let wV : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨⟨ww, hw0⟩, fun h ↦ hw2 (congrArg Subtype.val h)⟩
    have ha : H.adj xV wV := by
      rw [bicBoth_adj_iff hdegW]
      have hne : wV.1 ≠ w₁ := fun h ↦ hw1 (congrArg Subtype.val h)
      rcases hu with rfl | rfl <;> simp [xV, wV, hne, huw]
    rcases hσx_surj ⟨((xV, wV), false), ha⟩ rfl with ⟨r, hr, hreq⟩
    have hr0 : r ≠ 0 := fun h0 ↦ hw1 (congrArg (fun d : Dart H ↦ d.1.1.2.1.1) (h0 ▸ hreq.symm))
    exact ⟨r, by omega, hr, by simpa [z, hreq] using huw⟩
  have hex_y : ∀ ww, (ww = w₁.1 ∨ ww = w₂.1) → ∃ r, 1 ≤ r ∧ r < m_y ∧ G.adj (w r) ww := fun ww hww ↦ by
    obtain ⟨u, hu0, hu1, hu2, huw⟩ := case7_exists_y_nbr h5 hGbr hadj hdegW hdegU ww hww
    let uV : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u, hu2⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩
    have ha : H.adj uV yV := by
      rw [bicBoth_adj_iff hdegW]
      rcases hww with rfl | rfl <;> simp [uV, yV, hu1, huw]
    rcases hσy_surj ⟨((uV, yV), true), ha⟩ rfl with ⟨r, hr, hreq⟩
    have hr0 : r ≠ 0 := fun h0 ↦ hu1 (congrArg (fun d : Dart H ↦ d.1.1.1.1.1) (h0 ▸ hreq.symm))
    exact ⟨r, by omega, hr, by simpa [w, hreq] using huw⟩
  have hX_class :
      (G.adj u₁ (z 1) ∧ G.adj u₂ (z (m_x - 1))) ∨
      (G.adj u₂ (z 1) ∧ G.adj u₁ (z (m_x - 1))) ∨
      (G.adj u₁ (z 1) ∧ G.adj u₁ (z (m_x - 1)) ∧ ∃ i, 2 ≤ i ∧ i < m_x - 1 ∧ G.adj u₂ (z i) ∧
        ∀ w' : {w : {w : W // w ≠ w₀} // w ≠ w₂}, w' ≠ yV → w' ≠ ((M.σ^[i]) d_xy).1.1.2 → ¬ G.adj u₂ w'.1.1) ∨
      (G.adj u₂ (z 1) ∧ G.adj u₂ (z (m_x - 1)) ∧ ∃ i, 2 ≤ i ∧ i < m_x - 1 ∧ G.adj u₁ (z i) ∧
        ∀ w' : {w : {w : W // w ≠ w₀} // w ≠ w₂}, w' ≠ yV → w' ≠ ((M.σ^[i]) d_xy).1.1.2 → ¬ G.adj u₁ w'.1.1) := by
    by_cases h12 : G.adj u₁ (z 1) ∧ G.adj u₂ (z (m_x - 1))
    · exact Or.inl h12
    by_cases h21 : G.adj u₂ (z 1) ∧ G.adj u₁ (z (m_x - 1))
    · exact Or.inr (Or.inl h21)
    rcases hz_adj 1 (by omega) (by omega) with h1_1 | h1_2
    · have hm_1 : G.adj u₁ (z (m_x - 1)) := (hz_adj (m_x - 1) (by omega) (by omega)).resolve_right (fun h ↦ h12 ⟨h1_1, h⟩)
      have hnot_m2 : ¬ G.adj u₂ (z (m_x - 1)) := fun h ↦ h12 ⟨h1_1, h⟩
      have hnot_12 : ¬ G.adj u₂ (z 1) := fun h ↦ h21 ⟨h, hm_1⟩
      obtain ⟨i, hi1, hi2, h2i⟩ := hex_x u₂ (Or.inr rfl)
      have hi_ge2 : 2 ≤ i := by by_contra hlt; have heq : i = 1 := (by omega); exact hnot_12 (heq ▸ h2i)
      have hi_lt : i < m_x - 1 := by by_contra hge; have heq : i = m_x - 1 := (by omega); exact hnot_m2 (heq ▸ h2i)
      right; right; left
      refine ⟨h1_1, hm_1, i, hi_ge2, hi_lt, h2i, fun w' hw'y hw'i h2w' ↦ ?_⟩
      have ha : H.adj xV w' := by
        rw [bicBoth_adj_iff hdegW]
        have hne : w'.1 ≠ w₁ := fun h ↦ hw'y (Subtype.ext h)
        simp [xV, hne, h2w']
      rcases hσx_surj ⟨((xV, w'), false), ha⟩ rfl with ⟨j, hj, hjeq⟩
      have hj0 : j ≠ 0 := fun h0 ↦ hw'y (congrArg (fun d : Dart H ↦ d.1.1.2) (h0 ▸ hjeq.symm))
      have hji : j ≠ i := fun h ↦ hw'i (by rw [← h]; exact congrArg (fun d : Dart H ↦ d.1.1.2) hjeq.symm)
      have h2j : G.adj u₂ (z j) := by simpa [z, hjeq] using h2w'
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · exact hbicBoth_case7_same_two h5 hGbr hpf hadj hdegW hdegU hHbr M hu1w1 hxy
          m_x m_y hm_x hm_y hσx_per hσx_min hσy_per hσy_min hσy_surj j i (by omega) hlt (by omega)
          (Or.inl ⟨h1_1, hm_1, h2j, h2i⟩)
      · exact hbicBoth_case7_same_two h5 hGbr hpf hadj hdegW hdegU hHbr M hu1w1 hxy
          m_x m_y hm_x hm_y hσx_per hσx_min hσy_per hσy_min hσy_surj i j (by omega) hgt hj
          (Or.inl ⟨h1_1, hm_1, h2i, h2j⟩)
    · have hm_2 : G.adj u₂ (z (m_x - 1)) := (hz_adj (m_x - 1) (by omega) (by omega)).resolve_left (fun h ↦ h21 ⟨h1_2, h⟩)
      have hnot_m1 : ¬ G.adj u₁ (z (m_x - 1)) := fun h ↦ h21 ⟨h1_2, h⟩
      have hnot_11 : ¬ G.adj u₁ (z 1) := fun h ↦ h12 ⟨h, hm_2⟩
      obtain ⟨i, hi1, hi2, h1i⟩ := hex_x u₁ (Or.inl rfl)
      have hi_ge2 : 2 ≤ i := by by_contra hlt; have heq : i = 1 := (by omega); exact hnot_11 (heq ▸ h1i)
      have hi_lt : i < m_x - 1 := by by_contra hge; have heq : i = m_x - 1 := (by omega); exact hnot_m1 (heq ▸ h1i)
      right; right; right
      refine ⟨h1_2, hm_2, i, hi_ge2, hi_lt, h1i, fun w' hw'y hw'i h1w' ↦ ?_⟩
      have ha : H.adj xV w' := by
        rw [bicBoth_adj_iff hdegW]
        have hne : w'.1 ≠ w₁ := fun h ↦ hw'y (Subtype.ext h)
        simp [xV, hne, h1w']
      rcases hσx_surj ⟨((xV, w'), false), ha⟩ rfl with ⟨j, hj, hjeq⟩
      have hj0 : j ≠ 0 := fun h0 ↦ hw'y (congrArg (fun d : Dart H ↦ d.1.1.2) (h0 ▸ hjeq.symm))
      have hji : j ≠ i := fun h ↦ hw'i (by rw [← h]; exact congrArg (fun d : Dart H ↦ d.1.1.2) hjeq.symm)
      have h1j : G.adj u₁ (z j) := by simpa [z, hjeq] using h1w'
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · exact hbicBoth_case7_same_two h5 hGbr hpf hadj hdegW hdegU hHbr M hu1w1 hxy
          m_x m_y hm_x hm_y hσx_per hσx_min hσy_per hσy_min hσy_surj j i (by omega) hlt (by omega)
          (Or.inr ⟨h1_2, hm_2, h1j, h1i⟩)
      · exact hbicBoth_case7_same_two h5 hGbr hpf hadj hdegW hdegU hHbr M hu1w1 hxy
          m_x m_y hm_x hm_y hσx_per hσx_min hσy_per hσy_min hσy_surj i j (by omega) hgt hj
          (Or.inr ⟨h1_2, hm_2, h1i, h1j⟩)
  have hY_class :
      (G.adj (w 1) w₂.1 ∧ G.adj (w (m_y - 1)) w₁.1) ∨
      (G.adj (w 1) w₁.1 ∧ G.adj (w (m_y - 1)) w₂.1) ∨
      (G.adj (w 1) w₁.1 ∧ G.adj (w (m_y - 1)) w₁.1 ∧ ∃ k, 2 ≤ k ∧ k < m_y - 1 ∧ G.adj (w k) w₂.1 ∧
        ∀ u' : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}, u' ≠ xV → u' ≠ ((M.σ^[k]) d_yx).1.1.1 → ¬ G.adj u'.1.1 w₂.1) ∨
      (G.adj (w 1) w₂.1 ∧ G.adj (w (m_y - 1)) w₂.1 ∧ ∃ k, 2 ≤ k ∧ k < m_y - 1 ∧ G.adj (w k) w₁.1 ∧
        ∀ u' : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}, u' ≠ xV → u' ≠ ((M.σ^[k]) d_yx).1.1.1 → ¬ G.adj u'.1.1 w₁.1) := by
    by_cases h21 : G.adj (w 1) w₂.1 ∧ G.adj (w (m_y - 1)) w₁.1
    · exact Or.inl h21
    by_cases h12 : G.adj (w 1) w₁.1 ∧ G.adj (w (m_y - 1)) w₂.1
    · exact Or.inr (Or.inl h12)
    rcases hw_adj 1 (by omega) (by omega) with h1_1 | h1_2
    · have hm_1 : G.adj (w (m_y - 1)) w₁.1 := (hw_adj (m_y - 1) (by omega) (by omega)).resolve_right (fun h ↦ h12 ⟨h1_1, h⟩)
      have hnot_m2 : ¬ G.adj (w (m_y - 1)) w₂.1 := fun h ↦ h12 ⟨h1_1, h⟩
      have hnot_12 : ¬ G.adj (w 1) w₂.1 := fun h ↦ h21 ⟨h, hm_1⟩
      obtain ⟨k, hk1, hk2, h2k⟩ := hex_y w₂.1 (Or.inr rfl)
      have hk_ge2 : 2 ≤ k := by by_contra hlt; have heq : k = 1 := (by omega); exact hnot_12 (heq ▸ h2k)
      have hk_lt : k < m_y - 1 := by by_contra hge; have heq : k = m_y - 1 := (by omega); exact hnot_m2 (heq ▸ h2k)
      right; right; left
      refine ⟨h1_1, hm_1, k, hk_ge2, hk_lt, h2k, fun u' hu'x hu'k h2u' ↦ ?_⟩
      have ha : H.adj u' yV := by
        rw [bicBoth_adj_iff hdegW]
        have hne : u'.1.1 ≠ u₁ := fun h ↦ hu'x (Subtype.ext (Subtype.ext h))
        simp [yV, hne, h2u']
      rcases hσy_surj ⟨((u', yV), true), ha⟩ rfl with ⟨l, hl, hleq⟩
      have hl0 : l ≠ 0 := fun h0 ↦ hu'x (congrArg (fun d : Dart H ↦ d.1.1.1) (h0 ▸ hleq.symm))
      have hlk : l ≠ k := fun h ↦ hu'k (by rw [← h]; exact congrArg (fun d : Dart H ↦ d.1.1.1) hleq.symm)
      have h2l : G.adj (w l) w₂.1 := by simpa [w, hleq] using h2u'
      rcases lt_or_gt_of_ne hlk with hlt | hgt
      · exact case7_dual_same_two h5 hGbr hpf hadj hdegW hdegU hHbr M hu1w1 hxy
          m_x m_y hm_x hm_y hσx_per hσx_min hσx_surj hσy_per hσy_min hσy_surj l k (by omega) hlt (by omega)
          (Or.inl ⟨h1_1, hm_1, h2l, h2k⟩)
      · exact case7_dual_same_two h5 hGbr hpf hadj hdegW hdegU hHbr M hu1w1 hxy
          m_x m_y hm_x hm_y hσx_per hσx_min hσx_surj hσy_per hσy_min hσy_surj k l (by omega) hgt hl
          (Or.inl ⟨h1_1, hm_1, h2k, h2l⟩)
    · have hm_2 : G.adj (w (m_y - 1)) w₂.1 := (hw_adj (m_y - 1) (by omega) (by omega)).resolve_left (fun h ↦ h21 ⟨h1_2, h⟩)
      have hnot_m1 : ¬ G.adj (w (m_y - 1)) w₁.1 := fun h ↦ h21 ⟨h1_2, h⟩
      have hnot_11 : ¬ G.adj (w 1) w₁.1 := fun h ↦ h12 ⟨h, hm_2⟩
      obtain ⟨k, hk1, hk2, h1k⟩ := hex_y w₁.1 (Or.inl rfl)
      have hk_ge2 : 2 ≤ k := by by_contra hlt; have heq : k = 1 := (by omega); exact hnot_11 (heq ▸ h1k)
      have hk_lt : k < m_y - 1 := by by_contra hge; have heq : k = m_y - 1 := (by omega); exact hnot_m1 (heq ▸ h1k)
      right; right; right
      refine ⟨h1_2, hm_2, k, hk_ge2, hk_lt, h1k, fun u' hu'x hu'k h1u' ↦ ?_⟩
      have ha : H.adj u' yV := by
        rw [bicBoth_adj_iff hdegW]
        have hne : u'.1.1 ≠ u₁ := fun h ↦ hu'x (Subtype.ext (Subtype.ext h))
        simp [yV, hne, h1u']
      rcases hσy_surj ⟨((u', yV), true), ha⟩ rfl with ⟨l, hl, hleq⟩
      have hl0 : l ≠ 0 := fun h0 ↦ hu'x (congrArg (fun d : Dart H ↦ d.1.1.1) (h0 ▸ hleq.symm))
      have hlk : l ≠ k := fun h ↦ hu'k (by rw [← h]; exact congrArg (fun d : Dart H ↦ d.1.1.1) hleq.symm)
      have h1l : G.adj (w l) w₁.1 := by simpa [w, hleq] using h1u'
      rcases lt_or_gt_of_ne hlk with hlt | hgt
      · exact case7_dual_same_two h5 hGbr hpf hadj hdegW hdegU hHbr M hu1w1 hxy
          m_x m_y hm_x hm_y hσx_per hσx_min hσx_surj hσy_per hσy_min hσy_surj l k (by omega) hlt (by omega)
          (Or.inr ⟨h1_2, hm_2, h1l, h1k⟩)
      · exact case7_dual_same_two h5 hGbr hpf hadj hdegW hdegU hHbr M hu1w1 hxy
          m_x m_y hm_x hm_y hσx_per hσx_min hσx_surj hσy_per hσy_min hσy_surj k l (by omega) hgt hl
          (Or.inr ⟨h1_2, hm_2, h1k, h1l⟩)
  rcases hX_class with ⟨hx1_1, hxm_2⟩ | ⟨hx1_2, hxm_1⟩ | ⟨hx1_1, hxm_1, i, hi1, hi2, hxi_2, hxi_uniq⟩ | ⟨hx1_2, hxm_2, i, hi1, hi2, hxi_1, hxi_uniq⟩
  · rcases hY_class with ⟨hy1_2, hym_1⟩ | ⟨hy1_1, hym_2⟩ | ⟨hy1_1, hym_1, k, hk1, hk2, hyk_2, _⟩ | ⟨hy1_2, hym_2, k, hk1, hk2, hyk_1, _⟩
    · exact Or.inl (hbicBoth_case7_subcase72a h5 hGbr hpf hadj hdegW hdegU hHbr M hu1w1 hxy
        m_x m_y hm_x hm_y hσx_per hσx_min hσx_surj hσy_per hσy_min hσy_surj hx1_1 hxm_2 hy1_2 hym_1)
    · exact False.elim (hbicBoth_case7_opp_face h5 hGbr hpf hadj hdegW hdegU hHbr M hu1w1 hxy
        m_x m_y hm_x hm_y hσx_per hσx_min hσy_per hσy_min (m_x - 1) 1 (by omega) (by omega) (by omega) (by omega)
        (Or.inl ⟨hx1_1, hym_2, hxm_2, hy1_1⟩))
    · exact False.elim (hbicBoth_case7_opp_face_mirror h5 hGbr hpf hadj hdegW hdegU hHbr M hu1w1 hxy
        m_x m_y hm_x hm_y hσx_per hσx_min hσy_per hσy_min 1 k (by omega) (by omega) hk1 (by omega)
        (Or.inr ⟨hxm_2, hy1_1, hx1_1, hyk_2⟩))
    · exact False.elim (hbicBoth_case7_opp_face h5 hGbr hpf hadj hdegW hdegU hHbr M hu1w1 hxy
        m_x m_y hm_x hm_y hσx_per hσx_min hσy_per hσy_min (m_x - 1) k (by omega) (by omega) (by omega) hk2
        (Or.inl ⟨hx1_1, hym_2, hxm_2, hyk_1⟩))
  · rcases hY_class with ⟨hy1_2, hym_1⟩ | ⟨hy1_1, hym_2⟩ | ⟨hy1_1, hym_1, k, hk1, hk2, hyk_2, _⟩ | ⟨hy1_2, hym_2, k, hk1, hk2, hyk_1, _⟩
    · exact False.elim (hbicBoth_case7_opp_face h5 hGbr hpf hadj hdegW hdegU hHbr M hu1w1 hxy
        m_x m_y hm_x hm_y hσx_per hσx_min hσy_per hσy_min (m_x - 1) 1 (by omega) (by omega) (by omega) (by omega)
        (Or.inr ⟨hx1_2, hym_1, hxm_1, hy1_2⟩))
    · left
      let Mm := mirrorSphereBipMap M
      have hmx_per : (Mm.σ^[m_x]) d_xy = d_xy := by
        rw [mirrorSphereBipMap_σ_iter M d_xy m_x hσx_per m_x le_rfl]; simp
      have hmx_min : ∀ r, 0 < r → r < m_x → (Mm.σ^[r]) d_xy ≠ d_xy := fun r hr1 hr2 ↦ by
        rw [mirrorSphereBipMap_σ_iter M d_xy m_x hσx_per r (le_of_lt hr2)]
        exact hσx_min (m_x - r) (by omega) (by omega)
      have hmy_per : (Mm.σ^[m_y]) d_yx = d_yx := by
        rw [mirrorSphereBipMap_σ_iter M d_yx m_y hσy_per m_y le_rfl]; simp
      have hmy_min : ∀ r, 0 < r → r < m_y → (Mm.σ^[r]) d_yx ≠ d_yx := fun r hr1 hr2 ↦ by
        rw [mirrorSphereBipMap_σ_iter M d_yx m_y hσy_per r (le_of_lt hr2)]
        exact hσy_min (m_y - r) (by omega) (by omega)
      refine hbicBoth_case7_subcase72a h5 hGbr hpf hadj hdegW hdegU hHbr Mm hu1w1 hxy
        m_x m_y hm_x hm_y hmx_per hmx_min (case7_orbit_surj Mm d_xy m_x hmx_pos hmx_per)
        hmy_per hmy_min (case7_orbit_surj Mm d_yx m_y hmy_pos hmy_per) ?_ ?_ ?_ ?_
      · rw [mirrorSphereBipMap_σ_iter M d_xy m_x hσx_per 1 (by omega)]; exact hxm_1
      · rw [mirrorSphereBipMap_σ_iter M d_xy m_x hσx_per (m_x - 1) (by omega), show m_x - (m_x - 1) = 1 by omega]; exact hx1_2
      · rw [mirrorSphereBipMap_σ_iter M d_yx m_y hσy_per 1 (by omega)]; exact hym_2
      · rw [mirrorSphereBipMap_σ_iter M d_yx m_y hσy_per (m_y - 1) (by omega), show m_y - (m_y - 1) = 1 by omega]; exact hy1_1
    · exact False.elim (hbicBoth_case7_opp_face h5 hGbr hpf hadj hdegW hdegU hHbr M hu1w1 hxy
        m_x m_y hm_x hm_y hσx_per hσx_min hσy_per hσy_min (m_x - 1) k (by omega) (by omega) (by omega) hk2
        (Or.inr ⟨hx1_2, hym_1, hxm_1, hyk_2⟩))
    · exact False.elim (hbicBoth_case7_opp_face_mirror h5 hGbr hpf hadj hdegW hdegU hHbr M hu1w1 hxy
        m_x m_y hm_x hm_y hσx_per hσx_min hσy_per hσy_min 1 k (by omega) (by omega) hk1 (by omega)
        (Or.inl ⟨hxm_1, hy1_2, hx1_2, hyk_1⟩))
  · rcases hY_class with ⟨hy1_2, hym_1⟩ | ⟨hy1_1, hym_2⟩ | ⟨hy1_1, hym_1, k, hk1, hk2, hyk_2, hyk_uniq⟩ | ⟨hy1_2, hym_2, k, hk1, hk2, hyk_1, _⟩
    · exact False.elim (hbicBoth_case7_opp_face_mirror h5 hGbr hpf hadj hdegW hdegU hHbr M hu1w1 hxy
        m_x m_y hm_x hm_y hσx_per hσx_min hσy_per hσy_min i (m_y - 1) (by omega) hi2 (by omega) (by omega)
        (Or.inl ⟨hxm_1, hy1_2, hxi_2, hym_1⟩))
    · exact False.elim (hbicBoth_case7_opp_face h5 hGbr hpf hadj hdegW hdegU hHbr M hu1w1 hxy
        m_x m_y hm_x hm_y hσx_per hσx_min hσy_per hσy_min i 1 hi1 (by omega) (by omega) (by omega)
        (Or.inl ⟨hx1_1, hym_2, hxi_2, hy1_1⟩))
    · by_cases hu2w2 : G.adj u₂ w₂.1
      · let isoU := bicBoth_swapU_iso (hu₀ := hu₀) (w₁ := w₁) (w₂ := w₂) hdegW
        have hu₀' : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
        have hdegW' : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₂ u₁ :=
          ⟨hdegW.1.symm, fun u ↦ by rw [hdegW.2 u]; exact or_comm⟩
        have hdegU_U : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₂ u₁) ⟨u₀, hu₀'⟩ w₁ w₂ := by
          refine ⟨hdegU.1, fun ww ↦ ?_⟩
          simpa [bicontractW, deleteEdge, hu₀, hu₀', u0_ne_u1_of_degW hdegW] using hdegU.2 ww
        have hdegU_UW : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₂ u₁) ⟨u₀, hu₀'⟩ w₂ w₁ :=
          ⟨hdegU_U.1.symm, fun ww ↦ by rw [hdegU_U.2 ww]; exact or_comm⟩
        let isoW := bicBoth_swapW_iso hdegW' hdegU_U
        let iso : BipGraph.Iso H (bicBothGraph G u₀ u₂ u₁ w₀ hu₀' w₂ w₁) := ⟨isoU.eU.trans isoW.eU, isoU.eW.trans isoW.eW, fun a b ↦ (isoW.map_adj _ _).trans (isoU.map_adj _ _)⟩
        have hHbr' := isBrace_of_iso iso hHbr
        let M' := SphereBipMap.ofIso iso M
        let H' := bicBothGraph G u₀ u₂ u₁ w₀ hu₀' w₂ w₁
        let xV' : {u : {u : U // u ≠ u₁} // u ≠ ⟨u₀, hu₀'⟩} :=
          ⟨⟨u₂, hdegW'.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW' (congrArg Subtype.val h).symm⟩
        let yV' : {w : {w : W // w ≠ w₀} // w ≠ w₁} := ⟨w₂, hdegU_UW.1⟩
        have hxy' : H'.adj xV' yV' := by rw [bicBoth_adj_iff hdegW']; simp [xV', yV', hu2w2]
        let d_xy' : Dart H' := ⟨((xV', yV'), false), hxy'⟩
        let d_yx' : Dart H' := ⟨((xV', yV'), true), hxy'⟩
        have hmap_xy : mapDartOfIso iso d_xy = d_xy' := by
          ext <;> simp [mapDartOfIso, iso, isoU, isoW, bicBoth_swapU_iso, bicBoth_swapW_iso, d_xy, d_xy', xV, yV, xV', yV']
        have hmap_yx : mapDartOfIso iso d_yx = d_yx' := by
          ext <;> simp [mapDartOfIso, iso, isoU, isoW, bicBoth_swapU_iso, bicBoth_swapW_iso, d_yx, d_yx', xV, yV, xV', yV']
        have hiter := mapDartOfIso_σ_iter iso M
        have hmx_per : (M'.σ^[m_x]) d_xy' = d_xy' := by rw [← hmap_xy, hiter, hσx_per]
        have hmx_min : ∀ r, 0 < r → r < m_x → (M'.σ^[r]) d_xy' ≠ d_xy' := fun r hr1 hr2 h ↦ by
          rw [← hmap_xy, hiter] at h; exact hσx_min r hr1 hr2 ((mapDartOfIso iso).injective h)
        have hmy_per : (M'.σ^[m_y]) d_yx' = d_yx' := by rw [← hmap_yx, hiter, hσy_per]
        have hmy_min : ∀ r, 0 < r → r < m_y → (M'.σ^[r]) d_yx' ≠ d_yx' := fun r hr1 hr2 h ↦ by
          rw [← hmap_yx, hiter] at h; exact hσy_min r hr1 hr2 ((mapDartOfIso iso).injective h)
        have hval_z : ∀ r, 1 ≤ r → r < m_x → ((M'.σ^[r]) d_xy').1.1.2.1.1 = z r := fun r hr1 hr2 ↦ by
          rw [← hmap_xy, hiter]
          have hne_y : ((M.σ^[r]) d_xy).1.1.2.1 ≠ w₁ := fun h ↦ by
            have ht := htail_x r
            rcases h1 : (M.σ^[r]) d_xy with ⟨⟨⟨u, ww⟩, b⟩, ha⟩
            rw [h1] at ht h; cases b
            · exact hσx_min r (by omega) hr2 (by rw [h1]; exact Subtype.ext (Prod.ext (Prod.ext (Sum.inl.inj ht) (Subtype.ext h)) rfl))
            · simp [Dart.tail] at ht
          simp [mapDartOfIso, iso, isoU, isoW, bicBoth_swapU_iso, bicBoth_swapW_iso, hne_y, z]
        have hval_w : ∀ r, 1 ≤ r → r < m_y → ((M'.σ^[r]) d_yx').1.1.1.1.1 = w r := fun r hr1 hr2 ↦ by
          rw [← hmap_yx, hiter]
          have hne_x : ((M.σ^[r]) d_yx).1.1.1.1.1 ≠ u₁ := fun h ↦ by
            have ht := htail_y r
            rcases h1 : (M.σ^[r]) d_yx with ⟨⟨⟨u, ww⟩, b⟩, ha⟩
            rw [h1] at ht h; cases b
            · simp [Dart.tail] at ht
            · exact hσy_min r (by omega) hr2 (by rw [h1]; exact Subtype.ext (Prod.ext (Prod.ext (Subtype.ext (Subtype.ext h)) (Sum.inr.inj ht)) rfl))
          simp [mapDartOfIso, iso, isoU, isoW, bicBoth_swapU_iso, bicBoth_swapW_iso, hne_x, w]
        refine case7_unique_side_finish h5 hGbr hpf hadj hdegW' hdegU_UW hHbr' M' hu2w2 hxy'
          m_x m_y hm_x hm_y hmx_per hmx_min (case7_orbit_surj M' d_xy' m_x hmx_pos hmx_per)
          hmy_per hmy_min (case7_orbit_surj M' d_yx' m_y hmy_pos hmy_per)
          i k hi1 (by omega) hk1 (by omega)
          (by rw [show _ = _ from hval_z 1 (by omega) (by omega)]; exact hx1_1)
          (by rw [show _ = _ from hval_w 1 (by omega) (by omega)]; exact hy1_1)
          (by rw [show _ = _ from hval_z i (by omega) (by omega)]; exact hxi_2)
          (by rw [show _ = _ from hval_w k (by omega) (by omega)]; exact hyk_2) ?_ ?_
        · intro w' hw'y hw'i
          have hne2 : w'.1 ≠ w₂ := fun h ↦ hw'y (Subtype.ext h)
          let w0 : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w'.1, hne2⟩
          have hw0y : w0 ≠ yV := fun h ↦ w'.2 (congrArg Subtype.val h)
          have hw0i : w0 ≠ ((M.σ^[i]) d_xy).1.1.2 := fun h ↦ hw'i (by
            apply Subtype.ext; apply Subtype.ext
            rw [show ((M'.σ^[i]) d_xy').1.1.2.1.1 = z i from hval_z i (by omega) (by omega)]
            exact congrArg (fun x : {w : {w : W // w ≠ w₀} // w ≠ w₂} ↦ x.1.1) h)
          exact hxi_uniq w0 hw0y hw0i
        · intro u' hu'x hu'k
          have hne2 : u'.1.1 ≠ u₂ := fun h ↦ hu'x (Subtype.ext (Subtype.ext h))
          let u0 : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u'.1.1, hne2⟩, fun h ↦ u'.2 (Subtype.ext (congrArg (fun x : {u : U // u ≠ u₂} ↦ x.1) h))⟩
          have hu0x : u0 ≠ xV := fun h ↦ u'.1.2 (congrArg (fun x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ x.1.1) h)
          have hu0k : u0 ≠ ((M.σ^[k]) d_yx).1.1.1 := fun h ↦ hu'k (by
            apply Subtype.ext; apply Subtype.ext
            rw [show ((M'.σ^[k]) d_yx').1.1.1.1.1 = w k from hval_w k (by omega) (by omega)]
            exact congrArg (fun x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ x.1.1) h)
          exact hyk_uniq u0 hu0x hu0k
      · have hu2w1 : G.adj u₂ w₁.1 := by
          by_contra hnot
          have hbr := hGbr.2 {u₂} (Finset.singleton_nonempty u₂) (by simp; omega)
          simp only [Finset.card_singleton] at hbr
          have hsub : (Finset.univ.filter fun ww ↦ ∃ u ∈ ({u₂} : Finset U), G.adj u ww) ⊆ {w₀, z i} := by
            intro ww hww; rw [Finset.mem_filter] at hww
            rcases hww.2 with ⟨u, hu, huw⟩; rw [Finset.mem_singleton] at hu; subst hu
            simp only [Finset.mem_insert, Finset.mem_singleton]
            by_cases hw0 : ww = w₀
            · exact Or.inl hw0
            · right
              have hw1 : ww ≠ w₁.1 := fun h ↦ hnot (h ▸ huw)
              have hw2 : (⟨ww, hw0⟩ : {w : W // w ≠ w₀}) ≠ w₂ := fun h ↦ hu2w2 (congrArg Subtype.val h ▸ huw)
              by_contra hne_i
              exact hxi_uniq ⟨⟨ww, hw0⟩, hw2⟩ (fun h ↦ hw1 (congrArg (fun x : {w : {w : W // w ≠ w₀} // w ≠ w₂} ↦ x.1.1) h))
                (fun h ↦ hne_i (congrArg (fun x : {w : {w : W // w ≠ w₀} // w ≠ w₂} ↦ x.1.1) h)) huw
          have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
          omega
        have hu1w2 : G.adj u₁ w₂.1 := by
          by_contra hnot
          have hGd := isBrace_dual hGbr
          have hbr := hGd.2 {w₂.1} (Finset.singleton_nonempty w₂.1) (by simp; rw [← hGbr.1]; omega)
          simp only [Finset.card_singleton] at hbr
          have hsub : (Finset.univ.filter fun u ↦ ∃ ww ∈ ({w₂.1} : Finset W), G.dual.adj ww u) ⊆ {u₀, w k} := by
            intro u hu; rw [Finset.mem_filter] at hu
            rcases hu.2 with ⟨ww, hww, hwu⟩; rw [Finset.mem_singleton] at hww; subst hww
            simp only [Finset.mem_insert, Finset.mem_singleton]
            by_cases hu0 : u = u₀
            · exact Or.inl hu0
            · right
              have hu1 : u ≠ u₁ := fun h ↦ hnot (h ▸ hwu)
              have hu2 : u ≠ u₂ := fun h ↦ hu2w2 (h ▸ hwu)
              by_contra hne_k
              exact hyk_uniq ⟨⟨u, hu2⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩
                (fun h ↦ hu1 (congrArg (fun x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ x.1.1) h))
                (fun h ↦ hne_k (congrArg (fun x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ x.1.1) h)) hwu
          have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
          omega
        exact False.elim (not_pfaffian_bicBoth_three_cross_edges h5 hGbr hpf hadj hdegW (hasDegTwoU_del_of_bicW' hdegW hdegU)
          hu1w1 hu1w2 hu2w1)
    · exact False.elim (hbicBoth_case7_opp_face h5 hGbr hpf hadj hdegW hdegU hHbr M hu1w1 hxy
        m_x m_y hm_x hm_y hσx_per hσx_min hσy_per hσy_min i k hi1 (by omega) (by omega) hk2
        (Or.inl ⟨hx1_1, hym_2, hxi_2, hyk_1⟩))
  · rcases hY_class with ⟨hy1_2, hym_1⟩ | ⟨hy1_1, hym_2⟩ | ⟨hy1_1, hym_1, k, hk1, hk2, hyk_2, _⟩ | ⟨hy1_2, hym_2, k, hk1, hk2, hyk_1, hyk_uniq⟩
    · exact False.elim (hbicBoth_case7_opp_face h5 hGbr hpf hadj hdegW hdegU hHbr M hu1w1 hxy
        m_x m_y hm_x hm_y hσx_per hσx_min hσy_per hσy_min i 1 hi1 (by omega) (by omega) (by omega)
        (Or.inr ⟨hx1_2, hym_1, hxi_1, hy1_2⟩))
    · exact False.elim (hbicBoth_case7_opp_face_mirror h5 hGbr hpf hadj hdegW hdegU hHbr M hu1w1 hxy
        m_x m_y hm_x hm_y hσx_per hσx_min hσy_per hσy_min i (m_y - 1) (by omega) hi2 (by omega) (by omega)
        (Or.inr ⟨hxm_2, hy1_1, hxi_1, hym_2⟩))
    · exact False.elim (hbicBoth_case7_opp_face h5 hGbr hpf hadj hdegW hdegU hHbr M hu1w1 hxy
        m_x m_y hm_x hm_y hσx_per hσx_min hσy_per hσy_min i k hi1 (by omega) (by omega) hk2
        (Or.inr ⟨hx1_2, hym_1, hxi_1, hyk_2⟩))
    · exact case7_unique_side_finish h5 hGbr hpf hadj hdegW hdegU hHbr M hu1w1 hxy
        m_x m_y hm_x hm_y hσx_per hσx_min hσx_surj hσy_per hσy_min hσy_surj
        i k hi1 (by omega) hk1 (by omega) hx1_2 hy1_2 hxi_1 hyk_1 hxi_uniq hyk_uniq

/-- **Unconditional Case 7 (`H.adj x y`) of McCuaig (2004) Theorem 56 (Type 4).**
If `G` is a Pfaffian brace (`5 ≤ |U|`) whose double bicontraction `H` is a planar brace
with `H.adj x y`, then either `G` is planar or `G` has a `Trisector` with matching minors. -/
theorem hbicBoth_case7
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (M : SphereBipMap (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hxy : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩) :
    Nonempty (SphereBipMap G) ∨
    ∃ T : Trisector G, HasMatchingMinor T.piece1 G ∧ HasMatchingMinor T.piece2 G ∧ HasMatchingMinor T.piece3 G := by
  rw [bicBoth_adj_iff hdegW] at hxy
  simp only [↓reduceIte] at hxy
  rcases hxy with (hu1w1 | hu2w1) | (hu1w2 | hu2w2)
  · exact hbicBoth_case7_of_u1w1 h5 hGbr hpf hadj hdegW hdegU hHbr M hu1w1
  · let isoU := bicBoth_swapU_iso (hu₀ := hu₀) (w₁ := w₁) (w₂ := w₂) hdegW
    have hu₀' : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
    have hdegW' : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₂ u₁ :=
      ⟨hdegW.1.symm, fun u ↦ by rw [hdegW.2 u]; exact or_comm⟩
    have hdegU' : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₂ u₁) ⟨u₀, hu₀'⟩ w₁ w₂ := by
      refine ⟨hdegU.1, fun ww ↦ ?_⟩
      simpa [bicontractW, deleteEdge, hu₀, hu₀', u0_ne_u1_of_degW hdegW] using hdegU.2 ww
    exact hbicBoth_case7_of_u1w1 h5 hGbr hpf hadj hdegW' hdegU' (isBrace_of_iso isoU hHbr)
      (SphereBipMap.ofIso isoU M) hu2w1
  · let isoW := bicBoth_swapW_iso hdegW hdegU
    have hdegU' : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₂ w₁ :=
      ⟨hdegU.1.symm, fun ww ↦ by rw [hdegU.2 ww]; exact or_comm⟩
    exact hbicBoth_case7_of_u1w1 h5 hGbr hpf hadj hdegW hdegU' (isBrace_of_iso isoW hHbr)
      (SphereBipMap.ofIso isoW M) hu1w2
  · let isoU := bicBoth_swapU_iso (hu₀ := hu₀) (w₁ := w₁) (w₂ := w₂) hdegW
    have hu₀' : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
    have hdegW' : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₂ u₁ :=
      ⟨hdegW.1.symm, fun u ↦ by rw [hdegW.2 u]; exact or_comm⟩
    have hdegU_U : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₂ u₁) ⟨u₀, hu₀'⟩ w₁ w₂ := by
      refine ⟨hdegU.1, fun ww ↦ ?_⟩
      simpa [bicontractW, deleteEdge, hu₀, hu₀', u0_ne_u1_of_degW hdegW] using hdegU.2 ww
    have hdegU_UW : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₂ u₁) ⟨u₀, hu₀'⟩ w₂ w₁ :=
      ⟨hdegU_U.1.symm, fun ww ↦ by rw [hdegU_U.2 ww]; exact or_comm⟩
    let isoW := bicBoth_swapW_iso hdegW' hdegU_U
    let iso : BipGraph.Iso (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) (bicBothGraph G u₀ u₂ u₁ w₀ hu₀' w₂ w₁) := ⟨isoU.eU.trans isoW.eU, isoU.eW.trans isoW.eW, fun a b ↦ (isoW.map_adj _ _).trans (isoU.map_adj _ _)⟩
    exact hbicBoth_case7_of_u1w1 h5 hGbr hpf hadj hdegW' hdegU_UW (isBrace_of_iso iso hHbr)
      (SphereBipMap.ofIso iso M) hu2w2

end Case7Assemble

end MathLean.Erdos151.D5.BicBoth
