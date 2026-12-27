module

public import MathLean.Erdos151.D5.BicWCaseB_H32

@[expose] public section

-- === Merged from hbicw_case3_o2_close4.lean ===
namespace MathLean.Erdos151.D5.BicWCaseB

open MathLean.Erdos151.D1 MathLean.Erdos151.D2 MathLean.Erdos151.D3 MathLean.Erdos151.D5
open MathLean.Erdos151.D5.SphereMap
open MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.CaseB2
open MathLean.Erdos151.D5.BicW

section Case3O2Close4

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

private lemma getElem_eq_of_idx_eq4 {α : Type*} (L : List α) {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (h : i = j) :
    L[i]'hi = L[j]'hj := by subst h; rfl

/-! ### Helper 1: Exact cycle builder from MatchedChain P1 and AltChain P2 -/

lemma buildCycle_P1_P2 {H : BipGraph U W} (pm : U ≃ W) (_hpm : ∀ u, H.adj u (pm u))
    (v₁ v₀ : U) (hv10 : v₁ ≠ v₀) (z₁ z₂ : W) (h02 : pm v₀ = z₂) (h01 : H.adj v₀ z₁)
    (P1 P2 : List U)
    (hP1 : MatchedChain H pm v₁ z₁ P1) (hP2 : AltChain H pm v₁ z₂ P2)
    (hP1_av : ∀ u ∈ P1, u ≠ v₀ ∧ u ≠ v₁) (hP2_av : ∀ u ∈ P2, u ≠ v₀ ∧ u ≠ v₁)
    (hP12 : ∀ u ∈ P1, u ∉ P2) :
    let n := 1 + P2.length + 1 + P1.length
    let t := 1 + P2.length
    ∃ (uC : Fin n → U) (wC : Fin n → W),
      Function.Injective uC ∧ Function.Injective wC ∧
      (∀ r : Fin n, pm (uC r) = wC r) ∧
      (∀ r : Fin n, H.adj (uC r) (wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) ∧
      uC ⟨0, by omega⟩ = v₁ ∧
      uC ⟨t, by omega⟩ = v₀ ∧
      (∀ i (hi : i < P2.length), uC ⟨1 + i, by omega⟩ = P2[i]'hi) ∧
      (∀ j (hj : j < P1.length), uC ⟨t + 1 + j, by omega⟩ = P1[P1.length - 1 - j]'(by omega)) ∧
      (∀ u, (∃ r : Fin n, u = uC r) ↔ u = v₁ ∨ u = v₀ ∨ u ∈ P1 ∨ u ∈ P2) := by
  intro n t
  let C : List U := (v₁ :: P2) ++ (v₀ :: P1.reverse)
  have hC_len : C.length = n := by simp [C, n]; omega
  have hC_0 : C[0]'(by omega) = v₁ := by simp [C]
  have hC_P2 : ∀ i (hi : i < P2.length), C[1 + i]'(by omega) = P2[i]'hi := by
    intro i hi; dsimp only [C]
    rw [List.getElem_append_left (by simp; omega)]
    simp [Nat.add_comm]
  have hC_v0 : C[t]'(by omega) = v₀ := by
    dsimp only [C, t]
    rw [List.getElem_append_right (by simp)]
    simp [show 1 + P2.length - (P2.length + 1) = 0 by omega]
  have hC_P1 : ∀ j (hj : j < P1.length), C[t + 1 + j]'(by omega) = P1[P1.length - 1 - j]'(by omega) := by
    intro j hj; dsimp only [C, t]
    rw [List.getElem_append_right (by simp; omega)]
    simp [show 1 + P2.length + 1 + j - (P2.length + 1) = j + 1 by omega, List.getElem_reverse]
  have hC_nd : C.Nodup := by
    simp only [C, List.nodup_append, List.nodup_cons, List.nodup_reverse]
    refine ⟨⟨fun h ↦ (hP2_av v₁ h).2 rfl, hP2.nodup⟩,
            ⟨fun h ↦ (hP1_av v₀ (List.mem_reverse.mp h)).1 rfl, hP1.nodup⟩, ?_⟩
    intro x hx y hy heq; subst heq
    rcases List.mem_cons.mp hx with rfl | hx2 <;> rcases List.mem_cons.mp hy with h1 | hy1
    · exact hv10 h1
    · exact (hP1_av x (List.mem_reverse.mp hy1)).2 rfl
    · exact (hP2_av x hx2).1 h1
    · exact hP12 x (List.mem_reverse.mp hy1) hx2
  let uC : Fin n → U := fun r ↦ C[r.val]'(by omega)
  let wC : Fin n → W := fun r ↦ pm (uC r)
  have huC_inj : Function.Injective uC := fun a b h ↦ by
    have := (List.Nodup.getElem_inj_iff hC_nd).mp h
    exact Fin.ext this
  have hwC_inj : Function.Injective wC := pm.injective.comp huC_inj
  have hadj_next : ∀ r : Fin n, H.adj (uC r) (wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro r
    dsimp only [uC, wC]
    by_cases hr0 : r.val = 0
    · rw [getElem_eq_of_idx_eq4 C (by omega) (by omega : 0 < C.length) hr0, hC_0]
      by_cases hp2 : P2.length = 0
      · have h1 : (r.val + 1) % n = t := by rw [hr0, Nat.mod_eq_of_lt (by omega)]; dsimp [t]; omega
        rw [getElem_eq_of_idx_eq4 C (by omega) (by omega : t < C.length) h1, hC_v0, h02]
        exact hP2.empty_adj hp2
      · have h1 : (r.val + 1) % n = 1 + 0 := by rw [hr0, Nat.mod_eq_of_lt (by omega)]
        rw [getElem_eq_of_idx_eq4 C (by omega) (by omega : 1 + 0 < C.length) h1, hC_P2 0 (by omega)]
        exact hP2.head_adj (by omega)
    · by_cases hr2 : r.val < t
      · let i := r.val - 1
        have hi : i < P2.length := by dsimp [i, t] at *; omega
        rw [getElem_eq_of_idx_eq4 C (by omega) (by omega : 1 + i < C.length) (by dsimp [i]; omega), hC_P2 i hi]
        by_cases hlast : i + 1 = P2.length
        · have h1 : (r.val + 1) % n = t := by rw [Nat.mod_eq_of_lt (by omega)]; dsimp [i, t] at *; omega
          rw [getElem_eq_of_idx_eq4 C (by omega) (by omega : t < C.length) h1, hC_v0, h02]
          rw [getElem_eq_of_idx_eq4 P2 hi (by omega : P2.length - 1 < P2.length) (by omega)]
          exact hP2.last_adj (by omega)
        · have h1 : (r.val + 1) % n = 1 + (i + 1) := by rw [Nat.mod_eq_of_lt (by omega)]; dsimp [i]; omega
          rw [getElem_eq_of_idx_eq4 C (by omega) (by omega : 1 + (i + 1) < C.length) h1, hC_P2 (i + 1) (by omega)]
          exact hP2.mid_adj i (by omega)
      · by_cases hrt : r.val = t
        · rw [getElem_eq_of_idx_eq4 C (by omega) (by omega : t < C.length) hrt, hC_v0]
          by_cases hp1 : P1.length = 0
          · have h1 : (r.val + 1) % n = 0 := by rw [hrt, show t + 1 = n by dsimp [n, t]; omega, Nat.mod_self]
            rw [getElem_eq_of_idx_eq4 C (by omega) (by omega : 0 < C.length) h1, hC_0, hP1.empty_eq hp1]
            exact h01
          · have h1 : (r.val + 1) % n = t + 1 + 0 := by rw [hrt, Nat.mod_eq_of_lt (by dsimp [n, t]; omega)]
            rw [getElem_eq_of_idx_eq4 C (by omega) (by omega : t + 1 + 0 < C.length) h1, hC_P1 0 (by omega)]
            have hlast := hP1.last_eq (by omega)
            rw [getElem_eq_of_idx_eq4 P1 (by omega) (by omega : P1.length - 1 < P1.length) (by omega), hlast]
            exact h01
        · let j := r.val - (t + 1)
          have hj : j < P1.length := by dsimp [j, n, t] at *; omega
          rw [getElem_eq_of_idx_eq4 C (by omega) (by omega : t + 1 + j < C.length) (by dsimp [j]; omega), hC_P1 j hj]
          by_cases hlast : j + 1 = P1.length
          · have h1 : (r.val + 1) % n = 0 := by rw [show r.val + 1 = n by dsimp [j, n, t] at *; omega, Nat.mod_self]
            rw [getElem_eq_of_idx_eq4 C (by omega) (by omega : 0 < C.length) h1, hC_0]
            rw [getElem_eq_of_idx_eq4 P1 (by omega) (by omega : 0 < P1.length) (by omega)]
            exact hP1.head_adj (by omega)
          · have h1 : (r.val + 1) % n = t + 1 + (j + 1) := by rw [Nat.mod_eq_of_lt (by dsimp [j, n, t] at *; omega)]; dsimp [j]; omega
            rw [getElem_eq_of_idx_eq4 C (by omega) (by omega : t + 1 + (j + 1) < C.length) h1, hC_P1 (j + 1) (by omega)]
            have hm := hP1.mid_adj (P1.length - 1 - (j + 1)) (by omega)
            simpa [show P1.length - 1 - (j + 1) + 1 = P1.length - 1 - j by omega] using hm
  refine ⟨uC, wC, huC_inj, hwC_inj, fun _ ↦ rfl, hadj_next, hC_0, hC_v0, hC_P2, hC_P1, ?_⟩
  intro u; constructor
  · rintro ⟨r, rfl⟩
    have hm : C[r.val]'(by omega) ∈ C := List.getElem_mem _
    simp only [C, List.mem_append, List.mem_cons, List.mem_reverse] at hm
    tauto
  · intro hu
    have hm : u ∈ C := by simp only [C, List.mem_append, List.mem_cons, List.mem_reverse]; tauto
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hm
    exact ⟨⟨idx, by omega⟩, rfl⟩

/-! ### Helper 2: Exact version of matchedChain_replace_by_altChain tracking pm' on suffix -/

lemma matchedChain_replace_by_altChain_exact {H : BipGraph U W}
    (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u)) (v₁ : U) (z₁ : W)
    (P1 Q : List U) (hP1 : MatchedChain H pm v₁ z₁ P1) (hv1_P1 : v₁ ∉ P1)
    (x_end : U) (hx_end : x_end = v₁ ∨ x_end ∈ P1)
    (hQ : AltChain H pm v₁ (pm x_end) Q) (hv1_Q : v₁ ∉ Q) (hQP1 : ∀ u ∈ Q, u ∉ P1) :
    ∃ (pm' : U ≃ W) (P1' : List U),
      (∀ u, H.adj u (pm' u)) ∧
      (∀ u, u ≠ v₁ → u ∉ Q → u ∉ P1 → pm' u = pm u) ∧
      pm' v₁ = feW pm (pm x_end) Q ∧
      MatchedChain H pm' v₁ z₁ P1' ∧
      (∀ u ∈ P1', u ∈ Q ∨ u ∈ P1) ∧
      (∀ u, (u = v₁ ∨ u ∈ P1') → u ∉ Q →
        ((u = v₁ ∧ pm' u = feW pm (pm x_end) Q) ∨ (u ∈ P1 ∧ pm' u = pm u))) ∧
      (∀ i (hi : i + 1 < P1'.length),
        P1'[i + 1]'hi ∈ Q ∨
        (x_end = v₁ ∧ P1'[i]'(by omega) ∈ Q) ∨
        ∃ (j : ℕ) (hj : j + 1 < P1.length), pm' (P1'[i]'(by omega)) = pm (P1[j]'(by omega)) ∧ P1'[i + 1]'hi = P1[j + 1]'hj) ∧
      (∀ (hpos : 0 < P1'.length),
        P1'[0]'hpos ∈ Q ∨
        (Q = [] ∧ x_end = v₁ ∧ ∃ (hp : 0 < P1.length), P1'[0]'hpos = P1[0]'hp) ∨
        (Q = [] ∧ ∃ (idx : ℕ) (hidx : idx < P1.length), P1[idx]'hidx = x_end ∧
          ∃ (hidx1 : idx + 1 < P1.length), P1'[0]'hpos = P1[idx + 1]'hidx1)) := by
  rcases hx_end with hxv | hxP1
  · rw [hxv] at hQ ⊢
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
        · rw [getElem_eq_of_idx_eq4 C (Nat.mod_lt _ hCpos) hCpos (by rw [show 0 + 1 = C.length by omega, Nat.mod_self]), hC_0]
          exact hQ.empty_adj hq
        · rw [getElem_eq_of_idx_eq4 C (Nat.mod_lt _ hCpos) (by omega : 1 + 0 < C.length) (by rw [Nat.mod_eq_of_lt (by omega)]), hC_Q 0 (by omega)]
          exact hQ.head_adj (by omega)
      · have hi1 : i - 1 < Q.length := by omega
        rw [getElem_eq_of_idx_eq4 C hi (by omega) (by omega : i = 1 + (i - 1)), hC_Q (i - 1) hi1]
        by_cases hlast : i + 1 = C.length
        · rw [getElem_eq_of_idx_eq4 C (Nat.mod_lt _ hCpos) hCpos (by rw [hlast, Nat.mod_self]), hC_0,
              getElem_eq_of_idx_eq4 Q hi1 (by omega) (by omega : i - 1 = Q.length - 1)]
          exact hQ.last_adj (by omega)
        · rw [getElem_eq_of_idx_eq4 C (Nat.mod_lt _ hCpos) (by omega : 1 + i < C.length) (by rw [Nat.mod_eq_of_lt (by omega)]; omega),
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
        rw [getElem_eq_of_idx_eq4 C (Nat.mod_lt _ hCpos) hCpos (by rw [show 0 + 1 = C.length by omega, Nat.mod_self]), hC_0, hnil]; rfl
      · rw [getElem_eq_of_idx_eq4 C (Nat.mod_lt _ hCpos) (by omega : 1 + 0 < C.length) (by rw [Nat.mod_eq_of_lt (by omega)]),
            hC_Q 0 (by omega), feW_eq_of_pos pm (pm v₁) Q (by omega)]
    have hQ_mc : MatchedChain H pm' v₁ (pm v₁) Q := by
      have h := matchedChain_of_cycPerm_wrap pm hpm C hC_nd hC_ne (a := 0) hCpos
      simpa [C, pm'] using h
    refine ⟨pm', Q ++ P1, hpm', fun u h1 h2 _ ↦ hnotC u h1 h2, hpm'_v1,
      matchedChain_append_pm hQ_mc hP1 (fun u hu ↦ hnotC u (fun h ↦ hv1_P1 (h ▸ hu)) (fun h ↦ hQP1 u h hu)) hQP1,
      fun u hu ↦ List.mem_append.mp hu, ?_, ?_, ?_⟩
    · intro u hu huQ
      rcases hu with rfl | hu'
      · exact Or.inl ⟨rfl, hpm'_v1⟩
      · have huP1 : u ∈ P1 := (List.mem_append.mp hu').resolve_left huQ
        exact Or.inr ⟨huP1, hnotC u (fun h ↦ hv1_P1 (h ▸ huP1)) huQ⟩
    · intro i hi
      by_cases hiQ : i < Q.length
      · right; left; exact ⟨rfl, by rw [List.getElem_append_left hiQ]; exact List.getElem_mem _⟩
      · right; right
        have hj : i - Q.length + 1 < P1.length := by simp at hi; omega
        refine ⟨i - Q.length, hj, ?_, ?_⟩
        · rw [List.getElem_append_right (by omega)]
          exact hnotC _ (fun h ↦ hv1_P1 (h ▸ List.getElem_mem _)) (fun h ↦ hQP1 _ h (List.getElem_mem _))
        · rw [List.getElem_append_right (by omega)]
          exact getElem_eq_of_idx_eq4 P1 (by simp at hi; omega) hj (by omega)
    · intro hpos
      by_cases hq : 0 < Q.length
      · left; rw [List.getElem_append_left hq]; exact List.getElem_mem _
      · right; left
        have hnil : Q = [] := List.eq_nil_of_length_eq_zero (by omega)
        refine ⟨hnil, rfl, by simp [hnil] at hpos; exact hpos, ?_⟩
        simp [hnil]
  · -- x_end ∈ P1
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
      simp [show 1 + Q.length + i - (Q.length + 1) = i by omega, List.getElem_reverse]
    have hC_xend : C[1 + Q.length]'(by omega) = x_end := by
      rw [getElem_eq_of_idx_eq4 C (by omega) (by omega : 1 + Q.length + 0 < C.length) (by omega), hC_P 0 (by omega)]
      dsimp only [P_pref]; rw [List.getElem_take]
      rw [getElem_eq_of_idx_eq4 P1 (by rw [hpref_len]; omega) hidx (by rw [hpref_len]; omega), hget]
    have hC_cyc : ∀ i (hi : i < C.length), H.adj (C[i]'hi) (pm (C[(i + 1) % C.length]'(Nat.mod_lt _ hCpos))) := by
      intro i hi
      by_cases h0 : i = 0
      · subst h0; rw [hC_0]
        by_cases hq : Q.length = 0
        · rw [getElem_eq_of_idx_eq4 C (Nat.mod_lt _ hCpos) (by omega : 1 + Q.length < C.length) (by rw [Nat.mod_eq_of_lt (by omega)]; omega), hC_xend]
          exact hQ.empty_adj hq
        · rw [getElem_eq_of_idx_eq4 C (Nat.mod_lt _ hCpos) (by omega : 1 + 0 < C.length) (by rw [Nat.mod_eq_of_lt (by omega)]), hC_Q 0 (by omega)]
          exact hQ.head_adj (by omega)
      · by_cases hiQ : i ≤ Q.length
        · have hi1 : i - 1 < Q.length := by omega
          rw [getElem_eq_of_idx_eq4 C hi (by omega : 1 + (i - 1) < C.length) (by omega), hC_Q (i - 1) hi1]
          by_cases hlast : i = Q.length
          · rw [getElem_eq_of_idx_eq4 C (Nat.mod_lt _ hCpos) (by omega : 1 + Q.length < C.length) (by rw [Nat.mod_eq_of_lt (by omega)]; omega), hC_xend,
                getElem_eq_of_idx_eq4 Q hi1 (by omega) (by omega : i - 1 = Q.length - 1)]
            exact hQ.last_adj (by omega)
          · rw [getElem_eq_of_idx_eq4 C (Nat.mod_lt _ hCpos) (by omega : 1 + i < C.length) (by rw [Nat.mod_eq_of_lt (by omega)]; omega), hC_Q i (by omega)]
            have hst := hQ.mid_adj (i - 1) (by omega)
            simpa [Nat.sub_add_cancel (by omega : 1 ≤ i)] using hst
        · let j := i - (1 + Q.length)
          have hj : j < P_pref.length := by omega
          rw [getElem_eq_of_idx_eq4 C hi (by omega : 1 + Q.length + j < C.length) (by omega), hC_P j hj]
          by_cases hlast : i + 1 = C.length
          · rw [getElem_eq_of_idx_eq4 C (Nat.mod_lt _ hCpos) hCpos (by rw [hlast, Nat.mod_self]), hC_0,
                getElem_eq_of_idx_eq4 P_pref (by omega) (by omega : 0 < P_pref.length) (by omega)]
            exact hpref_mc.head_adj (by omega)
          · rw [getElem_eq_of_idx_eq4 C (Nat.mod_lt _ hCpos) (by omega : 1 + Q.length + (j + 1) < C.length) (by rw [Nat.mod_eq_of_lt (by omega)]; omega),
                hC_P (j + 1) (by omega)]
            have hst := hpref_mc.mid_adj (P_pref.length - 1 - (j + 1)) (by omega)
            simpa [show P_pref.length - 1 - (j + 1) + 1 = P_pref.length - 1 - j by omega] using hst
    let pm' := (cycPerm C hC_nd hC_ne).trans pm
    have hpm' := pm_flip_cycle_adj pm hpm C hC_nd hC_ne hC_cyc
    have hnotC : ∀ u, u ≠ v₁ → u ∉ Q → u ∉ P_pref → pm' u = pm u := fun u h1 h2 h3 ↦ by
      simp only [pm', Equiv.trans_apply]
      rw [cycPerm_not_mem C hC_nd hC_ne u (by simp [C, h1, h2, h3])]
    have hsuff_disj_pref : ∀ u ∈ P_suff, u ∉ P_pref := fun u hu hup ↦ by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
      obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hup
      dsimp only [P_suff, P_pref] at hj hk heq
      rw [List.getElem_drop, List.getElem_take] at heq
      have hkp : k < idx + 1 := by simp [List.length_take] at hk; omega
      have := (List.Nodup.getElem_inj_iff hP1.nodup).mp heq
      omega
    have hpm'_v1 : pm' v₁ = feW pm (pm x_end) Q := by
      have h1 : pm' v₁ = pm' (C[0]'hCpos) := rfl
      rw [h1]; simp only [pm', Equiv.trans_apply, cycPerm_getElem C hC_nd hC_ne 0 hCpos]
      by_cases hq : Q.length = 0
      · have hnil : Q = [] := List.eq_nil_of_length_eq_zero hq
        rw [getElem_eq_of_idx_eq4 C (Nat.mod_lt _ hCpos) (by omega : 1 + Q.length < C.length) (by rw [Nat.mod_eq_of_lt (by omega)]; omega),
            hC_xend, hnil]; rfl
      · rw [getElem_eq_of_idx_eq4 C (Nat.mod_lt _ hCpos) (by omega : 1 + 0 < C.length) (by rw [Nat.mod_eq_of_lt (by omega)]),
            hC_Q 0 (by omega), feW_eq_of_pos pm (pm x_end) Q (by omega)]
    have hQ_mc : MatchedChain H pm' v₁ (pm x_end) Q := by
      have h := matchedChain_of_cycPerm_seg pm hpm C hC_nd hC_ne (a := 0) (b := 1 + Q.length) (by omega) (by omega)
      have hslice : List.take (1 + Q.length - 0 - 1) (List.drop (0 + 1) C) = Q := by
        apply List.ext_getElem (by simp [hC_len]; omega)
        intro i hi1 hi2
        rw [List.getElem_take, List.getElem_drop]
        exact hC_Q i hi2
      rw [hslice, hC_0, hC_xend] at h
      exact h
    have hsuff_pm' : ∀ u ∈ P_suff, pm' u = pm u := fun u hu ↦
      hnotC u (fun h ↦ hv1_P1 (h ▸ List.mem_of_mem_drop hu)) (fun h ↦ hQP1 u h (List.mem_of_mem_drop hu)) (hsuff_disj_pref u hu)
    have hQ_disj_suff : ∀ u ∈ Q, u ∉ P_suff := fun u hu hus ↦ hQP1 u hu (List.mem_of_mem_drop hus)
    have hP1'_mc : MatchedChain H pm' v₁ z₁ (Q ++ P_suff) := by
      have hsuff_mc' : MatchedChain H pm x_end z₁ P_suff := hsuff_mc
      exact matchedChain_append_pm hQ_mc hsuff_mc' hsuff_pm' hQ_disj_suff
    refine ⟨pm', Q ++ P_suff, hpm',
      fun u h1 h2 h3 ↦ hnotC u h1 h2 (fun h ↦ h3 (List.mem_of_mem_take h)),
      hpm'_v1, hP1'_mc,
      fun u hu ↦ (List.mem_append.mp hu).imp id List.mem_of_mem_drop, ?_, ?_, ?_⟩
    · intro u hu huQ
      rcases hu with rfl | hu'
      · exact Or.inl ⟨rfl, hpm'_v1⟩
      · have huS : u ∈ P_suff := (List.mem_append.mp hu').resolve_left huQ
        exact Or.inr ⟨List.mem_of_mem_drop huS, hsuff_pm' u huS⟩
    · intro i hi
      by_cases hi1Q : i + 1 < Q.length
      · left; rw [List.getElem_append_left hi1Q]; exact List.getElem_mem _
      · by_cases hiQ : i < Q.length
        · right; right
          have hieq : i = Q.length - 1 := by omega
          have hj : idx + 1 < P1.length := by simp [P_suff] at hi; omega
          refine ⟨idx, hj, ?_, ?_⟩
          · rw [List.getElem_append_left hiQ, getElem_eq_of_idx_eq4 Q hiQ (by omega) hieq]
            have h1 : Q[Q.length - 1]'(by omega) = C[1 + (Q.length - 1)]'(by omega) := (hC_Q (Q.length - 1) (by omega)).symm
            rw [h1]; simp only [pm', Equiv.trans_apply, cycPerm_getElem C hC_nd hC_ne (1 + (Q.length - 1)) (by omega)]
            rw [getElem_eq_of_idx_eq4 C (Nat.mod_lt _ hCpos) (by omega : 1 + Q.length < C.length)
                (by rw [Nat.mod_eq_of_lt (by omega)]; omega), hC_xend, hget]
          · rw [List.getElem_append_right (by omega)]; dsimp [P_suff]; rw [List.getElem_drop]
            exact getElem_eq_of_idx_eq4 P1 (by simp [P_suff] at hi; omega) hj (by omega)
        · right; right
          have hj : idx + 1 + (i - Q.length) + 1 < P1.length := by simp [P_suff] at hi; omega
          refine ⟨idx + 1 + (i - Q.length), hj, ?_, ?_⟩
          · rw [List.getElem_append_right (by omega)]
            have hmem : P_suff[i - Q.length]'(by simp [P_suff] at hi ⊢; omega) ∈ P_suff := List.getElem_mem _
            rw [hsuff_pm' _ hmem]; dsimp [P_suff]; rw [List.getElem_drop]
          · rw [List.getElem_append_right (by omega)]; dsimp [P_suff]; rw [List.getElem_drop]
            exact getElem_eq_of_idx_eq4 P1 (by simp [P_suff] at hi; omega) hj (by omega)
    · intro hpos
      by_cases hq : 0 < Q.length
      · left; rw [List.getElem_append_left hq]; exact List.getElem_mem _
      · right; right
        have hnil : Q = [] := List.eq_nil_of_length_eq_zero (by omega)
        refine ⟨hnil, idx, hidx, hget, ?_, ?_⟩
        · simp [hnil, P_suff] at hpos; omega
        · simp [hnil, P_suff]

/-! ### Helper 3: IsBrace implies IsBipConnected -/

lemma isBipConnected_of_isBrace {H : BipGraph U W} (hbr : H.IsBrace) (h4 : 4 ≤ Fintype.card U)
    (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u)) :
    IsBipConnected H := by
  classical
  have hU_nonempty : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u₀⟩ := hU_nonempty
  have hreach_U : ∀ u : U, BipReach H (Sum.inl u₀) (Sum.inl u) := by
    let A : Finset U := Finset.univ.filter (fun u ↦ BipReach H (Sum.inl u₀) (Sum.inl u))
    have hu0A : u₀ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, BipReach.refl _⟩
    have hA_full : A = Finset.univ := by
      by_contra hne
      have hcard_lt : A.card < Fintype.card U :=
        lt_of_le_of_ne (Finset.card_le_univ A) (fun hc ↦ hne (Finset.eq_univ_of_card A hc))
      by_cases hbig : Fintype.card U - 2 < A.card
      · obtain ⟨u₁, hu1⟩ : ∃ u₁ : U, u₁ ∉ A := by
          by_contra hall; push Not at hall; exact hne (Finset.eq_univ_iff_forall.mpr hall)
        have hdeg : 3 ≤ (Finset.univ.filter (fun w ↦ H.adj u₁ w)).card := by
          have := hbr.2 {u₁} (by simp) (by simp; omega)
          simpa using this
        have hpmA : (A.image pm).card = A.card := Finset.card_image_of_injective _ pm.injective
        have hcardW : Fintype.card W = Fintype.card U := Fintype.card_congr pm.symm
        have hcompl : (Finset.univ \ A.image pm).card ≤ 1 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcardW, hpmA]; omega
        have hex : ∃ w, H.adj u₁ w ∧ w ∈ A.image pm := by
          by_contra hno; push Not at hno
          have hsub : Finset.univ.filter (fun w ↦ H.adj u₁ w) ⊆ Finset.univ \ A.image pm := by
            intro w hw; rw [Finset.mem_sdiff]; exact ⟨Finset.mem_univ _, hno w (Finset.mem_filter.mp hw).2⟩
          have := Finset.card_le_card hsub; omega
        rcases hex with ⟨w, hadj1, hw⟩
        rcases Finset.mem_image.mp hw with ⟨u', hu'A, rfl⟩
        have hru' := (Finset.mem_filter.mp hu'A).2
        exact hu1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, BipReach.stepWU (BipReach.stepUW hru' (hpm u')) hadj1⟩)
      · have hhall := hbr.2 A ⟨u₀, hu0A⟩ (by omega)
        have hpmA : (A.image pm).card = A.card := Finset.card_image_of_injective _ pm.injective
        have hex : ∃ w ∈ Finset.univ.filter (fun w ↦ ∃ u ∈ A, H.adj u w), w ∉ A.image pm := by
          by_contra hno; push Not at hno
          have hsub : Finset.univ.filter (fun w ↦ ∃ u ∈ A, H.adj u w) ⊆ A.image pm :=
            fun w hw ↦ hno w hw
          have := Finset.card_le_card hsub; omega
        rcases hex with ⟨w, hwN, hwNot⟩
        rcases Finset.mem_filter.mp hwN with ⟨_, u', hu'A, hadj'⟩
        have hru' := (Finset.mem_filter.mp hu'A).2
        have hrw : BipReach H (Sum.inl u₀) (Sum.inr w) := BipReach.stepUW hru' hadj'
        have hrpm : BipReach H (Sum.inl u₀) (Sum.inl (pm.symm w)) :=
          BipReach.stepWU hrw (by simpa using hpm (pm.symm w))
        have hmem : pm.symm w ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrpm⟩
        exact hwNot (Finset.mem_image.mpr ⟨pm.symm w, hmem, pm.apply_symm_apply w⟩)
    intro u
    have : u ∈ A := by rw [hA_full]; exact Finset.mem_univ u
    exact (Finset.mem_filter.mp this).2
  have hreach_all : ∀ v : U ⊕ W, BipReach H (Sum.inl u₀) v := fun v ↦ by
    cases v with
    | inl u => exact hreach_U u
    | inr w => exact BipReach.stepUW (hreach_U (pm.symm w)) (by simpa using hpm (pm.symm w))
  have hsymm : ∀ {a b : U ⊕ W}, BipReach H a b → BipReach H b a := by
    intro a b h
    induction h with
    | refl => exact BipReach.refl _
    | stepUW _ hadj ih => exact BipReach.trans (BipReach.stepWU (BipReach.refl _) hadj) ih
    | stepWU _ hadj ih => exact BipReach.trans (BipReach.stepUW (BipReach.refl _) hadj) ih
  intro v₁ v₂
  exact BipReach.trans (hsymm (hreach_all v₁)) (hreach_all v₂)

/-! ### Helper 4: Exact flip of C = (v₀ :: P1.reverse) ++ (v₁ :: P2) -/

lemma flip_P1_P2_exact {H : BipGraph U W} (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    (v₁ v₀ : U) (hv10 : v₁ ≠ v₀) (z₁ z₂ : W) (h02 : pm v₀ = z₂) (h01 : H.adj v₀ z₁)
    (P1 P2 : List U)
    (hP1 : MatchedChain H pm v₁ z₁ P1) (hP2 : AltChain H pm v₁ z₂ P2)
    (hP1_av : ∀ u ∈ P1, u ≠ v₀ ∧ u ≠ v₁) (hP2_av : ∀ u ∈ P2, u ≠ v₀ ∧ u ≠ v₁)
    (hP12 : ∀ u ∈ P1, u ∉ P2) :
    ∃ pm' : U ≃ W,
      (∀ u, H.adj u (pm' u)) ∧
      (∀ u, u ≠ v₀ → u ≠ v₁ → u ∉ P1 → u ∉ P2 → pm' u = pm u) ∧
      pm' v₀ = z₁ ∧
      H.adj v₀ z₂ ∧
      pm' v₁ = feW pm z₂ P2 ∧
      MatchedChain H pm' v₁ z₂ P2 ∧
      AltChain H pm' v₁ z₁ P1 ∧
      (∀ (hpos : 0 < P1.length), pm' (P1[0]'hpos) = pm v₁) ∧
      (∀ i (hi : i + 1 < P1.length), pm' (P1[i + 1]'hi) = pm (P1[i]'(by omega))) := by
  let C : List U := (v₀ :: P1.reverse) ++ (v₁ :: P2)
  have hC_ne : C ≠ [] := by simp [C]
  have hC_len : C.length = 1 + P1.length + 1 + P2.length := by simp [C]; omega
  have hCpos : 0 < C.length := by omega
  have hC_nd : C.Nodup := by
    simp only [C, List.nodup_append, List.nodup_cons, List.nodup_reverse]
    refine ⟨⟨fun h ↦ (hP1_av v₀ (List.mem_reverse.mp h)).1 rfl, hP1.nodup⟩,
            ⟨fun h ↦ (hP2_av v₁ h).2 rfl, hP2.nodup⟩, ?_⟩
    intro x hx y hy heq; subst heq
    rcases List.mem_cons.mp hx with h1 | hx' <;> rcases List.mem_cons.mp hy with h2 | hy'
    · exact hv10 (h2.symm.trans h1)
    · exact (hP2_av x hy').1 h1
    · exact (hP1_av x (List.mem_reverse.mp hx')).2 h2
    · exact hP12 x (List.mem_reverse.mp hx') hy'
  have hC_0 : C[0]'hCpos = v₀ := by simp [C]
  have hC_P1 : ∀ i (hi : i < P1.length), C[1 + i]'(by omega) = P1[P1.length - 1 - i]'(by omega) := by
    intro i hi; dsimp only [C]; rw [List.getElem_append_left (by simp; omega)]; simp [Nat.add_comm, List.getElem_reverse]
  have hC_v1 : C[1 + P1.length]'(by omega) = v₁ := by
    dsimp only [C]; rw [List.getElem_append_right (by simp)]
    have hsub : 1 + P1.length - (v₀ :: P1.reverse).length = 0 := by simp; omega
    simp only [hsub, List.getElem_cons_zero]
  have hC_P2 : ∀ i (hi : i < P2.length), C[1 + P1.length + 1 + i]'(by omega) = P2[i]'hi := by
    intro i hi; dsimp only [C]; rw [List.getElem_append_right (by simp; omega)]
    have hsub : 1 + P1.length + 1 + i - (v₀ :: P1.reverse).length = i + 1 := by simp; omega
    simp only [hsub, List.getElem_cons_succ]
  have hC_cyc : ∀ i (hi : i < C.length),
      H.adj (C[i]'hi) (pm (C[(i + 1) % C.length]'(Nat.mod_lt _ hCpos))) := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0; rw [hC_0]
      by_cases hp1 : P1.length = 0
      · have heq : C[(0 + 1) % C.length]'(Nat.mod_lt _ hCpos) = v₁ := by
          rw [getElem_eq_of_idx_eq4 C (Nat.mod_lt _ hCpos) (by omega : 1 + P1.length < C.length)
              (by rw [Nat.mod_eq_of_lt (by omega)]; omega), hC_v1]
        rw [heq, hP1.empty_eq hp1]; exact h01
      · convert h01 using 1
        rw [← hP1.last_eq (by omega)]; congr 1
        rw [getElem_eq_of_idx_eq4 C _ (by omega : 1 + 0 < C.length) (by rw [Nat.mod_eq_of_lt (by omega)]), hC_P1 0 (by omega)]
        exact getElem_eq_of_idx_eq4 P1 _ _ (by omega)
    · by_cases h1 : i < 1 + P1.length
      · have hi1 : i - 1 < P1.length := by omega
        rw [getElem_eq_of_idx_eq4 C hi (by omega) (by omega : i = 1 + (i - 1)), hC_P1 (i - 1) hi1]
        by_cases hlast : i + 1 = 1 + P1.length
        · rw [getElem_eq_of_idx_eq4 P1 (by omega) (by omega) (by omega : P1.length - 1 - (i - 1) = 0),
              getElem_eq_of_idx_eq4 C (Nat.mod_lt _ hCpos) (by omega : 1 + P1.length < C.length)
                (by rw [Nat.mod_eq_of_lt (by omega)]; exact hlast), hC_v1]
          exact hP1.head_adj (by omega)
        · rw [getElem_eq_of_idx_eq4 C (Nat.mod_lt _ hCpos) (by omega : 1 + i < C.length)
              (by rw [Nat.mod_eq_of_lt (by omega)]; omega), hC_P1 i (by omega),
              getElem_eq_of_idx_eq4 P1 (by omega) (by omega) (by omega : P1.length - 1 - (i - 1) = P1.length - 1 - i + 1)]
          exact hP1.mid_adj (P1.length - 1 - i) (by omega)
      · by_cases h2 : i = 1 + P1.length
        · rw [getElem_eq_of_idx_eq4 C hi (by omega) h2, hC_v1]
          by_cases hp2 : P2.length = 0
          · have heq : C[(i + 1) % C.length]'(Nat.mod_lt _ hCpos) = v₀ := by
              rw [getElem_eq_of_idx_eq4 C (Nat.mod_lt _ hCpos) hCpos (by rw [show i + 1 = C.length by omega, Nat.mod_self]), hC_0]
            rw [heq, h02]; exact hP2.empty_adj hp2
          · convert hP2.head_adj (by omega) using 2
            rw [← hC_P2 0 (by omega)]; exact getElem_eq_of_idx_eq4 C _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
        · let j := i - (1 + P1.length + 1)
          have hj : j < P2.length := by omega
          rw [getElem_eq_of_idx_eq4 C hi (by omega) (by omega : i = 1 + P1.length + 1 + j), hC_P2 j hj]
          by_cases hlast : j + 1 = P2.length
          · rw [getElem_eq_of_idx_eq4 P2 (j := P2.length - 1) hj (by omega) (by omega),
                getElem_eq_of_idx_eq4 C (Nat.mod_lt _ hCpos) hCpos (by rw [show i + 1 = C.length by omega, Nat.mod_self]),
                hC_0, h02]
            exact hP2.last_adj (by omega)
          · convert hP2.mid_adj j (by omega) using 2
            rw [← hC_P2 (j + 1) (by omega)]; exact getElem_eq_of_idx_eq4 C _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  let pm' := (cycPerm C hC_nd hC_ne).trans pm
  have hpm' : ∀ u, H.adj u (pm' u) := pm_flip_cycle_adj pm hpm C hC_nd hC_ne hC_cyc
  have hnotC : ∀ u : U, u ≠ v₀ → u ≠ v₁ → u ∉ P1 → u ∉ P2 → pm' u = pm u := fun u h0 h1 hp1 hp2 ↦ by
    have hu : u ∉ C := by simp only [C, List.mem_append, List.mem_cons, List.mem_reverse]; tauto
    simp [pm', cycPerm_not_mem C hC_nd hC_ne u hu]
  have hpm'_v0 : pm' v₀ = z₁ := by
    have h1 : pm' v₀ = pm' (C[0]'hCpos) := congrArg pm' hC_0.symm
    rw [h1]; simp only [pm', Equiv.trans_apply, cycPerm_getElem C hC_nd hC_ne 0 hCpos]
    by_cases hp1 : P1.length = 0
    · rw [getElem_eq_of_idx_eq4 C (Nat.mod_lt _ hCpos) (by omega : 1 + P1.length < C.length)
          (by rw [Nat.mod_eq_of_lt (by omega)]; omega), hC_v1, hP1.empty_eq hp1]
    · rw [getElem_eq_of_idx_eq4 C (Nat.mod_lt _ hCpos) (by omega : 1 + 0 < C.length) (by rw [Nat.mod_eq_of_lt (by omega)]),
          hC_P1 0 (by omega), getElem_eq_of_idx_eq4 P1 (by omega) (by omega) (by omega : P1.length - 1 - 0 = P1.length - 1),
          hP1.last_eq (by omega)]
  have hpm'_v1 : pm' v₁ = feW pm z₂ P2 := by
    have h1 : pm' v₁ = pm' (C[1 + P1.length]'(by omega)) := congrArg pm' hC_v1.symm
    rw [h1]; simp only [pm', Equiv.trans_apply, cycPerm_getElem C hC_nd hC_ne (1 + P1.length) (by omega)]
    by_cases hp2 : P2.length = 0
    · have hnil : P2 = [] := List.eq_nil_of_length_eq_zero hp2
      rw [getElem_eq_of_idx_eq4 C (Nat.mod_lt _ hCpos) hCpos (by rw [show 1 + P1.length + 1 = C.length by omega, Nat.mod_self]),
          hC_0, h02, hnil]; rfl
    · rw [getElem_eq_of_idx_eq4 C (Nat.mod_lt _ hCpos) (by omega : 1 + P1.length + 1 + 0 < C.length)
          (by rw [Nat.mod_eq_of_lt (by omega)]), hC_P2 0 (by omega), feW_eq_of_pos pm z₂ P2 (by omega)]
  have hP2_mc : MatchedChain H pm' v₁ z₂ P2 := by
    have h := matchedChain_of_cycPerm_wrap pm hpm C hC_nd hC_ne (a := 1 + P1.length) (by omega)
    have hslice : List.drop (1 + P1.length + 1) C = P2 := by
      apply List.ext_getElem (by simp [hC_len])
      intro i hi1 hi2; rw [List.getElem_drop]; exact hC_P2 i hi2
    rw [hslice, hC_v1, hC_0, h02] at h; exact h
  have hP1_ac : AltChain H pm' v₁ z₁ P1 := by
    have h := altChain_of_cycPerm_seg pm hpm C hC_nd hC_ne (a := 0) (b := 1 + P1.length) (by omega) (by omega)
    have hslice : (List.take (1 + P1.length - 0 - 1) (List.drop (0 + 1) C)).reverse = P1 := by
      apply List.ext_getElem (by simp [hC_len]; omega)
      intro i hi1 hi2
      rw [List.getElem_reverse, List.getElem_take, List.getElem_drop]
      have hlen_t : (List.take (1 + P1.length - 0 - 1) (List.drop (0 + 1) C)).length = P1.length := by simp [hC_len]; omega
      rw [getElem_eq_of_idx_eq4 C (by omega) (by omega : 1 + (P1.length - 1 - i) < C.length) (by omega),
          hC_P1 (P1.length - 1 - i) (by omega)]
      exact getElem_eq_of_idx_eq4 P1 (by omega) hi2 (by omega)
    rw [hslice, hC_v1, hC_0] at h
    simpa [pm', hpm'_v0] using h
  have hP1_pm0 : ∀ (hpos : 0 < P1.length), pm' (P1[0]'hpos) = pm v₁ := fun hpos ↦ by
    have h1 : P1[0]'hpos = C[1 + (P1.length - 1)]'(by omega) := by
      rw [hC_P1 (P1.length - 1) (by omega)]; exact getElem_eq_of_idx_eq4 P1 hpos (by omega) (by omega)
    rw [h1]; simp only [pm', Equiv.trans_apply, cycPerm_getElem C hC_nd hC_ne (1 + (P1.length - 1)) (by omega)]
    rw [getElem_eq_of_idx_eq4 C (Nat.mod_lt _ hCpos) (by omega : 1 + P1.length < C.length)
        (by rw [Nat.mod_eq_of_lt (by omega)]; omega), hC_v1]
  have hP1_step : ∀ i (hi : i + 1 < P1.length), pm' (P1[i + 1]'hi) = pm (P1[i]'(by omega)) := fun i hi ↦ by
    have h1 : P1[i + 1]'hi = C[1 + (P1.length - 1 - (i + 1))]'(by omega) := by
      rw [hC_P1 (P1.length - 1 - (i + 1)) (by omega)]
      exact getElem_eq_of_idx_eq4 P1 hi (by omega) (by omega)
    rw [h1]; simp only [pm', Equiv.trans_apply, cycPerm_getElem C hC_nd hC_ne (1 + (P1.length - 1 - (i + 1))) (by omega)]
    rw [getElem_eq_of_idx_eq4 C (Nat.mod_lt _ hCpos) (by omega : 1 + (P1.length - 1 - i) < C.length)
        (by rw [Nat.mod_eq_of_lt (by omega)]; omega), hC_P1 (P1.length - 1 - i) (by omega)]
    exact congrArg pm (getElem_eq_of_idx_eq4 P1 (by omega) (by omega) (by omega))
  exact ⟨pm', hpm', hnotC, hpm'_v0, h02 ▸ hpm v₀, hpm'_v1, hP2_mc, hP1_ac, hP1_pm0, hP1_step⟩

/-! ### Helper 5: Strict decrease of faces on side s when modifying cycle on side s -/

lemma face_side_card_lt_of_side_change {H : BipGraph U W} (M : SphereBipMap H) (hconn : IsBipConnected H)
    [Nonempty (U ⊕ W)] [Nonempty M.F]
    (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    (n : ℕ) (hn : 2 ≤ n) (uC : Fin n → U) (wC : Fin n → W)
    (huC_inj : Function.Injective uC) (hwC_inj : Function.Injective wC)
    (hpmC : ∀ r : Fin n, pm (uC r) = wC r)
    (hadj_next : ∀ r : Fin n, H.adj (uC r) (wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (S : M.F → ZMod 2)
    (hS : faceBdryMap M S = altCycleVec pm hpm n hn uC wC hpmC hadj_next)
    (s_in : ZMod 2) (f_ub : M.F) (hfub : S f_ub = s_in)
    (xC' : SphereMap.Edge H → ZMod 2) (hxC'_mem : xC' ∈ CycleSpace H)
    (d₀ : Dart H)
    (hd0_off : altCycleVec pm hpm n hn uC wC hpmC hadj_next d₀.edge = 0)
    (hd0_on' : xC' d₀.edge ≠ 0)
    (hd0_side : S (M.faceOf d₀) = s_in + 1)
    (hno_in : ∀ d : Dart H, S (M.faceOf d) = s_in → S (M.faceOf (Dart.rev d)) = s_in →
      xC' d.edge = 0) :
    ∃ S' : M.F → ZMod 2,
      faceBdryMap M S' = xC' ∧
      S' f_ub = s_in ∧
      (Finset.univ.filter (fun f : M.F ↦ S' f = s_in + 1)).card <
      (Finset.univ.filter (fun f : M.F ↦ S f = s_in + 1)).card := by
  classical
  let xC := altCycleVec pm hpm n hn uC wC hpmC hadj_next
  let x_sm := xC + xC'
  have hxC_mem : xC ∈ CycleSpace H := altCycleVec_mem_cycleSpace pm hpm n hn uC wC hpmC hadj_next
  have hx_sm_mem : x_sm ∈ CycleSpace H := Submodule.add_mem _ hxC_mem hxC'_mem
  have hx_sm_range : x_sm ∈ LinearMap.range (faceBdryMap M) := by
    rw [range_faceBdryMap_eq_cycleSpace M hconn]; exact hx_sm_mem
  rcases hx_sm_range with ⟨S_sm0, hS_sm0⟩
  let S_sm : M.F → ZMod 2 := fun f ↦ S_sm0 f + S_sm0 f_ub
  have hS_sm_bdry : faceBdryMap M S_sm = x_sm := by
    ext e
    change (S_sm0 (M.faceOf ⟨(e.1, false), e.2⟩) + S_sm0 f_ub) +
           (S_sm0 (M.faceOf ⟨(e.1, true), e.2⟩) + S_sm0 f_ub) = x_sm e
    have hconst : ∀ a b c : ZMod 2, (a + c) + (b + c) = a + b := by decide
    rw [hconst]
    exact congrFun hS_sm0 e
  have hS_sm_ub : S_sm f_ub = 0 := by
    dsimp [S_sm]
    have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
    exact h2 _
  have hfs : S (M.faceOf d₀) ≠ s_in := by
    rw [hd0_side]
    have hne : ∀ a : ZMod 2, a + 1 ≠ a := by decide
    exact hne s_in
  have hno_in_sm : ∀ d : Dart H, S (M.faceOf d) = s_in → S (M.faceOf (Dart.rev d)) = s_in →
      faceBdryMap M S_sm d.edge = 0 := by
    intro d h1 h2
    rw [hS_sm_bdry]
    have hxC0 : xC d.edge = 0 := by
      have he := congrFun hS d.edge
      dsimp only [xC]; rw [← he]
      cases hb : d.1.2 with
      | false =>
        have h1' : (⟨(d.1.1, false), d.2⟩ : Dart H) = d := by ext <;> simp [hb]
        have h2' : (⟨(d.1.1, true), d.2⟩ : Dart H) = Dart.rev d := by ext <;> simp [Dart.rev, hb]
        change S (M.faceOf ⟨(d.1.1, false), d.2⟩) + S (M.faceOf ⟨(d.1.1, true), d.2⟩) = 0
        rw [h1', h2', h1, h2]; exact (by decide : ∀ a : ZMod 2, a + a = 0) _
      | true =>
        have h1' : (⟨(d.1.1, true), d.2⟩ : Dart H) = d := by ext <;> simp [hb]
        have h2' : (⟨(d.1.1, false), d.2⟩ : Dart H) = Dart.rev d := by ext <;> simp [Dart.rev, hb]
        change S (M.faceOf ⟨(d.1.1, false), d.2⟩) + S (M.faceOf ⟨(d.1.1, true), d.2⟩) = 0
        rw [h1', h2', h1, h2]; exact (by decide : ∀ a : ZMod 2, a + a = 0) _
    have hxC'0 : xC' d.edge = 0 := hno_in d h1 h2
    change xC d.edge + xC' d.edge = 0
    rw [hxC0, hxC'0]; simp
  have hS_sm_zero : ∀ f : M.F, S f = s_in → S_sm f = 0 :=
    side_zero_on_other_side M hconn pm hpm n hn uC wC huC_inj hwC_inj hpmC hadj_next
      S S_sm hS s_in f_ub (M.faceOf d₀) hfub hS_sm_ub hfs hno_in_sm
  let S' : M.F → ZMod 2 := fun f ↦ S f + S_sm f
  have hS'_bdry : faceBdryMap M S' = xC' := by
    have hadd : faceBdryMap M S' = faceBdryMap M S + faceBdryMap M S_sm := by
      exact LinearMap.map_add (faceBdryMap M) S S_sm
    rw [hadd, hS, hS_sm_bdry]
    ext e; change xC e + (xC e + xC' e) = xC' e
    have h2 : ∀ a b : ZMod 2, a + (a + b) = b := by decide
    exact h2 _ _
  have hS'_ub : S' f_ub = s_in := by dsimp [S']; rw [hfub, hS_sm_ub, add_zero]
  have hsub : Finset.univ.filter (fun f : M.F ↦ S' f = s_in + 1) ⊆
      Finset.univ.filter (fun f : M.F ↦ S f = s_in + 1) := by
    intro f hf
    rw [Finset.mem_filter] at hf ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hne
    have hsin : S f = s_in := by
      have hz2 : ∀ a b : ZMod 2, a ≠ b + 1 → a = b := by decide
      exact hz2 (S f) s_in hne
    have h0 := hS_sm_zero f hsin
    have heq : S' f = s_in := by dsimp [S']; rw [hsin, h0, add_zero]
    rw [heq] at hf
    exact (by decide : ∀ a : ZMod 2, a ≠ a + 1) s_in hf.2
  have hd0_rev_side : S (M.faceOf (Dart.rev d₀)) = s_in + 1 := by
    have he := congrFun hS d₀.edge
    rw [hd0_off] at he
    have hz2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    cases hb : d₀.1.2 with
    | false =>
      have h1' : (⟨(d₀.1.1, false), d₀.2⟩ : Dart H) = d₀ := by ext <;> simp [hb]
      have h2' : (⟨(d₀.1.1, true), d₀.2⟩ : Dart H) = Dart.rev d₀ := by ext <;> simp [Dart.rev, hb]
      change S (M.faceOf ⟨(d₀.1.1, false), d₀.2⟩) + S (M.faceOf ⟨(d₀.1.1, true), d₀.2⟩) = 0 at he
      rw [h1', h2', hd0_side] at he; exact (hz2 _ _ he).symm
    | true =>
      have h1' : (⟨(d₀.1.1, true), d₀.2⟩ : Dart H) = d₀ := by ext <;> simp [hb]
      have h2' : (⟨(d₀.1.1, false), d₀.2⟩ : Dart H) = Dart.rev d₀ := by ext <;> simp [Dart.rev, hb]
      change S (M.faceOf ⟨(d₀.1.1, false), d₀.2⟩) + S (M.faceOf ⟨(d₀.1.1, true), d₀.2⟩) = 0 at he
      rw [h1', h2', hd0_side] at he; exact hz2 _ _ he
  have hsm_d0 : S_sm (M.faceOf d₀) + S_sm (M.faceOf (Dart.rev d₀)) ≠ 0 := by
    have he := congrFun hS_sm_bdry d₀.edge
    have hxsm1 : x_sm d₀.edge ≠ 0 := by
      change xC d₀.edge + xC' d₀.edge ≠ 0
      dsimp only [xC]; rw [hd0_off, zero_add]; exact hd0_on'
    rw [← he] at hxsm1
    cases hb : d₀.1.2 with
    | false =>
      have h1' : (⟨(d₀.1.1, false), d₀.2⟩ : Dart H) = d₀ := by ext <;> simp [hb]
      have h2' : (⟨(d₀.1.1, true), d₀.2⟩ : Dart H) = Dart.rev d₀ := by ext <;> simp [Dart.rev, hb]
      change S_sm (M.faceOf ⟨(d₀.1.1, false), d₀.2⟩) + S_sm (M.faceOf ⟨(d₀.1.1, true), d₀.2⟩) ≠ 0 at hxsm1
      rwa [h1', h2'] at hxsm1
    | true =>
      have h1' : (⟨(d₀.1.1, true), d₀.2⟩ : Dart H) = d₀ := by ext <;> simp [hb]
      have h2' : (⟨(d₀.1.1, false), d₀.2⟩ : Dart H) = Dart.rev d₀ := by ext <;> simp [Dart.rev, hb]
      change S_sm (M.faceOf ⟨(d₀.1.1, false), d₀.2⟩) + S_sm (M.faceOf ⟨(d₀.1.1, true), d₀.2⟩) ≠ 0 at hxsm1
      rw [h1', h2', add_comm] at hxsm1; exact hxsm1
  have hstrict : Finset.univ.filter (fun f : M.F ↦ S' f = s_in + 1) ⊂
      Finset.univ.filter (fun f : M.F ↦ S f = s_in + 1) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hsub, fun heq ↦ ?_⟩
    have hf1 : S' (M.faceOf d₀) = s_in + 1 := by
      have : M.faceOf d₀ ∈ Finset.univ.filter (fun f : M.F ↦ S' f = s_in + 1) := by
        rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd0_side⟩
      exact (Finset.mem_filter.mp this).2
    have hf2 : S' (M.faceOf (Dart.rev d₀)) = s_in + 1 := by
      have : M.faceOf (Dart.rev d₀) ∈ Finset.univ.filter (fun f : M.F ↦ S' f = s_in + 1) := by
        rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd0_rev_side⟩
      exact (Finset.mem_filter.mp this).2
    dsimp [S'] at hf1 hf2
    rw [hd0_side] at hf1; rw [hd0_rev_side] at hf2
    have hz : ∀ a b : ZMod 2, a + b = a → b = 0 := by decide
    have h1 := hz _ _ hf1; have h2 := hz _ _ hf2
    rw [h1, h2] at hsm_d0; exact hsm_d0 (by decide)
  exact ⟨S', hS'_bdry, hS'_ub, Finset.card_lt_card hstrict⟩

private lemma fin_apply_eq {n : ℕ} {α : Type*} (f : Fin n → α) {a : Fin n} (k : ℕ) (hk : k < n) (h : a.val = k) :
    f a = f ⟨k, hk⟩ := congrArg f (Fin.ext h)

private lemma fin_mk_apply_eq {n : ℕ} {α : Type*} (f : Fin n → α) {x : ℕ} {hx : x < n} (k : ℕ) (hk : k < n) (h : x = k) :
    f ⟨x, hx⟩ = f ⟨k, hk⟩ := congrArg f (Fin.ext h)

/-! ### Theorem 1: not_pfaffian_of_H32h -/

set_option maxHeartbeats 1600000 in
/-- **Elimination of McCuaig's H32h configuration** by strong induction on the number of faces on side s. -/
theorem not_pfaffian_of_H32h
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (h5 : 5 ≤ Fintype.card U) (hpf : HasBipartitePfaffianSigning G) (hadj : G.adj u₀ w₀)
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hHbr : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).IsBrace)
    (M : SphereBipMap (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂))
    (hnc : ∀ d₁ d₀ : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂),
      M.faceOf d₁ = M.faceOf d₀ →
      d₁.tail = Sum.inl ⟨u₁, hdeg.1⟩ →
      d₀.head = Sum.inl ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ → False)
    (c₁ c₂ : U) (D : H32hData G u₀ u₁ u₂ w₀ hdeg c₁ c₂) : False := by
  classical
  let H := bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂
  let v₁ : {u : U // u ≠ u₂} := ⟨u₁, hdeg.1⟩
  let v₀ : {u : U // u ≠ u₂} := ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩
  have hv10 : v₁ ≠ v₀ := fun h ↦ (u0_ne_u1_u2_of_hasDegTwoW hdeg).1 (congrArg Subtype.val h).symm
  have h4 : 4 ≤ Fintype.card {u : U // u ≠ u₂} := by
    rw [Fintype.card_subtype_compl]; simp; omega
  have : Nonempty ({u : U // u ≠ u₂} ⊕ {w : W // w ≠ w₀}) := ⟨Sum.inl v₁⟩
  have : Nonempty M.F := ⟨M.faceOf ⟨((v₁, D.R.pm v₁), false), D.R.hpm v₁⟩⟩
  have hconn : IsBipConnected H := isBipConnected_of_isBrace hHbr h4 D.R.pm D.R.hpm
  have hcolor : ∀ {c₁' c₂' : U}, ((c₁' = u₁ ∧ c₂' = u₂) ∨ (c₁' = u₂ ∧ c₂' = u₁)) →
      ∀ w : {w : W // w ≠ w₀}, H.adj v₁ w → G.adj c₁' w.1 ∨ G.adj c₂' w.1 := by
    intro c₁' c₂' hpair w hw
    have hw' : (deleteEdge G u₀ w₀).adj u₁ w.1 ∨ (deleteEdge G u₀ w₀).adj u₂ w.1 := by
      simpa [H, bicontractW, v₁] using hw
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hw'.imp (fun h ↦ h.1) (fun h ↦ h.1)
    · exact (hw'.imp (fun h ↦ h.1) (fun h ↦ h.1)).symm
  suffices hInd : ∀ N : ℕ, ∀ (c₁ c₂ : U) (D : H32hData G u₀ u₁ u₂ w₀ hdeg c₁ c₂)
      (S : M.F → ZMod 2),
      (∃ (uC : Fin (1 + D.R.P2.length + 1 + D.R.P1.length) → {u : U // u ≠ u₂})
         (wC : Fin (1 + D.R.P2.length + 1 + D.R.P1.length) → {w : W // w ≠ w₀})
         (_huC_inj : Function.Injective uC) (_hwC_inj : Function.Injective wC)
         (hpmC : ∀ r, D.R.pm (uC r) = wC r)
         (hadj_next : ∀ r, H.adj (uC r) (wC ⟨(r.val + 1) % _, Nat.mod_lt _ (by omega)⟩)),
        uC ⟨0, by omega⟩ = v₁ ∧
        uC ⟨1 + D.R.P2.length, by omega⟩ = v₀ ∧
        (∀ i (hi : i < D.R.P2.length), uC ⟨1 + i, by omega⟩ = D.R.P2[i]'hi) ∧
        (∀ j (hj : j < D.R.P1.length), uC ⟨1 + D.R.P2.length + 1 + j, by omega⟩ = D.R.P1[D.R.P1.length - 1 - j]'(by omega)) ∧
        (∀ u, (∃ r, u = uC r) ↔ u = v₁ ∨ u = v₀ ∨ u ∈ D.R.P1 ∨ u ∈ D.R.P2) ∧
        faceBdryMap M S = altCycleVec D.R.pm D.R.hpm _ (by omega) uC wC hpmC hadj_next) →
      (Finset.univ.filter (fun f : M.F ↦
        S f = S (M.faceOf ⟨((D.R.u_b, D.R.pm D.R.u_b), false), D.R.hpm D.R.u_b⟩) + 1)).card = N →
      False by
    obtain ⟨uC, wC, huC_inj, hwC_inj, hpmC, hadj_next, hu0, hut, huP2, huP1, hu_iff⟩ :=
      buildCycle_P1_P2 D.R.pm D.R.hpm v₁ v₀ hv10 D.R.z₁ D.R.z₂ D.R.h02 D.R.h01 D.R.P1 D.R.P2 D.R.hP1 D.R.hP2
        (fun u hu ↦ ⟨(D.R.hav _ (by simp) u hu).1, (D.R.hav _ (by simp) u hu).2.1⟩)
        (fun u hu ↦ ⟨(D.R.hav _ (by simp) u hu).1, (D.R.hav _ (by simp) u hu).2.1⟩)
        (fun u hu ↦ D.R.hdisj 0 1 (by decide) u hu)
    let xC := altCycleVec D.R.pm D.R.hpm _ (by omega) uC wC hpmC hadj_next
    obtain ⟨S, hS, _, _⟩ := sphereBipMap_cycle_separates M hconn xC
      (altCycleVec_mem_cycleSpace D.R.pm D.R.hpm _ (by omega) uC wC hpmC hadj_next)
    exact hInd _ c₁ c₂ D S ⟨uC, wC, huC_inj, hwC_inj, hpmC, hadj_next, hu0, hut, huP2, huP1, hu_iff, hS⟩ rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro c₁ c₂ D S hcyc hN
    rcases hcyc with ⟨uC, wC, huC_inj, hwC_inj, hpmC, hadj_next, hu0, hut, huP2, huP1, hu_iff, hS⟩
    let R := D.R
    let n := 1 + D.R.P2.length + 1 + D.R.P1.length
    let t := 1 + D.R.P2.length
    have hRP1 : R.P1.length = D.R.P1.length := rfl
    have hRP2 : R.P2.length = D.R.P2.length := rfl
    have hn : 2 ≤ n := by omega
    let xC := altCycleVec R.pm R.hpm n hn uC wC hpmC hadj_next
    have hxC_iff : ∀ d : Dart H, xC d.edge ≠ 0 ↔
        ∃ r : Fin n, (d.1.1 = (uC r, wC r)) ∨ (d.1.1 = (uC r, wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) :=
      fun d ↦ altCycleVec_ne_zero_iff R.pm R.hpm n hn uC wC huC_inj hwC_inj hpmC hadj_next d
    have hS_rev : ∀ d : Dart H, xC d.edge = 0 → S (M.faceOf d) = S (M.faceOf (Dart.rev d)) := by
      intro d hd
      have he := congrFun hS d.edge
      dsimp only [xC] at hd; rw [hd] at he
      have hz2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
      cases hb : d.1.2 with
      | false =>
        have h1 : (⟨(d.1.1, false), d.2⟩ : Dart H) = d := by ext <;> simp [hb]
        have h2 : (⟨(d.1.1, true), d.2⟩ : Dart H) = Dart.rev d := by ext <;> simp [Dart.rev, hb]
        change S (M.faceOf ⟨(d.1.1, false), d.2⟩) + S (M.faceOf ⟨(d.1.1, true), d.2⟩) = 0 at he
        rw [h1, h2] at he; exact hz2 _ _ he
      | true =>
        have h1 : (⟨(d.1.1, true), d.2⟩ : Dart H) = d := by ext <;> simp [hb]
        have h2 : (⟨(d.1.1, false), d.2⟩ : Dart H) = Dart.rev d := by ext <;> simp [Dart.rev, hb]
        change S (M.faceOf ⟨(d.1.1, false), d.2⟩) + S (M.faceOf ⟨(d.1.1, true), d.2⟩) = 0 at he
        rw [h1, h2] at he; exact (hz2 _ _ he).symm
    have hS_flip : ∀ d : Dart H, xC d.edge ≠ 0 → S (M.faceOf d) ≠ S (M.faceOf (Dart.rev d)) := by
      intro d hd heq
      have he := congrFun hS d.edge
      apply hd; dsimp only [xC]; rw [← he]
      have hz2 : ∀ a : ZMod 2, a + a = 0 := by decide
      cases hb : d.1.2 with
      | false =>
        have h1 : (⟨(d.1.1, false), d.2⟩ : Dart H) = d := by ext <;> simp [hb]
        have h2 : (⟨(d.1.1, true), d.2⟩ : Dart H) = Dart.rev d := by ext <;> simp [Dart.rev, hb]
        change S (M.faceOf ⟨(d.1.1, false), d.2⟩) + S (M.faceOf ⟨(d.1.1, true), d.2⟩) = 0
        rw [h1, h2, heq]; exact hz2 _
      | true =>
        have h1 : (⟨(d.1.1, true), d.2⟩ : Dart H) = d := by ext <;> simp [hb]
        have h2 : (⟨(d.1.1, false), d.2⟩ : Dart H) = Dart.rev d := by ext <;> simp [Dart.rev, hb]
        change S (M.faceOf ⟨(d.1.1, false), d.2⟩) + S (M.faceOf ⟨(d.1.1, true), d.2⟩) = 0
        rw [h1, h2, heq]; exact hz2 _
    have hS_avoid : ∀ (B : Set ({u : U // u ≠ u₂} ⊕ {w : W // w ≠ w₀})),
        (∀ d : Dart H, xC d.edge ≠ 0 → d.tail ∈ B) →
        ∀ {a b}, BipReachAvoiding H B a b →
        ∀ d₁ d₂ : Dart H, d₁.tail = a → d₂.tail = b → S (M.faceOf d₁) = S (M.faceOf d₂) := by
      obtain ⟨S₀, hS₀, _, hS₀_av⟩ := sphereBipMap_cycle_separates M hconn xC
        (altCycleVec_mem_cycleSpace R.pm R.hpm n hn uC wC hpmC hadj_next)
      have hdiff_zero : faceBdryMap M (S - S₀) = 0 := by rw [map_sub, hS, hS₀, sub_self]
      have hconst : ∀ f₁ f₂ : M.F, S f₁ - S₀ f₁ = S f₂ - S₀ f₂ :=
        ker_faceBdryMap_const M hconn (S - S₀) hdiff_zero
      intro B hB a b hr d₁ d₂ hd1 hd2
      have h0 := hS₀_av B hB hr d₁ d₂ hd1 hd2
      have hc := hconst (M.faceOf d₁) (M.faceOf d₂)
      rw [h0] at hc
      exact sub_left_inj.mp hc
    let d_ub : Dart H := ⟨((R.u_b, R.pm R.u_b), false), R.hpm R.u_b⟩
    let s_in : ZMod 2 := S (M.faceOf d_ub)
    let s : ZMod 2 := s_in + 1
    have hs_ne : s ≠ s_in := by dsimp [s]; exact (by decide : ∀ a : ZMod 2, a + 1 ≠ a) s_in
    -- u_b, Pmid, Lu1, Lu2, Q all avoid C and lie on side s_in
    have hub_notC : ∀ r : Fin n, R.u_b ≠ uC r := fun r heq ↦ by
      rcases (hu_iff R.u_b).mp ⟨r, heq⟩ with h | h | h | h
      · exact R.hub1 h
      · exact R.hub0 h
      · exact (R.hav R.P1 (by simp) _ h).2.2 rfl
      · exact (R.hav R.P2 (by simp) _ h).2.2 rfl
    have hPmid_notC : ∀ u ∈ R.Pmid, ∀ r : Fin n, u ≠ uC r := fun u hu r heq ↦ by
      rcases (hu_iff u).mp ⟨r, heq⟩ with h | h | h | h
      · exact (R.hav _ (by simp) u hu).2.1 h
      · exact (R.hav _ (by simp) u hu).1 h
      · exact R.hdisj 4 0 (by decide) u hu h
      · exact R.hdisj 4 1 (by decide) u hu h
    have hLu1_notC : ∀ u ∈ R.Lu1, ∀ r : Fin n, u ≠ uC r := fun u hu r heq ↦ by
      rcases (hu_iff u).mp ⟨r, heq⟩ with h | h | h | h
      · exact (R.hav _ (by simp) u hu).2.1 h
      · exact (R.hav _ (by simp) u hu).1 h
      · exact R.hdisj 2 0 (by decide) u hu h
      · exact R.hdisj 2 1 (by decide) u hu h
    have hLu2_notC : ∀ u ∈ R.Lu2, ∀ r : Fin n, u ≠ uC r := fun u hu r heq ↦ by
      rcases (hu_iff u).mp ⟨r, heq⟩ with h | h | h | h
      · exact (R.hav _ (by simp) u hu).2.1 h
      · exact (R.hav _ (by simp) u hu).1 h
      · exact R.hdisj 3 0 (by decide) u hu h
      · exact R.hdisj 3 1 (by decide) u hu h
    have hQ_notC : ∀ u ∈ D.Q, ∀ r : Fin n, u ≠ uC r := fun u hu r heq ↦ by
      rcases (hu_iff u).mp ⟨r, heq⟩ with h | h | h | h
      · exact (D.hQ_av u hu).1 h
      · exact (D.hQ_av u hu).2.1 h
      · exact D.hQP1 u hu h
      · exact D.hQP2 u hu h
    let VC : Set ({u : U // u ≠ u₂} ⊕ {w : W // w ≠ w₀}) :=
      { v | (∃ r : Fin n, v = Sum.inl (uC r)) ∨ (∃ r : Fin n, v = Sum.inr (wC r)) }
    have hVC_cover : ∀ d : Dart H, xC d.edge ≠ 0 → d.tail ∈ VC := fun d hd ↦ by
      rcases (hxC_iff d).mp hd with ⟨r, h | h⟩ <;>
      · rcases hd0 : d with ⟨⟨⟨u, w⟩, b⟩, _⟩
        rw [hd0] at h; dsimp at h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        cases b
        · exact Or.inl ⟨r, rfl⟩
        · exact Or.inr ⟨_, rfl⟩
    have hub_side : ∀ d : Dart H, d.tail = Sum.inl R.u_b → S (M.faceOf d) = s_in := fun d hd ↦ by
      have hnot : Sum.inl R.u_b ∉ VC := by
        rintro (⟨r, h⟩ | ⟨_, h⟩)
        · exact hub_notC r (Sum.inl.inj h)
        · exact Sum.inl_ne_inr h
      exact hS_avoid VC hVC_cover (BipReachAvoiding.refl hnot) d d_ub hd rfl
    have hPmid_side : ∀ u ∈ R.Pmid, ∀ d : Dart H, d.tail = Sum.inl u → S (M.faceOf d) = s_in :=
      altChain_to_pm_side_eq M R.pm R.hpm n hn uC wC hpmC xC hxC_iff S hS_avoid R.hPmid hub_notC hPmid_notC s_in hub_side
    have hLu1_side : ∀ u ∈ R.Lu1, ∀ d : Dart H, d.tail = Sum.inl u → S (M.faceOf d) = s_in :=
      altChain_from_u_side_eq M R.pm R.hpm n hn uC wC hpmC xC hxC_iff S hS_avoid R.hLu1 hub_notC hLu1_notC s_in hub_side
    have hLu2_side : ∀ u ∈ R.Lu2, ∀ d : Dart H, d.tail = Sum.inl u → S (M.faceOf d) = s_in :=
      altChain_from_u_side_eq M R.pm R.hpm n hn uC wC hpmC xC hxC_iff S hS_avoid R.hLu2 hub_notC hLu2_notC s_in hub_side
    have hxq_notC : ∀ r : Fin n, D.x_q ≠ uC r := fun r ↦ by
      rcases D.hx_q with h | heq
      · exact hPmid_notC D.x_q h r
      · rw [heq]; exact hub_notC r
    have hxq_side : ∀ d : Dart H, d.tail = Sum.inl D.x_q → S (M.faceOf d) = s_in := fun d hd ↦ by
      rcases D.hx_q with h | heq
      · exact hPmid_side D.x_q h d hd
      · rw [heq] at hd; exact hub_side d hd
    have hQ_side : ∀ u ∈ D.Q, ∀ d : Dart H, d.tail = Sum.inl u → S (M.faceOf d) = s_in :=
      altChain_to_pm_side_eq M R.pm R.hpm n hn uC wC hpmC xC hxC_iff S hS_avoid D.hQ hxq_notC hQ_notC s_in hxq_side
    -- Helper: splice D.Q + suffix of R.Pmid to get a color-c2 AltChain from v₁ to pm u_b
    have hQ_Pmid : ∃ Pmid' : List {u : U // u ≠ u₂},
        AltChain H R.pm v₁ (R.pm R.u_b) Pmid' ∧
        feW R.pm (R.pm R.u_b) Pmid' = feW R.pm (R.pm D.x_q) D.Q ∧
        (∀ u ∈ Pmid', u ∈ D.Q ∨ u ∈ R.Pmid) := by
      rcases D.hx_q with hxm | heq
      · obtain ⟨m, hm, hget⟩ := List.getElem_of_mem hxm
        have hQ' : AltChain H R.pm v₁ (R.pm (R.Pmid[m]'hm)) D.Q := hget ▸ D.hQ
        obtain ⟨hac, hfe⟩ := altChain_splice_suffix hm hQ' R.hPmid
          (fun u hu hm' ↦ D.hQPm u hu (List.mem_of_mem_drop hm'))
        refine ⟨D.Q ++ R.Pmid.drop m, hac, ?_, fun u hu ↦ (List.mem_append.mp hu).imp id List.mem_of_mem_drop⟩
        rw [hfe, hget]
      · exact ⟨D.Q, heq ▸ D.hQ, by rw [heq], fun u hu ↦ Or.inl hu⟩
    -- Main case split: does v₁ have a dart off C on side s?
    by_cases hv1_dart : ∃ d₀ : Dart H, d₀.tail = Sum.inl v₁ ∧ xC d₀.edge = 0 ∧ S (M.faceOf d₀) = s
    · rcases hv1_dart with ⟨d₀, hd0_tail, hd0_out, hd0_side⟩
      obtain ⟨k, L, hk1, hL, hL_fe, hL_notC, hL_side⟩ :=
        exists_altChain_to_cycle_of_dart hHbr h4 M R.pm R.hpm n hn uC wC huC_inj hpmC xC hxC_iff S hS_rev hS_avoid s
          d₀ (by rw [hu0]; exact hd0_tail) hd0_out hd0_side
      have hL : AltChain H R.pm v₁ (wC k) L := by rwa [← hu0]
      have hL_av : ∀ u ∈ L, u ≠ v₀ ∧ u ≠ v₁ ∧ u ≠ R.u_b := fun u hu ↦ by
        refine ⟨fun h ↦ hL_notC u hu ⟨t, by omega⟩ (h.trans hut.symm),
                fun h ↦ hL_notC u hu ⟨0, by omega⟩ (h.trans hu0.symm), fun h ↦ ?_⟩
        subst h
        have h1 := hL_side R.u_b hu d_ub rfl
        exact hs_ne h1.symm
      have hL_disj_s_in : ∀ u ∈ L, u ∉ R.Pmid ∧ u ∉ R.Lu1 ∧ u ∉ R.Lu2 ∧ u ∉ D.Q := fun u hu ↦ by
        let du : Dart H := ⟨((u, R.pm u), false), R.hpm u⟩
        have hsu : S (M.faceOf du) = s := hL_side u hu du rfl
        refine ⟨fun h ↦ hs_ne (hsu.symm.trans (hPmid_side u h du rfl)),
                fun h ↦ hs_ne (hsu.symm.trans (hLu1_side u h du rfl)),
                fun h ↦ hs_ne (hsu.symm.trans (hLu2_side u h du rfl)),
                fun h ↦ hs_ne (hsu.symm.trans (hQ_side u h du rfl))⟩
      have hL_disj_P1 : ∀ u ∈ L, u ∉ R.P1 := fun u hu hp ↦ by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
        exact hL_notC _ hu ⟨t + 1 + (R.P1.length - 1 - j), by omega⟩
          (by rw [huP1 (R.P1.length - 1 - j) (by omega)]; exact getElem_eq_of_idx_eq4 R.P1 hj (by omega) (by omega))
      have hL_disj_P2 : ∀ u ∈ L, u ∉ R.P2 := fun u hu hp ↦ by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
        exact hL_notC _ hu ⟨1 + i, by omega⟩ (huP2 i hi).symm
      have hd0_adj : H.adj v₁ d₀.1.1.2 := by
        rcases d₀ with ⟨⟨⟨u, w⟩, b⟩, had⟩
        cases b
        · have := Sum.inl.inj hd0_tail; subst this; exact had
        · exact nomatch hd0_tail
      -- Split on whether k lands on P2 ∪ {v₀} (k.val ≤ t) or on P1 (t < k.val)
      by_cases hkt : k.val ≤ t
      · -- Subcase 1a: splice L with suffix of P2 to get P2'
        have hP2'_ex : ∃ P2' : List {u : U // u ≠ u₂},
            AltChain H R.pm v₁ R.z₂ P2' ∧
            feW R.pm R.z₂ P2' = d₀.1.1.2 ∧
            (∀ u ∈ P2', u ∈ L ∨ u ∈ R.P2) ∧
            (∀ i (hi : i + 1 < P2'.length),
              P2'[i]'(by omega) ∈ L ∨ P2'[i + 1]'hi ∈ L ∨
              ∃ (j : ℕ) (hj : j + 1 < R.P2.length), P2'[i]'(by omega) = R.P2[j]'(by omega) ∧ P2'[i + 1]'hi = R.P2[j + 1]'hj) ∧
            (∀ (hpos : 0 < P2'.length), P2'[0]'hpos ∈ L ∨ (L = [] ∧ ∃ (j : ℕ) (hj : j < R.P2.length), P2'[0]'hpos = R.P2[j]'hj ∧ d₀.1.1.2 = R.pm (R.P2[j]'hj))) ∧
            (∀ (hpos : 0 < P2'.length), P2'[P2'.length - 1]'(by omega) ∈ L ∨
              ∃ (hp2 : 0 < R.P2.length), P2'[P2'.length - 1]'(by omega) = R.P2[R.P2.length - 1]'(by omega)) := by
          by_cases hkeq : k.val = t
          · have hwk : wC k = R.z₂ := by
              rw [← hpmC k, show k = ⟨t, by omega⟩ from Fin.ext hkeq, hut, R.h02]
            refine ⟨L, hwk ▸ hL, by rw [← hwk]; exact hL_fe, fun u hu ↦ Or.inl hu,
              fun i hi ↦ Or.inl (List.getElem_mem _), fun hpos ↦ Or.inl (List.getElem_mem _),
              fun hpos ↦ Or.inl (List.getElem_mem _)⟩
          · have hm : k.val - 1 < R.P2.length := by omega
            have huk : uC k = R.P2[k.val - 1]'hm := by
              rw [fin_apply_eq uC (1 + (k.val - 1)) (by omega) (by omega), huP2 (k.val - 1) hm]
            have hwk : wC k = R.pm (R.P2[k.val - 1]'hm) := by rw [← hpmC k, huk]
            obtain ⟨hac, hfe⟩ := altChain_splice_suffix hm (hwk ▸ hL) R.hP2
              (fun u hu hm' ↦ hL_disj_P2 u hu (List.mem_of_mem_drop hm'))
            refine ⟨L ++ R.P2.drop (k.val - 1), hac, by rw [hfe, ← hwk]; exact hL_fe,
              fun u hu ↦ (List.mem_append.mp hu).imp id List.mem_of_mem_drop, ?_, ?_, ?_⟩
            · intro i hi
              by_cases hiL : i < L.length
              · left; rw [List.getElem_append_left hiL]; exact List.getElem_mem _
              · right; right
                have hj : (k.val - 1) + (i - L.length) + 1 < R.P2.length := by simp at hi; omega
                refine ⟨(k.val - 1) + (i - L.length), hj, ?_, ?_⟩
                · rw [List.getElem_append_right (by omega), List.getElem_drop]
                · rw [List.getElem_append_right (by omega), List.getElem_drop]
                  exact getElem_eq_of_idx_eq4 R.P2 (by simp at hi; omega) hj (by omega)
            · intro hpos
              by_cases hL0 : 0 < L.length
              · left; rw [List.getElem_append_left hL0]; exact List.getElem_mem _
              · right
                have hnil : L = [] := List.eq_nil_of_length_eq_zero (by omega)
                refine ⟨hnil, k.val - 1, hm, ?_, ?_⟩
                · simp [hnil]
                · rw [← hL_fe, hnil]; simp [feW, hwk]
            · intro hpos
              right
              have hdp_pos : 0 < (R.P2.drop (k.val - 1)).length := by simp; omega
              refine ⟨by omega, ?_⟩
              rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
              exact getElem_eq_of_idx_eq4 R.P2 (by simp; omega) (by omega) (by simp; omega)
        rcases hP2'_ex with ⟨P2', hP2', hP2'_fe, hP2'_mem, hP2'_step, hP2'_hd, hP2'_last⟩
        rcases hcolor D.hc_pair d₀.1.1.2 hd0_adj with hc1_d0 | hc2_d0
        · -- Color c₁: replace P2 by P2' AND Pmid by Pmid' (color c₂) → RawH32A_c112!
          rcases hQ_Pmid with ⟨Pmid', hPmid', hPmid'_fe, hPmid'_mem⟩
          let R' : RawH32A H v₁ v₀ :=
            { pm := R.pm, hpm := R.hpm, u_b := R.u_b, hub0 := R.hub0, hub1 := R.hub1
              z₁ := R.z₁, z₂ := R.z₂, hz12 := R.hz12, h02 := R.h02, h01 := R.h01
              P1 := R.P1, P2 := P2', Lu1 := R.Lu1, Lu2 := R.Lu2, Pmid := Pmid'
              hP1 := R.hP1, hP2 := hP2', hLu1 := R.hLu1, hLu2 := R.hLu2, hPmid := hPmid'
              hav := fun A hA u hu ↦ by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
                rcases hA with rfl | rfl | rfl | rfl | rfl
                · exact R.hav _ (by simp) u hu
                · rcases hP2'_mem u hu with h | h
                  · exact hL_av u h
                  · exact R.hav _ (by simp) u h
                · exact R.hav _ (by simp) u hu
                · exact R.hav _ (by simp) u hu
                · rcases hPmid'_mem u hu with h | h
                  · exact ⟨(D.hQ_av u h).2.1, (D.hQ_av u h).1, (D.hQ_av u h).2.2⟩
                  · exact R.hav _ (by simp) u h
              hdisj := fun a b hab u hu ↦ by
                have hP2'_vs_P1 : ∀ x ∈ P2', x ∉ R.P1 := fun x hx ↦
                  (hP2'_mem x hx).elim (hL_disj_P1 x) (R.hdisj 1 0 (by decide) x)
                have hP2'_vs_Lu1 : ∀ x ∈ P2', x ∉ R.Lu1 := fun x hx ↦
                  (hP2'_mem x hx).elim (fun h ↦ (hL_disj_s_in x h).2.1) (R.hdisj 1 2 (by decide) x)
                have hP2'_vs_Lu2 : ∀ x ∈ P2', x ∉ R.Lu2 := fun x hx ↦
                  (hP2'_mem x hx).elim (fun h ↦ (hL_disj_s_in x h).2.2.1) (R.hdisj 1 3 (by decide) x)
                have hP2'_vs_Pmid' : ∀ x ∈ P2', x ∉ Pmid' := fun x hx hm ↦ by
                  rcases hP2'_mem x hx with h1 | h1 <;> rcases hPmid'_mem x hm with h2 | h2
                  · exact (hL_disj_s_in x h1).2.2.2 h2
                  · exact (hL_disj_s_in x h1).1 h2
                  · exact D.hQP2 x h2 h1
                  · exact R.hdisj 1 4 (by decide) x h1 h2
                have hPmid'_vs_P1 : ∀ x ∈ Pmid', x ∉ R.P1 := fun x hx ↦
                  (hPmid'_mem x hx).elim (D.hQP1 x) (R.hdisj 4 0 (by decide) x)
                have hPmid'_vs_Lu1 : ∀ x ∈ Pmid', x ∉ R.Lu1 := fun x hx ↦
                  (hPmid'_mem x hx).elim (D.hQLu1 x) (R.hdisj 4 2 (by decide) x)
                have hPmid'_vs_Lu2 : ∀ x ∈ Pmid', x ∉ R.Lu2 := fun x hx ↦
                  (hPmid'_mem x hx).elim (D.hQLu2 x) (R.hdisj 4 3 (by decide) x)
                fin_cases a <;> fin_cases b <;> dsimp at hu ⊢
                all_goals first
                  | exact absurd rfl hab
                  | exact hP2'_vs_P1 u hu | exact fun h ↦ hP2'_vs_P1 u h hu
                  | exact hP2'_vs_Lu1 u hu | exact fun h ↦ hP2'_vs_Lu1 u h hu
                  | exact hP2'_vs_Lu2 u hu | exact fun h ↦ hP2'_vs_Lu2 u h hu
                  | exact hP2'_vs_Pmid' u hu | exact fun h ↦ hP2'_vs_Pmid' u h hu
                  | exact hPmid'_vs_P1 u hu | exact fun h ↦ hPmid'_vs_P1 u h hu
                  | exact hPmid'_vs_Lu1 u hu | exact fun h ↦ hPmid'_vs_Lu1 u h hu
                  | exact hPmid'_vs_Lu2 u hu | exact fun h ↦ hPmid'_vs_Lu2 u h hu
                  | exact R.hdisj 0 2 (by decide) u hu | exact R.hdisj 2 0 (by decide) u hu
                  | exact R.hdisj 0 3 (by decide) u hu | exact R.hdisj 3 0 (by decide) u hu
                  | exact R.hdisj 2 3 (by decide) u hu | exact R.hdisj 3 2 (by decide) u hu }
          exact not_pfaffian_of_RawH32A_c112 hpf hadj hdeg D.hc_pair R' D.hc1
            (by dsimp [R']; rw [hP2'_fe]; exact hc1_d0)
            (by dsimp [R']; rw [hPmid'_fe]; exact D.hcQ)
        · -- Color c₂: replace P2 by P2' → new H32hData D' with strictly smaller N!
          have hQ_ne2' : feW R.pm (R.pm D.x_q) D.Q ≠ feW R.pm R.z₂ P2' := by
            rw [hP2'_fe]; intro heq
            -- feW R.pm (R.pm D.x_q) D.Q is pm y for some y ∈ D.Q ∪ {D.x_q}, all on side s_in!
            have hQ_w_side : ∃ y : {u : U // u ≠ u₂}, R.pm y = d₀.1.1.2 ∧
                (∀ d : Dart H, d.tail = Sum.inl y → S (M.faceOf d) = s_in) ∧ (∀ r : Fin n, y ≠ uC r) := by
              cases hq : D.Q with
              | nil =>
                rw [hq] at heq; simp only [feW] at heq
                exact ⟨D.x_q, heq, hxq_side, hxq_notC⟩
              | cons q0 qs =>
                rw [hq] at heq; simp only [feW] at heq
                exact ⟨q0, heq, hQ_side q0 (by rw [hq]; simp), hQ_notC q0 (by rw [hq]; simp)⟩
            rcases hQ_w_side with ⟨y, hpmy, hy_side, hy_notC⟩
            have hnot_w : Sum.inr (R.pm y) ∉ VC := by
              rintro (⟨_, h⟩ | ⟨r, h⟩)
              · exact Sum.inr_ne_inl h
              · exact hy_notC r (R.pm.injective ((Sum.inr.inj h).trans (hpmC r).symm))
            have hnot_u : Sum.inl y ∉ VC := by
              rintro (⟨r, h⟩ | ⟨_, h⟩)
              · exact hy_notC r (Sum.inl.inj h)
              · exact Sum.inl_ne_inr h
            have hreach : BipReachAvoiding H VC (Sum.inl y) (Sum.inr (R.pm y)) :=
              BipReachAvoiding.stepU (BipReachAvoiding.refl hnot_u) (R.hpm y) hnot_w
            let dy : Dart H := ⟨((y, R.pm y), false), R.hpm y⟩
            have hd0_rev_tail : (Dart.rev d₀).tail = Sum.inr (R.pm y) := by
              rw [hpmy]
              rcases d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
              cases b
              · rfl
              · exact nomatch hd0_tail
            have h1 := hS_avoid VC hVC_cover hreach dy (Dart.rev d₀) rfl hd0_rev_tail
            have h2 := hy_side dy rfl
            have h3 := hS_rev d₀ hd0_out
            exact hs_ne (hd0_side.symm.trans (h3.trans (h1.symm.trans h2)))
          let R' : RawH32A H v₁ v₀ :=
            { pm := R.pm, hpm := R.hpm, u_b := R.u_b, hub0 := R.hub0, hub1 := R.hub1
              z₁ := R.z₁, z₂ := R.z₂, hz12 := R.hz12, h02 := R.h02, h01 := R.h01
              P1 := R.P1, P2 := P2', Lu1 := R.Lu1, Lu2 := R.Lu2, Pmid := R.Pmid
              hP1 := R.hP1, hP2 := hP2', hLu1 := R.hLu1, hLu2 := R.hLu2, hPmid := R.hPmid
              hav := fun A hA u hu ↦ by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
                rcases hA with rfl | rfl | rfl | rfl | rfl
                · exact R.hav _ (by simp) u hu
                · exact (hP2'_mem u hu).elim (hL_av u) (R.hav _ (by simp) u)
                · exact R.hav _ (by simp) u hu
                · exact R.hav _ (by simp) u hu
                · exact R.hav _ (by simp) u hu
              hdisj := fun a b hab u hu ↦ by
                have hP2'_vs_P1 : ∀ x ∈ P2', x ∉ R.P1 := fun x hx ↦
                  (hP2'_mem x hx).elim (hL_disj_P1 x) (R.hdisj 1 0 (by decide) x)
                have hP2'_vs_Lu1 : ∀ x ∈ P2', x ∉ R.Lu1 := fun x hx ↦
                  (hP2'_mem x hx).elim (fun h ↦ (hL_disj_s_in x h).2.1) (R.hdisj 1 2 (by decide) x)
                have hP2'_vs_Lu2 : ∀ x ∈ P2', x ∉ R.Lu2 := fun x hx ↦
                  (hP2'_mem x hx).elim (fun h ↦ (hL_disj_s_in x h).2.2.1) (R.hdisj 1 3 (by decide) x)
                have hP2'_vs_Pmid : ∀ x ∈ P2', x ∉ R.Pmid := fun x hx ↦
                  (hP2'_mem x hx).elim (fun h ↦ (hL_disj_s_in x h).1) (R.hdisj 1 4 (by decide) x)
                fin_cases a <;> fin_cases b <;> dsimp at hu ⊢
                all_goals first
                  | exact absurd rfl hab
                  | exact hP2'_vs_P1 u hu | exact fun h ↦ hP2'_vs_P1 u h hu
                  | exact hP2'_vs_Lu1 u hu | exact fun h ↦ hP2'_vs_Lu1 u h hu
                  | exact hP2'_vs_Lu2 u hu | exact fun h ↦ hP2'_vs_Lu2 u h hu
                  | exact hP2'_vs_Pmid u hu | exact fun h ↦ hP2'_vs_Pmid u h hu
                  | exact R.hdisj 0 2 (by decide) u hu | exact R.hdisj 2 0 (by decide) u hu
                  | exact R.hdisj 0 3 (by decide) u hu | exact R.hdisj 3 0 (by decide) u hu
                  | exact R.hdisj 0 4 (by decide) u hu | exact R.hdisj 4 0 (by decide) u hu
                  | exact R.hdisj 2 3 (by decide) u hu | exact R.hdisj 3 2 (by decide) u hu
                  | exact R.hdisj 2 4 (by decide) u hu | exact R.hdisj 4 2 (by decide) u hu
                  | exact R.hdisj 3 4 (by decide) u hu | exact R.hdisj 4 3 (by decide) u hu }
          let D' : H32hData G u₀ u₁ u₂ w₀ hdeg c₁ c₂ :=
            { hc_pair := D.hc_pair, R := R', hc1 := D.hc1, hc2 := by dsimp [R']; rw [hP2'_fe]; exact hc2_d0
              hcM := D.hcM, x_q := D.x_q, hx_q := D.hx_q, Q := D.Q, hQ := D.hQ, hcQ := D.hcQ
              hQ_ne2 := hQ_ne2', hQ_av := D.hQ_av, hQP1 := D.hQP1
              hQP2 := fun u hu hp ↦ (hP2'_mem u hp).elim (fun hl ↦ (hL_disj_s_in u hl).2.2.2 hu) (D.hQP2 u hu)
              hQPm := D.hQPm, hQLu1 := D.hQLu1, hQLu2 := D.hQLu2 }
          obtain ⟨uC', wC', huC'_inj, hwC'_inj, hpmC', hadj_next', hu0', hut', huP2', huP1', hu_iff'⟩ :=
            buildCycle_P1_P2 R.pm R.hpm v₁ v₀ hv10 R.z₁ R.z₂ R.h02 R.h01 R.P1 P2' R.hP1 hP2'
              (fun u hu ↦ ⟨(R.hav R.P1 (by simp) u hu).1, (R.hav R.P1 (by simp) u hu).2.1⟩)
              (fun u hu ↦ ⟨(R'.hav P2' (by simp [R']) u hu).1, (R'.hav P2' (by simp [R']) u hu).2.1⟩)
              (fun u hu ↦ R'.hdisj 0 1 (by decide) u hu)
          let xC' := altCycleVec R.pm R.hpm _ (by omega) uC' wC' hpmC' hadj_next'
          have hxC'_iff := fun d ↦ altCycleVec_ne_zero_iff R.pm R.hpm _ (by omega) uC' wC' huC'_inj hwC'_inj hpmC' hadj_next' d
          have hd0_on' : xC' d₀.edge ≠ 0 := by
            rw [hxC'_iff]
            refine ⟨⟨0, by omega⟩, Or.inr ?_⟩
            have hd0_u : d₀.1.1.1 = v₁ := by
              rcases hd0_eq : d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩; rw [hd0_eq] at hd0_tail; cases b
              · exact Sum.inl.inj hd0_tail
              · exact nomatch hd0_tail
            apply Prod.ext
            · rw [hd0_u, hu0']
            · rw [← hpmC']
              by_cases hp2' : P2'.length = 0
              · have h1 : (0 + 1) % (1 + P2'.length + 1 + R.P1.length) = 1 + P2'.length := by
                  rw [Nat.mod_eq_of_lt (by omega)]; omega
                rw [fin_mk_apply_eq uC' (1 + P2'.length) (by omega) h1, hut', R.h02]
                have hnil : P2' = [] := List.eq_nil_of_length_eq_zero hp2'
                exact (by rw [← hP2'_fe, hnil]; rfl : d₀.1.1.2 = R.z₂)
              · have h1 : (0 + 1) % (1 + P2'.length + 1 + R.P1.length) = 1 + 0 := by
                  rw [Nat.mod_eq_of_lt (by omega)]
                rw [fin_mk_apply_eq uC' (1 + 0) (by omega) h1, huP2' 0 (by omega)]
                rw [← hP2'_fe, feW_eq_of_pos R.pm R.z₂ P2' (by omega)]
          -- Every edge of xC' is either in xC or has an endpoint in L (side s) or is d₀.edge (side s)
          have hno_in : ∀ d : Dart H, S (M.faceOf d) = s_in → S (M.faceOf (Dart.rev d)) = s_in → xC' d.edge = 0 := by
            intro d h1 h2
            by_contra hne
            have hnot_xC : xC d.edge = 0 := by
              by_contra hxc; exact hS_flip d hxc (h1.trans h2.symm)
            have hnot_uL : d.1.1.1 ∉ L := fun hL_mem ↦ by
              let dd : Dart H := ⟨(d.1.1, false), d.2⟩
              have hsd : S (M.faceOf dd) = s := hL_side d.1.1.1 hL_mem dd rfl
              cases hb : d.1.2 with
              | false =>
                have : dd = d := by ext <;> simp [dd, hb]
                rw [this, h1] at hsd; exact hs_ne hsd.symm
              | true =>
                have : dd = Dart.rev d := by ext <;> simp [dd, Dart.rev, hb]
                rw [this, h2] at hsd; exact hs_ne hsd.symm
            have hnot_wL : ∀ u ∈ L, d.1.1.2 ≠ R.pm u := fun u hu hweq ↦ by
              have hnot_u : Sum.inl u ∉ VC := by
                rintro (⟨r, h⟩ | ⟨_, h⟩)
                · exact hL_notC u hu r (Sum.inl.inj h)
                · exact Sum.inl_ne_inr h
              have hnot_w : Sum.inr (R.pm u) ∉ VC := by
                rintro (⟨_, h⟩ | ⟨r, h⟩)
                · exact Sum.inr_ne_inl h
                · exact hL_notC u hu r (R.pm.injective ((Sum.inr.inj h).trans (hpmC r).symm))
              let du : Dart H := ⟨((u, R.pm u), false), R.hpm u⟩
              let dd : Dart H := ⟨(d.1.1, true), d.2⟩
              have hreach : BipReachAvoiding H VC (Sum.inl u) (Sum.inr (R.pm u)) :=
                BipReachAvoiding.stepU (BipReachAvoiding.refl hnot_u) (R.hpm u) hnot_w
              have hsd : S (M.faceOf dd) = s :=
                (hS_avoid VC hVC_cover hreach du dd rfl (by simp [dd, Dart.tail, hweq])).symm.trans (hL_side u hu du rfl)
              cases hb : d.1.2 with
              | false =>
                have : dd = Dart.rev d := by ext <;> simp [dd, Dart.rev, hb]
                rw [this, h2] at hsd; exact hs_ne hsd.symm
              | true =>
                have : dd = d := by ext <;> simp [dd, hb]
                rw [this, h1] at hsd; exact hs_ne hsd.symm
            have hnot_d0 : d.1.1 ≠ d₀.1.1 := fun heq ↦ by
              have hd_e : d.edge = d₀.edge := Subtype.ext heq
              cases hb1 : d.1.2 <;> cases hb2 : d₀.1.2
              · have : d = d₀ := by ext <;> simp [hb1, hb2, heq]
                rw [this, hd0_side] at h1; exact hs_ne h1
              · have : d = Dart.rev d₀ := by ext <;> simp [Dart.rev, hb1, hb2, heq]
                rw [this, ← hS_rev d₀ hd0_out, hd0_side] at h1; exact hs_ne h1
              · have : Dart.rev d = d₀ := by ext <;> simp [Dart.rev, hb1, hb2, heq]
                rw [this, hd0_side] at h2; exact hs_ne h2
              · have : d = d₀ := by ext <;> simp [hb1, hb2, heq]
                rw [this, hd0_side] at h1; exact hs_ne h1
            have hd0_pair : d₀.1.1 = (v₁, d₀.1.1.2) := by
              rcases hd0_eq : d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩; rw [hd0_eq] at hd0_tail; cases b
              · exact Prod.ext (Sum.inl.inj hd0_tail) rfl
              · exact nomatch hd0_tail
            -- Now show d.1.1 ∈ xC', which forces d.1.1 ∈ xC (contradicting hnot_xC)!
            rcases (hxC'_iff d).mp hne with ⟨r, hpair | hpair⟩
            · -- Matched edge (uC' r, pm (uC' r)): since uC' r ∉ L, uC' r ∈ {v₁, v₀} ∪ P1 ∪ P2 → in xC!
              have hu_in : ∃ r₀ : Fin n, uC' r = uC r₀ := by
                rw [hu_iff]
                rcases (hu_iff' (uC' r)).mp ⟨r, rfl⟩ with h | h | h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inl h))
                · rcases hP2'_mem _ h with hL_m | hP2_m
                  · exact absurd (by rw [hpair]; exact hL_m) hnot_uL
                  · exact Or.inr (Or.inr (Or.inr hP2_m))
              rcases hu_in with ⟨r₀, hr₀⟩
              have hx1 : xC d.edge ≠ 0 := (hxC_iff d).mpr ⟨r₀, Or.inl (by rw [hpair, ← hpmC', hr₀, hpmC])⟩
              exact hx1 hnot_xC
            · -- Unmatched edge (uC' r, pm (uC' (r+1))): check where r lies
              let t' := 1 + P2'.length
              let n' := 1 + P2'.length + 1 + R.P1.length
              by_cases hr0 : r.val = 0
              · -- (v₁, feW P2') = d₀.1.1!
                apply hnot_d0; rw [hpair, hd0_pair]
                apply Prod.ext
                · rw [fin_apply_eq uC' 0 (by omega) hr0, hu0']
                · rw [← hpmC']
                  by_cases hp2' : P2'.length = 0
                  · have h1' : (r.val + 1) % n' = t' := by rw [hr0, Nat.mod_eq_of_lt (by omega)]; dsimp [t']; omega
                    rw [fin_mk_apply_eq uC' t' (by omega) h1', hut', R.h02]
                    have hnil : P2' = [] := List.eq_nil_of_length_eq_zero hp2'
                    rw [← hP2'_fe, hnil]; rfl
                  · have h1' : (r.val + 1) % n' = 1 + 0 := by rw [hr0, Nat.mod_eq_of_lt (by omega)]
                    rw [fin_mk_apply_eq uC' (1 + 0) (by omega) h1', huP2' 0 (by omega)]
                    rw [← hP2'_fe, feW_eq_of_pos R.pm R.z₂ P2' (by omega)]
              · by_cases hr2 : r.val < t'
                · let i := r.val - 1
                  have hi : i < P2'.length := by omega
                  have hur : uC' r = P2'[i]'hi := by
                    rw [fin_apply_eq uC' (1 + i) (by omega) (by omega), huP2' i hi]
                  by_cases hlast : i + 1 = P2'.length
                  · have h1' : (r.val + 1) % n' = t' := by rw [Nat.mod_eq_of_lt (by omega)]; omega
                    have hwn : wC' ⟨(r.val + 1) % n', Nat.mod_lt _ (by omega)⟩ = R.z₂ := by
                      rw [← hpmC', fin_mk_apply_eq uC' t' (by omega) h1', hut', R.h02]
                    rcases hP2'_last (by omega) with hL_m | ⟨hp2, hlast_eq⟩
                    · have h1u : d.1.1.1 = P2'[P2'.length - 1]'(by omega) := by
                        rw [congrArg Prod.fst hpair, hur]; exact getElem_eq_of_idx_eq4 P2' hi (by omega) (by omega)
                      exact hnot_uL (h1u.symm ▸ hL_m)
                    · -- (R.P2[last], R.z₂) is in xC at r₀ = t - 1!
                      have hx1 : xC d.edge ≠ 0 := (hxC_iff d).mpr ⟨⟨1 + (R.P2.length - 1), by omega⟩, Or.inr (by
                        have hur_last : uC' r = R.P2[R.P2.length - 1]'(by omega) := by
                          rw [hur, getElem_eq_of_idx_eq4 P2' hi (by omega : P2'.length - 1 < P2'.length) (by omega), hlast_eq]
                        rw [hpair, hur_last, hwn, huP2 (R.P2.length - 1) (by omega)]
                        congr 1
                        rw [← hpmC, fin_mk_apply_eq uC t (by omega) (by rw [Nat.mod_eq_of_lt (by dsimp [n]; omega)]; dsimp [t]; omega), hut, R.h02])⟩
                      exact hx1 hnot_xC
                  · have h1' : (r.val + 1) % n' = 1 + (i + 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
                    have hwn : wC' ⟨(r.val + 1) % n', Nat.mod_lt _ (by omega)⟩ = R.pm (P2'[i + 1]'(by omega)) := by
                      rw [← hpmC', fin_mk_apply_eq uC' (1 + (i + 1)) (by omega) h1', huP2' (i + 1) (by omega)]
                    rcases hP2'_step i (by omega) with hL1 | hL2 | ⟨j, hj, heq1, heq2⟩
                    · exact hnot_uL (by rw [congrArg Prod.fst hpair, hur]; exact hL1)
                    · exact hnot_wL _ hL2 (by rw [congrArg Prod.snd hpair, hwn])
                    · have hx1 : xC d.edge ≠ 0 := (hxC_iff d).mpr ⟨⟨1 + j, by omega⟩, Or.inr (by
                        rw [hpair, hur, hwn, heq1, heq2, huP2 j (by omega)]
                        congr 1
                        rw [← hpmC, fin_mk_apply_eq uC (1 + (j + 1)) (by omega) (by dsimp only; rw [Nat.mod_eq_of_lt (by dsimp [n]; omega)]; omega), huP2 (j + 1) hj])⟩
                      exact hx1 hnot_xC
                · by_cases hrt : r.val = t'
                  · have hur : uC' r = v₀ := by rw [fin_apply_eq uC' t' (by omega) hrt, hut']
                    have hwn : wC' ⟨(r.val + 1) % n', Nat.mod_lt _ (by omega)⟩ = wC ⟨(t + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
                      rw [← hpmC', ← hpmC]
                      by_cases hp1 : R.P1.length = 0
                      · rw [fin_mk_apply_eq uC' 0 (by omega) (by rw [hrt, show t' + 1 = n' by dsimp [t', n']; omega, Nat.mod_self]), hu0',
                            fin_mk_apply_eq uC 0 (by omega) (by rw [show t + 1 = n by dsimp [t, n]; omega, Nat.mod_self]), hu0]
                      · rw [fin_mk_apply_eq uC' (t' + 1 + 0) (by omega) (by rw [hrt, Nat.mod_eq_of_lt (by dsimp [t', n']; omega)]), huP1' 0 (by omega),
                            fin_mk_apply_eq uC (t + 1 + 0) (by omega) (by rw [Nat.mod_eq_of_lt (by dsimp [t, n]; omega)]), huP1 0 (by omega)]
                    have hx1 : xC d.edge ≠ 0 := (hxC_iff d).mpr ⟨⟨t, by omega⟩, Or.inr (by rw [hpair, hur, hwn, hut])⟩
                    exact hx1 hnot_xC
                  · let j := r.val - (t' + 1)
                    have hj : j < R.P1.length := by omega
                    have hur : uC' r = uC ⟨t + 1 + j, by omega⟩ := by
                      rw [fin_apply_eq uC' (t' + 1 + j) (by omega) (by omega), huP1' j hj, huP1 j hj]
                    have hwn : wC' ⟨(r.val + 1) % n', Nat.mod_lt _ (by omega)⟩ = wC ⟨(t + 1 + j + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
                      rw [← hpmC', ← hpmC]
                      by_cases hlast : j + 1 = R.P1.length
                      · rw [fin_mk_apply_eq uC' 0 (by omega) (by rw [show r.val + 1 = n' by dsimp [j, t', n'] at *; omega, Nat.mod_self]), hu0',
                            fin_mk_apply_eq uC 0 (by omega) (by rw [show t + 1 + j + 1 = n by dsimp [t, n]; omega, Nat.mod_self]), hu0]
                      · rw [fin_mk_apply_eq uC' (t' + 1 + (j + 1)) (by omega) (by rw [Nat.mod_eq_of_lt (by dsimp [j, t', n'] at *; omega)]; omega), huP1' (j + 1) (by omega),
                            fin_mk_apply_eq uC (t + 1 + (j + 1)) (by omega) (by rw [Nat.mod_eq_of_lt (by dsimp [t, n]; omega)]; omega), huP1 (j + 1) (by omega)]
                    have hx1 : xC d.edge ≠ 0 := (hxC_iff d).mpr ⟨⟨t + 1 + j, by omega⟩, Or.inr (by rw [hpair, hur, hwn])⟩
                    exact hx1 hnot_xC
          obtain ⟨S', hS'_bdry, hS'_ub, hcard_lt⟩ :=
            face_side_card_lt_of_side_change M hconn R.pm R.hpm n hn uC wC huC_inj hwC_inj hpmC hadj_next
              S hS s_in (M.faceOf d_ub) rfl xC'
              (altCycleVec_mem_cycleSpace R.pm R.hpm _ (by omega) uC' wC' hpmC' hadj_next')
              d₀ hd0_out hd0_on' hd0_side hno_in
          have hN' : (Finset.univ.filter (fun f : M.F ↦
              S' f = S' (M.faceOf ⟨((D'.R.u_b, D'.R.pm D'.R.u_b), false), D'.R.hpm D'.R.u_b⟩) + 1)).card < N := by
            have hd_ub_eq : (⟨((D'.R.u_b, D'.R.pm D'.R.u_b), false), D'.R.hpm D'.R.u_b⟩ : Dart H) = d_ub := rfl
            rw [hd_ub_eq, hS'_ub, ← hN]; exact hcard_lt
          exact ih _ hN' c₁ c₂ D' S'
            ⟨uC', wC', huC'_inj, hwC'_inj, hpmC', hadj_next', hu0', hut', huP2', huP1', hu_iff', hS'_bdry⟩ rfl
      · -- Subcase 1b: t < k.val, so uC k ∈ R.P1!
        have hj_k : k.val - (t + 1) < R.P1.length := by omega
        have huk_P1 : uC k ∈ R.P1 := by
          rw [fin_apply_eq uC (t + 1 + (k.val - (t + 1))) (by omega) (by omega), huP1 _ hj_k]
          exact List.getElem_mem _
        have hwk_eq : wC k = R.pm (uC k) := (hpmC k).symm
        obtain ⟨pm', P1', hpm', hpm'_out, hpm'_v1, hP1', hP1'_mem, hP1'_pm, hP1'_step, hP1'_hd⟩ :=
          matchedChain_replace_by_altChain_exact R.pm R.hpm v₁ R.z₁ R.P1 L R.hP1
            (fun h ↦ (R.hav _ (by simp) v₁ h).2.1 rfl) (uC k) (Or.inr huk_P1) (hwk_eq ▸ hL)
            (fun h ↦ (hL_av v₁ h).2.1 rfl) hL_disj_P1
        have hpm'_v1_d0 : pm' v₁ = d₀.1.1.2 := by rw [hpm'_v1, ← hwk_eq, hL_fe]
        have hpm'_v0 : pm' v₀ = R.z₂ := by
          rw [hpm'_out v₀ hv10.symm (fun h ↦ (hL_av v₀ h).1 rfl) (fun h ↦ (R.hav _ (by simp) v₀ h).1 rfl), R.h02]
        have hpm'_ub : pm' R.u_b = R.pm R.u_b :=
          hpm'_out R.u_b R.hub1 (fun h ↦ (hL_av R.u_b h).2.2 rfl) (fun h ↦ (R.hav _ (by simp) R.u_b h).2.2 rfl)
        have hpm'_P2 : ∀ u ∈ R.P2, pm' u = R.pm u := fun u hu ↦
          hpm'_out u (R.hav _ (by simp) u hu).2.1 (fun h ↦ hL_disj_P2 u h hu) (R.hdisj 1 0 (by decide) u hu)
        have hpm'_Lu1 : ∀ u ∈ R.Lu1, pm' u = R.pm u := fun u hu ↦
          hpm'_out u (R.hav _ (by simp) u hu).2.1 (fun h ↦ (hL_disj_s_in u h).2.1 hu) (R.hdisj 2 0 (by decide) u hu)
        have hpm'_Lu2 : ∀ u ∈ R.Lu2, pm' u = R.pm u := fun u hu ↦
          hpm'_out u (R.hav _ (by simp) u hu).2.1 (fun h ↦ (hL_disj_s_in u h).2.2.1 hu) (R.hdisj 3 0 (by decide) u hu)
        have hpm'_Pmid : ∀ u ∈ R.Pmid, pm' u = R.pm u := fun u hu ↦
          hpm'_out u (R.hav _ (by simp) u hu).2.1 (fun h ↦ (hL_disj_s_in u h).1 hu) (R.hdisj 4 0 (by decide) u hu)
        have hpm'_Q : ∀ u ∈ D.Q, pm' u = R.pm u := fun u hu ↦
          hpm'_out u (D.hQ_av u hu).1 (fun h ↦ (hL_disj_s_in u h).2.2.2 hu) (D.hQP1 u hu)
        have hpm'_xq : pm' D.x_q = R.pm D.x_q := by
          rcases D.hx_q with h | heq
          · exact hpm'_Pmid _ h
          · rw [heq]; exact hpm'_ub
        have hP2_ac' : AltChain H pm' v₁ R.z₂ R.P2 :=
          altChain_of_pm_eq R.hP2 hpm'_P2
        have hLu1_ac' : AltChain H pm' R.u_b R.z₁ R.Lu1 :=
          altChain_of_pm_eq R.hLu1 hpm'_Lu1
        have hLu2_ac' : AltChain H pm' R.u_b R.z₂ R.Lu2 :=
          altChain_of_pm_eq R.hLu2 hpm'_Lu2
        have hPmid_ac' : AltChain H pm' v₁ (pm' R.u_b) R.Pmid := by
          rw [hpm'_ub]; exact altChain_of_pm_eq R.hPmid hpm'_Pmid
        have hQ_ac' : AltChain H pm' v₁ (pm' D.x_q) D.Q := by
          rw [hpm'_xq]; exact altChain_of_pm_eq D.hQ hpm'_Q
        have hfe_P2' : feW pm' R.z₂ R.P2 = feW R.pm R.z₂ R.P2 := by
          cases hp2 : R.P2 with
          | nil => rfl
          | cons x xs => simp [feW, hpm'_P2 x (by rw [hp2]; simp)]
        have hfe_Pmid' : feW pm' (pm' R.u_b) R.Pmid = feW R.pm (R.pm R.u_b) R.Pmid := by
          cases hm : R.Pmid with
          | nil => simp [feW, hpm'_ub]
          | cons x xs => simp [feW, hpm'_Pmid x (by rw [hm]; simp)]
        have hfe_Q' : feW pm' (pm' D.x_q) D.Q = feW R.pm (R.pm D.x_q) D.Q := by
          cases hq : D.Q with
          | nil => simp [feW, hpm'_xq]
          | cons x xs => simp [feW, hpm'_Q x (by rw [hq]; simp)]
        let R' : RawH32A H v₁ v₀ :=
          { pm := pm', hpm := hpm', u_b := R.u_b, hub0 := R.hub0, hub1 := R.hub1
            z₁ := R.z₁, z₂ := R.z₂, hz12 := R.hz12, h02 := hpm'_v0, h01 := R.h01
            P1 := P1', P2 := R.P2, Lu1 := R.Lu1, Lu2 := R.Lu2, Pmid := R.Pmid
            hP1 := hP1', hP2 := hP2_ac', hLu1 := hLu1_ac', hLu2 := hLu2_ac', hPmid := hPmid_ac'
            hav := fun A hA u hu ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
              rcases hA with rfl | rfl | rfl | rfl | rfl
              · exact (hP1'_mem u hu).elim (hL_av u) (R.hav _ (by simp) u)
              · exact R.hav _ (by simp) u hu
              · exact R.hav _ (by simp) u hu
              · exact R.hav _ (by simp) u hu
              · exact R.hav _ (by simp) u hu
            hdisj := fun a b hab u hu ↦ by
              have hP1'_vs_P2 : ∀ x ∈ P1', x ∉ R.P2 := fun x hx ↦
                (hP1'_mem x hx).elim (hL_disj_P2 x) (R.hdisj 0 1 (by decide) x)
              have hP1'_vs_Lu1 : ∀ x ∈ P1', x ∉ R.Lu1 := fun x hx ↦
                (hP1'_mem x hx).elim (fun h ↦ (hL_disj_s_in x h).2.1) (R.hdisj 0 2 (by decide) x)
              have hP1'_vs_Lu2 : ∀ x ∈ P1', x ∉ R.Lu2 := fun x hx ↦
                (hP1'_mem x hx).elim (fun h ↦ (hL_disj_s_in x h).2.2.1) (R.hdisj 0 3 (by decide) x)
              have hP1'_vs_Pmid : ∀ x ∈ P1', x ∉ R.Pmid := fun x hx ↦
                (hP1'_mem x hx).elim (fun h ↦ (hL_disj_s_in x h).1) (R.hdisj 0 4 (by decide) x)
              fin_cases a <;> fin_cases b <;> dsimp at hu ⊢
              all_goals first
                | exact absurd rfl hab
                | exact hP1'_vs_P2 u hu | exact fun h ↦ hP1'_vs_P2 u h hu
                | exact hP1'_vs_Lu1 u hu | exact fun h ↦ hP1'_vs_Lu1 u h hu
                | exact hP1'_vs_Lu2 u hu | exact fun h ↦ hP1'_vs_Lu2 u h hu
                | exact hP1'_vs_Pmid u hu | exact fun h ↦ hP1'_vs_Pmid u h hu
                | exact R.hdisj 1 2 (by decide) u hu | exact R.hdisj 2 1 (by decide) u hu
                | exact R.hdisj 1 3 (by decide) u hu | exact R.hdisj 3 1 (by decide) u hu
                | exact R.hdisj 1 4 (by decide) u hu | exact R.hdisj 4 1 (by decide) u hu
                | exact R.hdisj 2 3 (by decide) u hu | exact R.hdisj 3 2 (by decide) u hu
                | exact R.hdisj 2 4 (by decide) u hu | exact R.hdisj 4 2 (by decide) u hu
                | exact R.hdisj 3 4 (by decide) u hu | exact R.hdisj 4 3 (by decide) u hu }
        rcases hcolor D.hc_pair d₀.1.1.2 hd0_adj with hc1_d0 | hc2_d0
        · -- Color c₁: new H32hData D' with strictly smaller N!
          let D' : H32hData G u₀ u₁ u₂ w₀ hdeg c₁ c₂ :=
            { hc_pair := D.hc_pair, R := R', hc1 := by dsimp [R']; rw [hpm'_v1_d0]; exact hc1_d0
              hc2 := by dsimp [R']; rw [hfe_P2']; exact D.hc2
              hcM := by dsimp [R']; rw [hfe_Pmid']; exact D.hcM
              x_q := D.x_q, hx_q := D.hx_q, Q := D.Q, hQ := hQ_ac'
              hcQ := by dsimp [R']; rw [hfe_Q']; exact D.hcQ
              hQ_ne2 := by dsimp [R']; rw [hfe_Q', hfe_P2']; exact D.hQ_ne2
              hQ_av := D.hQ_av
              hQP1 := fun u hu hp ↦ (hP1'_mem u hp).elim (fun hl ↦ (hL_disj_s_in u hl).2.2.2 hu) (D.hQP1 u hu)
              hQP2 := D.hQP2, hQPm := D.hQPm, hQLu1 := D.hQLu1, hQLu2 := D.hQLu2 }
          obtain ⟨uC', wC', huC'_inj, hwC'_inj, hpmC', hadj_next', hu0', hut', huP2', huP1', hu_iff'⟩ :=
            buildCycle_P1_P2 pm' hpm' v₁ v₀ hv10 R.z₁ R.z₂ hpm'_v0 R.h01 P1' R.P2 hP1' hP2_ac'
              (fun u hu ↦ ⟨(R'.hav P1' (by simp [R']) u hu).1, (R'.hav P1' (by simp [R']) u hu).2.1⟩)
              (fun u hu ↦ ⟨(R.hav R.P2 (by simp) u hu).1, (R.hav R.P2 (by simp) u hu).2.1⟩)
              (fun u hu ↦ R'.hdisj 0 1 (by decide) u hu)
          let xC' := altCycleVec pm' hpm' _ (by omega) uC' wC' hpmC' hadj_next'
          have hxC'_iff := fun d ↦ altCycleVec_ne_zero_iff pm' hpm' _ (by omega) uC' wC' huC'_inj hwC'_inj hpmC' hadj_next' d
          have hd0_on' : xC' d₀.edge ≠ 0 := by
            rw [hxC'_iff]
            refine ⟨⟨0, by omega⟩, Or.inl ?_⟩
            have hd0_u : d₀.1.1.1 = v₁ := by
              rcases hd0_eq : d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩; rw [hd0_eq] at hd0_tail; cases b
              · exact Sum.inl.inj hd0_tail
              · exact nomatch hd0_tail
            apply Prod.ext
            · rw [hd0_u, hu0']
            · rw [← hpmC', hu0']; exact hpm'_v1_d0.symm
          have hno_in : ∀ d : Dart H, S (M.faceOf d) = s_in → S (M.faceOf (Dart.rev d)) = s_in → xC' d.edge = 0 := by
            intro d h1 h2
            by_contra hne
            have hnot_xC : xC d.edge = 0 := by
              by_contra hxc; exact hS_flip d hxc (h1.trans h2.symm)
            have hnot_uL : d.1.1.1 ∉ L := fun hL_mem ↦ by
              let dd : Dart H := ⟨(d.1.1, false), d.2⟩
              have hsd : S (M.faceOf dd) = s := hL_side d.1.1.1 hL_mem dd rfl
              cases hb : d.1.2 with
              | false =>
                have : dd = d := by ext <;> simp [dd, hb]
                rw [this, h1] at hsd; exact hs_ne hsd.symm
              | true =>
                have : dd = Dart.rev d := by ext <;> simp [dd, Dart.rev, hb]
                rw [this, h2] at hsd; exact hs_ne hsd.symm
            have hnot_d0 : d.1.1 ≠ d₀.1.1 := fun heq ↦ by
              cases hb1 : d.1.2 <;> cases hb2 : d₀.1.2
              · have : d = d₀ := by ext <;> simp [hb1, hb2, heq]
                rw [this, hd0_side] at h1; exact hs_ne h1
              · have : d = Dart.rev d₀ := by ext <;> simp [Dart.rev, hb1, hb2, heq]
                rw [this, ← hS_rev d₀ hd0_out, hd0_side] at h1; exact hs_ne h1
              · have : Dart.rev d = d₀ := by ext <;> simp [Dart.rev, hb1, hb2, heq]
                rw [this, hd0_side] at h2; exact hs_ne h2
              · have : d = d₀ := by ext <;> simp [hb1, hb2, heq]
                rw [this, hd0_side] at h1; exact hs_ne h1
            have hd0_pair : d₀.1.1 = (v₁, d₀.1.1.2) := by
              rcases hd0_eq : d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩; rw [hd0_eq] at hd0_tail; cases b
              · exact Prod.ext (Sum.inl.inj hd0_tail) rfl
              · exact nomatch hd0_tail
            have huk_ne_v1 : uC k ≠ v₁ := fun heq ↦ by
              have := huC_inj (heq.trans hu0.symm)
              have : k.val = 0 := congrArg Fin.val this
              omega
            rcases (hxC'_iff d).mp hne with ⟨r, hpair | hpair⟩
            · -- Matched edge (uC' r, pm' (uC' r))
              rcases (hu_iff' (uC' r)).mp ⟨r, rfl⟩ with h | h | h | h
              · apply hnot_d0; rw [hpair, hd0_pair, h, ← hpmC', h, hpm'_v1_d0]
              · have hx1 : xC d.edge ≠ 0 := (hxC_iff d).mpr ⟨⟨t, by omega⟩, Or.inl (by
                  rw [hpair, ← hpmC', h, hut, hpm'_v0, ← hpmC, hut, R.h02])⟩
                exact hx1 hnot_xC
              · have hfst : d.1.1.1 = uC' r := congrArg Prod.fst hpair
                have hnotL : uC' r ∉ L := hfst ▸ hnot_uL
                rcases hP1'_pm (uC' r) (Or.inr h) hnotL with ⟨hv1, _⟩ | ⟨hP1_m, hpm_eq⟩
                · exact (R'.hav P1' (by simp [R']) _ h).2.1 hv1
                · obtain ⟨r₀, hr₀⟩ := (hu_iff (uC' r)).mpr (Or.inr (Or.inr (Or.inl hP1_m)))
                  have hx1 : xC d.edge ≠ 0 := (hxC_iff d).mpr ⟨r₀, Or.inl (by
                    rw [hpair, ← hpmC', hpm_eq, hr₀, hpmC])⟩
                  exact hx1 hnot_xC
              · obtain ⟨r₀, hr₀⟩ := (hu_iff (uC' r)).mpr (Or.inr (Or.inr (Or.inr h)))
                have hx1 : xC d.edge ≠ 0 := (hxC_iff d).mpr ⟨r₀, Or.inl (by
                  rw [hpair, ← hpmC', hpm'_P2 _ h, hr₀, hpmC])⟩
                exact hx1 hnot_xC
            · -- Unmatched edge (uC' r, pm' (uC' (r + 1)))
              let n' := 1 + R.P2.length + 1 + P1'.length
              by_cases hrt_lt : r.val < t
              · -- Both r and r+1 lie on {v₁} ∪ P2 ∪ {v₀}, with r+1 ≥ 1 so uC' (r+1) ≠ v₁
                have hu_r : uC' r = uC ⟨r.val, by omega⟩ := by
                  by_cases hr0 : r.val = 0
                  · rw [fin_apply_eq uC' 0 (by omega) hr0, hu0', fin_mk_apply_eq uC 0 (by omega) hr0, hu0]
                  · have hi : r.val - 1 < R.P2.length := by omega
                    rw [fin_apply_eq uC' (1 + (r.val - 1)) (by omega) (by omega), huP2' (r.val - 1) hi,
                        fin_mk_apply_eq uC (1 + (r.val - 1)) (by omega) (by omega), huP2 (r.val - 1) hi]
                have hw_rn : wC' ⟨(r.val + 1) % n', Nat.mod_lt _ (by omega)⟩ =
                    wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
                  rw [← hpmC', ← hpmC]
                  have hm1 : (r.val + 1) % n' = r.val + 1 := Nat.mod_eq_of_lt (by omega)
                  have hm2 : (r.val + 1) % n = r.val + 1 := Nat.mod_eq_of_lt (by omega)
                  by_cases hr1t : r.val + 1 = t
                  · rw [fin_mk_apply_eq uC' t (by omega) (by rw [hm1, hr1t]), hut',
                        fin_mk_apply_eq uC t (by omega) (by rw [hm2, hr1t]), hut, hpm'_v0, R.h02]
                  · have hi : r.val < R.P2.length := by omega
                    rw [fin_mk_apply_eq uC' (1 + r.val) (by omega) (by rw [hm1]; omega), huP2' r.val hi,
                        fin_mk_apply_eq uC (1 + r.val) (by omega) (by rw [hm2]; omega), huP2 r.val hi,
                        hpm'_P2 _ (List.getElem_mem hi)]
                have hx1 : xC d.edge ≠ 0 := (hxC_iff d).mpr ⟨⟨r.val, by omega⟩, Or.inr (by rw [hpair, hu_r, hw_rn])⟩
                exact hx1 hnot_xC
              · by_cases hrt : r.val = t
                · -- (v₀, z₁) is in xC at ⟨t, _⟩!
                  have hw_z1 : wC' ⟨(r.val + 1) % n', Nat.mod_lt _ (by omega)⟩ = R.z₁ := by
                    rw [← hpmC']
                    by_cases hp1' : P1'.length = 0
                    · rw [fin_mk_apply_eq uC' 0 (by omega) (by rw [hrt, show t + 1 = n' by dsimp [t, n']; omega, Nat.mod_self]), hu0', hP1'.empty_eq hp1']
                    · rw [fin_mk_apply_eq uC' (t + 1 + 0) (by omega) (by rw [hrt, Nat.mod_eq_of_lt (by dsimp [t, n']; omega)]), huP1' 0 (by omega),
                          getElem_eq_of_idx_eq4 P1' (by omega) (by omega) (by omega : P1'.length - 1 - 0 = P1'.length - 1),
                          hP1'.last_eq (by omega)]
                  have hw_z1_C : wC ⟨(t + 1) % n, Nat.mod_lt _ (by omega)⟩ = R.z₁ := by
                    rw [← hpmC]
                    by_cases hp1 : R.P1.length = 0
                    · rw [fin_mk_apply_eq uC 0 (by omega) (by rw [show t + 1 = n by dsimp [t, n]; omega, Nat.mod_self]), hu0, R.hP1.empty_eq hp1]
                    · rw [fin_mk_apply_eq uC (t + 1 + 0) (by omega) (by rw [Nat.mod_eq_of_lt (by dsimp [t, n]; omega)]), huP1 0 (by omega),
                          getElem_eq_of_idx_eq4 R.P1 (by omega) (by omega) (by omega : R.P1.length - 1 - 0 = R.P1.length - 1),
                          R.hP1.last_eq (by omega)]
                  have hur_t : uC' r = v₀ := by rw [fin_apply_eq uC' t (by omega) hrt, hut']
                  have hx1 : xC d.edge ≠ 0 := (hxC_iff d).mpr ⟨⟨t, by omega⟩, Or.inr (by
                    rw [hpair, hur_t, hut, hw_z1, hw_z1_C])⟩
                  exact hx1 hnot_xC
                · -- r.val > t: on P1'
                  let j := r.val - (t + 1)
                  have hj : j < P1'.length := by omega
                  have hur : uC' r = P1'[P1'.length - 1 - j]'(by omega) := by
                    rw [fin_apply_eq uC' (t + 1 + j) (by omega) (by omega), huP1' j hj]
                  have hur_notL : P1'[P1'.length - 1 - j]'(by omega) ∉ L := by
                    have hfst : d.1.1.1 = uC' r := congrArg Prod.fst hpair
                    rw [← hur]; exact hfst ▸ hnot_uL
                  by_cases hlast : j + 1 = P1'.length
                  · -- uC' r = P1'[0] ∉ L, uC' (r+1) = v₁
                    have h0_eq : P1'[P1'.length - 1 - j]'(by omega) = P1'[0]'(by omega) :=
                      getElem_eq_of_idx_eq4 P1' (by omega) (by omega) (by omega)
                    have h0_notL : P1'[0]'(by omega) ∉ L := h0_eq ▸ hur_notL
                    rcases hP1'_hd (by omega) with hL_m | ⟨_, hv1_eq, _⟩ | ⟨hLnil, idx, hidx, hget_idx, hidx1, h0_P1⟩
                    · exact h0_notL hL_m
                    · exact huk_ne_v1 hv1_eq
                    · -- d.1.1 = (R.P1[idx + 1], R.pm (R.P1[idx])) → in xC!
                      have hwn : wC' ⟨(r.val + 1) % n', Nat.mod_lt _ (by omega)⟩ = R.pm (R.P1[idx]'hidx) := by
                        rw [← hpmC', fin_mk_apply_eq uC' 0 (by omega) (by rw [show r.val + 1 = n' by dsimp [j, n', t] at *; omega, Nat.mod_self]),
                            hu0', hpm'_v1, hLnil, feW_eq_of_nil, hget_idx]
                      let r0_j := R.P1.length - 1 - (idx + 1)
                      have hr0_j : r0_j < R.P1.length := by omega
                      have hx1 : xC d.edge ≠ 0 := (hxC_iff d).mpr ⟨⟨t + 1 + r0_j, by omega⟩, Or.inr (by
                        rw [hpair, hur, h0_eq, h0_P1, hwn, huP1 r0_j hr0_j]
                        apply Prod.ext
                        · exact getElem_eq_of_idx_eq4 R.P1 hidx1 (by omega) (by dsimp [r0_j]; omega)
                        · rw [← hpmC, fin_mk_apply_eq uC (t + 1 + (r0_j + 1)) (by dsimp [r0_j, t, n]; omega) (by dsimp only; rw [Nat.mod_eq_of_lt (by dsimp [r0_j, t, n]; omega)]; omega),
                              huP1 (r0_j + 1) (by omega)]
                          exact congrArg R.pm (getElem_eq_of_idx_eq4 R.P1 hidx (by omega) (by dsimp [r0_j]; omega)))⟩
                      exact hx1 hnot_xC
                  · -- j + 1 < P1'.length: let i = P1'.length - 1 - (j + 1), so uC' r = P1'[i + 1] ∉ L and uC' (r+1) = P1'[i]
                    let i := P1'.length - 1 - (j + 1)
                    have hi1 : i + 1 < P1'.length := by omega
                    have hur' : uC' r = P1'[i + 1]'hi1 := by
                      rw [hur]; exact getElem_eq_of_idx_eq4 P1' (by omega) hi1 (by omega)
                    have hwn : wC' ⟨(r.val + 1) % n', Nat.mod_lt _ (by omega)⟩ = pm' (P1'[i]'(by omega)) := by
                      rw [← hpmC', fin_mk_apply_eq uC' (t + 1 + (j + 1)) (by omega) (by rw [Nat.mod_eq_of_lt (by dsimp [j, t, n'] at *; omega)]; omega),
                          huP1' (j + 1) (by omega)]
                    rcases hP1'_step i hi1 with hL_m | ⟨hv1_eq, _⟩ | ⟨m, hm, hpm_m, hP1_m1⟩
                    · exact hur_notL (by rw [getElem_eq_of_idx_eq4 P1' (by omega) hi1 (by omega)]; exact hL_m)
                    · exact huk_ne_v1 hv1_eq
                    · let r0_j := R.P1.length - 1 - (m + 1)
                      have hr0_j : r0_j < R.P1.length := by omega
                      have hx1 : xC d.edge ≠ 0 := (hxC_iff d).mpr ⟨⟨t + 1 + r0_j, by omega⟩, Or.inr (by
                        rw [hpair, hur', hP1_m1, hwn, hpm_m, huP1 r0_j hr0_j]
                        apply Prod.ext
                        · exact getElem_eq_of_idx_eq4 R.P1 hm (by omega) (by dsimp [r0_j]; omega)
                        · rw [← hpmC, fin_mk_apply_eq uC (t + 1 + (r0_j + 1)) (by dsimp [r0_j, t, n]; omega) (by dsimp only; rw [Nat.mod_eq_of_lt (by dsimp [r0_j, t, n]; omega)]; omega),
                              huP1 (r0_j + 1) (by omega)]
                          exact congrArg R.pm (getElem_eq_of_idx_eq4 R.P1 (by omega) (by omega) (by dsimp [r0_j]; omega)))⟩
                      exact hx1 hnot_xC
          obtain ⟨S', hS'_bdry, hS'_ub, hcard_lt⟩ :=
            face_side_card_lt_of_side_change M hconn R.pm R.hpm n hn uC wC huC_inj hwC_inj hpmC hadj_next
              S hS s_in (M.faceOf d_ub) rfl xC'
              (altCycleVec_mem_cycleSpace pm' hpm' _ (by omega) uC' wC' hpmC' hadj_next')
              d₀ hd0_out hd0_on' hd0_side hno_in
          have hN' : (Finset.univ.filter (fun f : M.F ↦
              S' f = S' (M.faceOf ⟨((D'.R.u_b, D'.R.pm D'.R.u_b), false), D'.R.hpm D'.R.u_b⟩) + 1)).card < N := by
            have hd_ub_eq : (⟨((D'.R.u_b, D'.R.pm D'.R.u_b), false), D'.R.hpm D'.R.u_b⟩ : Dart H) = d_ub := by
              ext <;> simp [D', R', d_ub, hpm'_ub]
            rw [hd_ub_eq, hS'_ub, ← hN]; exact hcard_lt
          exact ih _ hN' c₁ c₂ D' S'
            ⟨uC', wC', huC'_inj, hwC'_inj, hpmC', hadj_next', hu0', hut', huP2', huP1', hu_iff', hS'_bdry⟩ rfl
        · -- Color c₂: swap c₁ ↔ c₂ and call RawH32A_c112!
          exact not_pfaffian_of_RawH32A_c112 hpf hadj hdeg (D.hc_pair.imp And.symm And.symm).symm R'
            (by dsimp [R']; rw [hpm'_v1_d0]; exact hc2_d0)
            (by dsimp [R']; rw [hfe_P2']; exact D.hc2)
            (by dsimp [R']; rw [hfe_Pmid']; exact D.hcM)
    · -- Case 2: v₁ has NO dart off C on side s → Lemma 44!
      push Not at hv1_dart
      have hno_v1 : ∀ d : Dart H, d.tail = Sum.inl (uC ⟨0, by omega⟩) → xC d.edge = 0 → S (M.faceOf d) ≠ s := by
        intro d hd h0; rw [hu0] at hd; exact hv1_dart d hd h0
      have hnc' : ∀ d₁ d₀ : Dart H, M.faceOf d₁ = M.faceOf d₀ →
          d₁.tail = Sum.inl (uC ⟨0, by omega⟩) → d₀.head = Sum.inl (uC ⟨t, by omega⟩) → False := by
        intro d₁ d₀ hf h1 h0; rw [hu0] at h1; rw [hut] at h0; exact hnc d₁ d₀ hf h1 h0
      rcases lemma44_of_no_v1_dart hHbr h4 M R.pm R.hpm n hn uC wC huC_inj hwC_inj hpmC hadj_next
          t (by omega) (by omega) hnc' xC hxC_iff S hS_rev hS_flip hS_avoid s hno_v1 with
        ⟨i, j, L, hi1, hit, hj_or, hL, hL_notC, hL_side, _⟩ |
        ⟨i, j, L, hit, hj1, hjt, hL, hL_notC, hL_side, _⟩
      · -- Outcome 1: 1 ≤ i < t (uC i ∈ P2), t < j ∨ j = 0 (uC j ∈ P1 ∪ {v₁}) → flip C and apply not_pfaffian_of_H32g_c!
        have hL_av : ∀ u ∈ L, u ≠ v₀ ∧ u ≠ v₁ ∧ u ≠ R.u_b := fun u hu ↦ by
          refine ⟨fun h ↦ hL_notC u hu ⟨t, by omega⟩ (h.trans hut.symm),
                  fun h ↦ hL_notC u hu ⟨0, by omega⟩ (h.trans hu0.symm), fun h ↦ ?_⟩
          subst h; exact hs_ne (hL_side R.u_b hu d_ub rfl).symm
        have hL_disj_s_in : ∀ u ∈ L, u ∉ R.Pmid ∧ u ∉ R.Lu1 ∧ u ∉ R.Lu2 := fun u hu ↦ by
          let du : Dart H := ⟨((u, R.pm u), false), R.hpm u⟩
          have hsu : S (M.faceOf du) = s := hL_side u hu du rfl
          refine ⟨fun h ↦ hs_ne (hsu.symm.trans (hPmid_side u h du rfl)),
                  fun h ↦ hs_ne (hsu.symm.trans (hLu1_side u h du rfl)),
                  fun h ↦ hs_ne (hsu.symm.trans (hLu2_side u h du rfl))⟩
        have hL_disj_P1 : ∀ u ∈ L, u ∉ R.P1 := fun u hu hp ↦ by
          obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hp
          exact hL_notC _ hu ⟨t + 1 + (R.P1.length - 1 - m), by omega⟩
            (by rw [huP1 (R.P1.length - 1 - m) (by omega)]; exact getElem_eq_of_idx_eq4 R.P1 hm (by omega) (by omega))
        have hL_disj_P2 : ∀ u ∈ L, u ∉ R.P2 := fun u hu hp ↦ by
          obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hp
          exact hL_notC _ hu ⟨1 + m, by omega⟩ (huP2 m hm).symm
        obtain ⟨pm', hpm', hpm'_out, hpm'_v0, h02', hpm'_v1, hP2_mc, hP1_ac, hP1_pm0, hP1_step⟩ :=
          flip_P1_P2_exact R.pm R.hpm v₁ v₀ hv10 R.z₁ R.z₂ R.h02 R.h01 R.P1 R.P2 R.hP1 R.hP2
            (fun u hu ↦ ⟨(R.hav _ (by simp) u hu).1, (R.hav _ (by simp) u hu).2.1⟩)
            (fun u hu ↦ ⟨(R.hav _ (by simp) u hu).1, (R.hav _ (by simp) u hu).2.1⟩)
            (fun u hu ↦ R.hdisj 0 1 (by decide) u hu)
        have hpm'_ub : pm' R.u_b = R.pm R.u_b :=
          hpm'_out R.u_b R.hub0 R.hub1 (fun h ↦ (R.hav _ (by simp) R.u_b h).2.2 rfl) (fun h ↦ (R.hav _ (by simp) R.u_b h).2.2 rfl)
        have hpm'_Lu1 : ∀ u ∈ R.Lu1, pm' u = R.pm u := fun u hu ↦
          hpm'_out u (R.hav _ (by simp) u hu).1 (R.hav _ (by simp) u hu).2.1 (R.hdisj 2 0 (by decide) u hu) (R.hdisj 2 1 (by decide) u hu)
        have hpm'_Lu2 : ∀ u ∈ R.Lu2, pm' u = R.pm u := fun u hu ↦
          hpm'_out u (R.hav _ (by simp) u hu).1 (R.hav _ (by simp) u hu).2.1 (R.hdisj 3 0 (by decide) u hu) (R.hdisj 3 1 (by decide) u hu)
        have hpm'_Pmid : ∀ u ∈ R.Pmid, pm' u = R.pm u := fun u hu ↦
          hpm'_out u (R.hav _ (by simp) u hu).1 (R.hav _ (by simp) u hu).2.1 (R.hdisj 4 0 (by decide) u hu) (R.hdisj 4 1 (by decide) u hu)
        have hpm'_L : ∀ u ∈ L, pm' u = R.pm u := fun u hu ↦
          hpm'_out u (hL_av u hu).1 (hL_av u hu).2.1 (hL_disj_P1 u hu) (hL_disj_P2 u hu)
        have hL_pm' : AltChain H pm' (uC i) (wC j) L := altChain_of_pm_eq hL hpm'_L
        have hi_P2 : i.val - 1 < R.P2.length := by omega
        have hui : uC i = R.P2[i.val - 1]'hi_P2 := by
          rw [fin_apply_eq uC (1 + (i.val - 1)) (by omega) (by omega), huP2 (i.val - 1) hi_P2]
        -- Build E : AltChain H pm' (R.P2[i.val - 1]) R.z₁ E using L + suffix of R.P1
        have hE_ex : ∃ E : List {u : U // u ≠ u₂},
            AltChain H pm' (R.P2[i.val - 1]'hi_P2) R.z₁ E ∧ (∀ u ∈ E, u ∈ L ∨ u ∈ R.P1) := by
          rcases hj_or with hjt' | hj0
          · let m := R.P1.length - 1 - (j.val - (t + 1))
            have hm : m < R.P1.length := by omega
            have huj : uC j = R.P1[m]'hm := by
              rw [fin_apply_eq uC (t + 1 + (j.val - (t + 1))) (by omega) (by omega), huP1 _ (by omega)]
            have hwj : wC j = R.pm (R.P1[m]'hm) := by rw [← hpmC j, huj]
            by_cases hmlast : m + 1 = R.P1.length
            · have hz1 : wC j = R.z₁ := by
                rw [hwj, getElem_eq_of_idx_eq4 R.P1 hm (by omega : R.P1.length - 1 < R.P1.length) (by omega), R.hP1.last_eq (by omega)]
              exact ⟨L, by rw [← hui, ← hz1]; exact hL_pm', fun u hu ↦ Or.inl hu⟩
            · have hm1 : m + 1 < R.P1.length := by omega
              have hwj' : wC j = pm' (R.P1[m + 1]'hm1) := by rw [hwj, ← hP1_step m hm1]
              obtain ⟨hac, _⟩ := altChain_splice_suffix (a := R.P2[i.val - 1]'hi_P2) hm1 (by rw [← hui, ← hwj']; exact hL_pm') hP1_ac
                (fun u hu hm' ↦ hL_disj_P1 u hu (List.mem_of_mem_drop hm'))
              exact ⟨L ++ R.P1.drop (m + 1), hac, fun u hu ↦ (List.mem_append.mp hu).imp id List.mem_of_mem_drop⟩
          · have hwj : wC j = R.pm v₁ := by rw [← hpmC j, fin_apply_eq uC 0 (by omega) hj0, hu0]
            by_cases hp1 : R.P1.length = 0
            · have hz1 : wC j = R.z₁ := by rw [hwj, R.hP1.empty_eq hp1]
              exact ⟨L, by rw [← hui, ← hz1]; exact hL_pm', fun u hu ↦ Or.inl hu⟩
            · have hwj' : wC j = pm' (R.P1[0]'(by omega)) := by rw [hwj, ← hP1_pm0 (by omega)]
              obtain ⟨hac, _⟩ := altChain_splice_suffix (a := R.P2[i.val - 1]'hi_P2) (m := 0) (by omega) (by rw [← hui, ← hwj']; exact hL_pm') hP1_ac
                (fun u hu hm' ↦ hL_disj_P1 u hu (List.mem_of_mem_drop hm'))
              exact ⟨L ++ R.P1.drop 0, hac, fun u hu ↦ (List.mem_append.mp hu).imp id List.mem_of_mem_drop⟩
        rcases hE_ex with ⟨E, hE, hE_mem⟩
        have hfe_Pmid' : feW pm' (pm' R.u_b) R.Pmid = feW R.pm (R.pm R.u_b) R.Pmid := by
          cases hm : R.Pmid with
          | nil => simp [feW, hpm'_ub]
          | cons x xs => simp [feW, hpm'_Pmid x (by rw [hm]; simp)]
        exact not_pfaffian_of_H32g_c hpf hadj hdeg (D.hc_pair.imp And.symm And.symm).symm pm' hpm' R.u_b
          (fun h ↦ R.hub0 (Subtype.ext h)) (fun h ↦ R.hub1 (Subtype.ext h))
          R.z₂ R.z₁ R.hz12.symm hpm'_v0 h02'
          R.P2 R.Lu2 R.Lu1 R.Pmid hP2_mc
          (altChain_of_pm_eq R.hLu2 hpm'_Lu2) (altChain_of_pm_eq R.hLu1 hpm'_Lu1)
          (by rw [hpm'_ub]; exact altChain_of_pm_eq R.hPmid hpm'_Pmid)
          (by rw [hpm'_v1]; exact D.hc2)
          (by rw [hfe_Pmid']; exact D.hcM)
          (i.val - 1) hi_P2 E hE
          (fun A hA u hu ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
            rcases hA with rfl | rfl | rfl | rfl | rfl
            · have h := R.hav R.P2 (by simp) u hu; exact ⟨fun hv ↦ h.1 (Subtype.ext hv), fun hv ↦ h.2.1 (Subtype.ext hv), h.2.2⟩
            · have h := R.hav R.Lu2 (by simp) u hu; exact ⟨fun hv ↦ h.1 (Subtype.ext hv), fun hv ↦ h.2.1 (Subtype.ext hv), h.2.2⟩
            · have h := R.hav R.Lu1 (by simp) u hu; exact ⟨fun hv ↦ h.1 (Subtype.ext hv), fun hv ↦ h.2.1 (Subtype.ext hv), h.2.2⟩
            · have h := R.hav R.Pmid (by simp) u hu; exact ⟨fun hv ↦ h.1 (Subtype.ext hv), fun hv ↦ h.2.1 (Subtype.ext hv), h.2.2⟩
            · rcases hE_mem u hu with hL_m | hP1_m
              · have h := hL_av u hL_m; exact ⟨fun hv ↦ h.1 (Subtype.ext hv), fun hv ↦ h.2.1 (Subtype.ext hv), h.2.2⟩
              · have h := R.hav R.P1 (by simp) u hP1_m; exact ⟨fun hv ↦ h.1 (Subtype.ext hv), fun hv ↦ h.2.1 (Subtype.ext hv), h.2.2⟩)
          (fun a b hab u hu ↦ by
            have hE_vs_P2 : ∀ x ∈ E, x ∉ R.P2 := fun x hx ↦
              (hE_mem x hx).elim (hL_disj_P2 x) (R.hdisj 0 1 (by decide) x)
            have hE_vs_Lu2 : ∀ x ∈ E, x ∉ R.Lu2 := fun x hx ↦
              (hE_mem x hx).elim (fun h ↦ (hL_disj_s_in x h).2.2) (R.hdisj 0 3 (by decide) x)
            have hE_vs_Lu1 : ∀ x ∈ E, x ∉ R.Lu1 := fun x hx ↦
              (hE_mem x hx).elim (fun h ↦ (hL_disj_s_in x h).2.1) (R.hdisj 0 2 (by decide) x)
            have hE_vs_Pmid : ∀ x ∈ E, x ∉ R.Pmid := fun x hx ↦
              (hE_mem x hx).elim (fun h ↦ (hL_disj_s_in x h).1) (R.hdisj 0 4 (by decide) x)
            fin_cases a <;> fin_cases b <;> dsimp at hu ⊢
            all_goals first
              | exact absurd rfl hab
              | exact hE_vs_P2 u hu | exact fun h ↦ hE_vs_P2 u h hu
              | exact hE_vs_Lu2 u hu | exact fun h ↦ hE_vs_Lu2 u h hu
              | exact hE_vs_Lu1 u hu | exact fun h ↦ hE_vs_Lu1 u h hu
              | exact hE_vs_Pmid u hu | exact fun h ↦ hE_vs_Pmid u h hu
              | exact R.hdisj 1 3 (by decide) u hu | exact R.hdisj 3 1 (by decide) u hu
              | exact R.hdisj 1 2 (by decide) u hu | exact R.hdisj 2 1 (by decide) u hu
              | exact R.hdisj 1 4 (by decide) u hu | exact R.hdisj 4 1 (by decide) u hu
              | exact R.hdisj 3 2 (by decide) u hu | exact R.hdisj 2 3 (by decide) u hu
              | exact R.hdisj 3 4 (by decide) u hu | exact R.hdisj 4 3 (by decide) u hu
              | exact R.hdisj 2 4 (by decide) u hu | exact R.hdisj 4 2 (by decide) u hu)
      · -- Outcome 2: t < i (uC i ∈ P1), 1 ≤ j ≤ t (wC j on P2 ∪ {z₂}) → directly apply not_pfaffian_of_H32g_c!
        have hL_av : ∀ u ∈ L, u ≠ v₀ ∧ u ≠ v₁ ∧ u ≠ R.u_b := fun u hu ↦ by
          refine ⟨fun h ↦ hL_notC u hu ⟨t, by omega⟩ (h.trans hut.symm),
                  fun h ↦ hL_notC u hu ⟨0, by omega⟩ (h.trans hu0.symm), fun h ↦ ?_⟩
          subst h; exact hs_ne (hL_side R.u_b hu d_ub rfl).symm
        have hL_disj_s_in : ∀ u ∈ L, u ∉ R.Pmid ∧ u ∉ R.Lu1 ∧ u ∉ R.Lu2 ∧ u ∉ D.Q := fun u hu ↦ by
          let du : Dart H := ⟨((u, R.pm u), false), R.hpm u⟩
          have hsu : S (M.faceOf du) = s := hL_side u hu du rfl
          refine ⟨fun h ↦ hs_ne (hsu.symm.trans (hPmid_side u h du rfl)),
                  fun h ↦ hs_ne (hsu.symm.trans (hLu1_side u h du rfl)),
                  fun h ↦ hs_ne (hsu.symm.trans (hLu2_side u h du rfl)),
                  fun h ↦ hs_ne (hsu.symm.trans (hQ_side u h du rfl))⟩
        have hL_disj_P1 : ∀ u ∈ L, u ∉ R.P1 := fun u hu hp ↦ by
          obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hp
          exact hL_notC _ hu ⟨t + 1 + (R.P1.length - 1 - m), by omega⟩
            (by rw [huP1 (R.P1.length - 1 - m) (by omega)]; exact getElem_eq_of_idx_eq4 R.P1 hm (by omega) (by omega))
        have hL_disj_P2 : ∀ u ∈ L, u ∉ R.P2 := fun u hu hp ↦ by
          obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hp
          exact hL_notC _ hu ⟨1 + m, by omega⟩ (huP2 m hm).symm
        let kP1 := R.P1.length - 1 - (i.val - (t + 1))
        have hkP1 : kP1 < R.P1.length := by omega
        have hui : uC i = R.P1[kP1]'hkP1 := by
          rw [fin_apply_eq uC (t + 1 + (i.val - (t + 1))) (by omega) (by omega), huP1 _ (by omega)]
        have hE_ex : ∃ E : List {u : U // u ≠ u₂},
            AltChain H R.pm (R.P1[kP1]'hkP1) R.z₂ E ∧ (∀ u ∈ E, u ∈ L ∨ u ∈ R.P2) := by
          by_cases hjeq : j.val = t
          · have hwj : wC j = R.z₂ := by rw [← hpmC j, fin_apply_eq uC t (by omega) hjeq, hut, R.h02]
            exact ⟨L, by rw [← hui, ← hwj]; exact hL, fun u hu ↦ Or.inl hu⟩
          · have hm : j.val - 1 < R.P2.length := by omega
            have hwj : wC j = R.pm (R.P2[j.val - 1]'hm) := by
              rw [← hpmC j, fin_apply_eq uC (1 + (j.val - 1)) (by omega) (by omega), huP2 (j.val - 1) hm]
            obtain ⟨hac, _⟩ := altChain_splice_suffix (a := R.P1[kP1]'hkP1) hm (by rw [← hui, ← hwj]; exact hL) R.hP2
              (fun u hu hm' ↦ hL_disj_P2 u hu (List.mem_of_mem_drop hm'))
            exact ⟨L ++ R.P2.drop (j.val - 1), hac, fun u hu ↦ (List.mem_append.mp hu).imp id List.mem_of_mem_drop⟩
        rcases hE_ex with ⟨E, hE, hE_mem⟩
        rcases hQ_Pmid with ⟨Pmid', hPmid', hPmid'_fe, hPmid'_mem⟩
        exact not_pfaffian_of_H32g_c hpf hadj hdeg D.hc_pair R.pm R.hpm R.u_b
          (fun h ↦ R.hub0 (Subtype.ext h)) (fun h ↦ R.hub1 (Subtype.ext h))
          R.z₁ R.z₂ R.hz12 R.h02 R.h01
          R.P1 R.Lu1 R.Lu2 Pmid' R.hP1 R.hLu1 R.hLu2 hPmid' D.hc1
          (by rw [hPmid'_fe]; exact D.hcQ)
          kP1 hkP1 E hE
          (fun A hA u hu ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
            rcases hA with rfl | rfl | rfl | rfl | rfl
            · have h := R.hav R.P1 (by simp) u hu; exact ⟨fun hv ↦ h.1 (Subtype.ext hv), fun hv ↦ h.2.1 (Subtype.ext hv), h.2.2⟩
            · have h := R.hav R.Lu1 (by simp) u hu; exact ⟨fun hv ↦ h.1 (Subtype.ext hv), fun hv ↦ h.2.1 (Subtype.ext hv), h.2.2⟩
            · have h := R.hav R.Lu2 (by simp) u hu; exact ⟨fun hv ↦ h.1 (Subtype.ext hv), fun hv ↦ h.2.1 (Subtype.ext hv), h.2.2⟩
            · rcases hPmid'_mem u hu with hQ_m | hPm_m
              · have h := D.hQ_av u hQ_m; exact ⟨fun hv ↦ h.2.1 (Subtype.ext hv), fun hv ↦ h.1 (Subtype.ext hv), h.2.2⟩
              · have h := R.hav R.Pmid (by simp) u hPm_m; exact ⟨fun hv ↦ h.1 (Subtype.ext hv), fun hv ↦ h.2.1 (Subtype.ext hv), h.2.2⟩
            · rcases hE_mem u hu with hL_m | hP2_m
              · have h := hL_av u hL_m; exact ⟨fun hv ↦ h.1 (Subtype.ext hv), fun hv ↦ h.2.1 (Subtype.ext hv), h.2.2⟩
              · have h := R.hav R.P2 (by simp) u hP2_m; exact ⟨fun hv ↦ h.1 (Subtype.ext hv), fun hv ↦ h.2.1 (Subtype.ext hv), h.2.2⟩)
          (fun a b hab u hu ↦ by
            have hPm'_vs_P1 : ∀ x ∈ Pmid', x ∉ R.P1 := fun x hx ↦
              (hPmid'_mem x hx).elim (D.hQP1 x) (R.hdisj 4 0 (by decide) x)
            have hPm'_vs_Lu1 : ∀ x ∈ Pmid', x ∉ R.Lu1 := fun x hx ↦
              (hPmid'_mem x hx).elim (D.hQLu1 x) (R.hdisj 4 2 (by decide) x)
            have hPm'_vs_Lu2 : ∀ x ∈ Pmid', x ∉ R.Lu2 := fun x hx ↦
              (hPmid'_mem x hx).elim (D.hQLu2 x) (R.hdisj 4 3 (by decide) x)
            have hE_vs_P1 : ∀ x ∈ E, x ∉ R.P1 := fun x hx ↦
              (hE_mem x hx).elim (hL_disj_P1 x) (R.hdisj 1 0 (by decide) x)
            have hE_vs_Lu1 : ∀ x ∈ E, x ∉ R.Lu1 := fun x hx ↦
              (hE_mem x hx).elim (fun h ↦ (hL_disj_s_in x h).2.1) (R.hdisj 1 2 (by decide) x)
            have hE_vs_Lu2 : ∀ x ∈ E, x ∉ R.Lu2 := fun x hx ↦
              (hE_mem x hx).elim (fun h ↦ (hL_disj_s_in x h).2.2.1) (R.hdisj 1 3 (by decide) x)
            have hE_vs_Pm' : ∀ x ∈ E, x ∉ Pmid' := fun x hx hm ↦ by
              rcases hE_mem x hx with h1 | h1 <;> rcases hPmid'_mem x hm with h2 | h2
              · exact (hL_disj_s_in x h1).2.2.2 h2
              · exact (hL_disj_s_in x h1).1 h2
              · exact D.hQP2 x h2 h1
              · exact R.hdisj 1 4 (by decide) x h1 h2
            fin_cases a <;> fin_cases b <;> dsimp at hu ⊢
            all_goals first
              | exact absurd rfl hab
              | exact hPm'_vs_P1 u hu | exact fun h ↦ hPm'_vs_P1 u h hu
              | exact hPm'_vs_Lu1 u hu | exact fun h ↦ hPm'_vs_Lu1 u h hu
              | exact hPm'_vs_Lu2 u hu | exact fun h ↦ hPm'_vs_Lu2 u h hu
              | exact hE_vs_P1 u hu | exact fun h ↦ hE_vs_P1 u h hu
              | exact hE_vs_Lu1 u hu | exact fun h ↦ hE_vs_Lu1 u h hu
              | exact hE_vs_Lu2 u hu | exact fun h ↦ hE_vs_Lu2 u h hu
              | exact hE_vs_Pm' u hu | exact fun h ↦ hE_vs_Pm' u h hu
              | exact R.hdisj 0 2 (by decide) u hu | exact R.hdisj 2 0 (by decide) u hu
              | exact R.hdisj 0 3 (by decide) u hu | exact R.hdisj 3 0 (by decide) u hu
              | exact R.hdisj 2 3 (by decide) u hu | exact R.hdisj 3 2 (by decide) u hu)

end Case3O2Close4
end MathLean.Erdos151.D5.BicWCaseB

-- === Merged from hbicw_case3_o2_close5.lean ===
namespace MathLean.Erdos151.D5.BicWCaseB

open MathLean.Erdos151.D1 MathLean.Erdos151.D2 MathLean.Erdos151.D3 MathLean.Erdos151.D5
open MathLean.Erdos151.D5.SphereMap
open MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.CaseB2
open MathLean.Erdos151.D5.BicW

section Case3O2Close5

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

private lemma getElem_eq_of_idx_eq5 {α : Type*} (L : List α) {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (h : i = j) :
    L[i]'hi = L[j]'hj := by subst h; rfl

/-! ### Chunk 1: Symmetric PM Lift & Unified Opposite-Direction K_{3,3} Theorem for H32b -/

/-- Lift a PM pm of H = bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂ to G for any ordering (c₁, c₂) of {u₁, u₂},
mapping c₁ ↦ (pm v₁).1, c₂ ↦ w₀, and u ≠ c₁, c₂ ↦ (pm ⟨u, _⟩).1. -/
def liftPM_pair {G : BipGraph U W} {u₀ u₁ u₂ c₁ c₂ : U} {w₀ : W}
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hpair : (c₁ = u₁ ∧ c₂ = u₂) ∨ (c₁ = u₂ ∧ c₂ = u₁))
    (pm : {u : U // u ≠ u₂} ≃ {w : W // w ≠ w₀}) : U ≃ W where
  toFun u :=
    if hu1 : u = c₁ then (pm ⟨u₁, hdeg.1⟩).1
    else if hu2 : u = c₂ then w₀
    else (pm ⟨u, by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption⟩).1
  invFun w :=
    if hw1 : w = (pm ⟨u₁, hdeg.1⟩).1 then c₁
    else if hw0 : w = w₀ then c₂
    else (pm.symm ⟨w, hw0⟩).1
  left_inv u := by
    have hc12 : c₁ ≠ c₂ := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hdeg.1; exact hdeg.1.symm
    by_cases hu1 : u = c₁
    · subst hu1; simp
    · by_cases hu2 : u = c₂
      · subst hu2; simp [hc12.symm, (pm ⟨u₁, hdeg.1⟩).2.symm]
      · have hu_ne_u1 : u ≠ u₁ := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hu_ne_u2 : u ≠ u₂ := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hpm_ne : (pm ⟨u, hu_ne_u2⟩).1 ≠ (pm ⟨u₁, hdeg.1⟩).1 := fun h ↦
          hu_ne_u1 (congrArg Subtype.val (pm.injective (Subtype.ext h)))
        simp [hu1, hu2, hpm_ne, (pm ⟨u, hu_ne_u2⟩).2]
  right_inv w := by
    have hc12 : c₁ ≠ c₂ := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hdeg.1; exact hdeg.1.symm
    by_cases hw1 : w = (pm ⟨u₁, hdeg.1⟩).1
    · subst hw1; simp
    · by_cases hw0 : w = w₀
      · subst hw0; simp [(pm ⟨u₁, hdeg.1⟩).2.symm, hc12.symm]
      · have hsym_ne1 : (pm.symm ⟨w, hw0⟩).1 ≠ u₁ := fun h ↦
          hw1 (congrArg Subtype.val (by
            have h1 : pm.symm ⟨w, hw0⟩ = ⟨u₁, hdeg.1⟩ := Subtype.ext h
            have h2 : pm ⟨u₁, hdeg.1⟩ = ⟨w, hw0⟩ := by rw [← h1, pm.apply_symm_apply]
            exact h2.symm))
        have hsym_ne2 : (pm.symm ⟨w, hw0⟩).1 ≠ u₂ := (pm.symm ⟨w, hw0⟩).2
        have hsym_nec1 : (pm.symm ⟨w, hw0⟩).1 ≠ c₁ := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hsym_nec2 : (pm.symm ⟨w, hw0⟩).1 ≠ c₂ := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        simp [hw1, hw0, hsym_nec1, hsym_nec2]

lemma liftPM_pair_c1 {G : BipGraph U W} {u₀ u₁ u₂ c₁ c₂ : U} {w₀ : W}
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hpair : (c₁ = u₁ ∧ c₂ = u₂) ∨ (c₁ = u₂ ∧ c₂ = u₁))
    (pm : {u : U // u ≠ u₂} ≃ {w : W // w ≠ w₀}) :
    liftPM_pair hdeg hpair pm c₁ = (pm ⟨u₁, hdeg.1⟩).1 := by
  simp [liftPM_pair]

lemma liftPM_pair_c2 {G : BipGraph U W} {u₀ u₁ u₂ c₁ c₂ : U} {w₀ : W}
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hpair : (c₁ = u₁ ∧ c₂ = u₂) ∨ (c₁ = u₂ ∧ c₂ = u₁))
    (pm : {u : U // u ≠ u₂} ≃ {w : W // w ≠ w₀}) :
    liftPM_pair hdeg hpair pm c₂ = w₀ := by
  have hc12 : c₁ ≠ c₂ := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hdeg.1; exact hdeg.1.symm
  simp [liftPM_pair, hc12.symm]

lemma liftPM_pair_ne {G : BipGraph U W} {u₀ u₁ u₂ c₁ c₂ : U} {w₀ : W}
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hpair : (c₁ = u₁ ∧ c₂ = u₂) ∨ (c₁ = u₂ ∧ c₂ = u₁))
    (pm : {u : U // u ≠ u₂} ≃ {w : W // w ≠ w₀})
    (u : {u : U // u ≠ u₂}) (hu : u.1 ≠ u₁) :
    liftPM_pair hdeg hpair pm u.1 = (pm u).1 := by
  have hc1 : u.1 ≠ c₁ := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu; exact u.2
  have hc2 : u.1 ≠ c₂ := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact u.2; exact hu
  simp [liftPM_pair, hc1, hc2]

lemma liftPM_pair_adj {G : BipGraph U W} {u₀ u₁ u₂ c₁ c₂ : U} {w₀ : W}
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hpair : (c₁ = u₁ ∧ c₂ = u₂) ∨ (c₁ = u₂ ∧ c₂ = u₁))
    (pm : {u : U // u ≠ u₂} ≃ {w : W // w ≠ w₀})
    (hpm : ∀ u, (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj u (pm u))
    (hc1 : G.adj c₁ (pm ⟨u₁, hdeg.1⟩).1) :
    ∀ u, G.adj u (liftPM_pair hdeg hpair pm u) := by
  intro u
  by_cases hu1 : u = c₁
  · subst hu1; rw [liftPM_pair_c1]; exact hc1
  · by_cases hu2 : u = c₂
    · subst hu2; rw [liftPM_pair_c2]
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ((hdeg.2 _).mpr (Or.inr rfl)).1
      · exact ((hdeg.2 _).mpr (Or.inl rfl)).1
    · have hne1 : u ≠ u₁ := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hne2 : u ≠ u₂ := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      rw [liftPM_pair_ne hdeg hpair pm ⟨u, hne2⟩ hne1]
      exact hadj_of_bicontractW_ne hne1 (hpm ⟨u, hne2⟩)

lemma altChain_lift_pair {G : BipGraph U W} {u₀ u₁ u₂ c₁ c₂ : U} {w₀ : W}
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hpair : (c₁ = u₁ ∧ c₂ = u₂) ∨ (c₁ = u₂ ∧ c₂ = u₁))
    (pm : {u : U // u ≠ u₂} ≃ {w : W // w ≠ w₀})
    {a : {u : U // u ≠ u₂}} {b : {w : W // w ≠ w₀}} {L : List {u : U // u ≠ u₂}}
    (hL : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm a b L)
    (ha : a.1 ≠ u₁) (hav : ∀ u ∈ L, u.1 ≠ u₁) :
    AltChain G (liftPM_pair hdeg hpair pm) a.1 b.1 (L.map Subtype.val) := by
  refine ⟨hL.nodup.map Subtype.val_injective, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h0' : L.length = 0 := by simpa using h0
    exact hadj_of_bicontractW_ne ha (hL.empty_adj h0')
  · intro hpos
    have hpos' : 0 < L.length := by simpa using hpos
    simp only [List.getElem_map]
    rw [liftPM_pair_ne hdeg hpair pm (L[0]'hpos') (hav _ (List.getElem_mem hpos'))]
    exact hadj_of_bicontractW_ne ha (hL.head_adj hpos')
  · intro k hk
    have hk' : k + 1 < L.length := by simpa using hk
    simp only [List.getElem_map]
    rw [liftPM_pair_ne hdeg hpair pm (L[k + 1]'hk') (hav _ (List.getElem_mem hk'))]
    exact hadj_of_bicontractW_ne (hav _ (List.getElem_mem (by omega))) (hL.mid_adj k hk')
  · intro hpos
    have hpos' : 0 < L.length := by simpa using hpos
    simp only [List.length_map, List.getElem_map]
    exact hadj_of_bicontractW_ne (hav _ (List.getElem_mem (by omega))) (hL.last_adj hpos')

lemma altChain_lift_pair_from_c {G : BipGraph U W} {u₀ u₁ u₂ c₁ c₂ c : U} {w₀ : W}
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hpair : (c₁ = u₁ ∧ c₂ = u₂) ∨ (c₁ = u₂ ∧ c₂ = u₁))
    (pm : {u : U // u ≠ u₂} ≃ {w : W // w ≠ w₀})
    {b : {w : W // w ≠ w₀}} {L : List {u : U // u ≠ u₂}}
    (hL : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ b L)
    (hc : G.adj c (feW pm b L).1) (hav : ∀ u ∈ L, u.1 ≠ u₁) :
    AltChain G (liftPM_pair hdeg hpair pm) c b.1 (L.map Subtype.val) := by
  refine ⟨hL.nodup.map Subtype.val_injective, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h0' : L.length = 0 := by simpa using h0
    rcases L with _ | ⟨x, xs⟩
    · simpa [feW] using hc
    · simp at h0'
  · intro hpos
    have hpos' : 0 < L.length := by simpa using hpos
    simp only [List.getElem_map]
    rw [liftPM_pair_ne hdeg hpair pm (L[0]'hpos') (hav _ (List.getElem_mem hpos'))]
    rcases L with _ | ⟨x, xs⟩
    · simp at hpos'
    · simpa [feW] using hc
  · intro k hk
    have hk' : k + 1 < L.length := by simpa using hk
    simp only [List.getElem_map]
    rw [liftPM_pair_ne hdeg hpair pm (L[k + 1]'hk') (hav _ (List.getElem_mem hk'))]
    exact hadj_of_bicontractW_ne (hav _ (List.getElem_mem (by omega))) (hL.mid_adj k hk')
  · intro hpos
    have hpos' : 0 < L.length := by simpa using hpos
    simp only [List.length_map, List.getElem_map]
    exact hadj_of_bicontractW_ne (hav _ (List.getElem_mem (by omega))) (hL.last_adj hpos')

lemma matchedChain_lift_pair_c1 {G : BipGraph U W} {u₀ u₁ u₂ c₁ c₂ : U} {w₀ : W}
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hpair : (c₁ = u₁ ∧ c₂ = u₂) ∨ (c₁ = u₂ ∧ c₂ = u₁))
    (pm : {u : U // u ≠ u₂} ≃ {w : W // w ≠ w₀})
    {b : {w : W // w ≠ w₀}} {L : List {u : U // u ≠ u₂}}
    (hL : MatchedChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ b L)
    (hav : ∀ u ∈ L, u.1 ≠ u₁) :
    MatchedChain G (liftPM_pair hdeg hpair pm) c₁ b.1 (L.map Subtype.val) := by
  refine ⟨hL.nodup.map Subtype.val_injective, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h0' : L.length = 0 := by simpa using h0
    rw [liftPM_pair_c1]; exact congrArg Subtype.val (hL.empty_eq h0')
  · intro hpos
    have hpos' : 0 < L.length := by simpa using hpos
    simp only [List.getElem_map]
    rw [liftPM_pair_c1]
    exact hadj_of_bicontractW_ne (hav _ (List.getElem_mem hpos')) (hL.head_adj hpos')
  · intro k hk
    have hk' : k + 1 < L.length := by simpa using hk
    simp only [List.getElem_map]
    rw [liftPM_pair_ne hdeg hpair pm (L[k]'(by omega)) (hav _ (List.getElem_mem (by omega)))]
    exact hadj_of_bicontractW_ne (hav _ (List.getElem_mem hk')) (hL.mid_adj k hk')
  · intro hpos
    have hpos' : 0 < L.length := by simpa using hpos
    simp only [List.length_map, List.getElem_map]
    rw [liftPM_pair_ne hdeg hpair pm (L[L.length - 1]'(by omega)) (hav _ (List.getElem_mem (by omega)))]
    exact congrArg Subtype.val (hL.last_eq hpos')

lemma matchedChain_drop_suffix_pair {G : BipGraph U W} {u₀ u₁ u₂ c₁ c₂ : U} {w₀ : W}
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hpair : (c₁ = u₁ ∧ c₂ = u₂) ∨ (c₁ = u₂ ∧ c₂ = u₁))
    (pm : {u : U // u ≠ u₂} ≃ {w : W // w ≠ w₀})
    {b : {w : W // w ≠ w₀}} {P1 : List {u : U // u ≠ u₂}}
    (hP1 : MatchedChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ b P1)
    (hav : ∀ u ∈ P1, u.1 ≠ u₁)
    (k : ℕ) (hk : k < P1.length) :
    MatchedChain G (liftPM_pair hdeg hpair pm) (P1[k]'hk).1 b.1 ((P1.drop (k + 1)).map Subtype.val) := by
  have hmc := matchedChain_drop_suffix (pm := pm) hP1 hk
  refine ⟨hmc.nodup.map Subtype.val_injective, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h0' : (P1.drop (k + 1)).length = 0 := by simpa using h0
    rw [liftPM_pair_ne hdeg hpair pm (P1[k]'hk) (hav _ (List.getElem_mem hk))]
    exact congrArg Subtype.val (hmc.empty_eq h0')
  · intro hpos
    have hpos' : 0 < (P1.drop (k + 1)).length := by simpa using hpos
    simp only [List.getElem_map]
    rw [liftPM_pair_ne hdeg hpair pm (P1[k]'hk) (hav _ (List.getElem_mem hk))]
    exact hadj_of_bicontractW_ne (hav _ (List.mem_of_mem_drop (List.getElem_mem hpos'))) (hmc.head_adj hpos')
  · intro j hj
    have hj' : j + 1 < (P1.drop (k + 1)).length := by simpa using hj
    simp only [List.getElem_map]
    rw [liftPM_pair_ne hdeg hpair pm ((P1.drop (k + 1))[j]'(by omega))
      (hav _ (List.mem_of_mem_drop (List.getElem_mem (by omega))))]
    exact hadj_of_bicontractW_ne (hav _ (List.mem_of_mem_drop (List.getElem_mem hj'))) (hmc.mid_adj j hj')
  · intro hpos
    have hpos' : 0 < (P1.drop (k + 1)).length := by simpa using hpos
    simp only [List.length_map, List.getElem_map]
    rw [liftPM_pair_ne hdeg hpair pm ((P1.drop (k + 1))[(P1.drop (k + 1)).length - 1]'(by omega))
      (hav _ (List.mem_of_mem_drop (List.getElem_mem (by omega))))]
    exact congrArg Subtype.val (hmc.last_eq hpos')

/-- Reverse prefix of AltChain P22 from P22[k] back to c₂, followed by c₂ —[pmG]— w₀,
giving a MatchedChain G pmG (P22[k]).1 w₀. -/
lemma altChain_rev_to_matchedChain_pair {G : BipGraph U W} {u₀ u₁ u₂ c₁ c₂ : U} {w₀ : W}
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hpair : (c₁ = u₁ ∧ c₂ = u₂) ∨ (c₁ = u₂ ∧ c₂ = u₁))
    (pm : {u : U // u ≠ u₂} ≃ {w : W // w ≠ w₀})
    {b : {w : W // w ≠ w₀}} {P : List {u : U // u ≠ u₂}}
    (hP : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ b P)
    (hc2 : G.adj c₂ (feW pm b P).1) (hav : ∀ u ∈ P, u.1 ≠ u₁)
    (k : ℕ) (hk : k < P.length) :
    MatchedChain G (liftPM_pair hdeg hpair pm) (P[k]'hk).1 w₀
      (((P.take k).reverse).map Subtype.val ++ [c₂]) := by
  let pmG := liftPM_pair hdeg hpair pm
  let pre := (P.take k).reverse
  have hpre_len : pre.length = k := by simp [pre, List.length_take]; omega
  have hpre_get : ∀ i (hi : i < k), pre[i]'(by omega) = P[k - 1 - i]'(by omega) := by
    intro i hi; simp [pre, List.getElem_reverse, List.getElem_take, Nat.min_eq_left (Nat.le_of_lt hk)]
  have hc2_not_pre : c₂ ∉ pre.map Subtype.val := by
    intro h
    rcases List.mem_map.mp h with ⟨u, hu, heq⟩
    have huP : u ∈ P := List.mem_of_mem_take (List.mem_reverse.mp hu)
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact u.2 heq
    · exact hav u huP heq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    exact ⟨(List.nodup_reverse.mpr hP.nodup.take).map Subtype.val_injective, List.nodup_singleton _,
      fun x hx y hy heq ↦ hc2_not_pre ((List.mem_singleton.mp hy ▸ heq) ▸ hx)⟩
  · intro h0; simp at h0
  · intro hpos
    by_cases hk0 : k = 0
    · have hlen : (pre.map Subtype.val).length = 0 := by simp [hpre_len, hk0]
      have hget : (pre.map Subtype.val ++ [c₂])[0]'hpos = c₂ := by
        rw [List.getElem_append_right (by omega)]; simp [hlen]
      rw [hget, liftPM_pair_ne hdeg hpair pm (P[k]'hk) (hav _ (List.getElem_mem hk))]
      rcases P with _ | ⟨x, xs⟩
      · simp at hk
      · simp only [feW] at hc2
        have hPk : (x :: xs)[k]'hk = x := by subst hk0; rfl
        rw [hPk]; exact hc2
    · have hlt : 0 < (pre.map Subtype.val).length := by simp [hpre_len]; omega
      rw [List.getElem_append_left hlt, List.getElem_map,
          hpre_get 0 (by omega), liftPM_pair_ne hdeg hpair pm (P[k]'hk) (hav _ (List.getElem_mem hk))]
      have hm := hP.mid_adj (k - 1) (by omega)
      have heq : P[k - 1 + 1]'(by omega) = P[k]'hk := getElem_eq_of_idx_eq5 P _ _ (by omega)
      rw [heq] at hm
      exact hadj_of_bicontractW_ne (hav _ (List.getElem_mem (by omega))) hm
  · intro j hj
    have hj_lt : j + 1 < k + 1 := by simp [pre] at hj; omega
    have hj_pre : j < (pre.map Subtype.val).length := by simp [hpre_len]; omega
    rw [List.getElem_append_left hj_pre, List.getElem_map, hpre_get j (by omega),
        liftPM_pair_ne hdeg hpair pm (P[k - 1 - j]'(by omega)) (hav _ (List.getElem_mem (by omega)))]
    by_cases hlast : j + 1 = k
    · rw [List.getElem_append_right (by simp [hpre_len]; omega)]
      simp only [List.length_map, hpre_len, hlast, Nat.sub_self, List.getElem_singleton]
      rcases P with _ | ⟨x, xs⟩
      · simp at hk
      · simp only [feW] at hc2
        have h0 : (x :: xs)[k - 1 - j]'(by omega) = x := by
          have : k - 1 - j = 0 := by omega
          exact getElem_eq_of_idx_eq5 (x :: xs) _ (by simp) this
        rw [h0]; exact hc2
    · have hj1_pre : j + 1 < (pre.map Subtype.val).length := by simp [hpre_len]; omega
      rw [List.getElem_append_left hj1_pre, List.getElem_map, hpre_get (j + 1) (by omega)]
      have hm := hP.mid_adj (k - 1 - (j + 1)) (by omega)
      have heq : P[k - 1 - (j + 1) + 1]'(by omega) = P[k - 1 - j]'(by omega) :=
        getElem_eq_of_idx_eq5 P _ _ (by omega)
      rw [heq] at hm
      exact hadj_of_bicontractW_ne (hav _ (List.getElem_mem (by omega))) hm
  · intro hpos
    have hidx : (pre.map Subtype.val ++ [c₂]).length - 1 = (pre.map Subtype.val).length := by simp
    rw [List.getElem_append_right (by simp)]
    simp only [hidx, Nat.sub_self, List.getElem_singleton]
    exact liftPM_pair_c2 hdeg hpair pm

/-- Reverse prefix of MatchedChain P11 from P11[k] back to c₁, followed by c₁ — w₀,
giving an AltChain G pmG (P11[k]).1 w₀. -/
lemma matchedChain_pre_to_altChain_pair {G : BipGraph U W} {u₀ u₁ u₂ c₁ c₂ : U} {w₀ : W}
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hpair : (c₁ = u₁ ∧ c₂ = u₂) ∨ (c₁ = u₂ ∧ c₂ = u₁))
    (pm : {u : U // u ≠ u₂} ≃ {w : W // w ≠ w₀})
    {b : {w : W // w ≠ w₀}} {P : List {u : U // u ≠ u₂}}
    (hP : MatchedChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) pm ⟨u₁, hdeg.1⟩ b P)
    (hav : ∀ u ∈ P, u.1 ≠ u₁)
    (k : ℕ) (hk : k < P.length) :
    AltChain G (liftPM_pair hdeg hpair pm) (P[k]'hk).1 w₀
      (((P.take k).reverse).map Subtype.val ++ [c₁]) := by
  let pmG := liftPM_pair hdeg hpair pm
  let pre := (P.take k).reverse
  have hpre_len : pre.length = k := by simp [pre, List.length_take]; omega
  have hpre_get : ∀ i (hi : i < k), pre[i]'(by omega) = P[k - 1 - i]'(by omega) := by
    intro i hi; simp [pre, List.getElem_reverse, List.getElem_take, Nat.min_eq_left (Nat.le_of_lt hk)]
  have hc1_not_pre : c₁ ∉ pre.map Subtype.val := by
    intro h
    rcases List.mem_map.mp h with ⟨u, hu, heq⟩
    have huP : u ∈ P := List.mem_of_mem_take (List.mem_reverse.mp hu)
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hav u huP heq
    · exact u.2 heq
  have hc1_w0 : G.adj c₁ w₀ := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ((hdeg.2 _).mpr (Or.inl rfl)).1
    · exact ((hdeg.2 _).mpr (Or.inr rfl)).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    exact ⟨(List.nodup_reverse.mpr hP.nodup.take).map Subtype.val_injective, List.nodup_singleton _,
      fun x hx y hy heq ↦ hc1_not_pre ((List.mem_singleton.mp hy ▸ heq) ▸ hx)⟩
  · intro h0; simp at h0
  · intro hpos
    by_cases hk0 : k = 0
    · have hlen : (pre.map Subtype.val).length = 0 := by simp [hpre_len, hk0]
      have hget : (pre.map Subtype.val ++ [c₁])[0]'hpos = c₁ := by
        rw [List.getElem_append_right (by omega)]; simp [hlen]
      rw [hget, liftPM_pair_c1]
      have h0 : P[k]'hk = P[0]'(by omega) := getElem_eq_of_idx_eq5 P _ _ hk0
      rw [h0]
      exact hadj_of_bicontractW_ne (hav _ (List.getElem_mem (by omega))) (hP.head_adj (by omega))
    · have hlt : 0 < (pre.map Subtype.val).length := by simp [hpre_len]; omega
      rw [List.getElem_append_left hlt, List.getElem_map, hpre_get 0 (by omega),
          getElem_eq_of_idx_eq5 P (by omega) (by omega) (Nat.sub_zero _),
          liftPM_pair_ne hdeg hpair pm (P[k - 1]'(by omega)) (hav _ (List.getElem_mem (by omega)))]
      have hm := hP.mid_adj (k - 1) (by omega)
      have heq : P[k - 1 + 1]'(by omega) = P[k]'hk := getElem_eq_of_idx_eq5 P _ _ (by omega)
      rw [heq] at hm
      exact hadj_of_bicontractW_ne (hav _ (List.getElem_mem hk)) hm
  · intro j hj
    have hj_lt : j + 1 < k + 1 := by simp [pre] at hj; omega
    have hj_pre : j < (pre.map Subtype.val).length := by simp [hpre_len]; omega
    rw [List.getElem_append_left hj_pre, List.getElem_map, hpre_get j (by omega)]
    by_cases hlast : j + 1 = k
    · rw [List.getElem_append_right (by simp [hpre_len]; omega)]
      simp only [List.length_map, hpre_len, hlast, Nat.sub_self, List.getElem_singleton]
      rw [liftPM_pair_c1]
      have h0 : P[k - 1 - j]'(by omega) = P[0]'(by omega) := getElem_eq_of_idx_eq5 P _ _ (by omega)
      rw [h0]
      exact hadj_of_bicontractW_ne (hav _ (List.getElem_mem (by omega))) (hP.head_adj (by omega))
    · have hj1_pre : j + 1 < (pre.map Subtype.val).length := by simp [hpre_len]; omega
      rw [List.getElem_append_left hj1_pre, List.getElem_map, hpre_get (j + 1) (by omega),
          liftPM_pair_ne hdeg hpair pm (P[k - 1 - (j + 1)]'(by omega)) (hav _ (List.getElem_mem (by omega)))]
      have hm := hP.mid_adj (k - 1 - (j + 1)) (by omega)
      have heq : P[k - 1 - (j + 1) + 1]'(by omega) = P[k - 1 - j]'(by omega) :=
        getElem_eq_of_idx_eq5 P _ _ (by omega)
      rw [heq] at hm
      exact hadj_of_bicontractW_ne (hav _ (List.getElem_mem (by omega))) hm
  · intro hpos
    have hidx : (pre.map Subtype.val ++ [c₁]).length - 1 = (pre.map Subtype.val).length := by simp
    rw [List.getElem_append_right (by simp)]
    simp only [hidx, Nat.sub_self, List.getElem_singleton]
    exact hc1_w0

/-- Splice AltChain G pmG x (pmG (P[j])) L with P.drop j (where P is AltChain G pmG a z P)
when L and P.drop j are disjoint. -/
lemma altChain_splice_drop_G {G : BipGraph U W} {pmG : U ≃ W}
    {a x : U} {z : W} {L P : List U} {j : ℕ} (hj : j < P.length)
    (hP : AltChain G pmG a z P)
    (hL : AltChain G pmG x (pmG (P[j]'hj)) L)
    (hdisj : ∀ u ∈ L, u ∉ P.drop j) :
    AltChain G pmG x z (L ++ P.drop j) := by
  have hdrop_len : (P.drop j).length = P.length - j := List.length_drop
  have hdrop_pos : 0 < (P.drop j).length := by omega
  have hdrop_get : ∀ i (hi : i < (P.drop j).length), (P.drop j)[i]'hi = P[j + i]'(by omega) :=
    fun i hi ↦ List.getElem_drop
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    exact ⟨hL.nodup, hP.nodup.drop, fun u hu v hv heq ↦ hdisj u hu (heq ▸ hv)⟩
  · intro h0; simp [hdrop_len] at h0; omega
  · intro hpos
    by_cases hL0 : L.length = 0
    · rw [List.getElem_append_right (by omega)]
      simp only [hL0, Nat.sub_zero, hdrop_get 0 hdrop_pos, Nat.add_zero]
      exact hL.empty_adj hL0
    · rw [List.getElem_append_left (by omega)]
      exact hL.head_adj (by omega)
  · intro k hk
    by_cases hk1 : k + 1 < L.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hk1]
      exact hL.mid_adj k hk1
    · by_cases hk2 : k < L.length
      · have hkl : k = L.length - 1 := by omega
        rw [List.getElem_append_left hk2, List.getElem_append_right (by omega)]
        simp only [show k + 1 - L.length = 0 by omega, hdrop_get 0 hdrop_pos, Nat.add_zero]
        rw [getElem_eq_of_idx_eq5 L hk2 (by omega) hkl]
        exact hL.last_adj (by omega)
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hi1 : k - L.length < (P.drop j).length := by simp at hk; omega
        have hi2 : k + 1 - L.length < (P.drop j).length := by simp at hk; omega
        rw [hdrop_get _ hi1, hdrop_get _ hi2]
        have hm := hP.mid_adj (j + (k - L.length)) (by omega)
        have heq : P[j + (k - L.length) + 1]'(by omega) = P[j + (k + 1 - L.length)]'(by omega) :=
          getElem_eq_of_idx_eq5 P _ _ (by omega)
        rw [heq] at hm; exact hm
  · intro hpos
    rw [List.getElem_append_right (by simp; omega)]
    have hidx : (L ++ P.drop j).length - 1 - L.length = (P.drop j).length - 1 := by simp; omega
    have hi : (L ++ P.drop j).length - 1 - L.length < (P.drop j).length := by omega
    rw [hdrop_get _ hi]
    have heq : P[j + ((L ++ P.drop j).length - 1 - L.length)]'(by omega) = P[P.length - 1]'(by omega) :=
      getElem_eq_of_idx_eq5 P _ _ (by omega)
    rw [heq]; exact hP.last_adj (by omega)

/-- Suffix of an AltChain P after index k: AltChain G pmG (P[k]) z (P.drop (k + 1)). -/
lemma altChain_drop_after_G {G : BipGraph U W} {pmG : U ≃ W}
    {a : U} {z : W} {P : List U} (hP : AltChain G pmG a z P) (k : ℕ) (hk : k < P.length) :
    AltChain G pmG (P[k]'hk) z (P.drop (k + 1)) := by
  have hdrop_len : (P.drop (k + 1)).length = P.length - (k + 1) := List.length_drop
  have hdrop_get : ∀ i (hi : i < (P.drop (k + 1)).length), (P.drop (k + 1))[i]'hi = P[k + 1 + i]'(by omega) :=
    fun i hi ↦ List.getElem_drop
  refine ⟨hP.nodup.drop, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hlast : k = P.length - 1 := by simp at h0; omega
    rw [getElem_eq_of_idx_eq5 P hk (by omega) hlast]
    exact hP.last_adj (by omega)
  · intro hpos
    rw [hdrop_get 0 hpos]; simpa using hP.mid_adj k (by simp at hpos; omega)
  · intro j hj
    rw [hdrop_get j (by omega), hdrop_get (j + 1) hj]
    have hm := hP.mid_adj (k + 1 + j) (by simp at hj; omega)
    have heq : P[k + 1 + j + 1]'(by omega) = P[k + 1 + (j + 1)]'(by omega) :=
      getElem_eq_of_idx_eq5 P _ _ (by omega)
    rw [heq] at hm; exact hm
  · intro hpos
    rw [hdrop_get ((P.drop (k + 1)).length - 1) (by omega)]
    have heq : P[k + 1 + ((P.drop (k + 1)).length - 1)]'(by omega) = P[P.length - 1]'(by omega) :=
      getElem_eq_of_idx_eq5 P _ _ (by simp; omega)
    rw [heq]; exact hP.last_adj (by omega)

set_option maxHeartbeats 800000 in
/-- **Unified opposite-direction K_{3,3} bisubdivision contradiction for H32b:**
Given H32bData with:
- an AltChain L₁ in G (under liftPM_pair) from x₁ ∈ {c₁} ∪ P11 to w₁ ∈ pm(P21) ∪ {z₂},
- an AltChain L₂ in G (under liftPM_pair) from x₂ ∈ {c₂} ∪ P22 to w₂ ∈ pm(P12) ∪ {z₁},
where L₁, L₂ are disjoint from each other and from P11, P12, P21, P22, {u₀, c₁, c₂},
G is NOT Pfaffian! -/
theorem not_pfaffian_of_H32b_opp
    {G : BipGraph U W} {u₀ u₁ u₂ c₁ c₂ : U} {w₀ : W}
    (hpf : HasBipartitePfaffianSigning G) (hadj : G.adj u₀ w₀)
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (D : H32bData G u₀ u₁ u₂ w₀ hdeg c₁ c₂)
    (x₁ : U) (hx1 : x₁ = c₁ ∨ ∃ k : ℕ, ∃ hk : k < D.P11.length, x₁ = (D.P11[k]'hk).1)
    (w₁ : {w : W // w ≠ w₀})
    (hw1 : w₁ = D.z₂ ∨ ∃ j : ℕ, ∃ hj : j < D.P21.length, w₁ = D.pm (D.P21[j]'hj))
    (L₁ : List {u : U // u ≠ u₂})
    (hL1 : AltChain G (liftPM_pair hdeg D.hc_pair D.pm) x₁ w₁.1 (L₁.map Subtype.val))
    (hL1_av : ∀ u ∈ L₁, u.1 ≠ u₀ ∧ u.1 ≠ u₁ ∧ u ∉ D.P11 ∧ u ∉ D.P12 ∧ u ∉ D.P21 ∧ u ∉ D.P22)
    (x₂ : U) (hx2 : x₂ = c₂ ∨ ∃ k : ℕ, ∃ hk : k < D.P22.length, x₂ = (D.P22[k]'hk).1)
    (w₂ : {w : W // w ≠ w₀})
    (hw2 : w₂ = D.z₁ ∨ ∃ j : ℕ, ∃ hj : j < D.P12.length, w₂ = D.pm (D.P12[j]'hj))
    (L₂ : List {u : U // u ≠ u₂})
    (hL2 : AltChain G (liftPM_pair hdeg D.hc_pair D.pm) x₂ w₂.1 (L₂.map Subtype.val))
    (hL2_av : ∀ u ∈ L₂, u.1 ≠ u₀ ∧ u.1 ≠ u₁ ∧ u ∉ D.P11 ∧ u ∉ D.P12 ∧ u ∉ D.P21 ∧ u ∉ D.P22)
    (hL12_disj : ∀ u ∈ L₁, u ∉ L₂) : False := by
  classical
  let pmG := liftPM_pair hdeg D.hc_pair D.pm
  have hpmG : ∀ u, G.adj u (pmG u) := liftPM_pair_adj hdeg D.hc_pair D.pm D.hpm D.hc11
  have hu0_ne_u1 : u₀ ≠ u₁ := (u0_ne_u1_u2_of_hasDegTwoW hdeg).1
  have hu0_ne_u2 : u₀ ≠ u₂ := (u0_ne_u1_u2_of_hasDegTwoW hdeg).2
  have hc12 : c₁ ≠ c₂ := by rcases D.hc_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hdeg.1; exact hdeg.1.symm
  have hu0_ne_c1 : u₀ ≠ c₁ := by rcases D.hc_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu0_ne_u1; exact hu0_ne_u2
  have hu0_ne_c2 : u₀ ≠ c₂ := by rcases D.hc_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu0_ne_u2; exact hu0_ne_u1
  have hc1_w0 : G.adj c₁ w₀ := by
    rcases D.hc_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ((hdeg.2 _).mpr (Or.inl rfl)).1; exact ((hdeg.2 _).mpr (Or.inr rfl)).1
  have hP11_ne : ∀ u ∈ D.P11, u.1 ≠ u₁ ∧ u.1 ≠ u₀ ∧ u.1 ≠ c₁ ∧ u.1 ≠ c₂ := fun u hu ↦ by
    have h := D.hP11_av u hu
    have h1 : u.1 ≠ u₁ := fun e ↦ h.1 (Subtype.ext e)
    have h0 : u.1 ≠ u₀ := fun e ↦ h.2 (Subtype.ext e)
    refine ⟨h1, h0, ?_, ?_⟩
    · rcases D.hc_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h1; exact u.2
    · rcases D.hc_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact u.2; exact h1
  have hP12_ne : ∀ u ∈ D.P12, u.1 ≠ u₁ ∧ u.1 ≠ u₀ ∧ u.1 ≠ c₁ ∧ u.1 ≠ c₂ := fun u hu ↦ by
    have h := D.hP12_av u hu
    have h1 : u.1 ≠ u₁ := fun e ↦ h.1 (Subtype.ext e)
    have h0 : u.1 ≠ u₀ := fun e ↦ h.2 (Subtype.ext e)
    refine ⟨h1, h0, ?_, ?_⟩
    · rcases D.hc_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h1; exact u.2
    · rcases D.hc_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact u.2; exact h1
  have hP21_ne : ∀ u ∈ D.P21, u.1 ≠ u₁ ∧ u.1 ≠ u₀ ∧ u.1 ≠ c₁ ∧ u.1 ≠ c₂ := fun u hu ↦ by
    have h := D.hP21_av u hu
    have h1 : u.1 ≠ u₁ := fun e ↦ h.1 (Subtype.ext e)
    have h0 : u.1 ≠ u₀ := fun e ↦ h.2 (Subtype.ext e)
    refine ⟨h1, h0, ?_, ?_⟩
    · rcases D.hc_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h1; exact u.2
    · rcases D.hc_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact u.2; exact h1
  have hP22_ne : ∀ u ∈ D.P22, u.1 ≠ u₁ ∧ u.1 ≠ u₀ ∧ u.1 ≠ c₁ ∧ u.1 ≠ c₂ := fun u hu ↦ by
    have h := D.hP22_av u hu
    have h1 : u.1 ≠ u₁ := fun e ↦ h.1 (Subtype.ext e)
    have h0 : u.1 ≠ u₀ := fun e ↦ h.2 (Subtype.ext e)
    refine ⟨h1, h0, ?_, ?_⟩
    · rcases D.hc_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact h1; exact u.2
    · rcases D.hc_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact u.2; exact h1
  -- Build M1 (x₁ → z₁) and L12 (x₁ → w₀)
  have hX1 : ∃ (M1 L12 : List U),
      MatchedChain G pmG x₁ D.z₁.1 M1 ∧
      AltChain G pmG x₁ w₀ L12 ∧
      (∀ u ∈ M1, u ∈ D.P11.map Subtype.val ∧ u ≠ x₁) ∧
      (∀ u ∈ L12, (u ∈ D.P11.map Subtype.val ∨ u = c₁) ∧ u ≠ x₁) ∧
      (∀ u ∈ M1, u ∉ L12) := by
    rcases hx1 with rfl | ⟨k, hk, rfl⟩
    · refine ⟨D.P11.map Subtype.val, [],
        matchedChain_lift_pair_c1 hdeg D.hc_pair D.pm D.hP11 (fun u hu ↦ (hP11_ne u hu).1),
        ⟨List.nodup_nil, fun _ ↦ hc1_w0, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩,
        fun u hu ↦ ⟨hu, by rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩; exact (hP11_ne v hv).2.2.1⟩,
        fun _ h ↦ by simp at h, fun _ _ h ↦ by simp at h⟩
    · refine ⟨(D.P11.drop (k + 1)).map Subtype.val, (((D.P11.take k).reverse).map Subtype.val ++ [c₁]),
        matchedChain_drop_suffix_pair hdeg D.hc_pair D.pm D.hP11 (fun u hu ↦ (hP11_ne u hu).1) k hk,
        matchedChain_pre_to_altChain_pair hdeg D.hc_pair D.pm D.hP11 (fun u hu ↦ (hP11_ne u hu).1) k hk,
        ?_, ?_, ?_⟩
      · intro u hu
        rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
        refine ⟨List.mem_map_of_mem (List.mem_of_mem_drop hv), fun heq ↦ ?_⟩
        obtain ⟨i, hi, hv_eq⟩ := List.getElem_of_mem hv
        rw [List.getElem_drop] at hv_eq
        have hidx := (List.Nodup.getElem_inj_iff D.hP11.nodup).mp (hv_eq.trans (Subtype.ext heq))
        omega
      · intro u hu
        simp only [List.mem_append, List.mem_singleton] at hu
        rcases hu with hpre | rfl
        · rcases List.mem_map.mp hpre with ⟨v, hv, rfl⟩
          have hv' : v ∈ D.P11.take k := List.mem_reverse.mp hv
          refine ⟨Or.inl (List.mem_map_of_mem (List.mem_of_mem_take hv')), fun heq ↦ ?_⟩
          obtain ⟨i, hi, hv_eq⟩ := List.getElem_of_mem hv'
          rw [List.getElem_take] at hv_eq
          have hi_lt : i < k := by simp at hi; omega
          have hidx := (List.Nodup.getElem_inj_iff D.hP11.nodup).mp (hv_eq.trans (Subtype.ext heq))
          omega
        · exact ⟨Or.inr rfl, (hP11_ne _ (List.getElem_mem hk)).2.2.1.symm⟩
      · intro u hu hL
        rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
        simp only [List.mem_append, List.mem_singleton] at hL
        rcases hL with hpre | heq
        · rcases List.mem_map.mp hpre with ⟨v', hv', heq'⟩
          have hv'2 : v' ∈ D.P11.take k := List.mem_reverse.mp hv'
          obtain ⟨i, hi, h1⟩ := List.getElem_of_mem hv
          obtain ⟨j, hj, h2⟩ := List.getElem_of_mem hv'2
          rw [List.getElem_drop] at h1; rw [List.getElem_take] at h2
          have hj_lt : j < k := by simp at hj; omega
          have hidx := (List.Nodup.getElem_inj_iff D.hP11.nodup).mp (h1.trans ((Subtype.ext heq').symm.trans h2.symm))
          omega
        · exact (hP11_ne v (List.mem_of_mem_drop hv)).2.2.1 heq
  -- Build M2 (x₂ → w₀) and L20 (x₂ → z₂)
  have hX2 : ∃ (M2 L20 : List U),
      MatchedChain G pmG x₂ w₀ M2 ∧
      AltChain G pmG x₂ D.z₂.1 L20 ∧
      (∀ u ∈ M2, (u ∈ D.P22.map Subtype.val ∨ u = c₂) ∧ u ≠ x₂) ∧
      (∀ u ∈ L20, u ∈ D.P22.map Subtype.val ∧ u ≠ x₂) ∧
      (∀ u ∈ M2, u ∉ L20) := by
    rcases hx2 with rfl | ⟨k, hk, rfl⟩
    · refine ⟨[], D.P22.map Subtype.val,
        ⟨List.nodup_nil, fun _ ↦ liftPM_pair_c2 hdeg D.hc_pair D.pm, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩,
        altChain_lift_pair_from_c hdeg D.hc_pair D.pm D.hP22 D.hc22 (fun u hu ↦ (hP22_ne u hu).1),
        fun _ h ↦ by simp at h,
        fun u hu ↦ ⟨hu, by rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩; exact (hP22_ne v hv).2.2.2⟩,
        fun _ h _ ↦ by simp at h⟩
    · have hP22G : AltChain G pmG c₂ D.z₂.1 (D.P22.map Subtype.val) :=
        altChain_lift_pair_from_c hdeg D.hc_pair D.pm D.hP22 D.hc22 (fun u hu ↦ (hP22_ne u hu).1)
      have hk' : k < (D.P22.map Subtype.val).length := by simpa using hk
      have hL20 : AltChain G pmG (D.P22[k]'hk).1 D.z₂.1 ((D.P22.drop (k + 1)).map Subtype.val) := by
        have h := altChain_drop_after_G hP22G k hk'
        simpa [List.map_drop] using h
      refine ⟨(((D.P22.take k).reverse).map Subtype.val ++ [c₂]), (D.P22.drop (k + 1)).map Subtype.val,
        altChain_rev_to_matchedChain_pair hdeg D.hc_pair D.pm D.hP22 D.hc22 (fun u hu ↦ (hP22_ne u hu).1) k hk,
        hL20, ?_, ?_, ?_⟩
      · intro u hu
        simp only [List.mem_append, List.mem_singleton] at hu
        rcases hu with hpre | rfl
        · rcases List.mem_map.mp hpre with ⟨v, hv, rfl⟩
          have hv' : v ∈ D.P22.take k := List.mem_reverse.mp hv
          refine ⟨Or.inl (List.mem_map_of_mem (List.mem_of_mem_take hv')), fun heq ↦ ?_⟩
          obtain ⟨i, hi, hv_eq⟩ := List.getElem_of_mem hv'
          rw [List.getElem_take] at hv_eq
          have hi_lt : i < k := by simp at hi; omega
          have hidx := (List.Nodup.getElem_inj_iff D.hP22.nodup).mp (hv_eq.trans (Subtype.ext heq))
          omega
        · exact ⟨Or.inr rfl, (hP22_ne _ (List.getElem_mem hk)).2.2.2.symm⟩
      · intro u hu
        rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
        refine ⟨List.mem_map_of_mem (List.mem_of_mem_drop hv), fun heq ↦ ?_⟩
        obtain ⟨i, hi, hv_eq⟩ := List.getElem_of_mem hv
        rw [List.getElem_drop] at hv_eq
        have hidx := (List.Nodup.getElem_inj_iff D.hP22.nodup).mp (hv_eq.trans (Subtype.ext heq))
        omega
      · intro u hu hL
        rcases List.mem_map.mp hL with ⟨v, hv, rfl⟩
        simp only [List.mem_append, List.mem_singleton] at hu
        rcases hu with hpre | heq
        · rcases List.mem_map.mp hpre with ⟨v', hv', heq'⟩
          have hv'2 : v' ∈ D.P22.take k := List.mem_reverse.mp hv'
          obtain ⟨i, hi, h1⟩ := List.getElem_of_mem hv
          obtain ⟨j, hj, h2⟩ := List.getElem_of_mem hv'2
          rw [List.getElem_drop] at h1; rw [List.getElem_take] at h2
          have hj_lt : j < k := by simp at hj; omega
          have hidx := (List.Nodup.getElem_inj_iff D.hP22.nodup).mp (h1.trans ((Subtype.ext heq').symm.trans h2.symm))
          omega
        · exact (hP22_ne v (List.mem_of_mem_drop hv)).2.2.2 heq
  -- Build L10 (x₁ → z₂) from L₁ + suffix of P21
  have hL10_ex : ∃ L10 : List U, AltChain G pmG x₁ D.z₂.1 L10 ∧
      ∀ u ∈ L10, u ∈ L₁.map Subtype.val ∨ u ∈ D.P21.map Subtype.val := by
    rcases hw1 with rfl | ⟨j, hj, rfl⟩
    · exact ⟨L₁.map Subtype.val, hL1, fun _ h ↦ Or.inl h⟩
    · have hP21G : AltChain G pmG c₂ D.z₂.1 (D.P21.map Subtype.val) :=
        altChain_lift_pair_from_c hdeg D.hc_pair D.pm D.hP21 D.hc21 (fun u hu ↦ (hP21_ne u hu).1)
      have hj' : j < (D.P21.map Subtype.val).length := by simpa using hj
      have hpm_eq : pmG ((D.P21.map Subtype.val)[j]'hj') = (D.pm (D.P21[j]'hj)).1 := by
        simp only [List.getElem_map]
        exact liftPM_pair_ne hdeg D.hc_pair D.pm (D.P21[j]'hj) (hP21_ne _ (List.getElem_mem hj)).1
      have hL1' : AltChain G pmG x₁ (pmG ((D.P21.map Subtype.val)[j]'hj')) (L₁.map Subtype.val) := by
        rw [hpm_eq]; exact hL1
      refine ⟨L₁.map Subtype.val ++ (D.P21.map Subtype.val).drop j,
        altChain_splice_drop_G hj' hP21G hL1' (fun u hu hdrop ↦ ?_),
        fun u hu ↦ (List.mem_append.mp hu).imp id (fun h ↦ List.mem_of_mem_drop h)⟩
      rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
      rcases List.mem_map.mp (List.mem_of_mem_drop hdrop) with ⟨v', hv', heq⟩
      exact (hL1_av v hv).2.2.2.2.1 ((Subtype.ext heq) ▸ hv')
  -- Build L21 (x₂ → z₁) from L₂ + suffix of P12
  have hL21_ex : ∃ L21 : List U, AltChain G pmG x₂ D.z₁.1 L21 ∧
      ∀ u ∈ L21, u ∈ L₂.map Subtype.val ∨ u ∈ D.P12.map Subtype.val := by
    rcases hw2 with rfl | ⟨j, hj, rfl⟩
    · exact ⟨L₂.map Subtype.val, hL2, fun _ h ↦ Or.inl h⟩
    · have hP12G : AltChain G pmG c₁ D.z₁.1 (D.P12.map Subtype.val) :=
        altChain_lift_pair_from_c hdeg D.hc_pair D.pm D.hP12 D.hc12 (fun u hu ↦ (hP12_ne u hu).1)
      have hj' : j < (D.P12.map Subtype.val).length := by simpa using hj
      have hpm_eq : pmG ((D.P12.map Subtype.val)[j]'hj') = (D.pm (D.P12[j]'hj)).1 := by
        simp only [List.getElem_map]
        exact liftPM_pair_ne hdeg D.hc_pair D.pm (D.P12[j]'hj) (hP12_ne _ (List.getElem_mem hj)).1
      have hL2' : AltChain G pmG x₂ (pmG ((D.P12.map Subtype.val)[j]'hj')) (L₂.map Subtype.val) := by
        rw [hpm_eq]; exact hL2
      refine ⟨L₂.map Subtype.val ++ (D.P12.map Subtype.val).drop j,
        altChain_splice_drop_G hj' hP12G hL2' (fun u hu hdrop ↦ ?_),
        fun u hu ↦ (List.mem_append.mp hu).imp id (fun h ↦ List.mem_of_mem_drop h)⟩
      rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
      rcases List.mem_map.mp (List.mem_of_mem_drop hdrop) with ⟨v', hv', heq⟩
      exact (hL2_av v hv).2.2.2.1 ((Subtype.ext heq) ▸ hv')
  rcases hX1 with ⟨M1, L12, hM1, hL12, hM1_sub, hL12_sub, hM1_L12⟩
  rcases hX2 with ⟨M2, L20, hM2, hL20, hM2_sub, hL20_sub, hM2_L20⟩
  rcases hL10_ex with ⟨L10, hL10, hL10_sub⟩
  rcases hL21_ex with ⟨L21, hL21, hL21_sub⟩
  -- Branch vertices fU = ![u₀, x₁, x₂], fW = ![z₂, z₁, w₀]
  let fU : Fin 3 → U := ![u₀, x₁, x₂]
  let fW : Fin 3 → W := ![D.z₂.1, D.z₁.1, w₀]
  have hx1_ne_u0 : x₁ ≠ u₀ := by
    rcases hx1 with rfl | ⟨k, hk, rfl⟩; exact hu0_ne_c1.symm; exact (hP11_ne _ (List.getElem_mem hk)).2.1
  have hx2_ne_u0 : x₂ ≠ u₀ := by
    rcases hx2 with rfl | ⟨k, hk, rfl⟩; exact hu0_ne_c2.symm; exact (hP22_ne _ (List.getElem_mem hk)).2.1
  have hx1_ne_x2 : x₁ ≠ x₂ := by
    rcases hx1 with rfl | ⟨k1, hk1, rfl⟩ <;> rcases hx2 with rfl | ⟨k2, hk2, rfl⟩
    · exact hc12
    · exact (hP22_ne _ (List.getElem_mem hk2)).2.2.1.symm
    · exact (hP11_ne _ (List.getElem_mem hk1)).2.2.2
    · intro h; exact D.h11_22 _ (List.getElem_mem hk1) (Subtype.ext h ▸ List.getElem_mem hk2)
  have hfU_inj : Function.Injective fU := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [fU] at h ⊢
    all_goals first | rfl | exact absurd h hx1_ne_u0.symm | exact absurd h hx1_ne_u0 | exact absurd h hx2_ne_u0.symm | exact absurd h hx2_ne_u0 | exact absurd h hx1_ne_x2 | exact absurd h hx1_ne_x2.symm
  have hfW_inj : Function.Injective fW := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [fW] at h ⊢
    all_goals first | rfl | exact absurd (Subtype.ext h.symm) D.hz12 | exact absurd (Subtype.ext h) D.hz12 | exact absurd h D.z₂.2 | exact absurd h.symm D.z₂.2 | exact absurd h D.z₁.2 | exact absurd h.symm D.z₁.2
  have hpmG_u0 : pmG u₀ = D.z₂.1 := by
    rw [liftPM_pair_ne hdeg D.hc_pair D.pm ⟨u₀, hu0_ne_u2⟩ hu0_ne_u1]; exact congrArg Subtype.val D.hv0_pm
  have hu0_z1 : G.adj u₀ D.z₁.1 :=
    hadj_of_bicontractW_ne hu0_ne_u1 D.hv0_z1
  let M_int : Fin 3 → List U := ![([], M1, M2).1, M1, M2]
  let Ls : Fin 3 → Fin 3 → List U := fun i j ↦
    match i.val, j.val with
    | 0, 1 => []
    | 0, 2 => []
    | 1, 0 => L10
    | 1, 2 => L12
    | 2, 0 => L20
    | 2, 1 => L21
    | _, _ => []
  -- Helper: membership disjointness among {P11, P12, P21, P22, L₁, L₂, c₁, c₂, u₀}
  have hdisj_map : ∀ {A B : List {u : U // u ≠ u₂}}, (∀ u ∈ A, u ∉ B) →
      ∀ x ∈ A.map Subtype.val, x ∉ B.map Subtype.val := by
    intro A B h x hx hy
    rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases List.mem_map.mp hy with ⟨b, hb, heq⟩
    exact h a ha (Subtype.ext heq ▸ hb)
  have hc1_not_in : ∀ (L : List {u : U // u ≠ u₂}), (∀ u ∈ L, u.1 ≠ u₁) → c₁ ∉ L.map Subtype.val := by
    intro L h hmem
    rcases List.mem_map.mp hmem with ⟨u, hu, heq⟩
    rcases D.hc_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h u hu heq
    · exact u.2 heq
  have hc2_not_in : ∀ (L : List {u : U // u ≠ u₂}), (∀ u ∈ L, u.1 ≠ u₁) → c₂ ∉ L.map Subtype.val := by
    intro L h hmem
    rcases List.mem_map.mp hmem with ⟨u, hu, heq⟩
    rcases D.hc_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact u.2 heq
    · exact h u hu heq
  have hu0_not_in : ∀ (L : List {u : U // u ≠ u₂}), (∀ u ∈ L, u.1 ≠ u₀) → u₀ ∉ L.map Subtype.val := by
    intro L h hmem
    rcases List.mem_map.mp hmem with ⟨u, hu, heq⟩
    exact h u hu heq
  have hx1_in : x₁ = c₁ ∨ x₁ ∈ D.P11.map Subtype.val :=
    hx1.imp id (fun ⟨k, hk, heq⟩ ↦ heq ▸ List.mem_map_of_mem (List.getElem_mem hk))
  have hx2_in : x₂ = c₂ ∨ x₂ ∈ D.P22.map Subtype.val :=
    hx2.imp id (fun ⟨k, hk, heq⟩ ↦ heq ▸ List.mem_map_of_mem (List.getElem_mem hk))
  refine not_pfaffian_of_k33_bisubdivision
    ((M_int 0).length + (M_int 1).length + (M_int 2).length)
    hpf pmG hpmG fU fW hfU_inj hfW_inj M_int ?_ Ls ?_ ?_ ?_ ?_ ?_ ?_ rfl
  · intro i; fin_cases i <;> dsimp [M_int, fU, fW]
    · exact ⟨List.nodup_nil, fun _ ↦ hpmG_u0, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
    · exact hM1
    · exact hM2
  · intro i j hij; fin_cases i <;> fin_cases j <;> dsimp [Ls, fU, fW]
    all_goals first | exact absurd rfl hij | exact hL10 | exact hL12 | exact hL20 | exact hL21 | exact ⟨List.nodup_nil, fun _ ↦ hu0_z1, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩ | exact ⟨List.nodup_nil, fun _ ↦ hadj, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
  · intro i u hu hmem
    rcases hmem with ⟨r, rfl⟩
    fin_cases i <;> fin_cases r <;> dsimp [M_int, fU] at hu ⊢
    · simp at hu
    · simp at hu
    · simp at hu
    · exact hu0_not_in D.P11 (fun v hv ↦ (hP11_ne v hv).2.1) (hM1_sub u₀ hu).1
    · exact (hM1_sub x₁ hu).2 rfl
    · rcases hx2_in with rfl | hx2m
      · exact hc2_not_in D.P11 (fun v hv ↦ (hP11_ne v hv).1) (hM1_sub _ hu).1
      · exact hdisj_map D.h11_22 x₂ (hM1_sub x₂ hu).1 hx2m
    · rcases (hM2_sub u₀ hu).1 with h1 | h2
      · exact hu0_not_in D.P22 (fun v hv ↦ (hP22_ne v hv).2.1) h1
      · exact hu0_ne_c2 h2
    · rcases (hM2_sub x₁ hu).1 with h1 | h2
      · rcases hx1_in with rfl | hx1m
        · exact hc1_not_in D.P22 (fun v hv ↦ (hP22_ne v hv).1) h1
        · exact hdisj_map D.h11_22 x₁ hx1m h1
      · rcases hx1_in with rfl | hx1m
        · exact hc12 h2
        · exact hc2_not_in D.P11 (fun v hv ↦ (hP11_ne v hv).1) (h2 ▸ hx1m)
    · exact (hM2_sub x₂ hu).2 rfl
  · intro i j hij u hu hmem
    rcases hmem with ⟨r, rfl⟩
    fin_cases i <;> fin_cases j <;> dsimp [Ls] at hu
    all_goals try exact absurd rfl hij
    all_goals try (simp at hu)
    · -- L10 ⊆ L₁ ∪ P21
      rcases hL10_sub _ hu with h1 | h1 <;> (fin_cases r <;> dsimp [fU] at h1 ⊢)
      · exact hu0_not_in L₁ (fun v hv ↦ (hL1_av v hv).1) h1
      · rcases hx1_in with rfl | hx1m
        · exact hc1_not_in L₁ (fun v hv ↦ (hL1_av v hv).2.1) h1
        · exact hdisj_map (fun v hv ↦ (hL1_av v hv).2.2.1) x₁ h1 hx1m
      · rcases hx2_in with rfl | hx2m
        · exact hc2_not_in L₁ (fun v hv ↦ (hL1_av v hv).2.1) h1
        · exact hdisj_map (fun v hv ↦ (hL1_av v hv).2.2.2.2.2) x₂ h1 hx2m
      · exact hu0_not_in D.P21 (fun v hv ↦ (hP21_ne v hv).2.1) h1
      · rcases hx1_in with rfl | hx1m
        · exact hc1_not_in D.P21 (fun v hv ↦ (hP21_ne v hv).1) h1
        · exact hdisj_map D.h11_21 x₁ hx1m h1
      · rcases hx2_in with rfl | hx2m
        · exact hc2_not_in D.P21 (fun v hv ↦ (hP21_ne v hv).1) h1
        · exact hdisj_map D.h21_22 x₂ h1 hx2m
    · -- L12 ⊆ P11 ∪ {c₁} avoiding x₁
      fin_cases r <;> dsimp [fU] at hu ⊢
      · rcases (hL12_sub u₀ hu).1 with h1 | h2
        · exact hu0_not_in D.P11 (fun v hv ↦ (hP11_ne v hv).2.1) h1
        · exact hu0_ne_c1 h2
      · exact (hL12_sub x₁ hu).2 rfl
      · rcases (hL12_sub x₂ hu).1 with h1 | h2
        · rcases hx2_in with rfl | hx2m
          · exact hc2_not_in D.P11 (fun v hv ↦ (hP11_ne v hv).1) h1
          · exact hdisj_map D.h11_22 x₂ h1 hx2m
        · rcases hx2_in with rfl | hx2m
          · exact hc12 h2.symm
          · exact hc1_not_in D.P22 (fun v hv ↦ (hP22_ne v hv).1) (h2 ▸ hx2m)
    · -- L20 ⊆ P22 avoiding x₂
      fin_cases r <;> dsimp [fU] at hu ⊢
      · exact hu0_not_in D.P22 (fun v hv ↦ (hP22_ne v hv).2.1) (hL20_sub u₀ hu).1
      · rcases hx1_in with rfl | hx1m
        · exact hc1_not_in D.P22 (fun v hv ↦ (hP22_ne v hv).1) (hL20_sub _ hu).1
        · exact hdisj_map D.h11_22 x₁ hx1m (hL20_sub x₁ hu).1
      · exact (hL20_sub x₂ hu).2 rfl
    · -- L21 ⊆ L₂ ∪ P12
      rcases hL21_sub _ hu with h1 | h1 <;> (fin_cases r <;> dsimp [fU] at h1 ⊢)
      · exact hu0_not_in L₂ (fun v hv ↦ (hL2_av v hv).1) h1
      · rcases hx1_in with rfl | hx1m
        · exact hc1_not_in L₂ (fun v hv ↦ (hL2_av v hv).2.1) h1
        · exact hdisj_map (fun v hv ↦ (hL2_av v hv).2.2.1) x₁ h1 hx1m
      · rcases hx2_in with rfl | hx2m
        · exact hc2_not_in L₂ (fun v hv ↦ (hL2_av v hv).2.1) h1
        · exact hdisj_map (fun v hv ↦ (hL2_av v hv).2.2.2.2.2) x₂ h1 hx2m
      · exact hu0_not_in D.P12 (fun v hv ↦ (hP12_ne v hv).2.1) h1
      · rcases hx1_in with rfl | hx1m
        · exact hc1_not_in D.P12 (fun v hv ↦ (hP12_ne v hv).1) h1
        · exact hdisj_map D.h11_12 x₁ hx1m h1
      · rcases hx2_in with rfl | hx2m
        · exact hc2_not_in D.P12 (fun v hv ↦ (hP12_ne v hv).1) h1
        · exact hdisj_map D.h12_22 x₂ h1 hx2m
  · -- M_int pairwise disjoint
    intro i₁ i₂ hne u h1 h2
    fin_cases i₁ <;> fin_cases i₂ <;> dsimp [M_int] at h1 h2
    all_goals try exact absurd rfl hne
    all_goals try (simp at h1)
    all_goals try (simp at h2)
    · rcases (hM2_sub u h2).1 with hm2 | rfl
      · exact hdisj_map D.h11_22 u (hM1_sub u h1).1 hm2
      · exact hc2_not_in D.P11 (fun v hv ↦ (hP11_ne v hv).1) (hM1_sub _ h1).1
    · rcases (hM2_sub u h1).1 with hm2 | rfl
      · exact hdisj_map D.h11_22 u (hM1_sub u h2).1 hm2
      · exact hc2_not_in D.P11 (fun v hv ↦ (hP11_ne v hv).1) (hM1_sub _ h2).1
  · -- M_int disjoint from Ls
    intro i₁ i₂ j₂ hij u h1 h2
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> dsimp [M_int, Ls] at h1 h2
    all_goals try exact absurd rfl hij
    all_goals try (simp at h1)
    all_goals try (simp at h2)
    · -- M1 vs L10
      rcases hL10_sub u h2 with h | h
      · exact hdisj_map (fun v hv ↦ (hL1_av v hv).2.2.1) u h (hM1_sub u h1).1
      · exact hdisj_map D.h11_21 u (hM1_sub u h1).1 h
    · -- M1 vs L12
      exact hM1_L12 u h1 h2
    · -- M1 vs L20
      exact hdisj_map D.h11_22 u (hM1_sub u h1).1 (hL20_sub u h2).1
    · -- M1 vs L21
      rcases hL21_sub u h2 with h | h
      · exact hdisj_map (fun v hv ↦ (hL2_av v hv).2.2.1) u h (hM1_sub u h1).1
      · exact hdisj_map D.h11_12 u (hM1_sub u h1).1 h
    · -- M2 vs L10
      rcases (hM2_sub u h1).1 with hm2 | rfl <;> rcases hL10_sub u h2 with h | h
      · exact hdisj_map (fun v hv ↦ (hL1_av v hv).2.2.2.2.2) u h hm2
      · exact hdisj_map D.h21_22 u h hm2
      · exact hc2_not_in L₁ (fun v hv ↦ (hL1_av v hv).2.1) h
      · exact hc2_not_in D.P21 (fun v hv ↦ (hP21_ne v hv).1) h
    · -- M2 vs L12
      rcases (hM2_sub u h1).1 with hm2 | rfl <;> rcases (hL12_sub u h2).1 with h | h
      · exact hdisj_map D.h11_22 u h hm2
      · exact hc1_not_in D.P22 (fun v hv ↦ (hP22_ne v hv).1) (h ▸ hm2)
      · exact hc2_not_in D.P11 (fun v hv ↦ (hP11_ne v hv).1) h
      · exact hc12 h.symm
    · -- M2 vs L20
      exact hM2_L20 u h1 h2
    · -- M2 vs L21
      rcases (hM2_sub u h1).1 with hm2 | rfl <;> rcases hL21_sub u h2 with h | h
      · exact hdisj_map (fun v hv ↦ (hL2_av v hv).2.2.2.2.2) u h hm2
      · exact hdisj_map D.h12_22 u h hm2
      · exact hc2_not_in L₂ (fun v hv ↦ (hL2_av v hv).2.1) h
      · exact hc2_not_in D.P12 (fun v hv ↦ (hP12_ne v hv).1) h
  · -- Ls pairwise disjoint
    intro i₁ j₁ i₂ j₂ h1 h2 hne u hu1 hu2
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> dsimp [Ls] at hu1 hu2
    all_goals try exact absurd rfl h1
    all_goals try exact absurd rfl h2
    all_goals try exact absurd rfl hne
    all_goals try (simp at hu1)
    all_goals try (simp at hu2)
    · -- L10 vs L12
      rcases hL10_sub u hu1 with ha | ha <;> rcases (hL12_sub u hu2).1 with hb | rfl
      · exact hdisj_map (fun v hv ↦ (hL1_av v hv).2.2.1) u ha hb
      · exact hc1_not_in L₁ (fun v hv ↦ (hL1_av v hv).2.1) ha
      · exact hdisj_map D.h11_21 u hb ha
      · exact hc1_not_in D.P21 (fun v hv ↦ (hP21_ne v hv).1) ha
    · -- L10 vs L20
      rcases hL10_sub u hu1 with ha | ha
      · exact hdisj_map (fun v hv ↦ (hL1_av v hv).2.2.2.2.2) u ha (hL20_sub u hu2).1
      · exact hdisj_map D.h21_22 u ha (hL20_sub u hu2).1
    · -- L10 vs L21
      rcases hL10_sub u hu1 with ha | ha <;> rcases hL21_sub u hu2 with hb | hb
      · exact hdisj_map hL12_disj u ha hb
      · exact hdisj_map (fun v hv ↦ (hL1_av v hv).2.2.2.1) u ha hb
      · exact hdisj_map (fun v hv ↦ (hL2_av v hv).2.2.2.2.1) u hb ha
      · exact hdisj_map D.h12_21 u hb ha
    · -- L12 vs L10
      rcases (hL12_sub u hu1).1 with hb | rfl <;> rcases hL10_sub u hu2 with ha | ha
      · exact hdisj_map (fun v hv ↦ (hL1_av v hv).2.2.1) u ha hb
      · exact hdisj_map D.h11_21 u hb ha
      · exact hc1_not_in L₁ (fun v hv ↦ (hL1_av v hv).2.1) ha
      · exact hc1_not_in D.P21 (fun v hv ↦ (hP21_ne v hv).1) ha
    · -- L12 vs L20
      rcases (hL12_sub u hu1).1 with hb | rfl
      · exact hdisj_map D.h11_22 u hb (hL20_sub u hu2).1
      · exact hc1_not_in D.P22 (fun v hv ↦ (hP22_ne v hv).1) (hL20_sub _ hu2).1
    · -- L12 vs L21
      rcases (hL12_sub u hu1).1 with hb | rfl <;> rcases hL21_sub u hu2 with ha | ha
      · exact hdisj_map (fun v hv ↦ (hL2_av v hv).2.2.1) u ha hb
      · exact hdisj_map D.h11_12 u hb ha
      · exact hc1_not_in L₂ (fun v hv ↦ (hL2_av v hv).2.1) ha
      · exact hc1_not_in D.P12 (fun v hv ↦ (hP12_ne v hv).1) ha
    · -- L20 vs L10
      rcases hL10_sub u hu2 with ha | ha
      · exact hdisj_map (fun v hv ↦ (hL1_av v hv).2.2.2.2.2) u ha (hL20_sub u hu1).1
      · exact hdisj_map D.h21_22 u ha (hL20_sub u hu1).1
    · -- L20 vs L12
      rcases (hL12_sub u hu2).1 with hb | rfl
      · exact hdisj_map D.h11_22 u hb (hL20_sub u hu1).1
      · exact hc1_not_in D.P22 (fun v hv ↦ (hP22_ne v hv).1) (hL20_sub _ hu1).1
    · -- L20 vs L21
      rcases hL21_sub u hu2 with ha | ha
      · exact hdisj_map (fun v hv ↦ (hL2_av v hv).2.2.2.2.2) u ha (hL20_sub u hu1).1
      · exact hdisj_map D.h12_22 u ha (hL20_sub u hu1).1
    · -- L21 vs L10
      rcases hL21_sub u hu1 with hb | hb <;> rcases hL10_sub u hu2 with ha | ha
      · exact hdisj_map hL12_disj u ha hb
      · exact hdisj_map (fun v hv ↦ (hL2_av v hv).2.2.2.2.1) u hb ha
      · exact hdisj_map (fun v hv ↦ (hL1_av v hv).2.2.2.1) u ha hb
      · exact hdisj_map D.h12_21 u hb ha
    · -- L21 vs L12
      rcases hL21_sub u hu1 with ha | ha <;> rcases (hL12_sub u hu2).1 with hb | rfl
      · exact hdisj_map (fun v hv ↦ (hL2_av v hv).2.2.1) u ha hb
      · exact hc1_not_in L₂ (fun v hv ↦ (hL2_av v hv).2.1) ha
      · exact hdisj_map D.h11_12 u hb ha
      · exact hc1_not_in D.P12 (fun v hv ↦ (hP12_ne v hv).1) ha
    · -- L21 vs L20
      rcases hL21_sub u hu1 with ha | ha
      · exact hdisj_map (fun v hv ↦ (hL2_av v hv).2.2.2.2.2) u ha (hL20_sub u hu2).1
      · exact hdisj_map D.h12_22 u ha (hL20_sub u hu2).1


/-! ### Chunk 2: flipD1 Involution, 4-Region ZMod 2 Partition, and exists_dirPath_avoiding_one -/

/-- Exact cycle flip along D₁ = (v₁ :: P12) ++ P11.reverse:
flips pm along D₁ so that P12 becomes MatchedChain and P11 becomes AltChain,
while pm' agrees with pm everywhere outside {v₁} ∪ P11 ∪ P12. -/
lemma flip_D1_exact {H : BipGraph U W} (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    (v₁ : U) (z₁ : W) (P11 P12 : List U)
    (hP11 : MatchedChain H pm v₁ z₁ P11) (hP12 : AltChain H pm v₁ z₁ P12)
    (hv1_11 : v₁ ∉ P11) (hv1_12 : v₁ ∉ P12) (h11_12 : ∀ u ∈ P11, u ∉ P12)
    (he1 : pm v₁ ≠ feW pm z₁ P12) :
    ∃ pm' : U ≃ W,
      (∀ u, H.adj u (pm' u)) ∧
      (∀ u, u ≠ v₁ → u ∉ P11 → u ∉ P12 → pm' u = pm u) ∧
      pm' v₁ = feW pm z₁ P12 ∧
      MatchedChain H pm' v₁ z₁ P12 ∧
      AltChain H pm' v₁ z₁ P11 ∧
      feW pm' z₁ P11 = pm v₁ ∧
      (∀ (hpos : 0 < P12.length), pm' (P12[P12.length - 1]'(by omega)) = z₁) ∧
      (∀ (k : ℕ) (hk : k + 1 < P12.length), pm' (P12[k]'(by omega)) = pm (P12[k + 1]'hk)) ∧
      (∀ (hpos : 0 < P11.length), pm' (P11[0]'hpos) = pm v₁) ∧
      (∀ (k : ℕ) (hk : k + 1 < P11.length), pm' (P11[k + 1]'hk) = pm (P11[k]'(by omega))) := by
  let C : List U := (v₁ :: P12) ++ P11.reverse
  have hC_len : C.length = 1 + P12.length + P11.length := by simp [C]; omega
  have hC_ne : C ≠ [] := by simp [C]
  have hC_nd : C.Nodup := by
    simp only [C, List.nodup_append, List.nodup_cons, List.nodup_reverse]
    refine ⟨⟨hv1_12, hP12.nodup⟩, hP11.nodup, ?_⟩
    intro x hx y hy heq; subst heq
    rcases List.mem_cons.mp hx with rfl | hx12
    · exact hv1_11 (List.mem_reverse.mp hy)
    · exact h11_12 x (List.mem_reverse.mp hy) hx12
  have hC_0 : C[0]'(by omega) = v₁ := by simp [C]
  have hC_12 : ∀ i (hi : i < P12.length), C[1 + i]'(by omega) = P12[i]'hi := by
    intro i hi; dsimp only [C]
    rw [List.getElem_append_left (by simp; omega)]
    simp [Nat.add_comm]
  have hC_11 : ∀ j (hj : j < P11.length), C[1 + P12.length + j]'(by omega) = P11[P11.length - 1 - j]'(by omega) := by
    intro j hj; dsimp only [C]
    rw [List.getElem_append_right (by simp; omega)]
    simp [show 1 + P12.length + j - (P12.length + 1) = j by omega, List.getElem_reverse]
  have hC_step : ∀ i (hi : i < C.length), H.adj (C[i]'hi) (pm (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))) := by
    intro i hi
    by_cases hi0 : i = 0
    · rw [getElem_eq_of_idx_eq5 C hi (by omega : 0 < C.length) hi0, hC_0]
      by_cases hp12 : P12.length = 0
      · by_cases hp11 : P11.length = 0
        · exfalso
          have h1 : pm v₁ = z₁ := hP11.empty_eq hp11
          have h2 : feW pm z₁ P12 = z₁ := by cases P12 with | nil => simp [feW] | cons _ _ => simp at hp12
          exact he1 (h1.trans h2.symm)
        · have h1 : (i + 1) % C.length = 1 + P12.length + 0 := by
            rw [hi0, Nat.mod_eq_of_lt (by omega)]; omega
          rw [getElem_eq_of_idx_eq5 C (Nat.mod_lt _ (by omega)) (by omega) h1,
              hC_11 0 (by omega), getElem_eq_of_idx_eq5 P11 (by omega : P11.length - 1 - 0 < P11.length) (by omega : P11.length - 1 < P11.length) (by omega),
              hP11.last_eq (by omega)]
          exact hP12.empty_adj hp12
      · have h1 : (i + 1) % C.length = 1 + 0 := by rw [hi0, Nat.mod_eq_of_lt (by omega)]
        rw [getElem_eq_of_idx_eq5 C (Nat.mod_lt _ (by omega)) (by omega) h1, hC_12 0 (by omega)]
        exact hP12.head_adj (by omega)
    · by_cases hi12 : i < 1 + P12.length
      · let k := i - 1
        have hk : k < P12.length := by omega
        rw [getElem_eq_of_idx_eq5 C hi (by omega : 1 + k < C.length) (by omega), hC_12 k hk]
        by_cases hlast : k + 1 = P12.length
        · by_cases hp11 : P11.length = 0
          · have h1 : (i + 1) % C.length = 0 := by
              have : i + 1 = C.length := by omega
              rw [this, Nat.mod_self]
            rw [getElem_eq_of_idx_eq5 C (Nat.mod_lt _ (by omega)) (by omega) h1, hC_0, hP11.empty_eq hp11]
            rw [getElem_eq_of_idx_eq5 P12 hk (by omega : P12.length - 1 < P12.length) (by omega)]
            exact hP12.last_adj (by omega)
          · have h1 : (i + 1) % C.length = 1 + P12.length + 0 := by
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            rw [getElem_eq_of_idx_eq5 C (Nat.mod_lt _ (by omega)) (by omega) h1,
                hC_11 0 (by omega), getElem_eq_of_idx_eq5 P11 (by omega : P11.length - 1 - 0 < P11.length) (by omega : P11.length - 1 < P11.length) (by omega),
                hP11.last_eq (by omega), getElem_eq_of_idx_eq5 P12 hk (by omega : P12.length - 1 < P12.length) (by omega)]
            exact hP12.last_adj (by omega)
        · have h1 : (i + 1) % C.length = 1 + (k + 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [getElem_eq_of_idx_eq5 C (Nat.mod_lt _ (by omega)) (by omega) h1, hC_12 (k + 1) (by omega)]
          exact hP12.mid_adj k (by omega)
      · let j := i - (1 + P12.length)
        have hj : j < P11.length := by omega
        rw [getElem_eq_of_idx_eq5 C hi (by omega : 1 + P12.length + j < C.length) (by omega), hC_11 j hj]
        by_cases hlast : j + 1 = P11.length
        · have h1 : (i + 1) % C.length = 0 := by
            have : i + 1 = C.length := by omega
            rw [this, Nat.mod_self]
          rw [getElem_eq_of_idx_eq5 C (Nat.mod_lt _ (by omega)) (by omega) h1, hC_0]
          rw [getElem_eq_of_idx_eq5 P11 (by omega) (by omega : 0 < P11.length) (by omega)]
          exact hP11.head_adj (by omega)
        · have h1 : (i + 1) % C.length = 1 + P12.length + (j + 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [getElem_eq_of_idx_eq5 C (Nat.mod_lt _ (by omega)) (by omega) h1, hC_11 (j + 1) (by omega)]
          have hm := hP11.mid_adj (P11.length - 1 - (j + 1)) (by omega)
          rw [getElem_eq_of_idx_eq5 P11 (by omega) (by omega) (by omega : P11.length - 1 - (j + 1) + 1 = P11.length - 1 - j)] at hm
          exact hm
  let pm' := (cycPerm C hC_nd hC_ne).trans pm
  have hpm'_adj : ∀ u, H.adj u (pm' u) := pm_flip_cycle_adj pm hpm C hC_nd hC_ne hC_step
  have hpm'_out : ∀ u, u ≠ v₁ → u ∉ P11 → u ∉ P12 → pm' u = pm u := by
    intro u hu1 hu11 hu12
    have hu : u ∉ C := by simp only [C, List.mem_append, List.mem_cons, List.mem_reverse]; tauto
    simp [pm', cycPerm_not_mem C hC_nd hC_ne u hu]
  have hpm'_at : ∀ i (hi : i < C.length), pm' (C[i]'hi) = pm (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))) :=
    fun i hi ↦ by simp only [pm', Equiv.trans_apply, cycPerm_getElem C hC_nd hC_ne i hi]
  have hpm'_v1 : pm' v₁ = feW pm z₁ P12 := by
    rw [← hC_0, hpm'_at 0 (by omega)]
    by_cases hp12 : P12.length = 0
    · have hfe : feW pm z₁ P12 = z₁ := by cases P12 with | nil => rfl | cons _ _ => simp at hp12
      rw [hfe]
      by_cases hp11 : P11.length = 0
      · exact absurd ((hP11.empty_eq hp11).trans hfe.symm) he1
      · have h1 : (0 + 1) % C.length = 1 + P12.length + 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [getElem_eq_of_idx_eq5 C (Nat.mod_lt _ (by omega)) (by omega) h1,
            hC_11 0 (by omega), getElem_eq_of_idx_eq5 P11 (by omega : P11.length - 1 - 0 < P11.length) (by omega : P11.length - 1 < P11.length) (by omega),
            hP11.last_eq (by omega)]
    · have hpos12 : 0 < P12.length := by omega
      have hfe : feW pm z₁ P12 = pm (P12[0]'hpos12) := by cases P12 with | nil => simp at hp12 | cons x xs => rfl
      rw [hfe]
      have h1 : (0 + 1) % C.length = 1 + 0 := by rw [Nat.mod_eq_of_lt (by omega)]
      rw [getElem_eq_of_idx_eq5 C (Nat.mod_lt _ (by omega)) (by omega) h1, hC_12 0 hpos12]
  have hpm'_P12_last : ∀ (hpos : 0 < P12.length), pm' (P12[P12.length - 1]'(by omega)) = z₁ := by
    intro hpos
    rw [← hC_12 (P12.length - 1) (by omega), hpm'_at (1 + (P12.length - 1)) (by omega)]
    by_cases hp11 : P11.length = 0
    · have h1 : (1 + (P12.length - 1) + 1) % C.length = 0 := by
        have : 1 + (P12.length - 1) + 1 = C.length := by omega
        rw [this, Nat.mod_self]
      rw [getElem_eq_of_idx_eq5 C (Nat.mod_lt _ (by omega)) (by omega) h1, hC_0, hP11.empty_eq hp11]
    · have h1 : (1 + (P12.length - 1) + 1) % C.length = 1 + P12.length + 0 := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [getElem_eq_of_idx_eq5 C (Nat.mod_lt _ (by omega)) (by omega) h1,
          hC_11 0 (by omega), getElem_eq_of_idx_eq5 P11 (by omega : P11.length - 1 - 0 < P11.length) (by omega : P11.length - 1 < P11.length) (by omega),
          hP11.last_eq (by omega)]
  have hpm'_P12_mid : ∀ k (hk : k + 1 < P12.length), pm' (P12[k]'(by omega)) = pm (P12[k + 1]'hk) := by
    intro k hk
    rw [← hC_12 k (by omega), hpm'_at (1 + k) (by omega)]
    have h1 : (1 + k + 1) % C.length = 1 + (k + 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [getElem_eq_of_idx_eq5 C (Nat.mod_lt _ (by omega)) (by omega) h1, hC_12 (k + 1) hk]
  have hpm'_P11_0 : ∀ (hpos : 0 < P11.length), pm' (P11[0]'hpos) = pm v₁ := by
    intro hpos
    have h1 : P11[0]'hpos = C[1 + P12.length + (P11.length - 1)]'(by omega) := by
      rw [hC_11 (P11.length - 1) (by omega)]
      exact getElem_eq_of_idx_eq5 P11 hpos (by omega) (by omega)
    rw [h1, hpm'_at (1 + P12.length + (P11.length - 1)) (by omega)]
    have h2 : (1 + P12.length + (P11.length - 1) + 1) % C.length = 0 := by
      have : 1 + P12.length + (P11.length - 1) + 1 = C.length := by omega
      rw [this, Nat.mod_self]
    rw [getElem_eq_of_idx_eq5 C (Nat.mod_lt _ (by omega)) (by omega) h2, hC_0]
  have hpm'_P11_succ : ∀ k (hk : k + 1 < P11.length), pm' (P11[k + 1]'hk) = pm (P11[k]'(by omega)) := by
    intro k hk
    let j := P11.length - 1 - (k + 1)
    have hj : j < P11.length := by omega
    have h1 : P11[k + 1]'hk = C[1 + P12.length + j]'(by omega) := by
      rw [hC_11 j hj]; exact getElem_eq_of_idx_eq5 P11 hk (by omega) (by omega)
    rw [h1, hpm'_at (1 + P12.length + j) (by omega)]
    have h2 : (1 + P12.length + j + 1) % C.length = 1 + P12.length + (j + 1) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [getElem_eq_of_idx_eq5 C (Nat.mod_lt _ (by omega)) (by omega) h2, hC_11 (j + 1) (by omega)]
    exact congrArg pm (getElem_eq_of_idx_eq5 P11 (by omega) (by omega) (by omega))
  have hMC12 : MatchedChain H pm' v₁ z₁ P12 := by
    refine ⟨hP12.nodup, ?_, ?_, ?_, hpm'_P12_last⟩
    · intro h0; rw [hpm'_v1]; cases P12 with | nil => simp [feW] | cons _ _ => simp at h0
    · intro hpos; rw [hpm'_v1]
      rcases P12 with _ | ⟨x, xs⟩
      · simp at hpos
      · simp [feW]; exact hpm x
    · intro k hk; rw [hpm'_P12_mid k hk]; exact hpm (P12[k + 1]'hk)
  have hAC11 : AltChain H pm' v₁ z₁ P11 := by
    refine ⟨hP11.nodup, ?_, ?_, ?_, ?_⟩
    · intro h0; rw [← hP11.empty_eq h0]; exact hpm v₁
    · intro hpos; rw [hpm'_P11_0 hpos]; exact hpm v₁
    · intro k hk; rw [hpm'_P11_succ k hk]; exact hpm (P11[k]'(by omega))
    · intro hpos; rw [← hP11.last_eq hpos]; exact hpm (P11[P11.length - 1]'(by omega))
  have hfeW11 : feW pm' z₁ P11 = pm v₁ := by
    rcases hp11 : P11 with _ | ⟨x, xs⟩
    · simp only [feW]; exact (hP11.empty_eq (by simp [hp11])).symm
    · simp only [feW]
      have h0 := hpm'_P11_0 (by simp [hp11])
      simpa [hp11] using h0
  exact ⟨pm', hpm'_adj, hpm'_out, hpm'_v1, hMC12, hAC11, hfeW11, hpm'_P12_last, hpm'_P12_mid, hpm'_P11_0, hpm'_P11_succ⟩

/-- Build the exact pm-alternating cycle D₁ = (v₁ :: P12) ++ P11.reverse. -/
lemma buildCycle_D1 {H : BipGraph U W} (pm : U ≃ W) (_hpm : ∀ u, H.adj u (pm u))
    (v₁ : U) (z₁ : W) (P11 P12 : List U)
    (hP11 : MatchedChain H pm v₁ z₁ P11) (hP12 : AltChain H pm v₁ z₁ P12)
    (hv1_11 : v₁ ∉ P11) (hv1_12 : v₁ ∉ P12) (h11_12 : ∀ u ∈ P11, u ∉ P12)
    (he1 : pm v₁ ≠ feW pm z₁ P12) :
    let n := 1 + P12.length + P11.length
    2 ≤ n ∧
    ∃ (uD : Fin n → U) (wD : Fin n → W),
      Function.Injective uD ∧ Function.Injective wD ∧
      (∀ r : Fin n, pm (uD r) = wD r) ∧
      (∀ r : Fin n, H.adj (uD r) (wD ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) ∧
      (∀ u, (∃ r : Fin n, u = uD r) ↔ u = v₁ ∨ u ∈ P11 ∨ u ∈ P12) ∧
      (∀ d : Dart H,
        (∃ r : Fin n, d.1.1 = (uD r, wD r) ∨ d.1.1 = (uD r, wD ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) ↔
        (d.1.1.1 = v₁ ∧ d.1.1.2 = pm v₁) ∨
        (d.1.1.1 = v₁ ∧ d.1.1.2 = feW pm z₁ P12) ∨
        (∃ u ∈ P11, d.1.1.1 = u ∧ (d.1.1.2 = pm u ∨
          (∃ (i : ℕ) (hi : i < P11.length), u = P11[i]'hi ∧
            ((i = 0 ∧ d.1.1.2 = pm v₁) ∨ (∃ _ : 0 < i, d.1.1.2 = pm (P11[i - 1]'(by omega))))))) ∨
        (∃ u ∈ P12, d.1.1.1 = u ∧ (d.1.1.2 = pm u ∨
          (∃ (i : ℕ) (hi : i < P12.length), u = P12[i]'hi ∧
            ((i + 1 = P12.length ∧ d.1.1.2 = z₁) ∨ (∃ hlt : i + 1 < P12.length, d.1.1.2 = pm (P12[i + 1]'hlt))))))) := by
  intro n
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hp12 : P12.length = 0 := by omega
    have hp11 : P11.length = 0 := by omega
    have h1 : pm v₁ = z₁ := hP11.empty_eq hp11
    have h2 : feW pm z₁ P12 = z₁ := by cases P12 with | nil => simp [feW] | cons _ _ => simp at hp12
    exact he1 (h1.trans h2.symm)
  let C : List U := (v₁ :: P12) ++ P11.reverse
  have hC_len : C.length = n := by simp [C, n]; omega
  have hC_nd : C.Nodup := by
    simp only [C, List.nodup_append, List.nodup_cons, List.nodup_reverse]
    refine ⟨⟨hv1_12, hP12.nodup⟩, hP11.nodup, ?_⟩
    intro x hx y hy heq; subst heq
    rcases List.mem_cons.mp hx with rfl | hx12
    · exact hv1_11 (List.mem_reverse.mp hy)
    · exact h11_12 x (List.mem_reverse.mp hy) hx12
  have hC_0 : C[0]'(by omega) = v₁ := by simp [C]
  have hC_12 : ∀ i (hi : i < P12.length), C[1 + i]'(by omega) = P12[i]'hi := by
    intro i hi; dsimp only [C]
    rw [List.getElem_append_left (by simp; omega)]; simp [Nat.add_comm]
  have hC_11 : ∀ j (hj : j < P11.length), C[1 + P12.length + j]'(by omega) = P11[P11.length - 1 - j]'(by omega) := by
    intro j hj; dsimp only [C]
    rw [List.getElem_append_right (by simp; omega)]
    simp [show 1 + P12.length + j - (P12.length + 1) = j by omega, List.getElem_reverse]
  let uD : Fin n → U := fun r ↦ C[r.val]'(by omega)
  let wD : Fin n → W := fun r ↦ pm (uD r)
  have huD_inj : Function.Injective uD := fun a b h ↦ Fin.ext ((List.Nodup.getElem_inj_iff hC_nd).mp h)
  have hwD_inj : Function.Injective wD := pm.injective.comp huD_inj
  have hnext_val : ∀ r : Fin n,
      (r.val = 0 → wD ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ = feW pm z₁ P12) ∧
      (∀ i (hi : i < P12.length), r.val = 1 + i →
        (i + 1 = P12.length → wD ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ = z₁) ∧
        (∀ hlt : i + 1 < P12.length, wD ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ = pm (P12[i + 1]'hlt))) ∧
      (∀ j (hj : j < P11.length), r.val = 1 + P12.length + j →
        (j + 1 = P11.length → wD ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ = pm v₁) ∧
        (∀ hlt : j + 1 < P11.length, wD ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ = pm (P11[P11.length - 1 - (j + 1)]'(by omega)))) := by
    intro r
    refine ⟨?_, ?_, ?_⟩
    · intro hr0
      dsimp only [wD, uD]
      by_cases hp12 : P12.length = 0
      · have hfe : feW pm z₁ P12 = z₁ := by cases P12 with | nil => rfl | cons _ _ => simp at hp12
        rw [hfe]
        have hp11 : 0 < P11.length := by omega
        have h1 : (r.val + 1) % n = 1 + P12.length + 0 := by rw [hr0, Nat.mod_eq_of_lt (by omega)]; omega
        rw [getElem_eq_of_idx_eq5 C (by omega) (by omega) h1, hC_11 0 hp11,
            getElem_eq_of_idx_eq5 P11 (by omega : P11.length - 1 - 0 < P11.length) (by omega : P11.length - 1 < P11.length) (by omega), hP11.last_eq hp11]
      · have hpos12 : 0 < P12.length := by omega
        have hfe : feW pm z₁ P12 = pm (P12[0]'hpos12) := by cases P12 with | nil => simp at hp12 | cons x xs => rfl
        rw [hfe]
        have h1 : (r.val + 1) % n = 1 + 0 := by rw [hr0, Nat.mod_eq_of_lt (by omega)]
        rw [getElem_eq_of_idx_eq5 C (by omega) (by omega) h1, hC_12 0 hpos12]
    · intro i hi hri
      refine ⟨?_, ?_⟩
      · intro hlast; dsimp only [wD, uD]
        by_cases hp11 : P11.length = 0
        · have h1 : (r.val + 1) % n = 0 := by
            have : r.val + 1 = n := by omega
            rw [this, Nat.mod_self]
          rw [getElem_eq_of_idx_eq5 C (by omega) (by omega) h1, hC_0, hP11.empty_eq hp11]
        · have h1 : (r.val + 1) % n = 1 + P12.length + 0 := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [getElem_eq_of_idx_eq5 C (by omega) (by omega : 1 + P12.length + 0 < C.length) h1, hC_11 0 (by omega),
              getElem_eq_of_idx_eq5 P11 (by omega : P11.length - 1 - 0 < P11.length) (by omega : P11.length - 1 < P11.length) (by omega), hP11.last_eq (by omega)]
      · intro hlt; dsimp only [wD, uD]
        have h1 : (r.val + 1) % n = 1 + (i + 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [getElem_eq_of_idx_eq5 C (by omega) (by omega) h1, hC_12 (i + 1) hlt]
    · intro j hj hrj
      refine ⟨?_, ?_⟩
      · intro hlast; dsimp only [wD, uD]
        have h1 : (r.val + 1) % n = 0 := by
          have : r.val + 1 = n := by omega
          rw [this, Nat.mod_self]
        rw [getElem_eq_of_idx_eq5 C (by omega) (by omega) h1, hC_0]
      · intro hlt; dsimp only [wD, uD]
        have h1 : (r.val + 1) % n = 1 + P12.length + (j + 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [getElem_eq_of_idx_eq5 C (by omega) (by omega) h1, hC_11 (j + 1) hlt]
  have hadj_next : ∀ r : Fin n, H.adj (uD r) (wD ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro r
    by_cases hr0 : r.val = 0
    · rw [(hnext_val r).1 hr0]
      have hu : uD r = v₁ := by dsimp [uD]; rw [getElem_eq_of_idx_eq5 C (by omega) (by omega) hr0, hC_0]
      rw [hu]
      rcases hp12 : P12 with _ | ⟨x, xs⟩
      · simp [feW]; exact hP12.empty_adj (by simp [hp12])
      · simp [feW]; have := hP12.head_adj (by simp [hp12]); simpa [hp12] using this
    · by_cases hr12 : r.val < 1 + P12.length
      · let i := r.val - 1
        have hi : i < P12.length := by omega
        have hu : uD r = P12[i]'hi := by dsimp [uD]; rw [getElem_eq_of_idx_eq5 C (by omega) (by omega : 1 + i < C.length) (by omega), hC_12 i hi]
        rw [hu]
        by_cases hlast : i + 1 = P12.length
        · rw [((hnext_val r).2.1 i hi (by omega)).1 hlast, getElem_eq_of_idx_eq5 P12 hi (by omega : P12.length - 1 < P12.length) (by omega)]
          exact hP12.last_adj (by omega)
        · rw [((hnext_val r).2.1 i hi (by omega)).2 (by omega)]
          exact hP12.mid_adj i (by omega)
      · let j := r.val - (1 + P12.length)
        have hj : j < P11.length := by omega
        have hu : uD r = P11[P11.length - 1 - j]'(by omega) := by
          dsimp [uD]; rw [getElem_eq_of_idx_eq5 C (by omega) (by omega : 1 + P12.length + j < C.length) (by omega), hC_11 j hj]
        rw [hu]
        by_cases hlast : j + 1 = P11.length
        · have h0 : P11.length - 1 - j = 0 := by omega
          rw [((hnext_val r).2.2 j hj (by omega)).1 hlast, getElem_eq_of_idx_eq5 P11 (by omega) (by omega : 0 < P11.length) h0]
          exact hP11.head_adj (by omega)
        · rw [((hnext_val r).2.2 j hj (by omega)).2 (by omega)]
          have hm := hP11.mid_adj (P11.length - 1 - (j + 1)) (by omega)
          rw [getElem_eq_of_idx_eq5 P11 (by omega : P11.length - 1 - (j + 1) + 1 < P11.length) (by omega : P11.length - 1 - j < P11.length) (by omega)] at hm
          exact hm
  refine ⟨hn2, uD, wD, huD_inj, hwD_inj, fun _ ↦ rfl, hadj_next, ?_, ?_⟩
  · intro u; constructor
    · rintro ⟨r, rfl⟩
      have hm : C[r.val]'(by omega) ∈ C := List.getElem_mem _
      simp only [C, List.mem_append, List.mem_cons, List.mem_reverse] at hm; tauto
    · intro hu
      have hm : u ∈ C := by simp only [C, List.mem_append, List.mem_cons, List.mem_reverse]; tauto
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hm
      exact ⟨⟨idx, by omega⟩, rfl⟩
  · intro d; constructor
    · rintro ⟨r, h | h⟩
      · have h1 := Prod.mk.inj h
        by_cases hr0 : r.val = 0
        · left
          have hu : uD r = v₁ := by dsimp [uD]; rw [getElem_eq_of_idx_eq5 C (by omega) (by omega) hr0, hC_0]
          exact ⟨h1.1.trans hu, h1.2.trans (congrArg pm hu)⟩
        · by_cases hr12 : r.val < 1 + P12.length
          · right; right; right
            let i := r.val - 1
            have hi : i < P12.length := by omega
            have hu : uD r = P12[i]'hi := by dsimp [uD]; rw [getElem_eq_of_idx_eq5 C (by omega) (by omega : 1 + i < C.length) (by omega), hC_12 i hi]
            exact ⟨P12[i]'hi, List.getElem_mem hi, h1.1.trans hu, Or.inl (h1.2.trans (congrArg pm hu))⟩
          · right; right; left
            let j := r.val - (1 + P12.length)
            have hj : j < P11.length := by omega
            have hu : uD r = P11[P11.length - 1 - j]'(by omega) := by
              dsimp [uD]; rw [getElem_eq_of_idx_eq5 C (by omega) (by omega : 1 + P12.length + j < C.length) (by omega), hC_11 j hj]
            exact ⟨P11[P11.length - 1 - j]'(by omega), List.getElem_mem _, h1.1.trans hu, Or.inl (h1.2.trans (congrArg pm hu))⟩
      · have h1 := Prod.mk.inj h
        by_cases hr0 : r.val = 0
        · right; left
          have hu : uD r = v₁ := by dsimp [uD]; rw [getElem_eq_of_idx_eq5 C (by omega) (by omega) hr0, hC_0]
          exact ⟨h1.1.trans hu, h1.2.trans ((hnext_val r).1 hr0)⟩
        · by_cases hr12 : r.val < 1 + P12.length
          · right; right; right
            let i := r.val - 1
            have hi : i < P12.length := by omega
            have hu : uD r = P12[i]'hi := by dsimp [uD]; rw [getElem_eq_of_idx_eq5 C (by omega) (by omega : 1 + i < C.length) (by omega), hC_12 i hi]
            refine ⟨P12[i]'hi, List.getElem_mem hi, h1.1.trans hu, Or.inr ⟨i, hi, rfl, ?_⟩⟩
            by_cases hlast : i + 1 = P12.length
            · left; exact ⟨hlast, h1.2.trans (((hnext_val r).2.1 i hi (by omega)).1 hlast)⟩
            · right; exact ⟨by omega, h1.2.trans (((hnext_val r).2.1 i hi (by omega)).2 (by omega))⟩
          · right; right; left
            let j := r.val - (1 + P12.length)
            have hj : j < P11.length := by omega
            have hu : uD r = P11[P11.length - 1 - j]'(by omega) := by
              dsimp [uD]; rw [getElem_eq_of_idx_eq5 C (by omega) (by omega : 1 + P12.length + j < C.length) (by omega), hC_11 j hj]
            refine ⟨P11[P11.length - 1 - j]'(by omega), List.getElem_mem _, h1.1.trans hu, Or.inr ⟨P11.length - 1 - j, by omega, rfl, ?_⟩⟩
            by_cases hlast : j + 1 = P11.length
            · left; exact ⟨by omega, h1.2.trans (((hnext_val r).2.2 j hj (by omega)).1 hlast)⟩
            · right
              refine ⟨by omega, h1.2.trans ((((hnext_val r).2.2 j hj (by omega)).2 (by omega)).trans (congrArg pm (getElem_eq_of_idx_eq5 P11 (by omega : P11.length - 1 - (j + 1) < P11.length) (by omega : P11.length - 1 - j - 1 < P11.length) (by omega))))⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨u, hu, h1, h2 | ⟨i, hi, rfl, ⟨hi0, hw⟩ | ⟨hip, hw⟩⟩⟩ | ⟨u, hu, h1, h2 | ⟨i, hi, rfl, ⟨hil, hw⟩ | ⟨hlt, hw⟩⟩⟩)
      · exact ⟨⟨0, by omega⟩, Or.inl (Prod.ext (h1.trans hC_0.symm) (h2.trans (congrArg pm hC_0.symm)))⟩
      · exact ⟨⟨0, by omega⟩, Or.inr (Prod.ext (h1.trans hC_0.symm) (h2.trans ((hnext_val ⟨0, by omega⟩).1 rfl).symm))⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
        let j := P11.length - 1 - i
        have hu' : uD ⟨1 + P12.length + j, by omega⟩ = P11[i]'hi := by
          dsimp [uD]; rw [hC_11 j (by omega)]; exact getElem_eq_of_idx_eq5 P11 (by omega) hi (by omega)
        exact ⟨⟨1 + P12.length + j, by omega⟩, Or.inl (Prod.ext (h1.trans hu'.symm) (h2.trans (congrArg pm hu'.symm)))⟩
      · let j := P11.length - 1 - i
        have hu' : uD ⟨1 + P12.length + j, by omega⟩ = P11[i]'hi := by
          dsimp [uD]; rw [hC_11 j (by omega)]; exact getElem_eq_of_idx_eq5 P11 (by omega) hi (by omega)
        exact ⟨⟨1 + P12.length + j, by omega⟩, Or.inr (Prod.ext (h1.trans hu'.symm)
          (hw.trans (((hnext_val ⟨1 + P12.length + j, by omega⟩).2.2 j (by omega) rfl).1 (by omega)).symm))⟩
      · let j := P11.length - 1 - i
        have hu' : uD ⟨1 + P12.length + j, by omega⟩ = P11[i]'hi := by
          dsimp [uD]; rw [hC_11 j (by omega)]; exact getElem_eq_of_idx_eq5 P11 (by omega) hi (by omega)
        have hwn := ((hnext_val ⟨1 + P12.length + j, by omega⟩).2.2 j (by omega) rfl).2 (by omega)
        exact ⟨⟨1 + P12.length + j, by omega⟩, Or.inr (Prod.ext (h1.trans hu'.symm)
          (hw.trans ((congrArg pm (getElem_eq_of_idx_eq5 P11 (by omega : i - 1 < P11.length) (by omega : P11.length - 1 - (j + 1) < P11.length) (by omega))).trans hwn.symm)))⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
        have hu' : uD ⟨1 + i, by omega⟩ = P12[i]'hi := by dsimp [uD]; exact hC_12 i hi
        exact ⟨⟨1 + i, by omega⟩, Or.inl (Prod.ext (h1.trans hu'.symm) (h2.trans (congrArg pm hu'.symm)))⟩
      · have hu' : uD ⟨1 + i, by omega⟩ = P12[i]'hi := by dsimp [uD]; exact hC_12 i hi
        exact ⟨⟨1 + i, by omega⟩, Or.inr (Prod.ext (h1.trans hu'.symm)
          (hw.trans (((hnext_val ⟨1 + i, by omega⟩).2.1 i hi rfl).1 hil).symm))⟩
      · have hu' : uD ⟨1 + i, by omega⟩ = P12[i]'hi := by dsimp [uD]; exact hC_12 i hi
        exact ⟨⟨1 + i, by omega⟩, Or.inr (Prod.ext (h1.trans hu'.symm)
          (hw.trans (((hnext_val ⟨1 + i, by omega⟩).2.1 i hi rfl).2 hlt).symm))⟩

/-- In a brace H (4 ≤ |U|) with PM pm, deleting any single vertex v ∈ U leaves D(H, pm) - {v}
strongly connected: for any nonempty disjoint A, B : Finset U avoiding v, there exists
a ∈ A, b ∈ B, and an AltChain H pm a (pm b) Q whose internal vertices avoid A ∪ B ∪ {v}. -/
lemma exists_altChain_avoiding_one {H : BipGraph U W} (hbr : H.IsBrace)
    (h4 : 4 ≤ Fintype.card U) (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    (v : U) (A B : Finset U) (hA : A.Nonempty) (hB : B.Nonempty)
    (hvA : v ∉ A) (hvB : v ∉ B) (hAB : Disjoint A B) :
    ∃ (a b : U) (Q : List U), a ∈ A ∧ b ∈ B ∧
      AltChain H pm a (pm b) Q ∧
      (∀ u ∈ Q, u ≠ v ∧ u ∉ A ∧ u ∉ B) := by
  classical
  -- Reachable set in D(H, pm) - {v} starting from A without re-entering A or touching v
  -- Actually, track shortest directed paths from A in D(H, pm) - {v}:
  -- R = { u ≠ v | ∃ a ∈ A, ∃ P : List U, P.Nodup ∧ (∀ x ∈ P, x ≠ v) ∧ ... }
  -- Even simpler: let R = { u ≠ v | u ∈ A ∨ ∃ a ∈ A, ∃ Q : List U, AltChain H pm a (pm u) Q ∧ ∀ x ∈ Q, x ≠ v ∧ x ∉ A ∧ x ∉ B }
  let R : Finset U := Finset.univ.filter (fun u ↦
    u ≠ v ∧ (u ∈ A ∨ ∃ a ∈ A, ∃ Q : List U, AltChain H pm a (pm u) Q ∧ ∀ x ∈ Q, x ≠ v ∧ x ∉ A ∧ x ∉ B))
  have hA_sub_R : A ⊆ R := fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ a, fun h ↦ hvA (h ▸ ha), Or.inl ha⟩
  have hv_not_R : v ∉ R := fun h ↦ (Finset.mem_filter.mp h).2.1 rfl
  -- If R intersects B, we are done!
  by_cases hRB : ∃ b ∈ B, b ∈ R
  · rcases hRB with ⟨b, hbB, hbR⟩
    rcases (Finset.mem_filter.mp hbR).2.2 with hbA | ⟨a, haA, Q, hQ, hQav⟩
    · exact absurd hbA (Finset.disjoint_right.mp hAB hbB)
    · exact ⟨a, b, Q, haA, hbB, hQ, hQav⟩
  · -- Otherwise R ∩ B = ∅, so R avoids both v and B!
    -- Wait: if R ∩ B = ∅ and B is nonempty, then |R| ≤ |U| - 2 (since v ∉ R and b₀ ∈ B  R)!
    push Not at hRB
    exfalso
    rcases hB with ⟨b₀, hb₀B⟩
    have hb₀_not_R : b₀ ∉ R := hRB b₀ hb₀B
    have hb₀_ne_v : b₀ ≠ v := fun h ↦ hvB (h ▸ hb₀B)
    have hR_ne : R.Nonempty := hA.mono hA_sub_R
    have hR_le : R.card ≤ Fintype.card U - 2 := by
      have hsub : R ⊆ (Finset.univ.erase v).erase b₀ := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hb₀_not_R (h ▸ hx), Finset.mem_erase.mpr ⟨fun h ↦ hv_not_R (h ▸ hx), Finset.mem_univ x⟩⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hb₀_ne_v, Finset.mem_univ b₀⟩),
          Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at hcard
      omega
    -- By brace Hall condition, |N_H(R)| ≥ |R| + 2!
    have hHall : R.card + 2 ≤ (Finset.univ.filter (fun w ↦ ∃ u ∈ R, H.adj u w)).card :=
      hbr.2 R hR_ne (by omega)
    -- Every neighbor w of R must lie in pm(R ∪ {v})!
    have hsub_W : (Finset.univ.filter (fun w ↦ ∃ u ∈ R, H.adj u w)) ⊆ (insert v R).image pm := by
      intro w hw
      rcases (Finset.mem_filter.mp hw).2 with ⟨u, huR, hadj⟩
      let y := pm.symm w
      have hyw : pm y = w := pm.apply_symm_apply w
      rw [← hyw]
      refine Finset.mem_image_of_mem pm ?_
      by_cases hyv : y = v
      · rw [hyv]; exact Finset.mem_insert_self v R
      · refine Finset.mem_insert_of_mem ?_
        -- Show y ∈ R!
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyv, ?_⟩
        by_cases hyA : y ∈ A
        · exact Or.inl hyA
        · right
          rcases (Finset.mem_filter.mp huR).2.2 with huA | ⟨a, haA, Q, hQ, hQav⟩
          · exact ⟨u, huA, [], ⟨List.nodup_nil, fun _ ↦ hyw ▸ hadj, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩,
              fun _ h ↦ by simp at h⟩
          · by_cases huQ : u ∈ Q
            · -- u is already in Q: take prefix of Q up to u, then step to pm y!
              obtain ⟨k, hk, huk⟩ := List.getElem_of_mem huQ
              refine ⟨a, haA, Q.take (k + 1), ?_, fun x hx ↦ hQav x (List.mem_of_mem_take hx)⟩
              have hlen : (Q.take (k + 1)).length = k + 1 := by simp; omega
              refine ⟨hQ.nodup.take, fun h0 ↦ by omega, ?_, ?_, ?_⟩
              · intro hpos; rw [List.getElem_take]; exact hQ.head_adj (by omega)
              · intro j hj; rw [List.getElem_take, List.getElem_take]; exact hQ.mid_adj j (by omega)
              · intro hpos; rw [List.getElem_take]
                have : Q[(Q.take (k + 1)).length - 1]'(by omega) = u := by
                  rw [getElem_eq_of_idx_eq5 Q (by omega) hk (by omega)]; exact huk
                rw [this, hyw]; exact hadj
            · -- u ∉ Q, u ≠ v, u ∉ B (since u ∈ R and R ∩ B = ∅), u ∉ A (if u ∈ A, direct edge!)
              by_cases huA2 : u ∈ A
              · exact ⟨u, huA2, [], ⟨List.nodup_nil, fun _ ↦ hyw ▸ hadj, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩,
                  fun _ h ↦ by simp at h⟩
              · refine ⟨a, haA, Q ++ [u], ?_, ?_⟩
                · refine ⟨List.nodup_append.mpr ⟨hQ.nodup, List.nodup_singleton u, fun x hx y' hy' heq ↦ huQ ((List.mem_singleton.mp hy' ▸ heq) ▸ hx)⟩,
                    fun h0 ↦ by simp at h0, ?_, ?_, ?_⟩
                  · intro hpos
                    by_cases hQ0 : Q.length = 0
                    · rw [List.getElem_append_right (by omega)]; simp [hQ0]; exact hQ.empty_adj hQ0
                    · rw [List.getElem_append_left (by omega)]; exact hQ.head_adj (by omega)
                  · intro j hj
                    by_cases hj1 : j + 1 < Q.length
                    · rw [List.getElem_append_left (by omega), List.getElem_append_left hj1]; exact hQ.mid_adj j hj1
                    · have hjl : j = Q.length - 1 := by simp at hj; omega
                      have hjQ : j < Q.length := by simp at hj; omega
                      rw [List.getElem_append_left hjQ, List.getElem_append_right (by omega)]
                      simp only [show j + 1 - Q.length = 0 by omega, List.getElem_singleton]
                      rw [getElem_eq_of_idx_eq5 Q hjQ (by omega) hjl]
                      exact hQ.last_adj (by omega)
                  · intro hpos
                    rw [List.getElem_append_right (by simp)]
                    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel, Nat.sub_self, List.getElem_singleton, hyw]
                    exact hadj
                · intro x hx
                  rcases List.mem_append.mp hx with hxQ | hxu
                  · exact hQav x hxQ
                  · rw [List.mem_singleton.mp hxu]
                    exact ⟨(Finset.mem_filter.mp huR).2.1, huA2, fun h ↦ hRB u h huR⟩
    have hcard_le := Finset.card_le_card hsub_W
    rw [Finset.card_image_of_injective _ pm.injective, Finset.card_insert_of_notMem hv_not_R] at hcard_le
    omega

private lemma faceBdryMap_dart_eq {H : BipGraph U W} (M : SphereBipMap H) (S : M.F → ZMod 2) (d : Dart H) :
    faceBdryMap M S d.edge = S (M.faceOf d) + S (M.faceOf (Dart.rev d)) := by
  rcases d with ⟨⟨e, b⟩, h⟩
  cases b
  · rfl
  · exact add_comm _ _


/-! ### Chunk 3: H32bData.flipD1, H32bData.swapP2, face_side_card_lt_sub, and 4-Region Partition -/

/-- Exact version of face_side_card_lt_of_side_change that also returns ∀ f, S f = s_in → S' f = s_in. -/
lemma face_side_card_lt_sub {H : BipGraph U W} (M : SphereBipMap H) (hconn : IsBipConnected H)
    [Nonempty (U ⊕ W)] [Nonempty M.F]
    (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    (n : ℕ) (hn : 2 ≤ n) (uC : Fin n → U) (wC : Fin n → W)
    (huC_inj : Function.Injective uC) (hwC_inj : Function.Injective wC)
    (hpmC : ∀ r : Fin n, pm (uC r) = wC r)
    (hadj_next : ∀ r : Fin n, H.adj (uC r) (wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (S : M.F → ZMod 2)
    (hS : faceBdryMap M S = altCycleVec pm hpm n hn uC wC hpmC hadj_next)
    (s_in : ZMod 2) (f_ub : M.F) (hfub : S f_ub = s_in)
    (xC' : SphereMap.Edge H → ZMod 2) (hxC'_mem : xC' ∈ CycleSpace H)
    (d₀ : Dart H)
    (hd0_off : altCycleVec pm hpm n hn uC wC hpmC hadj_next d₀.edge = 0)
    (hd0_on' : xC' d₀.edge ≠ 0)
    (hd0_side : S (M.faceOf d₀) = s_in + 1)
    (hno_in : ∀ d : Dart H, S (M.faceOf d) = s_in → S (M.faceOf (Dart.rev d)) = s_in →
      xC' d.edge = 0) :
    ∃ S' : M.F → ZMod 2,
      faceBdryMap M S' = xC' ∧
      (∀ f : M.F, S f = s_in → S' f = s_in) ∧
      (Finset.univ.filter (fun f : M.F ↦ S' f = s_in + 1)).card <
      (Finset.univ.filter (fun f : M.F ↦ S f = s_in + 1)).card := by
  classical
  let xC := altCycleVec pm hpm n hn uC wC hpmC hadj_next
  let x_sm := xC + xC'
  have hxC_mem : xC ∈ CycleSpace H := altCycleVec_mem_cycleSpace pm hpm n hn uC wC hpmC hadj_next
  have hx_sm_mem : x_sm ∈ CycleSpace H := Submodule.add_mem _ hxC_mem hxC'_mem
  have hx_sm_range : x_sm ∈ LinearMap.range (faceBdryMap M) := by
    rw [range_faceBdryMap_eq_cycleSpace M hconn]; exact hx_sm_mem
  rcases hx_sm_range with ⟨S_sm0, hS_sm0⟩
  let S_sm : M.F → ZMod 2 := fun f ↦ S_sm0 f + S_sm0 f_ub
  have hS_sm_bdry : faceBdryMap M S_sm = x_sm := by
    ext e
    change (S_sm0 (M.faceOf ⟨(e.1, false), e.2⟩) + S_sm0 f_ub) +
           (S_sm0 (M.faceOf ⟨(e.1, true), e.2⟩) + S_sm0 f_ub) = x_sm e
    have hconst : ∀ a b c : ZMod 2, (a + c) + (b + c) = a + b := by decide
    rw [hconst]; exact congrFun hS_sm0 e
  have hS_sm_ub : S_sm f_ub = 0 := zmod2_add_self _
  have hS_sm_zero : ∀ f : M.F, S f = s_in → S_sm f = 0 := by
    have hfs : S (M.faceOf d₀) ≠ s_in := by
      rw [hd0_side]; generalize s_in = a; revert a; decide
    have hsm_no_in : ∀ d : Dart H, S (M.faceOf d) = s_in → S (M.faceOf (Dart.rev d)) = s_in →
        faceBdryMap M S_sm d.edge = 0 := by
      intro d h1 h2
      rw [hS_sm_bdry]
      have hxC0 : xC d.edge = 0 := by
        have he : xC d.edge = S (M.faceOf d) + S (M.faceOf (Dart.rev d)) := by
          dsimp only [xC]; rw [← congrFun hS d.edge, faceBdryMap_dart_eq]
        rw [he, h1, h2]; exact zmod2_add_self s_in
      change xC d.edge + xC' d.edge = 0; rw [hxC0, hno_in d h1 h2, add_zero]
    exact side_zero_on_other_side M hconn pm hpm n hn uC wC huC_inj hwC_inj hpmC hadj_next
      S S_sm hS s_in f_ub (M.faceOf d₀) hfub hS_sm_ub hfs hsm_no_in
  let S' : M.F → ZMod 2 := fun f ↦ S f + S_sm f
  have hS'_bdry : faceBdryMap M S' = xC' := by
    have hadd : faceBdryMap M S' = faceBdryMap M S + faceBdryMap M S_sm :=
      LinearMap.map_add (faceBdryMap M) S S_sm
    rw [hadd, hS, hS_sm_bdry]
    ext e; change xC e + (xC e + xC' e) = xC' e
    have h2 : ∀ a b : ZMod 2, a + (a + b) = b := by decide
    exact h2 _ _
  have hS'_pres : ∀ f : M.F, S f = s_in → S' f = s_in := by
    intro f hf; dsimp [S']; rw [hf, hS_sm_zero f hf, add_zero]
  -- Check strict subset: S' f = s_in + 1 → S f = s_in + 1, and one face of d₀ has S = s_in + 1 and S' = s_in!
  have hsub : Finset.univ.filter (fun f : M.F ↦ S' f = s_in + 1) ⊆
      Finset.univ.filter (fun f : M.F ↦ S f = s_in + 1) := by
    intro f hf
    have h1 := (Finset.mem_filter.mp hf).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ f, ?_⟩
    by_contra hne
    have hfs : S f = s_in := by
      have hdec : ∀ a b : ZMod 2, a ≠ b + 1 → a = b := by decide
      exact hdec (S f) s_in hne
    have h2 := hS'_pres f hfs
    rw [h1] at h2
    have hdec2 : ∀ b : ZMod 2, b + 1 ≠ b := by decide
    exact hdec2 s_in h2
  have hex_drop : ∃ f : M.F, S f = s_in + 1 ∧ S' f ≠ s_in + 1 := by
    have hS_rev0 : S (M.faceOf d₀) = S (M.faceOf (Dart.rev d₀)) := by
      have he : S (M.faceOf d₀) + S (M.faceOf (Dart.rev d₀)) = 0 := by
        rw [← faceBdryMap_dart_eq, congrFun hS d₀.edge]; exact hd0_off
      have hz2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
      exact hz2 _ _ he
    have hS'_flip : S' (M.faceOf d₀) ≠ S' (M.faceOf (Dart.rev d₀)) := by
      intro heq; apply hd0_on'
      rw [← congrFun hS'_bdry d₀.edge, faceBdryMap_dart_eq, heq]
      exact zmod2_add_self _
    by_cases h1 : S' (M.faceOf d₀) = s_in + 1
    · exact ⟨M.faceOf (Dart.rev d₀), hS_rev0.symm.trans hd0_side, fun h2 ↦ hS'_flip (h1.trans h2.symm)⟩
    · exact ⟨M.faceOf d₀, hd0_side, h1⟩
  rcases hex_drop with ⟨f_drop, hfd1, hfd2⟩
  refine ⟨S', hS'_bdry, hS'_pres, Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩)⟩
  have hmem : f_drop ∈ Finset.univ.filter (fun f : M.F ↦ S f = s_in + 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfd1⟩
  rw [← heq] at hmem
  exact hfd2 (Finset.mem_filter.mp hmem).2

/-- Swap P21 ↔ P22 in H32bData. -/
def H32bData.swapP2 {G : BipGraph U W} {u₀ u₁ u₂ c₁ c₂ : U} {w₀ : W}
    {hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂}
    (D : H32bData G u₀ u₁ u₂ w₀ hdeg c₁ c₂) : H32bData G u₀ u₁ u₂ w₀ hdeg c₁ c₂ where
  hc_pair := D.hc_pair
  pm := D.pm
  hpm := D.hpm
  z₁ := D.z₁
  z₂ := D.z₂
  hz12 := D.hz12
  hv0_pm := D.hv0_pm
  hv0_z1 := D.hv0_z1
  P11 := D.P11
  P12 := D.P12
  P21 := D.P22
  P22 := D.P21
  hP11 := D.hP11
  hP12 := D.hP12
  hP21 := D.hP22
  hP22 := D.hP21
  hc11 := D.hc11
  hc12 := D.hc12
  hc21 := D.hc22
  hc22 := D.hc21
  he1 := D.he1
  he2 := D.he2.symm
  hP11_av := D.hP11_av
  hP12_av := D.hP12_av
  hP21_av := D.hP22_av
  hP22_av := D.hP21_av
  h11_12 := D.h11_12
  h11_21 := D.h11_22
  h11_22 := D.h11_21
  h12_21 := D.h12_22
  h12_22 := D.h12_21
  h21_22 := fun u hu h21 ↦ D.h21_22 u h21 hu

/-- Flip pm along D₁ = P11 + P12 and swap (P11, P21) ↔ (P12, P22) in H32bData! -/
lemma H32bData.exists_flipD1 {G : BipGraph U W} {u₀ u₁ u₂ c₁ c₂ : U} {w₀ : W}
    {hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂}
    (D : H32bData G u₀ u₁ u₂ w₀ hdeg c₁ c₂) :
    ∃ D' : H32bData G u₀ u₁ u₂ w₀ hdeg c₁ c₂,
      D'.z₁ = D.z₁ ∧ D'.z₂ = D.z₂ ∧
      D'.P11 = D.P12 ∧ D'.P12 = D.P11 ∧ D'.P21 = D.P22 ∧ D'.P22 = D.P21 ∧
      (∀ u, u ≠ ⟨u₁, hdeg.1⟩ → u ∉ D.P11 → u ∉ D.P12 → D'.pm u = D.pm u) ∧
      (∀ (i : ℕ) (hi : i < D.P12.length), D'.pm (D.P12[i]'hi) = D.z₁ ∨ ∃ j : ℕ, ∃ hj : j < D.P12.length, D'.pm (D.P12[i]'hi) = D.pm (D.P12[j]'hj)) ∧
      (D'.pm ⟨u₁, hdeg.1⟩ = D.z₁ ∨ ∃ j : ℕ, ∃ hj : j < D.P12.length, D'.pm ⟨u₁, hdeg.1⟩ = D.pm (D.P12[j]'hj)) := by
  let H := bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂
  let v₁ : {u : U // u ≠ u₂} := ⟨u₁, hdeg.1⟩
  let v₀ : {u : U // u ≠ u₂} := ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩
  have hv10 : v₁ ≠ v₀ := fun h ↦ (u0_ne_u1_u2_of_hasDegTwoW hdeg).1 (congrArg Subtype.val h).symm
  obtain ⟨pm', hpm', hout, hv1_pm', hMC12, hAC11, hfeW11, hP12_last, hP12_mid, hP11_0, hP11_succ⟩ :=
    flip_D1_exact D.pm D.hpm v₁ D.z₁ D.P11 D.P12 D.hP11 D.hP12
      (fun h ↦ (D.hP11_av v₁ h).1 rfl) (fun h ↦ (D.hP12_av v₁ h).1 rfl) D.h11_12 D.he1
  have hpm'_P12 : ∀ (i : ℕ) (hi : i < D.P12.length), pm' (D.P12[i]'hi) = D.z₁ ∨ ∃ j : ℕ, ∃ hj : j < D.P12.length, pm' (D.P12[i]'hi) = D.pm (D.P12[j]'hj) := fun i hi ↦ by
    by_cases hlast : i + 1 = D.P12.length
    · left; rw [getElem_eq_of_idx_eq5 D.P12 hi (by omega : D.P12.length - 1 < D.P12.length) (by omega)]; exact hP12_last (by omega)
    · right; exact ⟨i + 1, by omega, hP12_mid i (by omega)⟩
  have hpm'_v1 : pm' v₁ = D.z₁ ∨ ∃ j : ℕ, ∃ hj : j < D.P12.length, pm' v₁ = D.pm (D.P12[j]'hj) := by
    rw [hv1_pm']; cases h12 : D.P12 with | nil => left; simp [feW] | cons x xs => right; exact ⟨0, by simp [h12], by simp [h12, feW]⟩
  have hv0_pm' : pm' v₀ = D.z₂ := by
    rw [hout v₀ hv10.symm (fun h ↦ (D.hP11_av v₀ h).2 rfl) (fun h ↦ (D.hP12_av v₀ h).2 rfl), D.hv0_pm]
  have hAC_pres : ∀ {P : List {u : U // u ≠ u₂}},
      AltChain H D.pm v₁ D.z₂ P →
      (∀ u ∈ P, u ≠ v₁ ∧ u ∉ D.P11 ∧ u ∉ D.P12) →
      AltChain H pm' v₁ D.z₂ P ∧ feW pm' D.z₂ P = feW D.pm D.z₂ P := by
    intro P hP hav
    have hpm_eq : ∀ u ∈ P, pm' u = D.pm u := fun u hu ↦ hout u (hav u hu).1 (hav u hu).2.1 (hav u hu).2.2
    refine ⟨⟨hP.nodup, hP.empty_adj, ?_, ?_, hP.last_adj⟩, ?_⟩
    · intro hpos; rw [hpm_eq _ (List.getElem_mem hpos)]; exact hP.head_adj hpos
    · intro k hk; rw [hpm_eq _ (List.getElem_mem hk)]; exact hP.mid_adj k hk
    · cases P with
      | nil => rfl
      | cons x xs => simp only [feW]; exact hpm_eq x (by simp)
  have hP22' := hAC_pres D.hP22 (fun u hu ↦ ⟨(D.hP22_av u hu).1, fun h ↦ D.h11_22 u h hu, fun h ↦ D.h12_22 u h hu⟩)
  have hP21' := hAC_pres D.hP21 (fun u hu ↦ ⟨(D.hP21_av u hu).1, fun h ↦ D.h11_21 u h hu, fun h ↦ D.h12_21 u h hu⟩)
  let D' : H32bData G u₀ u₁ u₂ w₀ hdeg c₁ c₂ :=
    { hc_pair := D.hc_pair
      pm := pm'
      hpm := hpm'
      z₁ := D.z₁
      z₂ := D.z₂
      hz12 := D.hz12
      hv0_pm := hv0_pm'
      hv0_z1 := D.hv0_z1
      P11 := D.P12
      P12 := D.P11
      P21 := D.P22
      P22 := D.P21
      hP11 := hMC12
      hP12 := hAC11
      hP21 := hP22'.1
      hP22 := hP21'.1
      hc11 := hv1_pm' ▸ D.hc12
      hc12 := hfeW11 ▸ D.hc11
      hc21 := hP22'.2 ▸ D.hc22
      hc22 := hP21'.2 ▸ D.hc21
      he1 := by rw [hv1_pm', hfeW11]; exact D.he1.symm
      he2 := by rw [hP22'.2, hP21'.2]; exact D.he2.symm
      hP11_av := D.hP12_av
      hP12_av := D.hP11_av
      hP21_av := D.hP22_av
      hP22_av := D.hP21_av
      h11_12 := fun u hu h11 ↦ D.h11_12 u h11 hu
      h11_21 := D.h12_22
      h11_22 := D.h12_21
      h12_21 := D.h11_22
      h12_22 := D.h11_21
      h21_22 := fun u hu h21 ↦ D.h21_22 u h21 hu }
  exact ⟨D', rfl, rfl, rfl, rfl, rfl, rfl, hout, hpm'_P12, hpm'_v1⟩

/-- Helper: given a cycle vector xC = altCycleVec ... and S with faceBdryMap M S = xC,
extract hS_rev, hS_flip, and hS_avoid. -/
lemma cycle_S_props {H : BipGraph U W} (M : SphereBipMap H) (hconn : IsBipConnected H)
    [Nonempty (U ⊕ W)] [Nonempty M.F]
    (xC : SphereMap.Edge H → ZMod 2) (S : M.F → ZMod 2) (hS : faceBdryMap M S = xC) :
    (∀ d : Dart H, xC d.edge = 0 → S (M.faceOf d) = S (M.faceOf (Dart.rev d))) ∧
    (∀ d : Dart H, xC d.edge ≠ 0 → S (M.faceOf d) ≠ S (M.faceOf (Dart.rev d))) ∧
    (∀ (B : Set (U ⊕ W)), (∀ d : Dart H, xC d.edge ≠ 0 → d.tail ∈ B) →
      ∀ {v₁ v₂ : U ⊕ W}, BipReachAvoiding H B v₁ v₂ →
      ∀ d₁ d₂ : Dart H, d₁.tail = v₁ → d₂.tail = v₂ → S (M.faceOf d₁) = S (M.faceOf d₂)) := by
  have hrev : ∀ d : Dart H, xC d.edge = 0 → S (M.faceOf d) = S (M.faceOf (Dart.rev d)) := by
    intro d hd
    have he : S (M.faceOf d) + S (M.faceOf (Dart.rev d)) = 0 := by
      rw [← faceBdryMap_dart_eq, congrFun hS d.edge]; exact hd
    have hz2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    exact hz2 _ _ he
  have hflip : ∀ d : Dart H, xC d.edge ≠ 0 → S (M.faceOf d) ≠ S (M.faceOf (Dart.rev d)) := by
    intro d hd heq; apply hd
    rw [← congrFun hS d.edge, faceBdryMap_dart_eq, heq]; exact zmod2_add_self _
  have havoid : ∀ (B : Set (U ⊕ W)), (∀ d : Dart H, xC d.edge ≠ 0 → d.tail ∈ B) →
      ∀ {v₁ v₂ : U ⊕ W}, BipReachAvoiding H B v₁ v₂ →
      ∀ d₁ d₂ : Dart H, d₁.tail = v₁ → d₂.tail = v₂ → S (M.faceOf d₁) = S (M.faceOf d₂) := by
    have hmem : xC ∈ CycleSpace H := by
      rw [← range_faceBdryMap_eq_cycleSpace M hconn]; exact ⟨S, hS⟩
    obtain ⟨S₀, hS₀, _, hS₀_av⟩ := sphereBipMap_cycle_separates M hconn xC hmem
    have hdiff : faceBdryMap M (S + S₀) = 0 := by
      rw [map_add, hS, hS₀]; ext e; simp [zmod2_add_self]
    intro B hB v₁ v₂ hreach d₁ d₂ hd1 hd2
    have h0 := hS₀_av B hB hreach d₁ d₂ hd1 hd2
    have hc := ker_faceBdryMap_const M hconn (S + S₀) hdiff (M.faceOf d₁) (M.faceOf d₂)
    simp only [Pi.add_apply, h0] at hc
    have hdec : ∀ a b c : ZMod 2, a + c = b + c → a = b := by decide
    exact hdec _ _ _ hc
  exact ⟨hrev, hflip, havoid⟩

/-- Helper: given an AltChain P from v₁ to z (avoiding C except at v₁ and z), all darts at internal
vertices of P AND the first dart (v₁, feW pm z P) have the SAME S-value! -/
lemma altChain_first_dart_side_eq {H : BipGraph U W} (M : SphereBipMap H) (hconn : IsBipConnected H)
    [Nonempty (U ⊕ W)] [Nonempty M.F]
    (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    (v₁ : U) (z : W) (P : List U) (hP : AltChain H pm v₁ z P)
    (xC : SphereMap.Edge H → ZMod 2) (S : M.F → ZMod 2) (hS : faceBdryMap M S = xC)
    (B : Set (U ⊕ W)) (hB : ∀ d : Dart H, xC d.edge ≠ 0 → d.tail ∈ B)
    (hP_notB : ∀ u ∈ P, Sum.inl u ∉ B ∧ Sum.inr (pm u) ∉ B)
    (d₀ : Dart H) (hd0 : d₀.1.1 = (v₁, feW pm z P)) (hd0_out : xC d₀.edge = 0) :
    (∀ u ∈ P, ∀ d : Dart H, d.tail = Sum.inl u → S (M.faceOf d) = S (M.faceOf d₀)) ∧
    (∀ u ∈ P, ∀ d : Dart H, d.tail = Sum.inr (pm u) → S (M.faceOf d) = S (M.faceOf d₀)) := by
  obtain ⟨hrev, _, havoid⟩ := cycle_S_props M hconn xC S hS
  have hreach_all : ∀ (i : ℕ) (hi : i < P.length),
      BipReachAvoiding H B (Sum.inr (pm (P[0]'(by omega)))) (Sum.inl (P[i]'hi)) ∧
      BipReachAvoiding H B (Sum.inr (pm (P[0]'(by omega)))) (Sum.inr (pm (P[i]'hi))) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have h0 := hP_notB (P[0]'hi) (List.getElem_mem hi)
      have r1 : BipReachAvoiding H B (Sum.inr (pm (P[0]'hi))) (Sum.inl (P[0]'hi)) :=
        BipReachAvoiding.stepW (BipReachAvoiding.refl h0.2) (hpm _) h0.1
      exact ⟨r1, BipReachAvoiding.refl h0.2⟩
    | succ i ih =>
      intro hi
      have ⟨rU, rW⟩ := ih (by omega)
      have h1 := hP_notB (P[i + 1]'hi) (List.getElem_mem hi)
      have rW' : BipReachAvoiding H B (Sum.inr (pm (P[0]'(by omega)))) (Sum.inr (pm (P[i + 1]'hi))) :=
        BipReachAvoiding.stepU rU (hP.mid_adj i hi) h1.2
      have rU' : BipReachAvoiding H B (Sum.inr (pm (P[0]'(by omega)))) (Sum.inl (P[i + 1]'hi)) :=
        BipReachAvoiding.stepW rW' (hpm _) h1.1
      exact ⟨rU', rW'⟩
  have h0_eq : ∀ (hpos : 0 < P.length), ∀ d : Dart H, d.tail = Sum.inr (pm (P[0]'hpos)) →
      S (M.faceOf d) = S (M.faceOf d₀) := by
    intro hpos d hd
    have hfe : feW pm z P = pm (P[0]'hpos) := by cases P with | nil => simp at hpos | cons x xs => rfl
    have hadj0 : H.adj v₁ (pm (P[0]'hpos)) := hP.head_adj hpos
    let d_in : Dart H := ⟨((v₁, pm (P[0]'hpos)), true), hadj0⟩
    have hd_edge : d_in.edge = d₀.edge := by ext <;> simp [Dart.edge, d_in, hd0, hfe]
    have hS_in : S (M.faceOf d_in) = S (M.faceOf d₀) := by
      cases hb : d₀.1.2 with
      | false =>
        have hrev_eq : Dart.rev d₀ = d_in := by
          rcases d₀ with ⟨⟨⟨u, w⟩, b⟩, h⟩; cases hb; simp only [Prod.mk.injEq] at hd0
          rcases hd0 with ⟨rfl, rfl⟩; simp [Dart.rev, d_in, hfe]
        rw [← hrev_eq]; exact (hrev d₀ hd0_out).symm
      | true =>
        have hrev_eq : d₀ = d_in := by
          rcases d₀ with ⟨⟨⟨u, w⟩, b⟩, h⟩; cases hb; simp only [Prod.mk.injEq] at hd0
          rcases hd0 with ⟨rfl, rfl⟩; simp [d_in, hfe]
        rw [hrev_eq]
    rw [← hS_in]
    exact havoid B hB (BipReachAvoiding.refl (hP_notB _ (List.getElem_mem hpos)).2) d d_in hd rfl
  refine ⟨fun u hu d hd ↦ ?_, fun u hu d hd ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    have hpos : 0 < P.length := by omega
    let d_start : Dart H := ⟨((P[0]'hpos, pm (P[0]'hpos)), true), hpm _⟩
    rw [← h0_eq hpos d_start rfl]
    exact (havoid B hB (hreach_all i hi).1 d_start d rfl hd).symm
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    have hpos : 0 < P.length := by omega
    let d_start : Dart H := ⟨((P[0]'hpos, pm (P[0]'hpos)), true), hpm _⟩
    rw [← h0_eq hpos d_start rfl]
    exact (havoid B hB (hreach_all i hi).2 d_start d rfl hd).symm


/-! ### Chunk 4: Cycle Algebra, Initial Alignment, and 4-Region Partition -/

/-- Canonical cycle data for C₁ = P11 + v₀ + P21 of an H32bData. -/
def h32b_C1_cycle {G : BipGraph U W} {u₀ u₁ u₂ c₁ c₂ : U} {w₀ : W}
    {hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂}
    (D : H32bData G u₀ u₁ u₂ w₀ hdeg c₁ c₂) :=
  buildCycle_P1_P2 D.pm D.hpm ⟨u₁, hdeg.1⟩ ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩
    (fun h ↦ (u0_ne_u1_u2_of_hasDegTwoW hdeg).1 (congrArg Subtype.val h).symm)
    D.z₁ D.z₂ D.hv0_pm D.hv0_z1 D.P11 D.P21 D.hP11 D.hP21
    (fun u hu ↦ ⟨(D.hP11_av u hu).2, (D.hP11_av u hu).1⟩)
    (fun u hu ↦ ⟨(D.hP21_av u hu).2, (D.hP21_av u hu).1⟩)
    D.h11_21

/-- Characterization of edges of C₁ = P11 + v₀ + P21. -/
lemma altCycleVec_C1_iff {H : BipGraph U W} (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    (v₁ v₀ : U) (hv10 : v₁ ≠ v₀) (z₁ z₂ : W) (h02 : pm v₀ = z₂) (h01 : H.adj v₀ z₁)
    (P1 P2 : List U)
    (hP1 : MatchedChain H pm v₁ z₁ P1) (hP2 : AltChain H pm v₁ z₂ P2)
    (hP1_av : ∀ u ∈ P1, u ≠ v₀ ∧ u ≠ v₁) (hP2_av : ∀ u ∈ P2, u ≠ v₀ ∧ u ≠ v₁)
    (hP12 : ∀ u ∈ P1, u ∉ P2)
    (uC : Fin (1 + P2.length + 1 + P1.length) → U)
    (wC : Fin (1 + P2.length + 1 + P1.length) → W)
    (huC_inj : Function.Injective uC) (hwC_inj : Function.Injective wC)
    (hpmC : ∀ r, pm (uC r) = wC r)
    (hadj_next : ∀ r, H.adj (uC r) (wC ⟨(r.val + 1) % _, Nat.mod_lt _ (by omega)⟩))
    (hu0 : uC ⟨0, by omega⟩ = v₁)
    (hut : uC ⟨1 + P2.length, by omega⟩ = v₀)
    (huP2 : ∀ i (hi : i < P2.length), uC ⟨1 + i, by omega⟩ = P2[i]'hi)
    (huP1 : ∀ j (hj : j < P1.length), uC ⟨1 + P2.length + 1 + j, by omega⟩ = P1[P1.length - 1 - j]'(by omega))
    (d : Dart H) :
    altCycleVec pm hpm (1 + P2.length + 1 + P1.length) (by omega) uC wC hpmC hadj_next d.edge ≠ 0 ↔
      (d.1.1.1 = v₁ ∧ (d.1.1.2 = pm v₁ ∨ d.1.1.2 = feW pm z₂ P2)) ∨
      (d.1.1.1 = v₀ ∧ (d.1.1.2 = z₂ ∨ d.1.1.2 = z₁)) ∨
      (∃ u ∈ P1, d.1.1.1 = u ∧ (d.1.1.2 = pm u ∨
        ∃ (i : ℕ) (hi : i < P1.length), u = P1[i]'hi ∧
          ((i = 0 ∧ d.1.1.2 = pm v₁) ∨ (∃ _ : 0 < i, d.1.1.2 = pm (P1[i - 1]'(by omega)))))) ∨
      (∃ u ∈ P2, d.1.1.1 = u ∧ (d.1.1.2 = pm u ∨
        ∃ (i : ℕ) (hi : i < P2.length), u = P2[i]'hi ∧
          ((i + 1 = P2.length ∧ d.1.1.2 = z₂) ∨ (∃ hlt : i + 1 < P2.length, d.1.1.2 = pm (P2[i + 1]'hlt))))) := by
  let n := 1 + P2.length + 1 + P1.length
  let t := 1 + P2.length
  rw [altCycleVec_ne_zero_iff pm hpm n (by omega) uC wC huC_inj hwC_inj hpmC hadj_next d]
  have hw0 : wC ⟨0, by omega⟩ = pm v₁ := by rw [← hpmC, hu0]
  have hwt : wC ⟨t, by omega⟩ = z₂ := by rw [← hpmC, hut, h02]
  have hw_next0 : wC ⟨(0 + 1) % n, Nat.mod_lt _ (by omega)⟩ = feW pm z₂ P2 := by
    by_cases hp2 : P2.length = 0
    · have hfe : feW pm z₂ P2 = z₂ := by cases P2 with | nil => rfl | cons _ _ => simp at hp2
      have heq : (⟨(0 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨t, by omega⟩ := Fin.ext (by dsimp [t, n]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      rw [heq, hwt, hfe]
    · have hpos : 0 < P2.length := by omega
      have hfe : feW pm z₂ P2 = pm (P2[0]'hpos) := by cases P2 with | nil => simp at hp2 | cons _ _ => rfl
      have heq : (⟨(0 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨1 + 0, by omega⟩ := Fin.ext (by dsimp [n]; rw [Nat.mod_eq_of_lt (by omega)])
      rw [heq, ← hpmC, huP2 0 hpos, hfe]
  have hw_nextt : wC ⟨(t + 1) % n, Nat.mod_lt _ (by omega)⟩ = z₁ := by
    by_cases hp1 : P1.length = 0
    · have h1 : (t + 1) % n = 0 := by
        have : t + 1 = n := by dsimp [t, n]; omega
        rw [this, Nat.mod_self]
      have : (⟨(t + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext h1
      rw [this, hw0, hP1.empty_eq hp1]
    · have h1 : (t + 1) % n = t + 1 + 0 := by rw [Nat.mod_eq_of_lt (by dsimp [t, n]; omega)]
      have : (⟨(t + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨t + 1 + 0, by dsimp [t, n]; omega⟩ := Fin.ext h1
      rw [this, ← hpmC, huP1 0 (by omega),
          getElem_eq_of_idx_eq5 P1 (by omega : P1.length - 1 - 0 < P1.length) (by omega : P1.length - 1 < P1.length) (by omega),
          hP1.last_eq (by omega)]
  constructor
  · rintro ⟨r, h | h⟩
    · have h1 := Prod.mk.inj h
      by_cases hr0 : r.val = 0
      · have hreq : r = ⟨0, by omega⟩ := Fin.ext hr0
        rw [hreq] at h1; left; exact ⟨h1.1.trans hu0, Or.inl (h1.2.trans hw0)⟩
      · by_cases hrt : r.val < t
        · right; right; right
          let i := r.val - 1
          have hi : i < P2.length := by dsimp [t] at hrt; omega
          have hreq : r = ⟨1 + i, by omega⟩ := Fin.ext (by dsimp [i]; omega)
          rw [hreq] at h1
          exact ⟨P2[i]'hi, List.getElem_mem hi, h1.1.trans (huP2 i hi), Or.inl (h1.2.trans ((hpmC _).symm.trans (congrArg pm (huP2 i hi))))⟩
        · by_cases hreqt : r.val = t
          · have hreq : r = ⟨t, by omega⟩ := Fin.ext hreqt
            rw [hreq] at h1; right; left; exact ⟨h1.1.trans hut, Or.inl (h1.2.trans hwt)⟩
          · right; right; left
            let j := r.val - (t + 1)
            have hj : j < P1.length := by dsimp [n, t] at *; omega
            have hreq : r = ⟨t + 1 + j, by omega⟩ := Fin.ext (by dsimp [j]; omega)
            rw [hreq] at h1
            exact ⟨P1[P1.length - 1 - j]'(by omega), List.getElem_mem _, h1.1.trans (huP1 j hj),
              Or.inl (h1.2.trans ((hpmC _).symm.trans (congrArg pm (huP1 j hj))))⟩
    · have h1 := Prod.mk.inj h
      by_cases hr0 : r.val = 0
      · have hreq : r = ⟨0, by omega⟩ := Fin.ext hr0
        rw [hreq] at h1; left; exact ⟨h1.1.trans hu0, Or.inr (h1.2.trans hw_next0)⟩
      · by_cases hrt : r.val < t
        · right; right; right
          let i := r.val - 1
          have hi : i < P2.length := by dsimp [t] at hrt; omega
          have hreq : r = ⟨1 + i, by omega⟩ := Fin.ext (by dsimp [i]; omega)
          rw [hreq] at h1
          refine ⟨P2[i]'hi, List.getElem_mem hi, h1.1.trans (huP2 i hi), Or.inr ⟨i, hi, rfl, ?_⟩⟩
          by_cases hlast : i + 1 = P2.length
          · left
            have hmod : ((1 + i) + 1) % n = t := by rw [Nat.mod_eq_of_lt (by dsimp [n, t] at *; omega)]; dsimp [t]; omega
            have heq : (⟨(1 + i + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨t, by omega⟩ := Fin.ext hmod
            exact ⟨hlast, h1.2.trans (by rw [heq, hwt])⟩
          · right
            have hmod : ((1 + i) + 1) % n = 1 + (i + 1) := by rw [Nat.mod_eq_of_lt (by dsimp [n, t] at *; omega)]; omega
            have heq : (⟨(1 + i + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨1 + (i + 1), by omega⟩ := Fin.ext hmod
            refine ⟨by omega, h1.2.trans (by rw [heq, ← hpmC, huP2 (i + 1) (by omega)])⟩
        · by_cases hreqt : r.val = t
          · have hreq : r = ⟨t, by omega⟩ := Fin.ext hreqt
            rw [hreq] at h1; right; left; exact ⟨h1.1.trans hut, Or.inr (h1.2.trans hw_nextt)⟩
          · right; right; left
            let j := r.val - (t + 1)
            have hj : j < P1.length := by dsimp [n, t] at *; omega
            have hreq : r = ⟨t + 1 + j, by omega⟩ := Fin.ext (by dsimp [j]; omega)
            rw [hreq] at h1
            refine ⟨P1[P1.length - 1 - j]'(by omega), List.getElem_mem _, h1.1.trans (huP1 j hj),
              Or.inr ⟨P1.length - 1 - j, by omega, rfl, ?_⟩⟩
            by_cases hlast : j + 1 = P1.length
            · left
              have hmod : (t + 1 + j + 1) % n = 0 := by
                have : t + 1 + j + 1 = n := by dsimp [n, t] at *; omega
                rw [this, Nat.mod_self]
              have heq : (⟨(t + 1 + j + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext hmod
              exact ⟨by omega, h1.2.trans (by rw [heq, hw0])⟩
            · right
              have hmod : (t + 1 + j + 1) % n = t + 1 + (j + 1) := by rw [Nat.mod_eq_of_lt (by dsimp [n, t] at *; omega)]; omega
              have heq : (⟨(t + 1 + j + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨t + 1 + (j + 1), by omega⟩ := Fin.ext hmod
              refine ⟨by omega, h1.2.trans (by
                rw [heq, ← hpmC, huP1 (j + 1) (by omega)]
                exact congrArg pm (getElem_eq_of_idx_eq5 P1 (by omega : P1.length - 1 - (j + 1) < P1.length) (by omega : P1.length - 1 - j - 1 < P1.length) (by omega)))⟩
  · rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ | ⟨u, hu, h1, h2 | ⟨i, hi, rfl, ⟨hi0, hw⟩ | ⟨hip, hw⟩⟩⟩ | ⟨u, hu, h1, h2 | ⟨i, hi, rfl, ⟨hil, hw⟩ | ⟨hlt, hw⟩⟩⟩)
    · exact ⟨⟨0, by omega⟩, Or.inl (Prod.ext (h1.trans hu0.symm) (h2.trans hw0.symm))⟩
    · exact ⟨⟨0, by omega⟩, Or.inr (Prod.ext (h1.trans hu0.symm) (h2.trans hw_next0.symm))⟩
    · exact ⟨⟨t, by omega⟩, Or.inl (Prod.ext (h1.trans hut.symm) (h2.trans hwt.symm))⟩
    · exact ⟨⟨t, by omega⟩, Or.inr (Prod.ext (h1.trans hut.symm) (h2.trans hw_nextt.symm))⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      let j := P1.length - 1 - i
      have hu' : uC ⟨t + 1 + j, by dsimp [n, t]; omega⟩ = P1[i]'hi := by
        rw [huP1 j (by omega)]; exact getElem_eq_of_idx_eq5 P1 (by omega) hi (by omega)
      exact ⟨⟨t + 1 + j, by dsimp [n, t]; omega⟩, Or.inl (Prod.ext (h1.trans hu'.symm) (h2.trans ((congrArg pm hu'.symm).trans (hpmC _))))⟩
    · let j := P1.length - 1 - i
      have hu' : uC ⟨t + 1 + j, by dsimp [n, t]; omega⟩ = P1[i]'hi := by
        rw [huP1 j (by omega)]; exact getElem_eq_of_idx_eq5 P1 (by omega) hi (by omega)
      have hmod : (t + 1 + j + 1) % n = 0 := by
        have : t + 1 + j + 1 = n := by dsimp [n, t, j]; omega
        rw [this, Nat.mod_self]
      have heq : (⟨(t + 1 + j + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext hmod
      exact ⟨⟨t + 1 + j, by dsimp [n, t]; omega⟩, Or.inr (Prod.ext (h1.trans hu'.symm) (by rw [heq, hw0]; exact hw))⟩
    · let j := P1.length - 1 - i
      have hu' : uC ⟨t + 1 + j, by dsimp [n, t]; omega⟩ = P1[i]'hi := by
        rw [huP1 j (by omega)]; exact getElem_eq_of_idx_eq5 P1 (by omega) hi (by omega)
      have hmod : (t + 1 + j + 1) % n = t + 1 + (j + 1) := by rw [Nat.mod_eq_of_lt (by dsimp [n, t, j]; omega)]; omega
      have heq : (⟨(t + 1 + j + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨t + 1 + (j + 1), by dsimp [n, t, j]; omega⟩ := Fin.ext hmod
      exact ⟨⟨t + 1 + j, by dsimp [n, t]; omega⟩, Or.inr (Prod.ext (h1.trans hu'.symm) (by
        rw [heq, ← hpmC, huP1 (j + 1) (by omega)]
        exact hw.trans (congrArg pm (getElem_eq_of_idx_eq5 P1 (by omega : i - 1 < P1.length) (by omega : P1.length - 1 - (j + 1) < P1.length) (by omega)))))⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      exact ⟨⟨1 + i, by dsimp [n, t]; omega⟩, Or.inl (Prod.ext (h1.trans (huP2 i hi).symm) (h2.trans ((congrArg pm (huP2 i hi).symm).trans (hpmC _))))⟩
    · have hmod : (1 + i + 1) % n = t := by rw [Nat.mod_eq_of_lt (by dsimp [n, t]; omega)]; dsimp [t]; omega
      have heq : (⟨(1 + i + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨t, by omega⟩ := Fin.ext hmod
      exact ⟨⟨1 + i, by dsimp [n, t]; omega⟩, Or.inr (Prod.ext (h1.trans (huP2 i hi).symm) (by rw [heq, hwt]; exact hw))⟩
    · have hmod : (1 + i + 1) % n = 1 + (i + 1) := by rw [Nat.mod_eq_of_lt (by dsimp [n, t]; omega)]; omega
      have heq : (⟨(1 + i + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨1 + (i + 1), by dsimp [n, t]; omega⟩ := Fin.ext hmod
      exact ⟨⟨1 + i, by dsimp [n, t]; omega⟩, Or.inr (Prod.ext (h1.trans (huP2 i hi).symm) (by rw [heq, ← hpmC, huP2 (i + 1) hlt]; exact hw))⟩

/-- Key ZMod 2 identity: for H32bData D with cycles C₁, C₂, D₁, the sum xD₂ = xC₁ + xC₂ + xD₁
is supported ONLY on edges of P21 and P22 (so its U-endpoints are in {v₁} ∪ P21 ∪ P22 and its
W-endpoints are in pm(P21) ∪ pm(P22) ∪ {z₂})! -/
lemma h32b_xD2_support {G : BipGraph U W} {u₀ u₁ u₂ c₁ c₂ : U} {w₀ : W}
    {hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂}
    (D : H32bData G u₀ u₁ u₂ w₀ hdeg c₁ c₂)
    (xC₁ xC₂ xD₁ : SphereMap.Edge (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) → ZMod 2)
    (hxC1 : ∀ d : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂), xC₁ d.edge ≠ 0 ↔
      (d.1.1.1 = ⟨u₁, hdeg.1⟩ ∧ (d.1.1.2 = D.pm ⟨u₁, hdeg.1⟩ ∨ d.1.1.2 = feW D.pm D.z₂ D.P21)) ∨
      (d.1.1.1 = ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ ∧ (d.1.1.2 = D.z₂ ∨ d.1.1.2 = D.z₁)) ∨
      (∃ u ∈ D.P11, d.1.1.1 = u ∧ (d.1.1.2 = D.pm u ∨
        ∃ (i : ℕ) (hi : i < D.P11.length), u = D.P11[i]'hi ∧
          ((i = 0 ∧ d.1.1.2 = D.pm ⟨u₁, hdeg.1⟩) ∨ (∃ _ : 0 < i, d.1.1.2 = D.pm (D.P11[i - 1]'(by omega)))))) ∨
      (∃ u ∈ D.P21, d.1.1.1 = u ∧ (d.1.1.2 = D.pm u ∨
        ∃ (i : ℕ) (hi : i < D.P21.length), u = D.P21[i]'hi ∧
          ((i + 1 = D.P21.length ∧ d.1.1.2 = D.z₂) ∨ (∃ hlt : i + 1 < D.P21.length, d.1.1.2 = D.pm (D.P21[i + 1]'hlt))))))
    (hxC2 : ∀ d : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂), xC₂ d.edge ≠ 0 ↔
      (d.1.1.1 = ⟨u₁, hdeg.1⟩ ∧ (d.1.1.2 = feW D.pm D.z₁ D.P12 ∨ d.1.1.2 = feW D.pm D.z₂ D.P22)) ∨
      (d.1.1.1 = ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ ∧ (d.1.1.2 = D.z₂ ∨ d.1.1.2 = D.z₁)) ∨
      (∃ u ∈ D.P12, d.1.1.1 = u ∧ (d.1.1.2 = D.pm u ∨
        ∃ (i : ℕ) (hi : i < D.P12.length), u = D.P12[i]'hi ∧
          ((i + 1 = D.P12.length ∧ d.1.1.2 = D.z₁) ∨ (∃ hlt : i + 1 < D.P12.length, d.1.1.2 = D.pm (D.P12[i + 1]'hlt))))) ∨
      (∃ u ∈ D.P22, d.1.1.1 = u ∧ (d.1.1.2 = D.pm u ∨
        ∃ (i : ℕ) (hi : i < D.P22.length), u = D.P22[i]'hi ∧
          ((i + 1 = D.P22.length ∧ d.1.1.2 = D.z₂) ∨ (∃ hlt : i + 1 < D.P22.length, d.1.1.2 = D.pm (D.P22[i + 1]'hlt))))))
    (hxD1 : ∀ d : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂), xD₁ d.edge ≠ 0 ↔
      (d.1.1.1 = ⟨u₁, hdeg.1⟩ ∧ d.1.1.2 = D.pm ⟨u₁, hdeg.1⟩) ∨
      (d.1.1.1 = ⟨u₁, hdeg.1⟩ ∧ d.1.1.2 = feW D.pm D.z₁ D.P12) ∨
      (∃ u ∈ D.P11, d.1.1.1 = u ∧ (d.1.1.2 = D.pm u ∨
        ∃ (i : ℕ) (hi : i < D.P11.length), u = D.P11[i]'hi ∧
          ((i = 0 ∧ d.1.1.2 = D.pm ⟨u₁, hdeg.1⟩) ∨ (∃ _ : 0 < i, d.1.1.2 = D.pm (D.P11[i - 1]'(by omega)))))) ∨
      (∃ u ∈ D.P12, d.1.1.1 = u ∧ (d.1.1.2 = D.pm u ∨
        ∃ (i : ℕ) (hi : i < D.P12.length), u = D.P12[i]'hi ∧
          ((i + 1 = D.P12.length ∧ d.1.1.2 = D.z₁) ∨ (∃ hlt : i + 1 < D.P12.length, d.1.1.2 = D.pm (D.P12[i + 1]'hlt))))))
    (d : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂)) :
    (xC₁ + xC₂ + xD₁) d.edge ≠ 0 →
      (d.1.1.1 = ⟨u₁, hdeg.1⟩ ∨ d.1.1.1 ∈ D.P21 ∨ d.1.1.1 ∈ D.P22) ∧
      (d.1.1.2 = D.z₂ ∨ (∃ u ∈ D.P21, d.1.1.2 = D.pm u) ∨ (∃ u ∈ D.P22, d.1.1.2 = D.pm u)) := by
  let v₁ : {u : U // u ≠ u₂} := ⟨u₁, hdeg.1⟩
  let v₀ : {u : U // u ≠ u₂} := ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩
  have hv10 : v₁ ≠ v₀ := fun h ↦ (u0_ne_u1_u2_of_hasDegTwoW hdeg).1 (congrArg Subtype.val h).symm
  have hz2_one : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  have hsum_zero : ∀ a b c : ZMod 2, (a ≠ 0 ↔ b ≠ 0) → c = 0 → a + b + c = 0 := by
    intro a b c hab hc
    by_cases ha : a = 0
    · have hb : b = 0 := by by_contra h; exact (hab.mpr h) ha
      simp [ha, hb, hc]
    · rw [hz2_one a ha, hz2_one b (hab.mp ha), hc]; decide
  intro hne
  have hfe21 : feW D.pm D.z₂ D.P21 = D.z₂ ∨ ∃ u ∈ D.P21, feW D.pm D.z₂ D.P21 = D.pm u := by
    cases h : D.P21 with
    | nil => left; simp [feW]
    | cons x xs => right; exact ⟨x, by simp, rfl⟩
  have hfe22 : feW D.pm D.z₂ D.P22 = D.z₂ ∨ ∃ u ∈ D.P22, feW D.pm D.z₂ D.P22 = D.pm u := by
    cases h : D.P22 with
    | nil => left; simp [feW]
    | cons x xs => right; exact ⟨x, by simp, rfl⟩
  by_cases hu1 : d.1.1.1 = v₁
  · refine ⟨Or.inl hu1, ?_⟩
    by_contra hw
    push Not at hw
    have hne21 : d.1.1.2 ≠ feW D.pm D.z₂ D.P21 := fun h ↦ by
      rcases hfe21 with h1 | ⟨u, hu, h1⟩; exact hw.1 (h.trans h1); exact hw.2.1 u hu (h.trans h1)
    have hne22 : d.1.1.2 ≠ feW D.pm D.z₂ D.P22 := fun h ↦ by
      rcases hfe22 with h1 | ⟨u, hu, h1⟩; exact hw.1 (h.trans h1); exact hw.2.2 u hu (h.trans h1)
    have h1 : xC₁ d.edge ≠ 0 ↔ d.1.1.2 = D.pm v₁ := by
      rw [hxC1 d]; constructor
      · rintro (⟨_, h | h⟩ | ⟨h0, _⟩ | ⟨u, hu, heq, _⟩ | ⟨u, hu, heq, _⟩)
        · exact h
        · exact absurd h hne21
        · exact absurd (hu1.symm.trans h0) hv10
        · exact absurd (hu1.symm.trans heq).symm (D.hP11_av u hu).1
        · exact absurd (hu1.symm.trans heq).symm (D.hP21_av u hu).1
      · intro h; exact Or.inl ⟨hu1, Or.inl h⟩
    have h2 : xC₂ d.edge ≠ 0 ↔ d.1.1.2 = feW D.pm D.z₁ D.P12 := by
      rw [hxC2 d]; constructor
      · rintro (⟨_, h | h⟩ | ⟨h0, _⟩ | ⟨u, hu, heq, _⟩ | ⟨u, hu, heq, _⟩)
        · exact h
        · exact absurd h hne22
        · exact absurd (hu1.symm.trans h0) hv10
        · exact absurd (hu1.symm.trans heq).symm (D.hP12_av u hu).1
        · exact absurd (hu1.symm.trans heq).symm (D.hP22_av u hu).1
      · intro h; exact Or.inl ⟨hu1, Or.inl h⟩
    have h3 : xD₁ d.edge ≠ 0 ↔ d.1.1.2 = D.pm v₁ ∨ d.1.1.2 = feW D.pm D.z₁ D.P12 := by
      rw [hxD1 d]; constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨u, hu, heq, _⟩ | ⟨u, hu, heq, _⟩)
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd (hu1.symm.trans heq).symm (D.hP11_av u hu).1
        · exact absurd (hu1.symm.trans heq).symm (D.hP12_av u hu).1
      · rintro (h | h); exact Or.inl ⟨hu1, h⟩; exact Or.inr (Or.inl ⟨hu1, h⟩)
    apply hne; change xC₁ d.edge + xC₂ d.edge + xD₁ d.edge = 0
    by_cases hp : d.1.1.2 = D.pm v₁
    · have hnp2 : d.1.1.2 ≠ feW D.pm D.z₁ D.P12 := fun h ↦ D.he1 (hp.symm.trans h)
      rw [hz2_one _ (h1.mpr hp), show xC₂ d.edge = 0 by by_contra h; exact hnp2 (h2.mp h),
          hz2_one _ (h3.mpr (Or.inl hp))]; decide
    · by_cases hp2 : d.1.1.2 = feW D.pm D.z₁ D.P12
      · rw [show xC₁ d.edge = 0 by by_contra h; exact hp (h1.mp h),
            hz2_one _ (h2.mpr hp2), hz2_one _ (h3.mpr (Or.inr hp2))]; decide
      · rw [show xC₁ d.edge = 0 by by_contra h; exact hp (h1.mp h),
            show xC₂ d.edge = 0 by by_contra h; exact hp2 (h2.mp h),
            show xD₁ d.edge = 0 by by_contra h; rcases h3.mp h with h' | h'; exact hp h'; exact hp2 h']; decide
  · by_cases hu21 : d.1.1.1 ∈ D.P21
    · refine ⟨Or.inr (Or.inl hu21), ?_⟩
      -- Only xC₁ can be nonzero!
      have hxC2_0 : xC₂ d.edge = 0 := by
        by_contra h
        rcases (hxC2 d).mp h with ⟨h1, _⟩ | ⟨h0, _⟩ | ⟨u, hu, heq, _⟩ | ⟨u, hu, heq, _⟩
        · exact hu1 h1
        · exact (D.hP21_av _ hu21).2 h0
        · exact D.h12_21 u hu (heq ▸ hu21)
        · exact D.h21_22 _ hu21 (heq ▸ hu)
      have hxD1_0 : xD₁ d.edge = 0 := by
        by_contra h
        rcases (hxD1 d).mp h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨u, hu, heq, _⟩ | ⟨u, hu, heq, _⟩
        · exact hu1 h1
        · exact hu1 h1
        · exact D.h11_21 u hu (heq ▸ hu21)
        · exact D.h12_21 u hu (heq ▸ hu21)
      have hxC1_ne : xC₁ d.edge ≠ 0 := fun h0 ↦ hne (by change xC₁ d.edge + xC₂ d.edge + xD₁ d.edge = 0; simp [h0, hxC2_0, hxD1_0])
      rcases (hxC1 d).mp hxC1_ne with ⟨h1, _⟩ | ⟨h0, _⟩ | ⟨u, hu, heq, _⟩ | ⟨u, hu, heq, hw | ⟨i, hi, _, ⟨_, hw⟩ | ⟨hlt, hw⟩⟩⟩
      · exact absurd h1 hu1
      · exact absurd h0 (D.hP21_av _ hu21).2
      · exact absurd (heq ▸ hu21) (D.h11_21 u hu)
      · exact Or.inr (Or.inl ⟨u, hu, hw⟩)
      · exact Or.inl hw
      · exact Or.inr (Or.inl ⟨D.P21[i + 1]'hlt, List.getElem_mem hlt, hw⟩)
    · by_cases hu22 : d.1.1.1 ∈ D.P22
      · refine ⟨Or.inr (Or.inr hu22), ?_⟩
        have hxC1_0 : xC₁ d.edge = 0 := by
          by_contra h
          rcases (hxC1 d).mp h with ⟨h1, _⟩ | ⟨h0, _⟩ | ⟨u, hu, heq, _⟩ | ⟨u, hu, heq, _⟩
          · exact hu1 h1
          · exact (D.hP22_av _ hu22).2 h0
          · exact D.h11_22 u hu (heq ▸ hu22)
          · exact D.h21_22 u hu (heq ▸ hu22)
        have hxD1_0 : xD₁ d.edge = 0 := by
          by_contra h
          rcases (hxD1 d).mp h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨u, hu, heq, _⟩ | ⟨u, hu, heq, _⟩
          · exact hu1 h1
          · exact hu1 h1
          · exact D.h11_22 u hu (heq ▸ hu22)
          · exact D.h12_22 u hu (heq ▸ hu22)
        have hxC2_ne : xC₂ d.edge ≠ 0 := fun h0 ↦ hne (by change xC₁ d.edge + xC₂ d.edge + xD₁ d.edge = 0; simp [h0, hxC1_0, hxD1_0])
        rcases (hxC2 d).mp hxC2_ne with ⟨h1, _⟩ | ⟨h0, _⟩ | ⟨u, hu, heq, _⟩ | ⟨u, hu, heq, hw | ⟨i, hi, _, ⟨_, hw⟩ | ⟨hlt, hw⟩⟩⟩
        · exact absurd h1 hu1
        · exact absurd h0 (D.hP22_av _ hu22).2
        · exact absurd (heq ▸ hu22) (D.h12_22 u hu)
        · exact Or.inr (Or.inr ⟨u, hu, hw⟩)
        · exact Or.inl hw
        · exact Or.inr (Or.inr ⟨D.P22[i + 1]'hlt, List.getElem_mem hlt, hw⟩)
      · -- d.1.1.1 ∉ {v₁} ∪ P21 ∪ P22: then xC₁ + xC₂ + xD₁ = 0!
        exfalso; apply hne; change xC₁ d.edge + xC₂ d.edge + xD₁ d.edge = 0
        by_cases hu0 : d.1.1.1 = v₀
        · have hD1_0 : xD₁ d.edge = 0 := by
            by_contra h
            rcases (hxD1 d).mp h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨u, hu, heq, _⟩ | ⟨u, hu, heq, _⟩
            · exact hu1 h1
            · exact hu1 h1
            · exact (D.hP11_av u hu).2 (heq.symm.trans hu0)
            · exact (D.hP12_av u hu).2 (heq.symm.trans hu0)
          have h12 : xC₁ d.edge ≠ 0 ↔ xC₂ d.edge ≠ 0 := by
            rw [hxC1 d, hxC2 d]; constructor
            · rintro (⟨h1, _⟩ | ⟨_, h2⟩ | ⟨u, hu, heq, _⟩ | ⟨u, hu, heq, _⟩)
              · exact absurd h1 hu1
              · exact Or.inr (Or.inl ⟨hu0, h2⟩)
              · exact absurd (heq.symm.trans hu0) (D.hP11_av u hu).2
              · exact absurd (heq.symm.trans hu0) (D.hP21_av u hu).2
            · rintro (⟨h1, _⟩ | ⟨_, h2⟩ | ⟨u, hu, heq, _⟩ | ⟨u, hu, heq, _⟩)
              · exact absurd h1 hu1
              · exact Or.inr (Or.inl ⟨hu0, h2⟩)
              · exact absurd (heq.symm.trans hu0) (D.hP12_av u hu).2
              · exact absurd (heq.symm.trans hu0) (D.hP22_av u hu).2
          exact hsum_zero _ _ _ h12 hD1_0
        · by_cases hu11 : d.1.1.1 ∈ D.P11
          · have hC2_0 : xC₂ d.edge = 0 := by
              by_contra h
              rcases (hxC2 d).mp h with ⟨h1, _⟩ | ⟨h0, _⟩ | ⟨u, hu, heq, _⟩ | ⟨u, hu, heq, _⟩
              · exact hu1 h1
              · exact hu0 h0
              · exact D.h11_12 _ hu11 (heq ▸ hu)
              · exact D.h11_22 _ hu11 (heq ▸ hu)
            have h13 : xC₁ d.edge ≠ 0 ↔ xD₁ d.edge ≠ 0 := by
              rw [hxC1 d, hxD1 d]; constructor
              · rintro (⟨h1, _⟩ | ⟨h0, _⟩ | h3 | ⟨u, hu, heq, _⟩)
                · exact absurd h1 hu1
                · exact absurd h0 hu0
                · exact Or.inr (Or.inr (Or.inl h3))
                · exact absurd (heq ▸ hu) hu21
              · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | h3 | ⟨u, hu, heq, _⟩)
                · exact absurd h1 hu1
                · exact absurd h1 hu1
                · exact Or.inr (Or.inr (Or.inl h3))
                · exact absurd (heq ▸ hu) (D.h11_12 _ hu11)
            have h := hsum_zero (xC₁ d.edge) (xD₁ d.edge) (xC₂ d.edge) h13 hC2_0
            rw [add_right_comm]; exact h
          · by_cases hu12 : d.1.1.1 ∈ D.P12
            · have hC1_0 : xC₁ d.edge = 0 := by
                by_contra h
                rcases (hxC1 d).mp h with ⟨h1, _⟩ | ⟨h0, _⟩ | ⟨u, hu, heq, _⟩ | ⟨u, hu, heq, _⟩
                · exact hu1 h1
                · exact hu0 h0
                · exact hu11 (heq ▸ hu)
                · exact hu21 (heq ▸ hu)
              have h23 : xC₂ d.edge ≠ 0 ↔ xD₁ d.edge ≠ 0 := by
                rw [hxC2 d, hxD1 d]; constructor
                · rintro (⟨h1, _⟩ | ⟨h0, _⟩ | h3 | ⟨u, hu, heq, _⟩)
                  · exact absurd h1 hu1
                  · exact absurd h0 hu0
                  · exact Or.inr (Or.inr (Or.inr h3))
                  · exact absurd (heq ▸ hu) hu22
                · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨u, hu, heq, _⟩ | h3)
                  · exact absurd h1 hu1
                  · exact absurd h1 hu1
                  · exact absurd (heq ▸ hu) hu11
                  · exact Or.inr (Or.inr (Or.inl h3))
              have h := hsum_zero (xC₂ d.edge) (xD₁ d.edge) (xC₁ d.edge) h23 hC1_0
              rw [hC1_0, zero_add]; rw [hC1_0, add_zero] at h; exact h
            · have h1 : xC₁ d.edge = 0 := by
                by_contra h
                rcases (hxC1 d).mp h with ⟨h1, _⟩ | ⟨h0, _⟩ | ⟨u, hu, heq, _⟩ | ⟨u, hu, heq, _⟩
                · exact hu1 h1
                · exact hu0 h0
                · exact hu11 (heq ▸ hu)
                · exact hu21 (heq ▸ hu)
              have h2 : xC₂ d.edge = 0 := by
                by_contra h
                rcases (hxC2 d).mp h with ⟨h1, _⟩ | ⟨h0, _⟩ | ⟨u, hu, heq, _⟩ | ⟨u, hu, heq, _⟩
                · exact hu1 h1
                · exact hu0 h0
                · exact hu12 (heq ▸ hu)
                · exact hu22 (heq ▸ hu)
              have h3 : xD₁ d.edge = 0 := by
                by_contra h
                rcases (hxD1 d).mp h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨u, hu, heq, _⟩ | ⟨u, hu, heq, _⟩
                · exact hu1 h1
                · exact hu1 h1
                · exact hu11 (heq ▸ hu)
                · exact hu12 (heq ▸ hu)
              simp [h1, h2, h3]


/-! ### Chunk 5a: Edge-Predicate H32bAligned, flipD1, Initial Alignment, and 4-Region Partition -/

/-- Two ZMod 2 edge vectors with the same support are equal. -/
lemma zmod2_vec_ext {α : Type*} {x y : α → ZMod 2}
    (h : ∀ a, x a ≠ 0 ↔ y a ≠ 0) : x = y := by
  ext a
  have h1 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases h1 (x a) with hx | hx <;> rcases h1 (y a) with hy | hy
  · rw [hx, hy]
  · exfalso; exact ((h a).mpr (by rw [hy]; decide)) hx
  · exfalso; exact ((h a).mp (by rw [hx]; decide)) hy
  · rw [hx, hy]

/-- First-edge adjacency of any AltChain. -/
private lemma altChain_feW_adj {H : BipGraph U W} {pm : U ≃ W} {v₁ : U} {z : W} {P : List U}
    (hP : AltChain H pm v₁ z P) : H.adj v₁ (feW pm z P) := by
  cases P with
  | nil => exact hP.empty_adj rfl
  | cons x xs => exact hP.head_adj (by simp)

/-- All 4 first edges at v₁ of H32bData are pairwise distinct. -/
private lemma h32b_feW_distinct {G : BipGraph U W} {u₀ u₁ u₂ c₁ c₂ : U} {w₀ : W}
    {hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂}
    (D : H32bData G u₀ u₁ u₂ w₀ hdeg c₁ c₂) :
    let v₁ : {u : U // u ≠ u₂} := ⟨u₁, hdeg.1⟩
    D.pm v₁ ≠ feW D.pm D.z₂ D.P21 ∧
    D.pm v₁ ≠ feW D.pm D.z₂ D.P22 ∧
    feW D.pm D.z₁ D.P12 ≠ feW D.pm D.z₂ D.P21 ∧
    feW D.pm D.z₁ D.P12 ≠ feW D.pm D.z₂ D.P22 := by
  let v₁ : {u : U // u ≠ u₂} := ⟨u₁, hdeg.1⟩
  let v₀ : {u : U // u ≠ u₂} := ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩
  have hv10 : v₁ ≠ v₀ := fun h ↦ (u0_ne_u1_u2_of_hasDegTwoW hdeg).1 (congrArg Subtype.val h).symm
  have hpm_ne_P2 : ∀ (P : List {u : U // u ≠ u₂}), (∀ u ∈ P, u ≠ v₁ ∧ u ≠ v₀) →
      D.pm v₁ ≠ feW D.pm D.z₂ P := by
    intro P hP
    cases P with
    | nil => simp [feW]; intro h; exact hv10 (D.pm.injective (h.trans D.hv0_pm.symm))
    | cons x xs => simp [feW]; intro h; exact (hP x (by simp)).1 h.symm
  have h12_ne_P2 : ∀ (P : List {u : U // u ≠ u₂}), (∀ u ∈ P, u ≠ v₁ ∧ u ≠ v₀) →
      (∀ u ∈ D.P12, u ∉ P) → (∀ u ∈ D.P11, u ∉ P) →
      feW D.pm D.z₁ D.P12 ≠ feW D.pm D.z₂ P := by
    intro P hP h12P h11P
    cases h12 : D.P12 with
    | nil =>
      cases P with
      | nil => simp [feW]; exact D.hz12
      | cons y ys =>
        simp [feW]; intro h
        by_cases hp11 : D.P11.length = 0
        · exact (hP y (by simp)).1 (D.pm.injective (h.symm.trans (D.hP11.empty_eq hp11).symm))
        · exact h11P _ (List.getElem_mem (show D.P11.length - 1 < D.P11.length by omega))
            (by rw [D.pm.injective ((D.hP11.last_eq (by omega)).trans h)]; simp)
    | cons x xs =>
      cases P with
      | nil =>
        simp [feW]; intro h
        exact (D.hP12_av x (by simp [h12])).2 (D.pm.injective (h.trans D.hv0_pm.symm))
      | cons y ys =>
        simp [feW]; intro h
        exact h12P x (by simp [h12]) (by rw [h]; simp)
  exact ⟨hpm_ne_P2 D.P21 D.hP21_av, hpm_ne_P2 D.P22 D.hP22_av,
    h12_ne_P2 D.P21 D.hP21_av D.h12_21 D.h11_21,
    h12_ne_P2 D.P22 D.hP22_av D.h12_22 D.h11_22⟩

/-- Edge predicate for C₁ = P11 + v₀ + P21 of H32bData D. -/
def isC1Edge {G : BipGraph U W} {u₀ u₁ u₂ c₁ c₂ : U} {w₀ : W}
    {hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂}
    (D : H32bData G u₀ u₁ u₂ w₀ hdeg c₁ c₂)
    (d : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂)) : Prop :=
  (d.1.1.1 = ⟨u₁, hdeg.1⟩ ∧ (d.1.1.2 = D.pm ⟨u₁, hdeg.1⟩ ∨ d.1.1.2 = feW D.pm D.z₂ D.P21)) ∨
  (d.1.1.1 = ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ ∧ (d.1.1.2 = D.z₂ ∨ d.1.1.2 = D.z₁)) ∨
  (∃ u ∈ D.P11, d.1.1.1 = u ∧ (d.1.1.2 = D.pm u ∨
    ∃ (i : ℕ) (hi : i < D.P11.length), u = D.P11[i]'hi ∧
      ((i = 0 ∧ d.1.1.2 = D.pm ⟨u₁, hdeg.1⟩) ∨ (∃ _ : 0 < i, d.1.1.2 = D.pm (D.P11[i - 1]'(by omega)))))) ∨
  (∃ u ∈ D.P21, d.1.1.1 = u ∧ (d.1.1.2 = D.pm u ∨
    ∃ (i : ℕ) (hi : i < D.P21.length), u = D.P21[i]'hi ∧
      ((i + 1 = D.P21.length ∧ d.1.1.2 = D.z₂) ∨ (∃ hlt : i + 1 < D.P21.length, d.1.1.2 = D.pm (D.P21[i + 1]'hlt)))))

/-- Edge predicate for C₂ = P12 + v₀ + P22 of H32bData D. -/
def isC2Edge {G : BipGraph U W} {u₀ u₁ u₂ c₁ c₂ : U} {w₀ : W}
    {hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂}
    (D : H32bData G u₀ u₁ u₂ w₀ hdeg c₁ c₂)
    (d : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂)) : Prop :=
  (d.1.1.1 = ⟨u₁, hdeg.1⟩ ∧ (d.1.1.2 = feW D.pm D.z₁ D.P12 ∨ d.1.1.2 = feW D.pm D.z₂ D.P22)) ∨
  (d.1.1.1 = ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ ∧ (d.1.1.2 = D.z₂ ∨ d.1.1.2 = D.z₁)) ∨
  (∃ u ∈ D.P12, d.1.1.1 = u ∧ (d.1.1.2 = D.pm u ∨
    ∃ (i : ℕ) (hi : i < D.P12.length), u = D.P12[i]'hi ∧
      ((i + 1 = D.P12.length ∧ d.1.1.2 = D.z₁) ∨ (∃ hlt : i + 1 < D.P12.length, d.1.1.2 = D.pm (D.P12[i + 1]'hlt))))) ∨
  (∃ u ∈ D.P22, d.1.1.1 = u ∧ (d.1.1.2 = D.pm u ∨
    ∃ (i : ℕ) (hi : i < D.P22.length), u = D.P22[i]'hi ∧
      ((i + 1 = D.P22.length ∧ d.1.1.2 = D.z₂) ∨ (∃ hlt : i + 1 < D.P22.length, d.1.1.2 = D.pm (D.P22[i + 1]'hlt)))))

/-- Edge-predicate-based alignment invariant for H32bData. -/
structure H32bAligned {G : BipGraph U W} {u₀ u₁ u₂ c₁ c₂ : U} {w₀ : W}
    {hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂}
    (M : SphereBipMap (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂))
    (D : H32bData G u₀ u₁ u₂ w₀ hdeg c₁ c₂)
    (S₁ S₂ : M.F → ZMod 2) : Prop where
  hC1 : ∀ d : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂), faceBdryMap M S₁ d.edge ≠ 0 ↔ isC1Edge D d
  hC2 : ∀ d : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂), faceBdryMap M S₂ d.edge ≠ 0 ↔ isC2Edge D d
  hS1_d12 : ∀ d : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂),
      d.1.1 = (⟨u₁, hdeg.1⟩, feW D.pm D.z₁ D.P12) → S₁ (M.faceOf d) = 0
  hS1_d22 : ∀ d : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂),
      d.1.1 = (⟨u₁, hdeg.1⟩, feW D.pm D.z₂ D.P22) → S₁ (M.faceOf d) = 0
  hS2_d11 : ∀ d : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂),
      d.1.1 = (⟨u₁, hdeg.1⟩, D.pm ⟨u₁, hdeg.1⟩) → S₂ (M.faceOf d) = 0
  hS2_d21 : ∀ d : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂),
      d.1.1 = (⟨u₁, hdeg.1⟩, feW D.pm D.z₂ D.P21) → S₂ (M.faceOf d) = 0
  hdisj : ∀ f : M.F, S₁ f = 1 → S₂ f = 0

/-- Flipping D₁ swaps isC1Edge ↔ isC2Edge and preserves H32bAligned (swapping S₁ ↔ S₂)! -/
lemma H32bAligned.flipD1 {G : BipGraph U W} {u₀ u₁ u₂ c₁ c₂ : U} {w₀ : W}
    {hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂}
    {M : SphereBipMap (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂)}
    {D : H32bData G u₀ u₁ u₂ w₀ hdeg c₁ c₂} {S₁ S₂ : M.F → ZMod 2}
    (hal : H32bAligned M D S₁ S₂) :
    ∃ D' : H32bData G u₀ u₁ u₂ w₀ hdeg c₁ c₂,
      D'.z₁ = D.z₁ ∧ D'.z₂ = D.z₂ ∧
      D'.P11 = D.P12 ∧ D'.P12 = D.P11 ∧ D'.P21 = D.P22 ∧ D'.P22 = D.P21 ∧
      (∀ u, u ≠ ⟨u₁, hdeg.1⟩ → u ∉ D.P11 → u ∉ D.P12 → D'.pm u = D.pm u) ∧
      (∀ (i : ℕ) (hi : i < D.P12.length), D'.pm (D.P12[i]'hi) = D.z₁ ∨ ∃ j : ℕ, ∃ hj : j < D.P12.length, D'.pm (D.P12[i]'hi) = D.pm (D.P12[j]'hj)) ∧
      (D'.pm ⟨u₁, hdeg.1⟩ = D.z₁ ∨ ∃ j : ℕ, ∃ hj : j < D.P12.length, D'.pm ⟨u₁, hdeg.1⟩ = D.pm (D.P12[j]'hj)) ∧
      (∀ (i : ℕ) (hi : i < D.P11.length), D.pm (D.P11[i]'hi) = D'.z₁ ∨ ∃ j : ℕ, ∃ hj : j < D.P11.length, D.pm (D.P11[i]'hi) = D'.pm (D.P11[j]'hj)) ∧
      (D.pm ⟨u₁, hdeg.1⟩ = D'.z₁ ∨ ∃ j : ℕ, ∃ hj : j < D.P11.length, D.pm ⟨u₁, hdeg.1⟩ = D'.pm (D.P11[j]'hj)) ∧
      H32bAligned M D' S₂ S₁ := by
  let H := bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂
  let v₁ : {u : U // u ≠ u₂} := ⟨u₁, hdeg.1⟩
  let v₀ : {u : U // u ≠ u₂} := ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩
  have hv10 : v₁ ≠ v₀ := fun h ↦ (u0_ne_u1_u2_of_hasDegTwoW hdeg).1 (congrArg Subtype.val h).symm
  obtain ⟨pm', hpm', hout, hv1_pm', hMC12, hAC11, hfeW11, hP12_last, hP12_mid, hP11_0, hP11_succ⟩ :=
    flip_D1_exact D.pm D.hpm v₁ D.z₁ D.P11 D.P12 D.hP11 D.hP12
      (fun h ↦ (D.hP11_av v₁ h).1 rfl) (fun h ↦ (D.hP12_av v₁ h).1 rfl) D.h11_12 D.he1
  have hv0_pm' : pm' v₀ = D.z₂ := by
    rw [hout v₀ hv10.symm (fun h ↦ (D.hP11_av v₀ h).2 rfl) (fun h ↦ (D.hP12_av v₀ h).2 rfl), D.hv0_pm]
  have hAC_pres : ∀ {P : List {u : U // u ≠ u₂}},
      AltChain H D.pm v₁ D.z₂ P →
      (∀ u ∈ P, u ≠ v₁ ∧ u ∉ D.P11 ∧ u ∉ D.P12) →
      AltChain H pm' v₁ D.z₂ P ∧ feW pm' D.z₂ P = feW D.pm D.z₂ P := by
    intro P hP hav
    have hpm_eq : ∀ u ∈ P, pm' u = D.pm u := fun u hu ↦ hout u (hav u hu).1 (hav u hu).2.1 (hav u hu).2.2
    refine ⟨⟨hP.nodup, hP.empty_adj, ?_, ?_, hP.last_adj⟩, ?_⟩
    · intro hpos; rw [hpm_eq _ (List.getElem_mem hpos)]; exact hP.head_adj hpos
    · intro k hk; rw [hpm_eq _ (List.getElem_mem hk)]; exact hP.mid_adj k hk
    · cases P with | nil => rfl | cons x xs => simp only [feW]; exact hpm_eq x (by simp)
  have hP22' := hAC_pres D.hP22 (fun u hu ↦ ⟨(D.hP22_av u hu).1, fun h ↦ D.h11_22 u h hu, fun h ↦ D.h12_22 u h hu⟩)
  have hP21' := hAC_pres D.hP21 (fun u hu ↦ ⟨(D.hP21_av u hu).1, fun h ↦ D.h11_21 u h hu, fun h ↦ D.h12_21 u h hu⟩)
  let D' : H32bData G u₀ u₁ u₂ w₀ hdeg c₁ c₂ :=
    { hc_pair := D.hc_pair, pm := pm', hpm := hpm', z₁ := D.z₁, z₂ := D.z₂, hz12 := D.hz12,
      hv0_pm := hv0_pm', hv0_z1 := D.hv0_z1, P11 := D.P12, P12 := D.P11, P21 := D.P22, P22 := D.P21,
      hP11 := hMC12, hP12 := hAC11, hP21 := hP22'.1, hP22 := hP21'.1,
      hc11 := hv1_pm' ▸ D.hc12, hc12 := hfeW11 ▸ D.hc11, hc21 := hP22'.2 ▸ D.hc22, hc22 := hP21'.2 ▸ D.hc21,
      he1 := by rw [hv1_pm', hfeW11]; exact D.he1.symm, he2 := by rw [hP22'.2, hP21'.2]; exact D.he2.symm,
      hP11_av := D.hP12_av, hP12_av := D.hP11_av, hP21_av := D.hP22_av, hP22_av := D.hP21_av,
      h11_12 := fun u hu h11 ↦ D.h11_12 u h11 hu, h11_21 := D.h12_22, h11_22 := D.h12_21,
      h12_21 := D.h11_22, h12_22 := D.h11_21, h21_22 := fun u hu h21 ↦ D.h21_22 u h21 hu }
  have hpm'_P22 : ∀ u ∈ D.P22, pm' u = D.pm u := fun u hu ↦
    hout u (D.hP22_av u hu).1 (fun h ↦ D.h11_22 u h hu) (fun h ↦ D.h12_22 u h hu)
  have hpm'_P21 : ∀ u ∈ D.P21, pm' u = D.pm u := fun u hu ↦
    hout u (D.hP21_av u hu).1 (fun h ↦ D.h11_21 u h hu) (fun h ↦ D.h12_21 u h hu)
  have hpm'_P12_list : ∀ (i : ℕ) (hi : i < D.P12.length), pm' (D.P12[i]'hi) = D.z₁ ∨ ∃ j : ℕ, ∃ hj : j < D.P12.length, pm' (D.P12[i]'hi) = D.pm (D.P12[j]'hj) := fun i hi ↦ by
    by_cases hlast : i + 1 = D.P12.length
    · left; rw [getElem_eq_of_idx_eq5 D.P12 hi (by omega : D.P12.length - 1 < D.P12.length) (by omega)]; exact hP12_last (by omega)
    · right; exact ⟨i + 1, by omega, hP12_mid i (by omega)⟩
  have hpm'_v1_list : pm' v₁ = D.z₁ ∨ ∃ j : ℕ, ∃ hj : j < D.P12.length, pm' v₁ = D.pm (D.P12[j]'hj) := by
    rw [hv1_pm']; cases h12 : D.P12 with | nil => left; simp [feW] | cons x xs => right; exact ⟨0, by simp [h12], by simp [h12, feW]⟩
  have hpm_P11_list : ∀ (i : ℕ) (hi : i < D.P11.length), D.pm (D.P11[i]'hi) = D'.z₁ ∨ ∃ j : ℕ, ∃ hj : j < D.P11.length, D.pm (D.P11[i]'hi) = pm' (D.P11[j]'hj) := fun i hi ↦ by
    by_cases hlast : i + 1 = D.P11.length
    · left; rw [getElem_eq_of_idx_eq5 D.P11 hi (by omega : D.P11.length - 1 < D.P11.length) (by omega)]; exact D.hP11.last_eq (by omega)
    · right; exact ⟨i + 1, by omega, (hP11_succ i (by omega)).symm⟩
  have hpm_v1_list : D.pm v₁ = D'.z₁ ∨ ∃ j : ℕ, ∃ hj : j < D.P11.length, D.pm v₁ = pm' (D.P11[j]'hj) := by
    by_cases h0 : D.P11.length = 0
    · left; exact D.hP11.empty_eq h0
    · right; exact ⟨0, by omega, (hP11_0 (by omega)).symm⟩
  refine ⟨D', rfl, rfl, rfl, rfl, rfl, rfl, hout, hpm'_P12_list, hpm'_v1_list, hpm_P11_list, hpm_v1_list, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- hC1 for D' ↔ hC2 for D
    intro d; rw [hal.hC2 d]; dsimp only [isC2Edge, isC1Edge, D']
    have hfe12_0 : ∀ (L : List {u : U // u ≠ u₂}) (hpos : 0 < L.length), feW D.pm D.z₁ L = D.pm (L[0]'hpos) := fun L hpos ↦ by
      cases L with | nil => simp at hpos | cons x xs => rfl
    have hv1_eq : pm' ⟨u₁, hdeg.1⟩ = feW D.pm D.z₁ D.P12 := hv1_pm'
    simp only [hv1_eq, hP22'.2]
    constructor
    · rintro (h1 | h2 | ⟨u, hu, heq, hw | ⟨i, hi, rfl, ⟨hil, hw⟩ | ⟨hlt, hw⟩⟩⟩ | ⟨u, hu, heq, hw | ⟨i, hi, rfl, ⟨hil, hw⟩ | ⟨hlt, hw⟩⟩⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · right; right; left
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
        refine ⟨D.P12[i]'hi, List.getElem_mem hi, heq, Or.inr ⟨i, hi, rfl, ?_⟩⟩
        by_cases hi0 : i = 0
        · left; refine ⟨hi0, hw.trans ?_⟩
          rw [hfe12_0 D.P12 (by omega)]; exact congrArg D.pm (getElem_eq_of_idx_eq5 D.P12 hi (by omega) hi0)
        · right; refine ⟨by omega, hw.trans ?_⟩
          have hm := hP12_mid (i - 1) (by omega)
          rw [getElem_eq_of_idx_eq5 D.P12 (by omega : i - 1 + 1 < D.P12.length) hi (by omega)] at hm
          exact hm.symm
      · right; right; left
        refine ⟨D.P12[i]'hi, List.getElem_mem hi, heq, Or.inl (hw.trans ?_)⟩
        rw [getElem_eq_of_idx_eq5 D.P12 hi (by omega : D.P12.length - 1 < D.P12.length) (by omega)]
        exact (hP12_last (by omega)).symm
      · right; right; left
        exact ⟨D.P12[i]'hi, List.getElem_mem hi, heq, Or.inl (hw.trans (hP12_mid i hlt).symm)⟩
      · right; right; right
        exact ⟨u, hu, heq, Or.inl (hw.trans (hpm'_P22 u hu).symm)⟩
      · right; right; right
        exact ⟨D.P22[i]'hi, List.getElem_mem hi, heq, Or.inr ⟨i, hi, rfl, Or.inl ⟨hil, hw⟩⟩⟩
      · right; right; right
        exact ⟨D.P22[i]'hi, List.getElem_mem hi, heq, Or.inr ⟨i, hi, rfl, Or.inr ⟨hlt, hw.trans (hpm'_P22 _ (List.getElem_mem hlt)).symm⟩⟩⟩
    · rintro (h1 | h2 | ⟨u, hu, heq, hw | ⟨i, hi, rfl, ⟨hi0, hw⟩ | ⟨hip, hw⟩⟩⟩ | ⟨u, hu, heq, hw | ⟨i, hi, rfl, ⟨hil, hw⟩ | ⟨hlt, hw⟩⟩⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · right; right; left
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
        refine ⟨D.P12[i]'hi, List.getElem_mem hi, heq, Or.inr ⟨i, hi, rfl, ?_⟩⟩
        by_cases hil : i + 1 = D.P12.length
        · left; refine ⟨hil, hw.trans ?_⟩
          rw [getElem_eq_of_idx_eq5 D.P12 hi (by omega : D.P12.length - 1 < D.P12.length) (by omega)]
          exact hP12_last (by omega)
        · right; exact ⟨by omega, hw.trans (hP12_mid i (by omega))⟩
      · right; right; left
        refine ⟨D.P12[i]'hi, List.getElem_mem hi, heq, Or.inl (hw.trans ?_)⟩
        rw [hfe12_0 D.P12 (by omega)]; exact congrArg D.pm (getElem_eq_of_idx_eq5 D.P12 (by omega) hi hi0.symm)
      · right; right; left
        refine ⟨D.P12[i]'hi, List.getElem_mem hi, heq, Or.inl (hw.trans ?_)⟩
        have hm := hP12_mid (i - 1) (by omega)
        rw [getElem_eq_of_idx_eq5 D.P12 (by omega : i - 1 + 1 < D.P12.length) hi (by omega)] at hm
        exact hm
      · right; right; right
        exact ⟨u, hu, heq, Or.inl (hw.trans (hpm'_P22 u hu))⟩
      · right; right; right
        exact ⟨D.P22[i]'hi, List.getElem_mem hi, heq, Or.inr ⟨i, hi, rfl, Or.inl ⟨hil, hw⟩⟩⟩
      · right; right; right
        exact ⟨D.P22[i]'hi, List.getElem_mem hi, heq, Or.inr ⟨i, hi, rfl, Or.inr ⟨hlt, hw.trans (hpm'_P22 _ (List.getElem_mem hlt))⟩⟩⟩
  · -- hC2 for D' ↔ hC1 for D
    intro d; rw [hal.hC1 d]; dsimp only [isC1Edge, isC2Edge, D']
    simp only [hfeW11, hP21'.2]
    constructor
    · rintro (h1 | h2 | ⟨u, hu, heq, hw | ⟨i, hi, rfl, ⟨hi0, hw⟩ | ⟨hip, hw⟩⟩⟩ | ⟨u, hu, heq, hw | ⟨i, hi, rfl, ⟨hil, hw⟩ | ⟨hlt, hw⟩⟩⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · right; right; left
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
        refine ⟨D.P11[i]'hi, List.getElem_mem hi, heq, Or.inr ⟨i, hi, rfl, ?_⟩⟩
        by_cases hil : i + 1 = D.P11.length
        · left; refine ⟨hil, hw.trans ?_⟩
          rw [getElem_eq_of_idx_eq5 D.P11 hi (by omega : D.P11.length - 1 < D.P11.length) (by omega)]
          exact D.hP11.last_eq (by omega)
        · right; exact ⟨by omega, hw.trans (hP11_succ i (by omega)).symm⟩
      · right; right; left
        refine ⟨D.P11[i]'hi, List.getElem_mem hi, heq, Or.inl (hw.trans ?_)⟩
        rw [getElem_eq_of_idx_eq5 D.P11 hi (by omega : 0 < D.P11.length) hi0]
        exact (hP11_0 (by omega)).symm
      · right; right; left
        refine ⟨D.P11[i]'hi, List.getElem_mem hi, heq, Or.inl (hw.trans ?_)⟩
        have hm := hP11_succ (i - 1) (by omega)
        rw [getElem_eq_of_idx_eq5 D.P11 (by omega : i - 1 + 1 < D.P11.length) hi (by omega)] at hm
        exact hm.symm
      · right; right; right
        exact ⟨u, hu, heq, Or.inl (hw.trans (hpm'_P21 u hu).symm)⟩
      · right; right; right
        exact ⟨D.P21[i]'hi, List.getElem_mem hi, heq, Or.inr ⟨i, hi, rfl, Or.inl ⟨hil, hw⟩⟩⟩
      · right; right; right
        exact ⟨D.P21[i]'hi, List.getElem_mem hi, heq, Or.inr ⟨i, hi, rfl, Or.inr ⟨hlt, hw.trans (hpm'_P21 _ (List.getElem_mem hlt)).symm⟩⟩⟩
    · rintro (h1 | h2 | ⟨u, hu, heq, hw | ⟨i, hi, rfl, ⟨hil, hw⟩ | ⟨hlt, hw⟩⟩⟩ | ⟨u, hu, heq, hw | ⟨i, hi, rfl, ⟨hil, hw⟩ | ⟨hlt, hw⟩⟩⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · right; right; left
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
        refine ⟨D.P11[i]'hi, List.getElem_mem hi, heq, Or.inr ⟨i, hi, rfl, ?_⟩⟩
        by_cases hi0 : i = 0
        · left; refine ⟨hi0, hw.trans ?_⟩
          rw [getElem_eq_of_idx_eq5 D.P11 hi (by omega : 0 < D.P11.length) hi0]
          exact hP11_0 (by omega)
        · right; refine ⟨by omega, hw.trans ?_⟩
          have hm := hP11_succ (i - 1) (by omega)
          rw [getElem_eq_of_idx_eq5 D.P11 (by omega : i - 1 + 1 < D.P11.length) hi (by omega)] at hm
          exact hm
      · right; right; left
        refine ⟨D.P11[i]'hi, List.getElem_mem hi, heq, Or.inl (hw.trans ?_)⟩
        rw [getElem_eq_of_idx_eq5 D.P11 hi (by omega : D.P11.length - 1 < D.P11.length) (by omega)]
        exact (D.hP11.last_eq (by omega)).symm
      · right; right; left
        exact ⟨D.P11[i]'hi, List.getElem_mem hi, heq, Or.inl (hw.trans (hP11_succ i hlt))⟩
      · right; right; right
        exact ⟨u, hu, heq, Or.inl (hw.trans (hpm'_P21 u hu))⟩
      · right; right; right
        exact ⟨D.P21[i]'hi, List.getElem_mem hi, heq, Or.inr ⟨i, hi, rfl, Or.inl ⟨hil, hw⟩⟩⟩
      · right; right; right
        exact ⟨D.P21[i]'hi, List.getElem_mem hi, heq, Or.inr ⟨i, hi, rfl, Or.inr ⟨hlt, hw.trans (hpm'_P21 _ (List.getElem_mem hlt))⟩⟩⟩
  · intro d hd; dsimp only [D'] at hd; rw [hfeW11] at hd; exact hal.hS2_d11 d hd
  · intro d hd; dsimp only [D'] at hd; rw [hP21'.2] at hd; exact hal.hS2_d21 d hd
  · intro d hd; dsimp only [D'] at hd; rw [hv1_pm'] at hd; exact hal.hS1_d12 d hd
  · intro d hd; dsimp only [D'] at hd; rw [hP22'.2] at hd; exact hal.hS1_d22 d hd
  · intro f hf2
    by_contra hne1
    have h1 : S₁ f = 1 := by generalize S₁ f = a at hne1; revert a hne1; decide
    have := hal.hdisj f h1; rw [hf2] at this; exact absurd this (by decide)


private lemma feW_eq_nil (pm : U ≃ W) (z : W) (L : List U) (h : L.length = 0) :
    feW pm z L = z := by
  cases L with | nil => rfl | cons _ _ => simp at h

private lemma feW_eq_head (pm : U ≃ W) (z : W) (L : List U) (h : 0 < L.length) :
    feW pm z L = pm (L[0]'h) := by
  cases L with | nil => simp at h | cons _ _ => rfl

/-! ### Chunk 5b: Cycle Existence, Initial Alignment, and 4-Region Partition -/

/-- For any H32bData D, there exist xC₁, xC₂, xD₁ ∈ CycleSpace H matching isC1Edge, isC2Edge, and D₁. -/
lemma h32b_cycles_exist {G : BipGraph U W} {u₀ u₁ u₂ c₁ c₂ : U} {w₀ : W}
    {hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂}
    (D : H32bData G u₀ u₁ u₂ w₀ hdeg c₁ c₂) :
    let H := bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂
    ∃ (xC₁ xC₂ xD₁ : SphereMap.Edge H → ZMod 2),
      xC₁ ∈ CycleSpace H ∧ xC₂ ∈ CycleSpace H ∧ xD₁ ∈ CycleSpace H ∧
      (∀ d : Dart H, xC₁ d.edge ≠ 0 ↔ isC1Edge D d) ∧
      (∀ d : Dart H, xC₂ d.edge ≠ 0 ↔ isC2Edge D d) ∧
      (∀ d : Dart H, xD₁ d.edge ≠ 0 ↔
        (d.1.1.1 = ⟨u₁, hdeg.1⟩ ∧ d.1.1.2 = D.pm ⟨u₁, hdeg.1⟩) ∨
        (d.1.1.1 = ⟨u₁, hdeg.1⟩ ∧ d.1.1.2 = feW D.pm D.z₁ D.P12) ∨
        (∃ u ∈ D.P11, d.1.1.1 = u ∧ (d.1.1.2 = D.pm u ∨
          ∃ (i : ℕ) (hi : i < D.P11.length), u = D.P11[i]'hi ∧
            ((i = 0 ∧ d.1.1.2 = D.pm ⟨u₁, hdeg.1⟩) ∨ (∃ _ : 0 < i, d.1.1.2 = D.pm (D.P11[i - 1]'(by omega)))))) ∨
        (∃ u ∈ D.P12, d.1.1.1 = u ∧ (d.1.1.2 = D.pm u ∨
          ∃ (i : ℕ) (hi : i < D.P12.length), u = D.P12[i]'hi ∧
            ((i + 1 = D.P12.length ∧ d.1.1.2 = D.z₁) ∨ (∃ hlt : i + 1 < D.P12.length, d.1.1.2 = D.pm (D.P12[i + 1]'hlt)))))) := by
  let H := bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂
  let v₁ : {u : U // u ≠ u₂} := ⟨u₁, hdeg.1⟩
  let v₀ : {u : U // u ≠ u₂} := ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩
  have hv10 : v₁ ≠ v₀ := fun h ↦ (u0_ne_u1_u2_of_hasDegTwoW hdeg).1 (congrArg Subtype.val h).symm
  -- xC₁
  obtain ⟨uC1, wC1, huC1, hwC1, hpmC1, hadj1, hu01, hut1, huP21, huP11, _⟩ := h32b_C1_cycle D
  let xC₁ := altCycleVec D.pm D.hpm _ (by omega) uC1 wC1 hpmC1 hadj1
  have hxC1_mem : xC₁ ∈ CycleSpace H := altCycleVec_mem_cycleSpace D.pm D.hpm _ (by omega) uC1 wC1 hpmC1 hadj1
  have hxC1_iff : ∀ d : Dart H, xC₁ d.edge ≠ 0 ↔ isC1Edge D d := fun d ↦
    altCycleVec_C1_iff D.pm D.hpm v₁ v₀ hv10 D.z₁ D.z₂ D.hv0_pm D.hv0_z1 D.P11 D.P21 D.hP11 D.hP21
      (fun u hu ↦ ⟨(D.hP11_av u hu).2, (D.hP11_av u hu).1⟩)
      (fun u hu ↦ ⟨(D.hP21_av u hu).2, (D.hP21_av u hu).1⟩) D.h11_21
      uC1 wC1 huC1 hwC1 hpmC1 hadj1 hu01 hut1 huP21 huP11 d
  -- xC₂ via flip_D1_exact
  obtain ⟨pm', hpm', hout, hv1_pm', hMC12, _, _, hP12_last, hP12_mid, _, _⟩ :=
    flip_D1_exact D.pm D.hpm v₁ D.z₁ D.P11 D.P12 D.hP11 D.hP12
      (fun h ↦ (D.hP11_av v₁ h).1 rfl) (fun h ↦ (D.hP12_av v₁ h).1 rfl) D.h11_12 D.he1
  have hv0_pm' : pm' v₀ = D.z₂ := by
    rw [hout v₀ hv10.symm (fun h ↦ (D.hP11_av v₀ h).2 rfl) (fun h ↦ (D.hP12_av v₀ h).2 rfl), D.hv0_pm]
  have hpm'_P22 : ∀ u ∈ D.P22, pm' u = D.pm u := fun u hu ↦
    hout u (D.hP22_av u hu).1 (fun h ↦ D.h11_22 u h hu) (fun h ↦ D.h12_22 u h hu)
  have hP22' : AltChain H pm' v₁ D.z₂ D.P22 := by
    refine ⟨D.hP22.nodup, D.hP22.empty_adj, ?_, ?_, D.hP22.last_adj⟩
    · intro hpos; rw [hpm'_P22 _ (List.getElem_mem hpos)]; exact D.hP22.head_adj hpos
    · intro k hk; rw [hpm'_P22 _ (List.getElem_mem hk)]; exact D.hP22.mid_adj k hk
  have hfe22' : feW pm' D.z₂ D.P22 = feW D.pm D.z₂ D.P22 := by
    cases h : D.P22 with | nil => rfl | cons x xs => simp only [feW]; exact hpm'_P22 x (by simp [h])
  obtain ⟨uC2, wC2, huC2, hwC2, hpmC2, hadj2, hu02, hut2, huP22, huP12, _⟩ :=
    buildCycle_P1_P2 pm' hpm' v₁ v₀ hv10 D.z₁ D.z₂ hv0_pm' D.hv0_z1 D.P12 D.P22 hMC12 hP22'
      (fun u hu ↦ ⟨(D.hP12_av u hu).2, (D.hP12_av u hu).1⟩)
      (fun u hu ↦ ⟨(D.hP22_av u hu).2, (D.hP22_av u hu).1⟩) D.h12_22
  let xC₂ := altCycleVec pm' hpm' _ (by omega) uC2 wC2 hpmC2 hadj2
  have hxC2_mem : xC₂ ∈ CycleSpace H := altCycleVec_mem_cycleSpace pm' hpm' _ (by omega) uC2 wC2 hpmC2 hadj2
  have hfe12_0 : ∀ (L : List {u : U // u ≠ u₂}) (hpos : 0 < L.length), feW D.pm D.z₁ L = D.pm (L[0]'hpos) :=
    fun L hpos ↦ by cases L with | nil => simp at hpos | cons x xs => rfl
  have hxC2_iff : ∀ d : Dart H, xC₂ d.edge ≠ 0 ↔ isC2Edge D d := fun d ↦ by
    rw [altCycleVec_C1_iff pm' hpm' v₁ v₀ hv10 D.z₁ D.z₂ hv0_pm' D.hv0_z1 D.P12 D.P22 hMC12 hP22'
        (fun u hu ↦ ⟨(D.hP12_av u hu).2, (D.hP12_av u hu).1⟩)
        (fun u hu ↦ ⟨(D.hP22_av u hu).2, (D.hP22_av u hu).1⟩) D.h12_22
        uC2 wC2 huC2 hwC2 hpmC2 hadj2 hu02 hut2 huP22 huP12 d]
    dsimp only [isC2Edge]; simp only [hv1_pm', hfe22']
    constructor
    · rintro (h1 | h2 | ⟨u, hu, heq, hw | ⟨i, hi, rfl, ⟨hi0, hw⟩ | ⟨hip, hw⟩⟩⟩ | ⟨u, hu, heq, hw | ⟨i, hi, rfl, ⟨hil, hw⟩ | ⟨hlt, hw⟩⟩⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · right; right; left
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
        refine ⟨D.P12[i]'hi, List.getElem_mem hi, heq, Or.inr ⟨i, hi, rfl, ?_⟩⟩
        by_cases hil : i + 1 = D.P12.length
        · left; refine ⟨hil, hw.trans ?_⟩
          rw [getElem_eq_of_idx_eq5 D.P12 hi (by omega : D.P12.length - 1 < D.P12.length) (by omega)]
          exact hP12_last (by omega)
        · right; exact ⟨by omega, hw.trans (hP12_mid i (by omega))⟩
      · right; right; left
        refine ⟨D.P12[i]'hi, List.getElem_mem hi, heq, Or.inl (hw.trans ?_)⟩
        rw [hfe12_0 D.P12 (by omega)]; exact congrArg D.pm (getElem_eq_of_idx_eq5 D.P12 (by omega) hi hi0.symm)
      · right; right; left
        refine ⟨D.P12[i]'hi, List.getElem_mem hi, heq, Or.inl (hw.trans ?_)⟩
        have hm := hP12_mid (i - 1) (by omega)
        rw [getElem_eq_of_idx_eq5 D.P12 (by omega : i - 1 + 1 < D.P12.length) hi (by omega)] at hm
        exact hm
      · right; right; right; exact ⟨u, hu, heq, Or.inl (hw.trans (hpm'_P22 u hu))⟩
      · right; right; right; exact ⟨D.P22[i]'hi, List.getElem_mem hi, heq, Or.inr ⟨i, hi, rfl, Or.inl ⟨hil, hw⟩⟩⟩
      · right; right; right; exact ⟨D.P22[i]'hi, List.getElem_mem hi, heq, Or.inr ⟨i, hi, rfl, Or.inr ⟨hlt, hw.trans (hpm'_P22 _ (List.getElem_mem hlt))⟩⟩⟩
    · rintro (h1 | h2 | ⟨u, hu, heq, hw | ⟨i, hi, rfl, ⟨hil, hw⟩ | ⟨hlt, hw⟩⟩⟩ | ⟨u, hu, heq, hw | ⟨i, hi, rfl, ⟨hil, hw⟩ | ⟨hlt, hw⟩⟩⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · right; right; left
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
        refine ⟨D.P12[i]'hi, List.getElem_mem hi, heq, Or.inr ⟨i, hi, rfl, ?_⟩⟩
        by_cases hi0 : i = 0
        · left; refine ⟨hi0, hw.trans ?_⟩
          rw [hfe12_0 D.P12 (by omega)]; exact congrArg D.pm (getElem_eq_of_idx_eq5 D.P12 hi (by omega) hi0)
        · right; refine ⟨by omega, hw.trans ?_⟩
          have hm := hP12_mid (i - 1) (by omega)
          rw [getElem_eq_of_idx_eq5 D.P12 (by omega : i - 1 + 1 < D.P12.length) hi (by omega)] at hm
          exact hm.symm
      · right; right; left
        refine ⟨D.P12[i]'hi, List.getElem_mem hi, heq, Or.inl (hw.trans ?_)⟩
        rw [getElem_eq_of_idx_eq5 D.P12 hi (by omega : D.P12.length - 1 < D.P12.length) (by omega)]
        exact (hP12_last (by omega)).symm
      · right; right; left; exact ⟨D.P12[i]'hi, List.getElem_mem hi, heq, Or.inl (hw.trans (hP12_mid i hlt).symm)⟩
      · right; right; right; exact ⟨u, hu, heq, Or.inl (hw.trans (hpm'_P22 u hu).symm)⟩
      · right; right; right; exact ⟨D.P22[i]'hi, List.getElem_mem hi, heq, Or.inr ⟨i, hi, rfl, Or.inl ⟨hil, hw⟩⟩⟩
      · right; right; right; exact ⟨D.P22[i]'hi, List.getElem_mem hi, heq, Or.inr ⟨i, hi, rfl, Or.inr ⟨hlt, hw.trans (hpm'_P22 _ (List.getElem_mem hlt)).symm⟩⟩⟩
  -- xD₁
  obtain ⟨hnD1, uD1, wD1, huD1, hwD1, hpmD1, hadjD1, _, hD1_iff⟩ :=
    buildCycle_D1 D.pm D.hpm v₁ D.z₁ D.P11 D.P12 D.hP11 D.hP12
      (fun h ↦ (D.hP11_av v₁ h).1 rfl) (fun h ↦ (D.hP12_av v₁ h).1 rfl) D.h11_12 D.he1
  let xD₁ := altCycleVec D.pm D.hpm _ hnD1 uD1 wD1 hpmD1 hadjD1
  have hxD1_mem : xD₁ ∈ CycleSpace H := altCycleVec_mem_cycleSpace D.pm D.hpm _ hnD1 uD1 wD1 hpmD1 hadjD1
  have hxD1_iff : ∀ d : Dart H, xD₁ d.edge ≠ 0 ↔ _ := fun d ↦
    (altCycleVec_ne_zero_iff D.pm D.hpm _ hnD1 uD1 wD1 huD1 hwD1 hpmD1 hadjD1 d).trans (hD1_iff d)
  exact ⟨xC₁, xC₂, xD₁, hxC1_mem, hxC2_mem, hxD1_mem, hxC1_iff, hxC2_iff, hxD1_iff⟩

/-- Helper: reachability from (v₀, z₁) to any vertex of P11, P12, pm v₁ avoiding D₂ = {v₁} ∪ P21 ∪ P22 × pm(P21) ∪ pm(P22) ∪ {z₂}. -/
private lemma h32b_reach_avoid_D2 {G : BipGraph U W} {u₀ u₁ u₂ c₁ c₂ : U} {w₀ : W}
    {hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂}
    (D : H32bData G u₀ u₁ u₂ w₀ hdeg c₁ c₂) :
    let H := bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂
    let v₁ : {u : U // u ≠ u₂} := ⟨u₁, hdeg.1⟩
    let v₀ : {u : U // u ≠ u₂} := ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩
    let BD2 : Set ({u : U // u ≠ u₂} ⊕ {w : W // w ≠ w₀}) :=
      { v | (∃ u, (u = v₁ ∨ u ∈ D.P21 ∨ u ∈ D.P22) ∧ v = Sum.inl u) ∨
            (∃ w, (w = D.z₂ ∨ (∃ u ∈ D.P21, w = D.pm u) ∨ (∃ u ∈ D.P22, w = D.pm u)) ∧ v = Sum.inr w) }
    BipReachAvoiding H BD2 (Sum.inl v₀) (Sum.inr D.z₁) ∧
    BipReachAvoiding H BD2 (Sum.inl v₀) (Sum.inr (D.pm v₁)) ∧
    (∀ u ∈ D.P11, BipReachAvoiding H BD2 (Sum.inl v₀) (Sum.inl u) ∧ BipReachAvoiding H BD2 (Sum.inl v₀) (Sum.inr (D.pm u))) ∧
    (∀ u ∈ D.P12, BipReachAvoiding H BD2 (Sum.inl v₀) (Sum.inl u) ∧ BipReachAvoiding H BD2 (Sum.inl v₀) (Sum.inr (D.pm u))) := by
  let H := bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂
  let v₁ : {u : U // u ≠ u₂} := ⟨u₁, hdeg.1⟩
  let v₀ : {u : U // u ≠ u₂} := ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩
  have hv10 : v₁ ≠ v₀ := fun h ↦ (u0_ne_u1_u2_of_hasDegTwoW hdeg).1 (congrArg Subtype.val h).symm
  let BD2 : Set ({u : U // u ≠ u₂} ⊕ {w : W // w ≠ w₀}) :=
    { v | (∃ u, (u = v₁ ∨ u ∈ D.P21 ∨ u ∈ D.P22) ∧ v = Sum.inl u) ∨
          (∃ w, (w = D.z₂ ∨ (∃ u ∈ D.P21, w = D.pm u) ∨ (∃ u ∈ D.P22, w = D.pm u)) ∧ v = Sum.inr w) }
  have hv0_not : Sum.inl v₀ ∉ BD2 := by
    rintro (⟨u, h1 | h1 | h1, heq⟩ | ⟨w, _, heq⟩)
    · exact hv10 (Sum.inl.inj heq ▸ h1).symm
    · exact (D.hP21_av _ h1).2 (Sum.inl.inj heq).symm
    · exact (D.hP22_av _ h1).2 (Sum.inl.inj heq).symm
    · exact Sum.inl_ne_inr heq
  have hz1_not : Sum.inr D.z₁ ∉ BD2 := by
    rintro (⟨u, _, heq⟩ | ⟨w, h1 | ⟨u, hu, h1⟩ | ⟨u, hu, h1⟩, heq⟩)
    · exact Sum.inr_ne_inl heq
    · exact D.hz12 ((Sum.inr.inj heq).trans h1)
    · have hzu : D.z₁ = D.pm u := (Sum.inr.inj heq).trans h1
      by_cases hp11 : D.P11.length = 0
      · exact (D.hP21_av u hu).1 (D.pm.injective (hzu.symm.trans (D.hP11.empty_eq hp11).symm))
      · exact D.h11_21 _ (List.getElem_mem (show D.P11.length - 1 < D.P11.length by omega))
          (D.pm.injective ((D.hP11.last_eq (by omega)).trans hzu) ▸ hu)
    · have hzu : D.z₁ = D.pm u := (Sum.inr.inj heq).trans h1
      by_cases hp11 : D.P11.length = 0
      · exact (D.hP22_av u hu).1 (D.pm.injective (hzu.symm.trans (D.hP11.empty_eq hp11).symm))
      · exact D.h11_22 _ (List.getElem_mem (show D.P11.length - 1 < D.P11.length by omega))
          (D.pm.injective ((D.hP11.last_eq (by omega)).trans hzu) ▸ hu)
  have hpmv1_not : Sum.inr (D.pm v₁) ∉ BD2 := by
    rintro (⟨u, _, heq⟩ | ⟨w, h1 | ⟨u, hu, h1⟩ | ⟨u, hu, h1⟩, heq⟩)
    · exact Sum.inr_ne_inl heq
    · exact hv10 (D.pm.injective (((Sum.inr.inj heq).trans h1).trans D.hv0_pm.symm))
    · exact (D.hP21_av u hu).1 (D.pm.injective ((Sum.inr.inj heq).trans h1)).symm
    · exact (D.hP22_av u hu).1 (D.pm.injective ((Sum.inr.inj heq).trans h1)).symm
  have hP11_not : ∀ u ∈ D.P11, Sum.inl u ∉ BD2 ∧ Sum.inr (D.pm u) ∉ BD2 := fun u hu ↦ by
    refine ⟨?_, ?_⟩
    · rintro (⟨x, h1 | h1 | h1, heq⟩ | ⟨_, _, heq⟩)
      · exact (D.hP11_av u hu).1 ((Sum.inl.inj heq).trans h1)
      · exact D.h11_21 u hu ((Sum.inl.inj heq) ▸ h1)
      · exact D.h11_22 u hu ((Sum.inl.inj heq) ▸ h1)
      · exact Sum.inl_ne_inr heq
    · rintro (⟨_, _, heq⟩ | ⟨w, h1 | ⟨x, hx, h1⟩ | ⟨x, hx, h1⟩, heq⟩)
      · exact Sum.inr_ne_inl heq
      · exact (D.hP11_av u hu).2 (D.pm.injective (((Sum.inr.inj heq).trans h1).trans D.hv0_pm.symm))
      · exact D.h11_21 u hu (D.pm.injective ((Sum.inr.inj heq).trans h1) ▸ hx)
      · exact D.h11_22 u hu (D.pm.injective ((Sum.inr.inj heq).trans h1) ▸ hx)
  have hP12_not : ∀ u ∈ D.P12, Sum.inl u ∉ BD2 ∧ Sum.inr (D.pm u) ∉ BD2 := fun u hu ↦ by
    refine ⟨?_, ?_⟩
    · rintro (⟨x, h1 | h1 | h1, heq⟩ | ⟨_, _, heq⟩)
      · exact (D.hP12_av u hu).1 ((Sum.inl.inj heq).trans h1)
      · exact D.h12_21 u hu ((Sum.inl.inj heq) ▸ h1)
      · exact D.h12_22 u hu ((Sum.inl.inj heq) ▸ h1)
      · exact Sum.inl_ne_inr heq
    · rintro (⟨_, _, heq⟩ | ⟨w, h1 | ⟨x, hx, h1⟩ | ⟨x, hx, h1⟩, heq⟩)
      · exact Sum.inr_ne_inl heq
      · exact (D.hP12_av u hu).2 (D.pm.injective (((Sum.inr.inj heq).trans h1).trans D.hv0_pm.symm))
      · exact D.h12_21 u hu (D.pm.injective ((Sum.inr.inj heq).trans h1) ▸ hx)
      · exact D.h12_22 u hu (D.pm.injective ((Sum.inr.inj heq).trans h1) ▸ hx)
  have hr_z1 : BipReachAvoiding H BD2 (Sum.inl v₀) (Sum.inr D.z₁) :=
    BipReachAvoiding.stepU (BipReachAvoiding.refl hv0_not) D.hv0_z1 hz1_not
  -- Walk backwards along P11 from z₁ to pm v₁
  have hr_P11 : ∀ (k : ℕ) (hk : k < D.P11.length),
      BipReachAvoiding H BD2 (Sum.inl v₀) (Sum.inl (D.P11[D.P11.length - 1 - k]'(by omega))) ∧
      BipReachAvoiding H BD2 (Sum.inl v₀) (Sum.inr (D.pm (D.P11[D.P11.length - 1 - k]'(by omega)))) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hlast := D.hP11.last_eq (by omega)
      have h0 : D.P11[D.P11.length - 1 - 0]'(by omega) = D.P11[D.P11.length - 1]'(by omega) :=
        getElem_eq_of_idx_eq5 D.P11 (by omega) (by omega) (by omega)
      have hW : BipReachAvoiding H BD2 (Sum.inl v₀) (Sum.inr (D.pm (D.P11[D.P11.length - 1 - 0]'(by omega)))) := by
        rw [h0, hlast]; exact hr_z1
      exact ⟨BipReachAvoiding.stepW hW (D.hpm _) (hP11_not _ (List.getElem_mem _)).1, hW⟩
    | succ k ih =>
      intro hk
      have ⟨hU, _⟩ := ih (by omega)
      have hm := D.hP11.mid_adj (D.P11.length - 1 - (k + 1)) (by omega)
      rw [getElem_eq_of_idx_eq5 D.P11 (by omega : D.P11.length - 1 - (k + 1) + 1 < D.P11.length) (by omega : D.P11.length - 1 - k < D.P11.length) (by omega)] at hm
      have hW : BipReachAvoiding H BD2 (Sum.inl v₀) (Sum.inr (D.pm (D.P11[D.P11.length - 1 - (k + 1)]'(by omega)))) :=
        BipReachAvoiding.stepU hU hm (hP11_not _ (List.getElem_mem _)).2
      exact ⟨BipReachAvoiding.stepW hW (D.hpm _) (hP11_not _ (List.getElem_mem _)).1, hW⟩
  have hr_pmv1 : BipReachAvoiding H BD2 (Sum.inl v₀) (Sum.inr (D.pm v₁)) := by
    by_cases hp11 : D.P11.length = 0
    · rw [D.hP11.empty_eq hp11]; exact hr_z1
    · have hU := (hr_P11 (D.P11.length - 1) (by omega)).1
      rw [getElem_eq_of_idx_eq5 D.P11 (by omega) (by omega : 0 < D.P11.length) (by omega)] at hU
      exact BipReachAvoiding.stepU hU (D.hP11.head_adj (by omega)) hpmv1_not
  -- Walk backwards along P12 from z₁
  have hr_P12 : ∀ (k : ℕ) (hk : k < D.P12.length),
      BipReachAvoiding H BD2 (Sum.inl v₀) (Sum.inl (D.P12[D.P12.length - 1 - k]'(by omega))) ∧
      BipReachAvoiding H BD2 (Sum.inl v₀) (Sum.inr (D.pm (D.P12[D.P12.length - 1 - k]'(by omega)))) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : D.P12[D.P12.length - 1 - 0]'(by omega) = D.P12[D.P12.length - 1]'(by omega) :=
        getElem_eq_of_idx_eq5 D.P12 (by omega) (by omega) (by omega)
      have hU : BipReachAvoiding H BD2 (Sum.inl v₀) (Sum.inl (D.P12[D.P12.length - 1 - 0]'(by omega))) :=
        BipReachAvoiding.stepW hr_z1 (by rw [h0]; exact D.hP12.last_adj (by omega)) (hP12_not _ (List.getElem_mem _)).1
      exact ⟨hU, BipReachAvoiding.stepU hU (D.hpm _) (hP12_not _ (List.getElem_mem _)).2⟩
    | succ k ih =>
      intro hk
      have ⟨_, hW⟩ := ih (by omega)
      have hm := D.hP12.mid_adj (D.P12.length - 1 - (k + 1)) (by omega)
      rw [getElem_eq_of_idx_eq5 D.P12 (by omega : D.P12.length - 1 - (k + 1) + 1 < D.P12.length) (by omega : D.P12.length - 1 - k < D.P12.length) (by omega)] at hm
      have hU : BipReachAvoiding H BD2 (Sum.inl v₀) (Sum.inl (D.P12[D.P12.length - 1 - (k + 1)]'(by omega))) :=
        BipReachAvoiding.stepW hW hm (hP12_not _ (List.getElem_mem _)).1
      exact ⟨hU, BipReachAvoiding.stepU hU (D.hpm _) (hP12_not _ (List.getElem_mem _)).2⟩
  refine ⟨hr_z1, hr_pmv1, ?_, ?_⟩
  · intro u hu; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    have h := hr_P11 (D.P11.length - 1 - i) (by omega)
    rw [getElem_eq_of_idx_eq5 D.P11 (by omega) hi (by omega)] at h; exact h
  · intro u hu; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    have h := hr_P12 (D.P12.length - 1 - i) (by omega)
    rw [getElem_eq_of_idx_eq5 D.P12 (by omega) hi (by omega)] at h; exact h

/-- Helper: reachability from (v₀, z₂) to any vertex of P21, P22 avoiding D₁ = {v₁} ∪ P11 ∪ P12 × pm(P11) ∪ pm(P12) ∪ {pm v₁}. -/
private lemma h32b_reach_avoid_D1 {G : BipGraph U W} {u₀ u₁ u₂ c₁ c₂ : U} {w₀ : W}
    {hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂}
    (D : H32bData G u₀ u₁ u₂ w₀ hdeg c₁ c₂) :
    let H := bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂
    let v₁ : {u : U // u ≠ u₂} := ⟨u₁, hdeg.1⟩
    let v₀ : {u : U // u ≠ u₂} := ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩
    let BD1 : Set ({u : U // u ≠ u₂} ⊕ {w : W // w ≠ w₀}) :=
      { v | (∃ u, (u = v₁ ∨ u ∈ D.P11 ∨ u ∈ D.P12) ∧ v = Sum.inl u) ∨
            (∃ w, (w = D.pm v₁ ∨ w = D.z₁ ∨ (∃ u ∈ D.P11, w = D.pm u) ∨ (∃ u ∈ D.P12, w = D.pm u)) ∧ v = Sum.inr w) }
    BipReachAvoiding H BD1 (Sum.inl v₀) (Sum.inr D.z₂) ∧
    (∀ u ∈ D.P21, BipReachAvoiding H BD1 (Sum.inl v₀) (Sum.inl u) ∧ BipReachAvoiding H BD1 (Sum.inl v₀) (Sum.inr (D.pm u))) ∧
    (∀ u ∈ D.P22, BipReachAvoiding H BD1 (Sum.inl v₀) (Sum.inl u) ∧ BipReachAvoiding H BD1 (Sum.inl v₀) (Sum.inr (D.pm u))) := by
  let H := bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂
  let v₁ : {u : U // u ≠ u₂} := ⟨u₁, hdeg.1⟩
  let v₀ : {u : U // u ≠ u₂} := ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩
  have hv10 : v₁ ≠ v₀ := fun h ↦ (u0_ne_u1_u2_of_hasDegTwoW hdeg).1 (congrArg Subtype.val h).symm
  let BD1 : Set ({u : U // u ≠ u₂} ⊕ {w : W // w ≠ w₀}) :=
    { v | (∃ u, (u = v₁ ∨ u ∈ D.P11 ∨ u ∈ D.P12) ∧ v = Sum.inl u) ∨
          (∃ w, (w = D.pm v₁ ∨ w = D.z₁ ∨ (∃ u ∈ D.P11, w = D.pm u) ∨ (∃ u ∈ D.P12, w = D.pm u)) ∧ v = Sum.inr w) }
  have hv0_not : Sum.inl v₀ ∉ BD1 := by
    rintro (⟨u, h1 | h1 | h1, heq⟩ | ⟨_, _, heq⟩)
    · exact hv10 (Sum.inl.inj heq ▸ h1).symm
    · exact (D.hP11_av _ h1).2 (Sum.inl.inj heq).symm
    · exact (D.hP12_av _ h1).2 (Sum.inl.inj heq).symm
    · exact Sum.inl_ne_inr heq
  have hz2_not : Sum.inr D.z₂ ∉ BD1 := by
    rintro (⟨_, _, heq⟩ | ⟨w, h1 | h1 | ⟨u, hu, h1⟩ | ⟨u, hu, h1⟩, heq⟩)
    · exact Sum.inr_ne_inl heq
    · exact hv10 (D.pm.injective (((Sum.inr.inj heq).trans h1).symm.trans D.hv0_pm.symm))
    · exact D.hz12 ((Sum.inr.inj heq).trans h1).symm
    · exact (D.hP11_av u hu).2 (D.pm.injective (((Sum.inr.inj heq).trans h1).symm.trans D.hv0_pm.symm))
    · exact (D.hP12_av u hu).2 (D.pm.injective (((Sum.inr.inj heq).trans h1).symm.trans D.hv0_pm.symm))
  have hr_z2 : BipReachAvoiding H BD1 (Sum.inl v₀) (Sum.inr D.z₂) :=
    BipReachAvoiding.stepU (BipReachAvoiding.refl hv0_not) (D.hv0_pm ▸ D.hpm v₀) hz2_not
  have hP2_reach : ∀ (P : List {u : U // u ≠ u₂}),
      AltChain H D.pm v₁ D.z₂ P →
      (∀ u ∈ P, u ≠ v₁ ∧ u ≠ v₀ ∧ u ∉ D.P11 ∧ u ∉ D.P12) →
      ∀ u ∈ P, BipReachAvoiding H BD1 (Sum.inl v₀) (Sum.inl u) ∧ BipReachAvoiding H BD1 (Sum.inl v₀) (Sum.inr (D.pm u)) := by
    intro P hP hav
    have hP_not : ∀ u ∈ P, Sum.inl u ∉ BD1 ∧ Sum.inr (D.pm u) ∉ BD1 := fun u hu ↦ by
      refine ⟨?_, ?_⟩
      · rintro (⟨x, h1 | h1 | h1, heq⟩ | ⟨_, _, heq⟩)
        · exact (hav u hu).1 ((Sum.inl.inj heq).trans h1)
        · exact (hav u hu).2.2.1 ((Sum.inl.inj heq) ▸ h1)
        · exact (hav u hu).2.2.2 ((Sum.inl.inj heq) ▸ h1)
        · exact Sum.inl_ne_inr heq
      · rintro (⟨_, _, heq⟩ | ⟨w, h1 | h1 | ⟨x, hx, h1⟩ | ⟨x, hx, h1⟩, heq⟩)
        · exact Sum.inr_ne_inl heq
        · exact (hav u hu).1 (D.pm.injective ((Sum.inr.inj heq).trans h1))
        · have hzu : D.pm u = D.z₁ := (Sum.inr.inj heq).trans h1
          by_cases hp11 : D.P11.length = 0
          · exact (hav u hu).1 (D.pm.injective (hzu.trans (D.hP11.empty_eq hp11).symm))
          · exact (hav u hu).2.2.1 (D.pm.injective (hzu.trans (D.hP11.last_eq (by omega)).symm) ▸ List.getElem_mem (show D.P11.length - 1 < D.P11.length by omega))
        · exact (hav u hu).2.2.1 (D.pm.injective ((Sum.inr.inj heq).trans h1) ▸ hx)
        · exact (hav u hu).2.2.2 (D.pm.injective ((Sum.inr.inj heq).trans h1) ▸ hx)
    have hr : ∀ (k : ℕ) (hk : k < P.length),
        BipReachAvoiding H BD1 (Sum.inl v₀) (Sum.inl (P[P.length - 1 - k]'(by omega))) ∧
        BipReachAvoiding H BD1 (Sum.inl v₀) (Sum.inr (D.pm (P[P.length - 1 - k]'(by omega)))) := by
      intro k; induction k with
      | zero =>
        intro hk
        have h0 : P[P.length - 1 - 0]'(by omega) = P[P.length - 1]'(by omega) :=
          getElem_eq_of_idx_eq5 P (by omega) (by omega) (by omega)
        have hU : BipReachAvoiding H BD1 (Sum.inl v₀) (Sum.inl (P[P.length - 1 - 0]'(by omega))) :=
          BipReachAvoiding.stepW hr_z2 (by rw [h0]; exact hP.last_adj (by omega)) (hP_not _ (List.getElem_mem _)).1
        exact ⟨hU, BipReachAvoiding.stepU hU (D.hpm _) (hP_not _ (List.getElem_mem _)).2⟩
      | succ k ih =>
        intro hk
        have ⟨_, hW⟩ := ih (by omega)
        have hm := hP.mid_adj (P.length - 1 - (k + 1)) (by omega)
        rw [getElem_eq_of_idx_eq5 P (by omega : P.length - 1 - (k + 1) + 1 < P.length) (by omega : P.length - 1 - k < P.length) (by omega)] at hm
        have hU : BipReachAvoiding H BD1 (Sum.inl v₀) (Sum.inl (P[P.length - 1 - (k + 1)]'(by omega))) :=
          BipReachAvoiding.stepW hW hm (hP_not _ (List.getElem_mem _)).1
        exact ⟨hU, BipReachAvoiding.stepU hU (D.hpm _) (hP_not _ (List.getElem_mem _)).2⟩
    intro u hu; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    have h := hr (P.length - 1 - i) (by omega)
    rw [getElem_eq_of_idx_eq5 P (by omega) hi (by omega)] at h; exact h
  exact ⟨hr_z2,
    hP2_reach D.P21 D.hP21 (fun u hu ↦ ⟨(D.hP21_av u hu).1, (D.hP21_av u hu).2, fun h ↦ D.h11_21 _ h hu, fun h ↦ D.h12_21 _ h hu⟩),
    hP2_reach D.P22 D.hP22 (fun u hu ↦ ⟨(D.hP22_av u hu).1, (D.hP22_av u hu).2, fun h ↦ D.h11_22 _ h hu, fun h ↦ D.h12_22 _ h hu⟩)⟩

/-- Given H32bAligned M D S₁ S₂, construct S_{D₁} and S_{D₂} such that
S₁ + S₂ + S_{D₁} + S_{D₂} = 1, S_{D₁} = 0 on {v₀, z₂} ∪ P21 ∪ P22,
and S_{D₂} = 0 on {v₀, z₁, pm v₁} ∪ P11 ∪ P12! -/
lemma h32b_four_regions {G : BipGraph U W} {u₀ u₁ u₂ c₁ c₂ : U} {w₀ : W}
    {hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂}
    (M : SphereBipMap (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂))
    (hconn : IsBipConnected (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂))
    [Nonempty ({u : U // u ≠ u₂} ⊕ {w : W // w ≠ w₀})] [Nonempty M.F]
    (D : H32bData G u₀ u₁ u₂ w₀ hdeg c₁ c₂)
    (S₁ S₂ : M.F → ZMod 2) (hal : H32bAligned M D S₁ S₂) :
    ∃ (S_D1 S_D2 : M.F → ZMod 2),
      (∀ f : M.F, S₁ f + S₂ f + S_D1 f + S_D2 f = 1) ∧
      (∀ d : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂),
        (d.tail = Sum.inl ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ ∨
         d.tail = Sum.inr D.z₂ ∨
         (∃ u ∈ D.P21, d.tail = Sum.inl u ∨ d.tail = Sum.inr (D.pm u)) ∨
         (∃ u ∈ D.P22, d.tail = Sum.inl u ∨ d.tail = Sum.inr (D.pm u))) →
        S_D1 (M.faceOf d) = 0) ∧
      (∀ d : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂),
        (d.tail = Sum.inl ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ ∨
         d.tail = Sum.inr D.z₁ ∨
         d.tail = Sum.inr (D.pm ⟨u₁, hdeg.1⟩) ∨
         (∃ u ∈ D.P11, d.tail = Sum.inl u ∨ d.tail = Sum.inr (D.pm u)) ∨
         (∃ u ∈ D.P12, d.tail = Sum.inl u ∨ d.tail = Sum.inr (D.pm u))) →
        S_D2 (M.faceOf d) = 0) ∧
      (∀ d : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂),
        (∀ u, d.1.1.1 = u → u ≠ ⟨u₁, hdeg.1⟩ ∧ u ∉ D.P11 ∧ u ∉ D.P12) →
        S_D1 (M.faceOf d) = S_D1 (M.faceOf (Dart.rev d))) ∧
      (∀ d : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂),
        (∀ u, d.1.1.1 = u → u ≠ ⟨u₁, hdeg.1⟩ ∧ u ∉ D.P21 ∧ u ∉ D.P22) →
        S_D2 (M.faceOf d) = S_D2 (M.faceOf (Dart.rev d))) ∧
      (∀ d : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂),
        d.1.1.2 ≠ D.z₁ → d.1.1.2 ≠ D.pm ⟨u₁, hdeg.1⟩ →
        (∀ u ∈ D.P11, d.1.1.2 ≠ D.pm u) → (∀ u ∈ D.P12, d.1.1.2 ≠ D.pm u) →
        S_D1 (M.faceOf d) = S_D1 (M.faceOf (Dart.rev d))) ∧
      (∀ d : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂),
        d.1.1.2 ≠ D.z₂ →
        (∀ u ∈ D.P21, d.1.1.2 ≠ D.pm u) → (∀ u ∈ D.P22, d.1.1.2 ≠ D.pm u) →
        S_D2 (M.faceOf d) = S_D2 (M.faceOf (Dart.rev d))) := by
  let H := bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂
  let v₁ : {u : U // u ≠ u₂} := ⟨u₁, hdeg.1⟩
  let v₀ : {u : U // u ≠ u₂} := ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩
  obtain ⟨xC₁, xC₂, xD₁, hxC1_mem, hxC2_mem, hxD1_mem, hxC1_iff, hxC2_iff, hxD1_iff⟩ := h32b_cycles_exist D
  have hS1_eq : faceBdryMap M S₁ = xC₁ := zmod2_vec_ext (fun e ↦ by
    let d : Dart H := ⟨(e.1, false), e.2⟩
    exact (hal.hC1 d).trans (hxC1_iff d).symm)
  have hS2_eq : faceBdryMap M S₂ = xC₂ := zmod2_vec_ext (fun e ↦ by
    let d : Dart H := ⟨(e.1, false), e.2⟩
    exact (hal.hC2 d).trans (hxC2_iff d).symm)
  obtain ⟨S_D1_0, hSD1_0, _, _⟩ := sphereBipMap_cycle_separates M hconn xD₁ hxD1_mem
  let d_v0 : Dart H := ⟨((v₀, D.z₁), false), D.hv0_z1⟩
  let S_D1 : M.F → ZMod 2 := fun f ↦ S_D1_0 f + S_D1_0 (M.faceOf d_v0)
  have hSD1_bdry : faceBdryMap M S_D1 = xD₁ := by
    ext e
    change (S_D1_0 (M.faceOf ⟨(e.1, false), e.2⟩) + S_D1_0 (M.faceOf d_v0)) +
           (S_D1_0 (M.faceOf ⟨(e.1, true), e.2⟩) + S_D1_0 (M.faceOf d_v0)) = xD₁ e
    have hc : ∀ a b c : ZMod 2, (a + c) + (b + c) = a + b := by decide
    rw [hc]; exact congrFun hSD1_0 e
  have hSD1_dv0 : S_D1 (M.faceOf d_v0) = 0 := zmod2_add_self _
  let S_D2 : M.F → ZMod 2 := fun f ↦ 1 + S₁ f + S₂ f + S_D1 f
  have hSD2_bdry : faceBdryMap M S_D2 = xC₁ + xC₂ + xD₁ := by
    ext e
    have h1 := congrFun hS1_eq e; have h2 := congrFun hS2_eq e; have h3 := congrFun hSD1_bdry e
    change (1 + S₁ _ + S₂ _ + S_D1 _) + (1 + S₁ _ + S₂ _ + S_D1 _) = xC₁ e + xC₂ e + xD₁ e
    rw [← h1, ← h2, ← h3]
    change (1 + S₁ _ + S₂ _ + S_D1 _) + (1 + S₁ _ + S₂ _ + S_D1 _) =
           (S₁ _ + S₁ _) + (S₂ _ + S₂ _) + (S_D1 _ + S_D1 _)
    generalize S₁ (M.faceOf ⟨(e.1, false), e.2⟩) = a₁
    generalize S₁ (M.faceOf ⟨(e.1, true), e.2⟩) = b₁
    generalize S₂ (M.faceOf ⟨(e.1, false), e.2⟩) = a₂
    generalize S₂ (M.faceOf ⟨(e.1, true), e.2⟩) = b₂
    generalize S_D1 (M.faceOf ⟨(e.1, false), e.2⟩) = a₃
    generalize S_D1 (M.faceOf ⟨(e.1, true), e.2⟩) = b₃
    revert a₁ b₁ a₂ b₂ a₃ b₃; decide
  have hSD2_dv0 : S_D2 (M.faceOf d_v0) = 0 := by
    -- Across d_v0 = (v₀, z₁), both S₁ and S₂ flip, and S₁ f = 1 → S₂ f = 0, so S₁ + S₂ = 1!
    obtain ⟨_, hS1_flip, _⟩ := cycle_S_props M hconn xC₁ S₁ hS1_eq
    obtain ⟨_, hS2_flip, _⟩ := cycle_S_props M hconn xC₂ S₂ hS2_eq
    have h1 : xC₁ d_v0.edge ≠ 0 := (hxC1_iff d_v0).mpr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
    have h2 : xC₂ d_v0.edge ≠ 0 := (hxC2_iff d_v0).mpr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
    have hf1 := hS1_flip d_v0 h1
    have hf2 := hS2_flip d_v0 h2
    have hsum12 : S₁ (M.faceOf d_v0) + S₂ (M.faceOf d_v0) = 1 := by
      have hd1 := hal.hdisj (M.faceOf d_v0); have hd2 := hal.hdisj (M.faceOf (Dart.rev d_v0))
      generalize S₁ (M.faceOf d_v0) = a₁ at hf1 hd1 ⊢
      generalize S₁ (M.faceOf (Dart.rev d_v0)) = b₁ at hf1 hd2
      generalize S₂ (M.faceOf d_v0) = a₂ at hf2 hd1 ⊢
      generalize S₂ (M.faceOf (Dart.rev d_v0)) = b₂ at hf2 hd2
      revert a₁ b₁ a₂ b₂ hf1 hf2 hd1 hd2; decide
    dsimp [S_D2]; rw [hSD1_dv0, add_zero]
    have : 1 + S₁ (M.faceOf d_v0) + S₂ (M.faceOf d_v0) = 1 + (S₁ (M.faceOf d_v0) + S₂ (M.faceOf d_v0)) := by ring
    rw [this, hsum12]; decide
  obtain ⟨hSD1_rev, _, hSD1_av⟩ := cycle_S_props M hconn xD₁ S_D1 hSD1_bdry
  obtain ⟨hSD2_rev, _, hSD2_av⟩ := cycle_S_props M hconn (xC₁ + xC₂ + xD₁) S_D2 hSD2_bdry
  obtain ⟨hr1_z2, hr1_21, hr1_22⟩ := h32b_reach_avoid_D1 D
  obtain ⟨hr2_z1, hr2_pmv1, hr2_11, hr2_12⟩ := h32b_reach_avoid_D2 D
  have hBD1_cover : ∀ d : Dart H, xD₁ d.edge ≠ 0 →
      d.tail ∈ { v | (∃ u, (u = v₁ ∨ u ∈ D.P11 ∨ u ∈ D.P12) ∧ v = Sum.inl u) ∨
        (∃ w, (w = D.pm v₁ ∨ w = D.z₁ ∨ (∃ u ∈ D.P11, w = D.pm u) ∨ (∃ u ∈ D.P12, w = D.pm u)) ∧ v = Sum.inr w) } := by
    intro d hd
    rcases d with ⟨⟨⟨u, w⟩, b⟩, had⟩
    have h := (hxD1_iff ⟨((u, w), b), had⟩).mp hd
    cases b
    · left
      rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨x, hx, heq, _⟩ | ⟨x, hx, heq, _⟩
      · exact ⟨v₁, Or.inl rfl, rfl⟩
      · exact ⟨v₁, Or.inl rfl, rfl⟩
      · exact ⟨x, Or.inr (Or.inl hx), congrArg Sum.inl heq⟩
      · exact ⟨x, Or.inr (Or.inr hx), congrArg Sum.inl heq⟩
    · right
      rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨x, hx, _, rfl | ⟨i, hi, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩⟩ | ⟨x, hx, _, rfl | ⟨i, hi, _, ⟨_, rfl⟩ | ⟨hlt, rfl⟩⟩⟩
      · exact ⟨D.pm v₁, Or.inl rfl, rfl⟩
      · by_cases hp12 : D.P12.length = 0
        · exact ⟨D.z₁, Or.inr (Or.inl rfl), by simp [Dart.tail, feW_eq_nil _ _ _ hp12]⟩
        · have hpos : 0 < D.P12.length := by omega
          exact ⟨D.pm (D.P12[0]'hpos), Or.inr (Or.inr (Or.inr ⟨_, List.getElem_mem hpos, rfl⟩)), by simp [Dart.tail, feW_eq_head _ _ _ hpos]⟩
      · exact ⟨D.pm x, Or.inr (Or.inr (Or.inl ⟨x, hx, rfl⟩)), rfl⟩
      · exact ⟨D.pm v₁, Or.inl rfl, rfl⟩
      · exact ⟨D.pm (D.P11[i - 1]'(by omega)), Or.inr (Or.inr (Or.inl ⟨_, List.getElem_mem _, rfl⟩)), rfl⟩
      · exact ⟨D.pm x, Or.inr (Or.inr (Or.inr ⟨x, hx, rfl⟩)), rfl⟩
      · exact ⟨D.z₁, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨D.pm (D.P12[i + 1]'hlt), Or.inr (Or.inr (Or.inr ⟨_, List.getElem_mem _, rfl⟩)), rfl⟩
  have hBD2_cover : ∀ d : Dart H, (xC₁ + xC₂ + xD₁) d.edge ≠ 0 →
      d.tail ∈ { v | (∃ u, (u = v₁ ∨ u ∈ D.P21 ∨ u ∈ D.P22) ∧ v = Sum.inl u) ∨
        (∃ w, (w = D.z₂ ∨ (∃ u ∈ D.P21, w = D.pm u) ∨ (∃ u ∈ D.P22, w = D.pm u)) ∧ v = Sum.inr w) } := by
    intro d hd
    have h := h32b_xD2_support D xC₁ xC₂ xD₁ hxC1_iff hxC2_iff hxD1_iff d hd
    rcases d with ⟨⟨⟨u, w⟩, b⟩, had⟩
    cases b
    · exact Or.inl ⟨u, h.1, rfl⟩
    · exact Or.inr ⟨w, h.2, rfl⟩
  refine ⟨S_D1, S_D2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f; dsimp [S_D2]
    generalize S₁ f = a; generalize S₂ f = b; generalize S_D1 f = c; revert a b c; decide
  · intro d hd
    rw [← hSD1_dv0]
    rcases hd with h0 | hz2 | ⟨u, hu, h | h⟩ | ⟨u, hu, h | h⟩
    · exact (hSD1_av _ hBD1_cover (BipReachAvoiding.refl (by
        rintro (⟨x, h1 | h1 | h1, heq⟩ | ⟨_, _, heq⟩)
        · exact (u0_ne_u1_u2_of_hasDegTwoW hdeg).1 (congrArg Subtype.val (Sum.inl.inj heq ▸ h1))
        · exact (D.hP11_av _ h1).2 (Sum.inl.inj heq).symm
        · exact (D.hP12_av _ h1).2 (Sum.inl.inj heq).symm
        · exact Sum.inl_ne_inr heq)) d_v0 d rfl h0).symm
    · exact (hSD1_av _ hBD1_cover hr1_z2 d_v0 d rfl hz2).symm
    · exact (hSD1_av _ hBD1_cover (hr1_21 u hu).1 d_v0 d rfl h).symm
    · exact (hSD1_av _ hBD1_cover (hr1_21 u hu).2 d_v0 d rfl h).symm
    · exact (hSD1_av _ hBD1_cover (hr1_22 u hu).1 d_v0 d rfl h).symm
    · exact (hSD1_av _ hBD1_cover (hr1_22 u hu).2 d_v0 d rfl h).symm
  · intro d hd
    rw [← hSD2_dv0]
    rcases hd with h0 | hz1 | hpmv1 | ⟨u, hu, h | h⟩ | ⟨u, hu, h | h⟩
    · exact (hSD2_av _ hBD2_cover (BipReachAvoiding.refl (by
        rintro (⟨x, h1 | h1 | h1, heq⟩ | ⟨_, _, heq⟩)
        · exact (u0_ne_u1_u2_of_hasDegTwoW hdeg).1 (congrArg Subtype.val (Sum.inl.inj heq ▸ h1))
        · exact (D.hP21_av _ h1).2 (Sum.inl.inj heq).symm
        · exact (D.hP22_av _ h1).2 (Sum.inl.inj heq).symm
        · exact Sum.inl_ne_inr heq)) d_v0 d rfl h0).symm
    · exact (hSD2_av _ hBD2_cover hr2_z1 d_v0 d rfl hz1).symm
    · exact (hSD2_av _ hBD2_cover hr2_pmv1 d_v0 d rfl hpmv1).symm
    · exact (hSD2_av _ hBD2_cover (hr2_11 u hu).1 d_v0 d rfl h).symm
    · exact (hSD2_av _ hBD2_cover (hr2_11 u hu).2 d_v0 d rfl h).symm
    · exact (hSD2_av _ hBD2_cover (hr2_12 u hu).1 d_v0 d rfl h).symm
    · exact (hSD2_av _ hBD2_cover (hr2_12 u hu).2 d_v0 d rfl h).symm
  · intro d hd
    apply hSD1_rev d
    by_contra hne
    have h := hd d.1.1.1 rfl
    rcases (hxD1_iff d).mp hne with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨u, hu, heq, _⟩ | ⟨u, hu, heq, _⟩
    · exact h.1 h1
    · exact h.1 h1
    · exact h.2.1 (heq ▸ hu)
    · exact h.2.2 (heq ▸ hu)
  · intro d hd
    apply hSD2_rev d
    by_contra hne
    have h := hd d.1.1.1 rfl
    rcases (h32b_xD2_support D xC₁ xC₂ xD₁ hxC1_iff hxC2_iff hxD1_iff d hne).1 with h1 | h1 | h1
    · exact h.1 h1
    · exact h.2.1 h1
    · exact h.2.2 h1
  · intro d hz1 hpmv1 h11 h12
    apply hSD1_rev d
    by_contra hne
    have hm := hBD1_cover ⟨(d.1.1, true), d.2⟩ hne
    rcases hm with ⟨_, _, h⟩ | ⟨w, hw, heq⟩
    · exact Sum.inl_ne_inr h.symm
    · have hw' : d.1.1.2 = w := Sum.inr.inj heq
      rcases hw with rfl | rfl | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · exact hpmv1 hw'
      · exact hz1 hw'
      · exact h11 u hu hw'
      · exact h12 u hu hw'
  · intro d hz2 h21 h22
    apply hSD2_rev d
    by_contra hne
    rcases (h32b_xD2_support D xC₁ xC₂ xD₁ hxC1_iff hxC2_iff hxD1_iff d hne).2 with h1 | ⟨u, hu, h1⟩ | ⟨u, hu, h1⟩
    · exact hz2 h1
    · exact h21 u hu h1
    · exact h22 u hu h1

/-- Any H32bData can be aligned (possibly after swapping P21 ↔ P22) into H32bAligned! -/
lemma h32b_initial_align {G : BipGraph U W} {u₀ u₁ u₂ c₁ c₂ : U} {w₀ : W}
    {hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂}
    (M : SphereBipMap (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂))
    (hconn : IsBipConnected (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂))
    [Nonempty ({u : U // u ≠ u₂} ⊕ {w : W // w ≠ w₀})] [Nonempty M.F]
    (D : H32bData G u₀ u₁ u₂ w₀ hdeg c₁ c₂) :
    ∃ (D₀ : H32bData G u₀ u₁ u₂ w₀ hdeg c₁ c₂) (S₁ S₂ : M.F → ZMod 2),
      H32bAligned M D₀ S₁ S₂ := by
  let H := bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂
  let v₁ : {u : U // u ≠ u₂} := ⟨u₁, hdeg.1⟩
  let v₀ : {u : U // u ≠ u₂} := ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩
  have hv10 : v₁ ≠ v₀ := fun h ↦ (u0_ne_u1_u2_of_hasDegTwoW hdeg).1 (congrArg Subtype.val h).symm
  -- Helper: given any D' and S₁ for C₁(D') with S₁(d12)=0 and S₁(d22)=0, construct S₂ and H32bAligned!
  have hBuild : ∀ (D' : H32bData G u₀ u₁ u₂ w₀ hdeg c₁ c₂) (S₁ : M.F → ZMod 2),
      (∀ d : Dart H, faceBdryMap M S₁ d.edge ≠ 0 ↔ isC1Edge D' d) →
      (∀ d : Dart H, d.1.1 = (v₁, feW D'.pm D'.z₁ D'.P12) → S₁ (M.faceOf d) = 0) →
      (∀ d : Dart H, d.1.1 = (v₁, feW D'.pm D'.z₂ D'.P22) → S₁ (M.faceOf d) = 0) →
      ∃ S₂ : M.F → ZMod 2, H32bAligned M D' S₁ S₂ := by
    intro D' S₁ hS1_iff hS1_12 hS1_22
    obtain ⟨uC1, wC1, huC1, hwC1, hpmC1, hadj1, hu01, hut1, huP21, huP11, _⟩ := h32b_C1_cycle D'
    obtain ⟨xC₁, xC₂, xD₁, hxC1_mem, hxC2_mem, hxD1_mem, hxC1_iff, hxC2_iff, hxD1_iff⟩ := h32b_cycles_exist D'
    have hS1_eq_xC1 : faceBdryMap M S₁ = xC₁ := zmod2_vec_ext (fun e ↦ by
      let d : Dart H := ⟨(e.1, false), e.2⟩; exact (hS1_iff d).trans (hxC1_iff d).symm)
    have hS1_eq_alt : faceBdryMap M S₁ = altCycleVec D'.pm D'.hpm _ (by omega) uC1 wC1 hpmC1 hadj1 :=
      zmod2_vec_ext (fun e ↦ by
        let d : Dart H := ⟨(e.1, false), e.2⟩
        exact (hS1_iff d).trans (altCycleVec_C1_iff D'.pm D'.hpm v₁ v₀ hv10 D'.z₁ D'.z₂ D'.hv0_pm D'.hv0_z1
          D'.P11 D'.P21 D'.hP11 D'.hP21
          (fun u hu ↦ ⟨(D'.hP11_av u hu).2, (D'.hP11_av u hu).1⟩)
          (fun u hu ↦ ⟨(D'.hP21_av u hu).2, (D'.hP21_av u hu).1⟩) D'.h11_21
          uC1 wC1 huC1 hwC1 hpmC1 hadj1 hu01 hut1 huP21 huP11 d).symm)
    let d_v0 : Dart H := ⟨((v₀, D'.z₁), false), D'.hv0_z1⟩
    obtain ⟨hS1_rev, hS1_flip, hS1_av⟩ := cycle_S_props M hconn xC₁ S₁ hS1_eq_xC1
    have hd_v0_on : xC₁ d_v0.edge ≠ 0 := (hxC1_iff d_v0).mpr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
    have hex_f1 : ∃ f_in : M.F, (f_in = M.faceOf d_v0 ∨ f_in = M.faceOf (Dart.rev d_v0)) ∧ S₁ f_in = 1 := by
      have hf := hS1_flip d_v0 hd_v0_on
      by_cases h : S₁ (M.faceOf d_v0) = 1
      · exact ⟨M.faceOf d_v0, Or.inl rfl, h⟩
      · refine ⟨M.faceOf (Dart.rev d_v0), Or.inr rfl, ?_⟩
        generalize S₁ (M.faceOf d_v0) = a at h hf; generalize S₁ (M.faceOf (Dart.rev d_v0)) = b at hf ⊢
        revert a b h hf; decide
    rcases hex_f1 with ⟨f_in, hf_in_case, hf_in_1⟩
    -- Build S_{D₁} normalized 0 at f_in
    obtain ⟨SD1_0, hSD1_0, _, _⟩ := sphereBipMap_cycle_separates M hconn xD₁ hxD1_mem
    let S_D1 : M.F → ZMod 2 := fun f ↦ SD1_0 f + SD1_0 f_in
    have hSD1_bdry : faceBdryMap M S_D1 = xD₁ := by
      ext e; change (SD1_0 _ + SD1_0 f_in) + (SD1_0 _ + SD1_0 f_in) = xD₁ e
      have hc : ∀ a b c : ZMod 2, (a + c) + (b + c) = a + b := by decide
      rw [hc]; exact congrFun hSD1_0 e
    have hSD1_fin : S_D1 f_in = 0 := zmod2_add_self _
    -- Build S_{D₂} normalized 0 at f_in
    let xD₂ := xC₁ + xC₂ + xD₁
    have hxD2_mem : xD₂ ∈ CycleSpace H := Submodule.add_mem _ (Submodule.add_mem _ hxC1_mem hxC2_mem) hxD1_mem
    obtain ⟨SD2_0, hSD2_0, _, _⟩ := sphereBipMap_cycle_separates M hconn xD₂ hxD2_mem
    let S_D2 : M.F → ZMod 2 := fun f ↦ SD2_0 f + SD2_0 f_in
    have hSD2_bdry : faceBdryMap M S_D2 = xD₂ := by
      ext e; change (SD2_0 _ + SD2_0 f_in) + (SD2_0 _ + SD2_0 f_in) = xD₂ e
      have hc : ∀ a b c : ZMod 2, (a + c) + (b + c) = a + b := by decide
      rw [hc]; exact congrFun hSD2_0 e
    have hSD2_fin : S_D2 f_in = 0 := zmod2_add_self _
    -- Show P12 and P22 have S₁ = 0 on all their internal vertices!
    let BC1 : Set ({u : U // u ≠ u₂} ⊕ {w : W // w ≠ w₀}) :=
      { v | (∃ u, (u = v₁ ∨ u = v₀ ∨ u ∈ D'.P11 ∨ u ∈ D'.P21) ∧ v = Sum.inl u) ∨
            (∃ w, (w = D'.pm v₁ ∨ w = D'.z₂ ∨ w = D'.z₁ ∨ (∃ u ∈ D'.P11, w = D'.pm u) ∨ (∃ u ∈ D'.P21, w = D'.pm u)) ∧ v = Sum.inr w) }
    have hBC1_cover : ∀ d : Dart H, xC₁ d.edge ≠ 0 → d.tail ∈ BC1 := by
      intro d hd; rcases d with ⟨⟨⟨u, w⟩, b⟩, had⟩
      have h := (hxC1_iff ⟨((u, w), b), had⟩).mp hd
      cases b
      · left; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨x, hx, heq, _⟩ | ⟨x, hx, heq, _⟩
        · exact ⟨v₁, Or.inl rfl, rfl⟩
        · exact ⟨v₀, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨x, Or.inr (Or.inr (Or.inl hx)), congrArg Sum.inl heq⟩
        · exact ⟨x, Or.inr (Or.inr (Or.inr hx)), congrArg Sum.inl heq⟩
      · right; rcases h with ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨x, hx, _, rfl | ⟨i, hi, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩⟩ | ⟨x, hx, _, rfl | ⟨i, hi, _, ⟨_, rfl⟩ | ⟨hlt, rfl⟩⟩⟩
        · exact ⟨D'.pm v₁, Or.inl rfl, rfl⟩
        · by_cases hp21 : D'.P21.length = 0
          · have hfe : feW D'.pm D'.z₂ D'.P21 = D'.z₂ := feW_eq_nil _ _ _ hp21
            exact ⟨D'.z₂, Or.inr (Or.inl rfl), by simp [Dart.tail, hfe]⟩
          · have hpos : 0 < D'.P21.length := by omega
            have hfe : feW D'.pm D'.z₂ D'.P21 = D'.pm (D'.P21[0]'hpos) := feW_eq_head _ _ _ hpos
            exact ⟨D'.pm (D'.P21[0]'hpos), Or.inr (Or.inr (Or.inr (Or.inr ⟨_, List.getElem_mem hpos, rfl⟩))), by simp [Dart.tail, hfe]⟩
        · exact ⟨D'.z₂, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨D'.z₁, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
        · exact ⟨D'.pm x, Or.inr (Or.inr (Or.inr (Or.inl ⟨x, hx, rfl⟩))), rfl⟩
        · exact ⟨D'.pm v₁, Or.inl rfl, rfl⟩
        · exact ⟨D'.pm (D'.P11[i - 1]'(by omega)), Or.inr (Or.inr (Or.inr (Or.inl ⟨_, List.getElem_mem _, rfl⟩))), rfl⟩
        · exact ⟨D'.pm x, Or.inr (Or.inr (Or.inr (Or.inr ⟨x, hx, rfl⟩))), rfl⟩
        · exact ⟨D'.z₂, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨D'.pm (D'.P21[i + 1]'hlt), Or.inr (Or.inr (Or.inr (Or.inr ⟨_, List.getElem_mem _, rfl⟩))), rfl⟩
    let d12 : Dart H := ⟨((v₁, feW D'.pm D'.z₁ D'.P12), false), altChain_feW_adj D'.hP12⟩
    let d22 : Dart H := ⟨((v₁, feW D'.pm D'.z₂ D'.P22), false), altChain_feW_adj D'.hP22⟩
    have hfe_dis := h32b_feW_distinct D'
    have hd12_off : xC₁ d12.edge = 0 := by
      by_contra hne
      rcases (hxC1_iff d12).mp hne with ⟨_, h1 | h1⟩ | ⟨h0, _⟩ | ⟨u, hu, heq, _⟩ | ⟨u, hu, heq, _⟩
      · exact D'.he1 h1.symm
      · exact hfe_dis.2.2.1 h1
      · exact hv10 h0
      · exact (D'.hP11_av u hu).1 heq.symm
      · exact (D'.hP21_av u hu).1 heq.symm
    have hd22_off : xC₁ d22.edge = 0 := by
      by_contra hne
      rcases (hxC1_iff d22).mp hne with ⟨_, h1 | h1⟩ | ⟨h0, _⟩ | ⟨u, hu, heq, _⟩ | ⟨u, hu, heq, _⟩
      · exact hfe_dis.2.1 h1.symm
      · exact D'.he2 h1.symm
      · exact hv10 h0
      · exact (D'.hP11_av u hu).1 heq.symm
      · exact (D'.hP21_av u hu).1 heq.symm
    have hP12_S1_0 : ∀ u ∈ D'.P12, ∀ d : Dart H, d.tail = Sum.inl u → S₁ (M.faceOf d) = 0 := by
      have h := (altChain_first_dart_side_eq M hconn D'.pm D'.hpm v₁ D'.z₁ D'.P12 D'.hP12 xC₁ S₁ hS1_eq_xC1 BC1 hBC1_cover
        (fun u hu ↦ ⟨by
          rintro (⟨x, h1 | h1 | h1 | h1, heq⟩ | ⟨_, _, heq⟩)
          · exact (D'.hP12_av u hu).1 ((Sum.inl.inj heq).trans h1)
          · exact (D'.hP12_av u hu).2 ((Sum.inl.inj heq).trans h1)
          · exact D'.h11_12 x h1 ((Sum.inl.inj heq) ▸ hu)
          · exact D'.h12_21 u hu ((Sum.inl.inj heq) ▸ h1)
          · exact Sum.inl_ne_inr heq, by
          rintro (⟨_, _, heq⟩ | ⟨w, h1 | h1 | h1 | ⟨x, hx, h1⟩ | ⟨x, hx, h1⟩, heq⟩)
          · exact Sum.inr_ne_inl heq
          · exact (D'.hP12_av u hu).1 (D'.pm.injective ((Sum.inr.inj heq).trans h1))
          · exact (D'.hP12_av u hu).2 (D'.pm.injective (((Sum.inr.inj heq).trans h1).trans D'.hv0_pm.symm))
          · have hzu : D'.pm u = D'.z₁ := (Sum.inr.inj heq).trans h1
            by_cases hp11 : D'.P11.length = 0
            · exact (D'.hP12_av u hu).1 (D'.pm.injective (hzu.trans (D'.hP11.empty_eq hp11).symm))
            · exact D'.h11_12 _ (List.getElem_mem (show D'.P11.length - 1 < D'.P11.length by omega))
                (D'.pm.injective (hzu.trans (D'.hP11.last_eq (by omega)).symm) ▸ hu)
          · exact D'.h11_12 x hx (D'.pm.injective ((Sum.inr.inj heq).trans h1) ▸ hu)
          · exact D'.h12_21 u hu (D'.pm.injective ((Sum.inr.inj heq).trans h1) ▸ hx)⟩) d12 rfl hd12_off).1
      intro u hu d hd; rw [h u hu d hd]; exact hS1_12 d12 rfl
    have hP22_S1_0 : ∀ u ∈ D'.P22, ∀ d : Dart H, d.tail = Sum.inl u → S₁ (M.faceOf d) = 0 := by
      have h := (altChain_first_dart_side_eq M hconn D'.pm D'.hpm v₁ D'.z₂ D'.P22 D'.hP22 xC₁ S₁ hS1_eq_xC1 BC1 hBC1_cover
        (fun u hu ↦ ⟨by
          rintro (⟨x, h1 | h1 | h1 | h1, heq⟩ | ⟨_, _, heq⟩)
          · exact (D'.hP22_av u hu).1 ((Sum.inl.inj heq).trans h1)
          · exact (D'.hP22_av u hu).2 ((Sum.inl.inj heq).trans h1)
          · exact D'.h11_22 x h1 ((Sum.inl.inj heq) ▸ hu)
          · exact D'.h21_22 x h1 ((Sum.inl.inj heq) ▸ hu)
          · exact Sum.inl_ne_inr heq, by
          rintro (⟨_, _, heq⟩ | ⟨w, h1 | h1 | h1 | ⟨x, hx, h1⟩ | ⟨x, hx, h1⟩, heq⟩)
          · exact Sum.inr_ne_inl heq
          · exact (D'.hP22_av u hu).1 (D'.pm.injective ((Sum.inr.inj heq).trans h1))
          · exact (D'.hP22_av u hu).2 (D'.pm.injective (((Sum.inr.inj heq).trans h1).trans D'.hv0_pm.symm))
          · have hzu : D'.pm u = D'.z₁ := (Sum.inr.inj heq).trans h1
            by_cases hp11 : D'.P11.length = 0
            · exact (D'.hP22_av u hu).1 (D'.pm.injective (hzu.trans (D'.hP11.empty_eq hp11).symm))
            · exact D'.h11_22 _ (List.getElem_mem (show D'.P11.length - 1 < D'.P11.length by omega))
                (D'.pm.injective (hzu.trans (D'.hP11.last_eq (by omega)).symm) ▸ hu)
          · exact D'.h11_22 x hx (D'.pm.injective ((Sum.inr.inj heq).trans h1) ▸ hu)
          · exact D'.h21_22 x hx (D'.pm.injective ((Sum.inr.inj heq).trans h1) ▸ hu)⟩) d22 rfl hd22_off).1
      intro u hu d hd; rw [h u hu d hd]; exact hS1_22 d22 rfl
    -- Apply side_zero_on_other_side to S_D1 and S_D2 on side 1 of C₁!
    have hSD1_zero : ∀ f : M.F, S₁ f = 1 → S_D1 f = 0 :=
      side_zero_on_other_side M hconn D'.pm D'.hpm _ (by omega) uC1 wC1 huC1 hwC1 hpmC1 hadj1
        S₁ S_D1 hS1_eq_alt 1 f_in (M.faceOf d12) hf_in_1 hSD1_fin
        (by rw [hS1_12 d12 rfl]; decide) (by
          intro d h1 h2; rw [hSD1_bdry]
          by_contra hne
          have hC1_0 : xC₁ d.edge = 0 := by
            rw [← hS1_eq_xC1, faceBdryMap_dart_eq, h1, h2]; decide
          rcases (hxD1_iff d).mp hne with ⟨hu, hw⟩ | ⟨hu, hw⟩ | ⟨u, hu, heq, hrest⟩ | ⟨u, hu, heq, _⟩
          · exact (hxC1_iff d).mpr (Or.inl ⟨hu, Or.inl hw⟩) hC1_0
          · have : S₁ (M.faceOf d) = 0 := hS1_12 d (Prod.ext hu hw)
            rw [h1] at this; exact absurd this (by decide)
          · exact (hxC1_iff d).mpr (Or.inr (Or.inr (Or.inl ⟨u, hu, heq, hrest⟩))) hC1_0
          · let d' : Dart H := ⟨(d.1.1, false), d.2⟩
            have h0 : S₁ (M.faceOf d') = 0 := hP12_S1_0 u hu d' (by simp [d', Dart.tail, heq])
            cases hb : d.1.2 with
            | false =>
              have : d = d' := by rcases d with ⟨⟨e, b⟩, h⟩; cases hb; rfl
              rw [this, h0] at h1; exact absurd h1 (by decide)
            | true =>
              have : Dart.rev d = d' := by rcases d with ⟨⟨e, b⟩, h⟩; cases hb; rfl
              rw [this, h0] at h2; exact absurd h2 (by decide))
    have hSD2_zero : ∀ f : M.F, S₁ f = 1 → S_D2 f = 0 :=
      side_zero_on_other_side M hconn D'.pm D'.hpm _ (by omega) uC1 wC1 huC1 hwC1 hpmC1 hadj1
        S₁ S_D2 hS1_eq_alt 1 f_in (M.faceOf d22) hf_in_1 hSD2_fin
        (by rw [hS1_22 d22 rfl]; decide) (by
          intro d h1 h2; rw [hSD2_bdry]
          by_contra hne
          have hC1_0 : xC₁ d.edge = 0 := by
            rw [← hS1_eq_xC1, faceBdryMap_dart_eq, h1, h2]; decide
          have hsupp := h32b_xD2_support D' xC₁ xC₂ xD₁ hxC1_iff hxC2_iff hxD1_iff d hne
          rcases hsupp.1 with hu1 | hu21 | hu22
          · -- d.1.1.1 = v₁, not on C₁, and on xD₂ so must be (v₁, feW P22)!
            have hC2_ne : xC₂ d.edge ≠ 0 := by
              have hD1_0 : xD₁ d.edge = 0 := by
                by_contra h3
                rcases (hxD1_iff d).mp h3 with ⟨_, hw⟩ | ⟨_, hw⟩ | ⟨u, hu, heq, _⟩ | ⟨u, hu, heq, _⟩
                · exact (hxC1_iff d).mpr (Or.inl ⟨hu1, Or.inl hw⟩) hC1_0
                · have : S₁ (M.faceOf d) = 0 := hS1_12 d (Prod.ext hu1 hw)
                  rw [h1] at this; exact absurd this (by decide)
                · exact (D'.hP11_av u hu).1 (heq.symm.trans hu1)
                · exact (D'.hP12_av u hu).1 (heq.symm.trans hu1)
              intro h2_0; apply hne; change xC₁ d.edge + xC₂ d.edge + xD₁ d.edge = 0; simp [hC1_0, h2_0, hD1_0]
            rcases (hxC2_iff d).mp hC2_ne with ⟨_, hw | hw⟩ | ⟨h0, _⟩ | ⟨u, hu, heq, _⟩ | ⟨u, hu, heq, _⟩
            · have : S₁ (M.faceOf d) = 0 := hS1_12 d (Prod.ext hu1 hw); rw [h1] at this; exact absurd this (by decide)
            · have : S₁ (M.faceOf d) = 0 := hS1_22 d (Prod.ext hu1 hw); rw [h1] at this; exact absurd this (by decide)
            · exact hv10 (hu1.symm.trans h0)
            · exact (D'.hP12_av u hu).1 (heq.symm.trans hu1)
            · exact (D'.hP22_av u hu).1 (heq.symm.trans hu1)
          · -- d.1.1.1 ∈ P21: cannot be on xC₂ or xD₁, so must be on xC₁, contradicting hC1_0!
            have hC2_0 : xC₂ d.edge = 0 := by
              by_contra h; rcases (hxC2_iff d).mp h with ⟨h1', _⟩ | ⟨h0, _⟩ | ⟨u, hu, heq, _⟩ | ⟨u, hu, heq, _⟩
              · exact (D'.hP21_av _ hu21).1 h1'
              · exact (D'.hP21_av _ hu21).2 h0
              · exact D'.h12_21 u hu (heq ▸ hu21)
              · exact D'.h21_22 _ hu21 (heq ▸ hu)
            have hD1_0 : xD₁ d.edge = 0 := by
              by_contra h; rcases (hxD1_iff d).mp h with ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨u, hu, heq, _⟩ | ⟨u, hu, heq, _⟩
              · exact (D'.hP21_av _ hu21).1 h1'
              · exact (D'.hP21_av _ hu21).1 h1'
              · exact D'.h11_21 u hu (heq ▸ hu21)
              · exact D'.h12_21 u hu (heq ▸ hu21)
            apply hne; change xC₁ d.edge + xC₂ d.edge + xD₁ d.edge = 0; simp [hC1_0, hC2_0, hD1_0]
          · -- d.1.1.1 ∈ P22: S₁ = 0 on d's U-tail!
            let d' : Dart H := ⟨(d.1.1, false), d.2⟩
            have h0 : S₁ (M.faceOf d') = 0 := hP22_S1_0 _ hu22 d' (by simp [d', Dart.tail])
            cases hb : d.1.2 with
            | false =>
              have : d = d' := by rcases d with ⟨⟨e, b⟩, h⟩; cases hb; rfl
              rw [this, h0] at h1; exact absurd h1 (by decide)
            | true =>
              have : Dart.rev d = d' := by rcases d with ⟨⟨e, b⟩, h⟩; cases hb; rfl
              rw [this, h0] at h2; exact absurd h2 (by decide))
    let S₂ : M.F → ZMod 2 := fun f ↦ 1 + S₁ f + S_D1 f + S_D2 f
    have hS2_bdry : faceBdryMap M S₂ = xC₂ := by
      ext e
      have h1 := congrFun hS1_eq_xC1 e; have h2 := congrFun hSD1_bdry e; have h3 := congrFun hSD2_bdry e
      change (1 + S₁ _ + S_D1 _ + S_D2 _) + (1 + S₁ _ + S_D1 _ + S_D2 _) = xC₂ e
      have hsum : (1 + S₁ (M.faceOf ⟨(e.1, false), e.2⟩) + S_D1 (M.faceOf ⟨(e.1, false), e.2⟩) + S_D2 (M.faceOf ⟨(e.1, false), e.2⟩)) +
          (1 + S₁ (M.faceOf ⟨(e.1, true), e.2⟩) + S_D1 (M.faceOf ⟨(e.1, true), e.2⟩) + S_D2 (M.faceOf ⟨(e.1, true), e.2⟩)) =
          faceBdryMap M S₁ e + faceBdryMap M S_D1 e + faceBdryMap M S_D2 e := by
        change _ = (S₁ _ + S₁ _) + (S_D1 _ + S_D1 _) + (S_D2 _ + S_D2 _)
        generalize S₁ (M.faceOf ⟨(e.1, false), e.2⟩) = a₁; generalize S₁ (M.faceOf ⟨(e.1, true), e.2⟩) = b₁
        generalize S_D1 (M.faceOf ⟨(e.1, false), e.2⟩) = a₂; generalize S_D1 (M.faceOf ⟨(e.1, true), e.2⟩) = b₂
        generalize S_D2 (M.faceOf ⟨(e.1, false), e.2⟩) = a₃; generalize S_D2 (M.faceOf ⟨(e.1, true), e.2⟩) = b₃
        revert a₁ b₁ a₂ b₂ a₃ b₃; decide
      rw [hsum, h1, h2, h3]
      change xC₁ e + xD₁ e + (xC₁ e + xC₂ e + xD₁ e) = xC₂ e
      generalize xC₁ e = a; generalize xC₂ e = b; generalize xD₁ e = c; revert a b c; decide
    have hdisj : ∀ f : M.F, S₁ f = 1 → S₂ f = 0 := fun f hf ↦ by
      dsimp [S₂]; rw [hf, hSD1_zero f hf, hSD2_zero f hf]; decide
    obtain ⟨hS2_rev, _, _⟩ := cycle_S_props M hconn xC₂ S₂ hS2_bdry
    refine ⟨S₂, ⟨hS1_iff, fun d ↦ by rw [hS2_bdry]; exact hxC2_iff d, hS1_12, hS1_22, ?_, ?_, hdisj⟩⟩
    · intro d hd
      have h1 : xC₁ d.edge ≠ 0 := (hxC1_iff d).mpr (Or.inl ⟨(Prod.mk.inj hd).1, Or.inl (Prod.mk.inj hd).2⟩)
      have h2 : xC₂ d.edge = 0 := by
        by_contra hne
        rcases (hxC2_iff d).mp hne with ⟨_, hw | hw⟩ | ⟨h0, _⟩ | ⟨u, hu, heq, _⟩ | ⟨u, hu, heq, _⟩
        · exact D'.he1 ((Prod.mk.inj hd).2.symm.trans hw)
        · exact hfe_dis.2.1 ((Prod.mk.inj hd).2.symm.trans hw)
        · exact hv10 ((Prod.mk.inj hd).1.symm.trans h0)
        · exact (D'.hP12_av u hu).1 (heq.symm.trans (Prod.mk.inj hd).1)
        · exact (D'.hP22_av u hu).1 (heq.symm.trans (Prod.mk.inj hd).1)
      have hf1 := hS1_flip d h1
      by_cases hs : S₁ (M.faceOf d) = 1
      · exact hdisj _ hs
      · rw [hS2_rev d h2]; apply hdisj
        generalize S₁ (M.faceOf d) = a at hs hf1; generalize S₁ (M.faceOf (Dart.rev d)) = b at hf1 ⊢
        revert a b hs hf1; decide
    · intro d hd
      have h1 : xC₁ d.edge ≠ 0 := (hxC1_iff d).mpr (Or.inl ⟨(Prod.mk.inj hd).1, Or.inr (Prod.mk.inj hd).2⟩)
      have h2 : xC₂ d.edge = 0 := by
        by_contra hne
        rcases (hxC2_iff d).mp hne with ⟨_, hw | hw⟩ | ⟨h0, _⟩ | ⟨u, hu, heq, _⟩ | ⟨u, hu, heq, _⟩
        · exact hfe_dis.2.2.1 (hw.symm.trans (Prod.mk.inj hd).2)
        · exact D'.he2 ((Prod.mk.inj hd).2.symm.trans hw)
        · exact hv10 ((Prod.mk.inj hd).1.symm.trans h0)
        · exact (D'.hP12_av u hu).1 (heq.symm.trans (Prod.mk.inj hd).1)
        · exact (D'.hP22_av u hu).1 (heq.symm.trans (Prod.mk.inj hd).1)
      have hf1 := hS1_flip d h1
      by_cases hs : S₁ (M.faceOf d) = 1
      · exact hdisj _ hs
      · rw [hS2_rev d h2]; apply hdisj
        generalize S₁ (M.faceOf d) = a at hs hf1; generalize S₁ (M.faceOf (Dart.rev d)) = b at hf1 ⊢
        revert a b hs hf1; decide
  -- Now align D (or D.swapP2)!
  obtain ⟨uC1, wC1, huC1, hwC1, hpmC1, hadj1, hu01, hut1, huP21, huP11, _⟩ := h32b_C1_cycle D
  obtain ⟨xC₁, xC₂, xD₁, hxC1_mem, hxC2_mem, hxD1_mem, hxC1_iff, hxC2_iff, hxD1_iff⟩ := h32b_cycles_exist D
  obtain ⟨S1_0, hS1_0, _, _⟩ := sphereBipMap_cycle_separates M hconn xC₁ hxC1_mem
  let d12 : Dart H := ⟨((v₁, feW D.pm D.z₁ D.P12), false), altChain_feW_adj D.hP12⟩
  let d22 : Dart H := ⟨((v₁, feW D.pm D.z₂ D.P22), false), altChain_feW_adj D.hP22⟩
  let S₁ : M.F → ZMod 2 := fun f ↦ S1_0 f + S1_0 (M.faceOf d22)
  have hS1_bdry : faceBdryMap M S₁ = xC₁ := by
    ext e; change (S1_0 _ + S1_0 (M.faceOf d22)) + (S1_0 _ + S1_0 (M.faceOf d22)) = xC₁ e
    have hc : ∀ a b c : ZMod 2, (a + c) + (b + c) = a + b := by decide
    rw [hc]; exact congrFun hS1_0 e
  have hS1_d22_0 : S₁ (M.faceOf d22) = 0 := zmod2_add_self _
  obtain ⟨hS1_rev, hS1_flip, _⟩ := cycle_S_props M hconn xC₁ S₁ hS1_bdry
  have hfe_dis := h32b_feW_distinct D
  have hd22_off : xC₁ d22.edge = 0 := by
    by_contra hne; rcases (hxC1_iff d22).mp hne with ⟨_, h1 | h1⟩ | ⟨h0, _⟩ | ⟨u, hu, heq, _⟩ | ⟨u, hu, heq, _⟩
    · exact hfe_dis.2.1 h1.symm
    · exact D.he2 h1.symm
    · exact hv10 h0
    · exact (D.hP11_av u hu).1 heq.symm
    · exact (D.hP21_av u hu).1 heq.symm
  have hd12_off : xC₁ d12.edge = 0 := by
    by_contra hne; rcases (hxC1_iff d12).mp hne with ⟨_, h1 | h1⟩ | ⟨h0, _⟩ | ⟨u, hu, heq, _⟩ | ⟨u, hu, heq, _⟩
    · exact D.he1 h1.symm
    · exact hfe_dis.2.2.1 h1
    · exact hv10 h0
    · exact (D.hP11_av u hu).1 heq.symm
    · exact (D.hP21_av u hu).1 heq.symm
  have hS1_all22 : ∀ d : Dart H, d.1.1 = (v₁, feW D.pm D.z₂ D.P22) → S₁ (M.faceOf d) = 0 := by
    intro d hd
    cases hb : d.1.2 with
    | false =>
      have hdeq : d = d22 := Subtype.ext (Prod.ext hd hb)
      rw [hdeq]; exact hS1_d22_0
    | true =>
      have hdeq : Dart.rev d = d22 := Subtype.ext (Prod.ext hd (by simp [Dart.rev, hb, d22]))
      have hoff : xC₁ d.edge = 0 := by have : d.edge = (Dart.rev d).edge := rfl; rw [this, hdeq]; exact hd22_off
      rw [hS1_rev d hoff, hdeq]; exact hS1_d22_0
  by_cases h12_0 : S₁ (M.faceOf d12) = 0
  · have hS1_all12 : ∀ d : Dart H, d.1.1 = (v₁, feW D.pm D.z₁ D.P12) → S₁ (M.faceOf d) = 0 := by
      intro d hd
      cases hb : d.1.2 with
      | false =>
        have hdeq : d = d12 := Subtype.ext (Prod.ext hd hb)
        rw [hdeq]; exact h12_0
      | true =>
        have hdeq : Dart.rev d = d12 := Subtype.ext (Prod.ext hd (by simp [Dart.rev, hb, d12]))
        have hoff : xC₁ d.edge = 0 := by have : d.edge = (Dart.rev d).edge := rfl; rw [this, hdeq]; exact hd12_off
        rw [hS1_rev d hoff, hdeq]; exact h12_0
    obtain ⟨S₂, hal⟩ := hBuild D S₁ (fun d ↦ by rw [hS1_bdry]; exact hxC1_iff d) hS1_all12 hS1_all22
    exact ⟨D, S₁, S₂, hal⟩
  · -- S₁ (M.faceOf d12) = 1: swap P21 ↔ P22 and take S₁' = S₁ + S_{D₂} + 1!
    have h12_1 : S₁ (M.faceOf d12) = 1 := by generalize S₁ (M.faceOf d12) = a at h12_0 ⊢; revert a h12_0; decide
    let xD₂ := xC₁ + xC₂ + xD₁
    have hxD2_mem : xD₂ ∈ CycleSpace H := Submodule.add_mem _ (Submodule.add_mem _ hxC1_mem hxC2_mem) hxD1_mem
    obtain ⟨SD2_0, hSD2_0, _, _⟩ := sphereBipMap_cycle_separates M hconn xD₂ hxD2_mem
    let d_v0 : Dart H := ⟨((v₀, D.z₁), false), D.hv0_z1⟩
    let S_D2 : M.F → ZMod 2 := fun f ↦ SD2_0 f + SD2_0 (M.faceOf d_v0)
    have hSD2_bdry : faceBdryMap M S_D2 = xD₂ := by
      ext e; change (SD2_0 _ + SD2_0 (M.faceOf d_v0)) + (SD2_0 _ + SD2_0 (M.faceOf d_v0)) = xD₂ e
      have hc : ∀ a b c : ZMod 2, (a + c) + (b + c) = a + b := by decide
      rw [hc]; exact congrFun hSD2_0 e
    have hSD2_dv0 : S_D2 (M.faceOf d_v0) = 0 := zmod2_add_self _
    obtain ⟨hSD2_rev, _, hSD2_av⟩ := cycle_S_props M hconn xD₂ S_D2 hSD2_bdry
    -- S_D2 = 0 on both faces of d_v0, so pick f_in on d_v0 with S₁ f_in = 1 and S_D2 f_in = 0!
    have hd_v0_off_D2 : xD₂ d_v0.edge = 0 := by
      by_contra hne
      rcases (h32b_xD2_support D xC₁ xC₂ xD₁ hxC1_iff hxC2_iff hxD1_iff d_v0 hne).1 with h1 | h1 | h1
      · exact hv10 h1.symm
      · exact (D.hP21_av _ h1).2 rfl
      · exact (D.hP22_av _ h1).2 rfl
    have hex_f1 : ∃ f_in : M.F, S₁ f_in = 1 ∧ S_D2 f_in = 0 := by
      have hf := hS1_flip d_v0 ((hxC1_iff d_v0).mpr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)))
      by_cases h : S₁ (M.faceOf d_v0) = 1
      · exact ⟨M.faceOf d_v0, h, hSD2_dv0⟩
      · refine ⟨M.faceOf (Dart.rev d_v0), ?_, by rw [← hSD2_rev d_v0 hd_v0_off_D2]; exact hSD2_dv0⟩
        generalize S₁ (M.faceOf d_v0) = a at h hf; generalize S₁ (M.faceOf (Dart.rev d_v0)) = b at hf ⊢
        revert a b h hf; decide
    rcases hex_f1 with ⟨f_in, hf_in_1, hf_in_D2⟩
    -- S_D2 = 0 on d12 (reaches d_v0 avoiding D₂)!
    have hSD2_d12 : S_D2 (M.faceOf d12) = 0 := by
      obtain ⟨hr2_z1, _, _, hr2_12⟩ := h32b_reach_avoid_D2 D
      have hBD2_cover : ∀ d : Dart H, xD₂ d.edge ≠ 0 →
          d.tail ∈ { v | (∃ u, (u = v₁ ∨ u ∈ D.P21 ∨ u ∈ D.P22) ∧ v = Sum.inl u) ∨
            (∃ w, (w = D.z₂ ∨ (∃ u ∈ D.P21, w = D.pm u) ∨ (∃ u ∈ D.P22, w = D.pm u)) ∧ v = Sum.inr w) } := by
        intro d hd; have h := h32b_xD2_support D xC₁ xC₂ xD₁ hxC1_iff hxC2_iff hxD1_iff d hd
        rcases d with ⟨⟨⟨u, w⟩, b⟩, had⟩; cases b; exact Or.inl ⟨u, h.1, rfl⟩; exact Or.inr ⟨w, h.2, rfl⟩
      have hd12_off_D2 : xD₂ d12.edge = 0 := by
        by_contra hne
        rcases (h32b_xD2_support D xC₁ xC₂ xD₁ hxC1_iff hxC2_iff hxD1_iff d12 hne).2 with hw | ⟨u, hu, hw⟩ | ⟨u, hu, hw⟩
        · cases h12 : D.P12 with
          | nil => exact D.hz12 (by simpa [d12, feW, h12] using hw)
          | cons x xs =>
            have hwx : D.pm x = D.z₂ := by simpa [d12, feW, h12] using hw
            exact (D.hP12_av x (by simp [h12])).2 (D.pm.injective (hwx.trans D.hv0_pm.symm))
        · cases h12 : D.P12 with
          | nil =>
            have hzu : D.z₁ = D.pm u := by simpa [d12, feW, h12] using hw
            by_cases hp11 : D.P11.length = 0
            · exact (D.hP21_av u hu).1 (D.pm.injective (hzu.symm.trans (D.hP11.empty_eq hp11).symm))
            · exact D.h11_21 _ (List.getElem_mem (show D.P11.length - 1 < D.P11.length by omega))
                (D.pm.injective ((D.hP11.last_eq (by omega)).trans hzu) ▸ hu)
          | cons x xs => exact D.h12_21 x (by simp [h12]) (D.pm.injective (by simpa [d12, feW, h12] using hw) ▸ hu)
        · cases h12 : D.P12 with
          | nil =>
            have hzu : D.z₁ = D.pm u := by simpa [d12, feW, h12] using hw
            by_cases hp11 : D.P11.length = 0
            · exact (D.hP22_av u hu).1 (D.pm.injective (hzu.symm.trans (D.hP11.empty_eq hp11).symm))
            · exact D.h11_22 _ (List.getElem_mem (show D.P11.length - 1 < D.P11.length by omega))
                (D.pm.injective ((D.hP11.last_eq (by omega)).trans hzu) ▸ hu)
          | cons x xs => exact D.h12_22 x (by simp [h12]) (D.pm.injective (by simpa [d12, feW, h12] using hw) ▸ hu)
      rw [hSD2_rev d12 hd12_off_D2, ← hSD2_dv0]
      cases h12 : D.P12 with
      | nil =>
        exact (hSD2_av _ hBD2_cover hr2_z1 d_v0 (Dart.rev d12) rfl (by simp [Dart.rev, Dart.tail, d12, feW, h12])).symm
      | cons x xs =>
        exact (hSD2_av _ hBD2_cover (hr2_12 x (by simp [h12])).2 d_v0 (Dart.rev d12) rfl (by simp [Dart.rev, Dart.tail, d12, feW, h12])).symm
    -- Show ∀ f, S₁ f = 1 → S_D2 f = 0 via side_zero_on_other_side on C₁!
    have hS1_eq_alt : faceBdryMap M S₁ = altCycleVec D.pm D.hpm _ (by omega) uC1 wC1 hpmC1 hadj1 :=
      zmod2_vec_ext (fun e ↦ by
        let d : Dart H := ⟨(e.1, false), e.2⟩
        rw [hS1_bdry]; exact (hxC1_iff d).trans (altCycleVec_C1_iff D.pm D.hpm v₁ v₀ hv10 D.z₁ D.z₂ D.hv0_pm D.hv0_z1
          D.P11 D.P21 D.hP11 D.hP21
          (fun u hu ↦ ⟨(D.hP11_av u hu).2, (D.hP11_av u hu).1⟩)
          (fun u hu ↦ ⟨(D.hP21_av u hu).2, (D.hP21_av u hu).1⟩) D.h11_21
          uC1 wC1 huC1 hwC1 hpmC1 hadj1 hu01 hut1 huP21 huP11 d).symm)
    let BC1 : Set ({u : U // u ≠ u₂} ⊕ {w : W // w ≠ w₀}) :=
      { v | (∃ u, (u = v₁ ∨ u = v₀ ∨ u ∈ D.P11 ∨ u ∈ D.P21) ∧ v = Sum.inl u) ∨
            (∃ w, (w = D.pm v₁ ∨ w = D.z₂ ∨ w = D.z₁ ∨ (∃ u ∈ D.P11, w = D.pm u) ∨ (∃ u ∈ D.P21, w = D.pm u)) ∧ v = Sum.inr w) }
    have hBC1_cover : ∀ d : Dart H, xC₁ d.edge ≠ 0 → d.tail ∈ BC1 := by
      intro d hd; rcases d with ⟨⟨⟨u, w⟩, b⟩, had⟩
      have h := (hxC1_iff ⟨((u, w), b), had⟩).mp hd
      cases b
      · left; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨x, hx, heq, _⟩ | ⟨x, hx, heq, _⟩
        · exact ⟨v₁, Or.inl rfl, rfl⟩
        · exact ⟨v₀, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨x, Or.inr (Or.inr (Or.inl hx)), congrArg Sum.inl heq⟩
        · exact ⟨x, Or.inr (Or.inr (Or.inr hx)), congrArg Sum.inl heq⟩
      · right; rcases h with ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨x, hx, _, rfl | ⟨i, hi, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩⟩ | ⟨x, hx, _, rfl | ⟨i, hi, _, ⟨_, rfl⟩ | ⟨hlt, rfl⟩⟩⟩
        · exact ⟨D.pm v₁, Or.inl rfl, rfl⟩
        · by_cases hp21 : D.P21.length = 0
          · have hfe : feW D.pm D.z₂ D.P21 = D.z₂ := feW_eq_nil _ _ _ hp21
            exact ⟨D.z₂, Or.inr (Or.inl rfl), by simp [Dart.tail, hfe]⟩
          · have hpos : 0 < D.P21.length := by omega
            have hfe : feW D.pm D.z₂ D.P21 = D.pm (D.P21[0]'hpos) := feW_eq_head _ _ _ hpos
            exact ⟨D.pm (D.P21[0]'hpos), Or.inr (Or.inr (Or.inr (Or.inr ⟨_, List.getElem_mem hpos, rfl⟩))), by simp [Dart.tail, hfe]⟩
        · exact ⟨D.z₂, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨D.z₁, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
        · exact ⟨D.pm x, Or.inr (Or.inr (Or.inr (Or.inl ⟨x, hx, rfl⟩))), rfl⟩
        · exact ⟨D.pm v₁, Or.inl rfl, rfl⟩
        · exact ⟨D.pm (D.P11[i - 1]'(by omega)), Or.inr (Or.inr (Or.inr (Or.inl ⟨_, List.getElem_mem _, rfl⟩))), rfl⟩
        · exact ⟨D.pm x, Or.inr (Or.inr (Or.inr (Or.inr ⟨x, hx, rfl⟩))), rfl⟩
        · exact ⟨D.z₂, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨D.pm (D.P21[i + 1]'hlt), Or.inr (Or.inr (Or.inr (Or.inr ⟨_, List.getElem_mem _, rfl⟩))), rfl⟩
    have hP22_S1_0 : ∀ u ∈ D.P22, ∀ d : Dart H, d.tail = Sum.inl u → S₁ (M.faceOf d) = 0 := by
      have h := (altChain_first_dart_side_eq M hconn D.pm D.hpm v₁ D.z₂ D.P22 D.hP22 xC₁ S₁ hS1_bdry BC1 hBC1_cover
        (fun u hu ↦ ⟨by
          rintro (⟨x, h1 | h1 | h1 | h1, heq⟩ | ⟨_, _, heq⟩)
          · exact (D.hP22_av u hu).1 ((Sum.inl.inj heq).trans h1)
          · exact (D.hP22_av u hu).2 ((Sum.inl.inj heq).trans h1)
          · exact D.h11_22 x h1 ((Sum.inl.inj heq) ▸ hu)
          · exact D.h21_22 x h1 ((Sum.inl.inj heq) ▸ hu)
          · exact Sum.inl_ne_inr heq, by
          rintro (⟨_, _, heq⟩ | ⟨w, h1 | h1 | h1 | ⟨x, hx, h1⟩ | ⟨x, hx, h1⟩, heq⟩)
          · exact Sum.inr_ne_inl heq
          · exact (D.hP22_av u hu).1 (D.pm.injective ((Sum.inr.inj heq).trans h1))
          · exact (D.hP22_av u hu).2 (D.pm.injective (((Sum.inr.inj heq).trans h1).trans D.hv0_pm.symm))
          · have hzu : D.pm u = D.z₁ := (Sum.inr.inj heq).trans h1
            by_cases hp11 : D.P11.length = 0
            · exact (D.hP22_av u hu).1 (D.pm.injective (hzu.trans (D.hP11.empty_eq hp11).symm))
            · exact D.h11_22 _ (List.getElem_mem (show D.P11.length - 1 < D.P11.length by omega))
                (D.pm.injective (hzu.trans (D.hP11.last_eq (by omega)).symm) ▸ hu)
          · exact D.h11_22 x hx (D.pm.injective ((Sum.inr.inj heq).trans h1) ▸ hu)
          · exact D.h21_22 x hx (D.pm.injective ((Sum.inr.inj heq).trans h1) ▸ hu)⟩) d22 rfl hd22_off).1
      intro u hu d hd; rw [h u hu d hd]; exact hS1_d22_0
    have hSD2_zero : ∀ f : M.F, S₁ f = 1 → S_D2 f = 0 :=
      side_zero_on_other_side M hconn D.pm D.hpm _ (by omega) uC1 wC1 huC1 hwC1 hpmC1 hadj1
        S₁ S_D2 hS1_eq_alt 1 f_in (M.faceOf d22) hf_in_1 hf_in_D2
        (by rw [hS1_d22_0]; decide) (by
          intro d h1 h2; rw [hSD2_bdry]
          by_contra hne
          have hC1_0 : xC₁ d.edge = 0 := by rw [← hS1_bdry, faceBdryMap_dart_eq, h1, h2]; decide
          have hsupp := h32b_xD2_support D xC₁ xC₂ xD₁ hxC1_iff hxC2_iff hxD1_iff d hne
          rcases hsupp.1 with hu1 | hu21 | hu22
          · -- d.1.1.1 = v₁, not on C₁, and on xD₂: must be (v₁, feW P22) since S₁ = 1 on d!
            -- Wait: could d = (v₁, feW P12)? No, (v₁, feW P12) is NOT on xD₂!
            have hC2_ne : xC₂ d.edge ≠ 0 := by
              have hD1_0 : xD₁ d.edge = 0 := by
                by_contra h3
                rcases (hxD1_iff d).mp h3 with ⟨_, hw⟩ | ⟨_, hw⟩ | ⟨u, hu, heq, _⟩ | ⟨u, hu, heq, _⟩
                · exact (hxC1_iff d).mpr (Or.inl ⟨hu1, Or.inl hw⟩) hC1_0
                · -- d = (v₁, feW P12) is on xD₁ AND on xC₂, so xC₁ + xC₂ + xD₁ = 0!
                  have h2' : xC₂ d.edge ≠ 0 := (hxC2_iff d).mpr (Or.inl ⟨hu1, Or.inl hw⟩)
                  have hz2 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
                  apply hne; change xC₁ d.edge + xC₂ d.edge + xD₁ d.edge = 0
                  rw [hC1_0, hz2 _ h2', hz2 _ h3]; decide
                · exact (D.hP11_av u hu).1 (heq.symm.trans hu1)
                · exact (D.hP12_av u hu).1 (heq.symm.trans hu1)
              intro h2_0; apply hne; change xC₁ d.edge + xC₂ d.edge + xD₁ d.edge = 0; simp [hC1_0, h2_0, hD1_0]
            rcases (hxC2_iff d).mp hC2_ne with ⟨_, hw | hw⟩ | ⟨h0, _⟩ | ⟨u, hu, heq, _⟩ | ⟨u, hu, heq, _⟩
            · have h3 : xD₁ d.edge ≠ 0 := (hxD1_iff d).mpr (Or.inr (Or.inl ⟨hu1, hw⟩))
              have hz2 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
              apply hne; change xC₁ d.edge + xC₂ d.edge + xD₁ d.edge = 0
              rw [hC1_0, hz2 _ hC2_ne, hz2 _ h3]; decide
            · have : S₁ (M.faceOf d) = 0 := hS1_all22 d (Prod.ext hu1 hw); rw [h1] at this; exact absurd this (by decide)
            · exact hv10 (hu1.symm.trans h0)
            · exact (D.hP12_av u hu).1 (heq.symm.trans hu1)
            · exact (D.hP22_av u hu).1 (heq.symm.trans hu1)
          · have hC2_0 : xC₂ d.edge = 0 := by
              by_contra h; rcases (hxC2_iff d).mp h with ⟨h1', _⟩ | ⟨h0, _⟩ | ⟨u, hu, heq, _⟩ | ⟨u, hu, heq, _⟩
              · exact (D.hP21_av _ hu21).1 h1'
              · exact (D.hP21_av _ hu21).2 h0
              · exact D.h12_21 u hu (heq ▸ hu21)
              · exact D.h21_22 _ hu21 (heq ▸ hu)
            have hD1_0 : xD₁ d.edge = 0 := by
              by_contra h; rcases (hxD1_iff d).mp h with ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨u, hu, heq, _⟩ | ⟨u, hu, heq, _⟩
              · exact (D.hP21_av _ hu21).1 h1'
              · exact (D.hP21_av _ hu21).1 h1'
              · exact D.h11_21 u hu (heq ▸ hu21)
              · exact D.h12_21 u hu (heq ▸ hu21)
            apply hne; change xC₁ d.edge + xC₂ d.edge + xD₁ d.edge = 0; simp [hC1_0, hC2_0, hD1_0]
          · let d' : Dart H := ⟨(d.1.1, false), d.2⟩
            have h0 : S₁ (M.faceOf d') = 0 := hP22_S1_0 _ hu22 d' (by simp [d', Dart.tail])
            cases hb : d.1.2 with
            | false =>
              have : d = d' := by rcases d with ⟨⟨e, b⟩, h⟩; cases hb; rfl
              rw [this, h0] at h1; exact absurd h1 (by decide)
            | true =>
              have : Dart.rev d = d' := by rcases d with ⟨⟨e, b⟩, h⟩; cases hb; rfl
              rw [this, h0] at h2; exact absurd h2 (by decide))
    let S₁' : M.F → ZMod 2 := fun f ↦ S₁ f + S_D2 f + 1
    have hS1'_bdry : faceBdryMap M S₁' = xC₂ + xD₁ := by
      ext e
      have h1 := congrFun hS1_bdry e; have h2 := congrFun hSD2_bdry e
      change (S₁ _ + S_D2 _ + 1) + (S₁ _ + S_D2 _ + 1) = xC₂ e + xD₁ e
      have hsum : (S₁ (M.faceOf ⟨(e.1, false), e.2⟩) + S_D2 (M.faceOf ⟨(e.1, false), e.2⟩) + 1) +
          (S₁ (M.faceOf ⟨(e.1, true), e.2⟩) + S_D2 (M.faceOf ⟨(e.1, true), e.2⟩) + 1) =
          faceBdryMap M S₁ e + faceBdryMap M S_D2 e := by
        change _ = (S₁ _ + S₁ _) + (S_D2 _ + S_D2 _)
        generalize S₁ (M.faceOf ⟨(e.1, false), e.2⟩) = a₁; generalize S₁ (M.faceOf ⟨(e.1, true), e.2⟩) = b₁
        generalize S_D2 (M.faceOf ⟨(e.1, false), e.2⟩) = a₂; generalize S_D2 (M.faceOf ⟨(e.1, true), e.2⟩) = b₂
        revert a₁ b₁ a₂ b₂; decide
      rw [hsum, h1, h2]
      change xC₁ e + (xC₁ e + xC₂ e + xD₁ e) = xC₂ e + xD₁ e
      generalize xC₁ e = a; generalize xC₂ e = b; generalize xD₁ e = c; revert a b c; decide
    have hS1'_iff : ∀ d : Dart H, faceBdryMap M S₁' d.edge ≠ 0 ↔ isC1Edge D.swapP2 d := by
      intro d; rw [hS1'_bdry]
      -- xC₂ + xD₁ = isC1Edge D.swapP2 (which is P11 + v₀ + P22)!
      have hz2 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      have hxor : ∀ a b : ZMod 2, (a + b ≠ 0) ↔ ((a ≠ 0 ∧ b = 0) ∨ (a = 0 ∧ b ≠ 0)) := by decide
      change xC₂ d.edge + xD₁ d.edge ≠ 0 ↔ _
      rw [hxor]
      dsimp only [isC1Edge, H32bData.swapP2]
      constructor
      · rintro (⟨h2, h3⟩ | ⟨h2, h3⟩)
        · rcases (hxC2_iff d).mp h2 with ⟨hu, hw | hw⟩ | h0 | ⟨u, hu, heq, hrest⟩ | h22
          · exact absurd ((hxD1_iff d).mpr (Or.inr (Or.inl ⟨hu, hw⟩))) (fun h ↦ h h3)
          · exact Or.inl ⟨hu, Or.inr hw⟩
          · exact Or.inr (Or.inl h0)
          · exact absurd ((hxD1_iff d).mpr (Or.inr (Or.inr (Or.inr ⟨u, hu, heq, hrest⟩)))) (fun h ↦ h h3)
          · exact Or.inr (Or.inr (Or.inr h22))
        · rcases (hxD1_iff d).mp h3 with ⟨hu, hw⟩ | ⟨hu, hw⟩ | h11 | ⟨u, hu, heq, hrest⟩
          · exact Or.inl ⟨hu, Or.inl hw⟩
          · exact absurd ((hxC2_iff d).mpr (Or.inl ⟨hu, Or.inl hw⟩)) (fun h ↦ h h2)
          · exact Or.inr (Or.inr (Or.inl h11))
          · exact absurd ((hxC2_iff d).mpr (Or.inr (Or.inr (Or.inl ⟨u, hu, heq, hrest⟩)))) (fun h ↦ h h2)
      · rintro (⟨hu, hw | hw⟩ | ⟨hu, hw⟩ | ⟨u, hu, heq, hrest⟩ | ⟨u, hu, heq, hrest⟩)
        · right; refine ⟨?_, (hxD1_iff d).mpr (Or.inl ⟨hu, hw⟩)⟩
          by_contra h2; rcases (hxC2_iff d).mp h2 with ⟨_, hw' | hw'⟩ | ⟨h0, _⟩ | ⟨u, hu', heq, _⟩ | ⟨u, hu', heq, _⟩
          · exact D.he1 (hw.symm.trans hw')
          · exact hfe_dis.2.1 (hw.symm.trans hw')
          · exact hv10 (hu.symm.trans h0)
          · exact (D.hP12_av u hu').1 (heq.symm.trans hu)
          · exact (D.hP22_av u hu').1 (heq.symm.trans hu)
        · left; refine ⟨(hxC2_iff d).mpr (Or.inl ⟨hu, Or.inr hw⟩), ?_⟩
          by_contra h3; rcases (hxD1_iff d).mp h3 with ⟨_, hw'⟩ | ⟨_, hw'⟩ | ⟨u, hu', heq, _⟩ | ⟨u, hu', heq, _⟩
          · exact hfe_dis.2.1 (hw'.symm.trans hw)
          · exact hfe_dis.2.2.2 (hw'.symm.trans hw)
          · exact (D.hP11_av u hu').1 (heq.symm.trans hu)
          · exact (D.hP12_av u hu').1 (heq.symm.trans hu)
        · left; refine ⟨(hxC2_iff d).mpr (Or.inr (Or.inl ⟨hu, hw⟩)), ?_⟩
          by_contra h3; rcases (hxD1_iff d).mp h3 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨u, hu', heq, _⟩ | ⟨u, hu', heq, _⟩
          · exact hv10 (h1.symm.trans hu)
          · exact hv10 (h1.symm.trans hu)
          · exact (D.hP11_av u hu').2 (heq.symm.trans hu)
          · exact (D.hP12_av u hu').2 (heq.symm.trans hu)
        · right; refine ⟨?_, (hxD1_iff d).mpr (Or.inr (Or.inr (Or.inl ⟨u, hu, heq, hrest⟩)))⟩
          by_contra h2; rcases (hxC2_iff d).mp h2 with ⟨h1, _⟩ | ⟨h0, _⟩ | ⟨x, hx, heq', _⟩ | ⟨x, hx, heq', _⟩
          · exact (D.hP11_av u hu).1 (heq.symm.trans h1)
          · exact (D.hP11_av u hu).2 (heq.symm.trans h0)
          · exact D.h11_12 u hu ((heq.symm.trans heq') ▸ hx)
          · exact D.h11_22 u hu ((heq.symm.trans heq') ▸ hx)
        · left; refine ⟨(hxC2_iff d).mpr (Or.inr (Or.inr (Or.inr ⟨u, hu, heq, hrest⟩))), ?_⟩
          by_contra h3; rcases (hxD1_iff d).mp h3 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨x, hx, heq', _⟩ | ⟨x, hx, heq', _⟩
          · exact (D.hP22_av u hu).1 (heq.symm.trans h1)
          · exact (D.hP22_av u hu).1 (heq.symm.trans h1)
          · exact D.h11_22 x hx ((heq'.symm.trans heq) ▸ hu)
          · exact D.h12_22 x hx ((heq'.symm.trans heq) ▸ hu)
    obtain ⟨hS1'_rev, _, _⟩ := cycle_S_props M hconn (xC₂ + xD₁) S₁' hS1'_bdry
    have hS1'_12 : ∀ d : Dart H, d.1.1 = (v₁, feW D.swapP2.pm D.swapP2.z₁ D.swapP2.P12) → S₁' (M.faceOf d) = 0 := by
      intro d hd
      have h0 : S₁' (M.faceOf d12) = 0 := by dsimp [S₁']; rw [h12_1, hSD2_d12]; decide
      have hoff : (xC₂ + xD₁) d12.edge = 0 := by
        rw [← hS1'_bdry]; by_contra hne
        rcases (hS1'_iff d12).mp hne with ⟨_, hw | hw⟩ | ⟨h0', _⟩ | ⟨u, hu, heq, _⟩ | ⟨u, hu, heq, _⟩
        · exact D.he1 hw.symm
        · exact hfe_dis.2.2.2 hw
        · exact hv10 h0'
        · exact (D.hP11_av u hu).1 heq.symm
        · exact (D.hP22_av u hu).1 heq.symm
      cases hb : d.1.2 with
      | false =>
        have hdeq : d = d12 := Subtype.ext (Prod.ext hd hb)
        rw [hdeq]; exact h0
      | true =>
        have hdeq : Dart.rev d = d12 := Subtype.ext (Prod.ext hd (by simp [Dart.rev, hb, d12]))
        have hoff' : (xC₂ + xD₁) d.edge = 0 := by have : d.edge = (Dart.rev d).edge := rfl; rw [this, hdeq]; exact hoff
        rw [hS1'_rev d hoff', hdeq]; exact h0
    have hS1'_21 : ∀ d : Dart H, d.1.1 = (v₁, feW D.swapP2.pm D.swapP2.z₂ D.swapP2.P22) → S₁' (M.faceOf d) = 0 := by
      intro d hd
      have h1 : xC₁ d.edge ≠ 0 := (hxC1_iff d).mpr (Or.inl ⟨(Prod.mk.inj hd).1, Or.inr (Prod.mk.inj hd).2⟩)
      have hoff : (xC₂ + xD₁) d.edge = 0 := by
        rw [← hS1'_bdry]; by_contra hne
        rcases (hS1'_iff d).mp hne with ⟨_, hw | hw⟩ | ⟨h0', _⟩ | ⟨u, hu, heq, _⟩ | ⟨u, hu, heq, _⟩
        · exact hfe_dis.1 (hw.symm.trans (Prod.mk.inj hd).2)
        · exact D.he2 ((Prod.mk.inj hd).2.symm.trans hw)
        · exact hv10 ((Prod.mk.inj hd).1.symm.trans h0')
        · exact (D.hP11_av u hu).1 (heq.symm.trans (Prod.mk.inj hd).1)
        · exact (D.hP22_av u hu).1 (heq.symm.trans (Prod.mk.inj hd).1)
      have hf1 := hS1_flip d h1
      by_cases hs : S₁ (M.faceOf d) = 1
      · dsimp [S₁']; rw [hs, hSD2_zero _ hs]; decide
      · rw [hS1'_rev d hoff]; dsimp [S₁']
        have hs' : S₁ (M.faceOf (Dart.rev d)) = 1 := by
          generalize S₁ (M.faceOf d) = a at hs hf1; generalize S₁ (M.faceOf (Dart.rev d)) = b at hf1 ⊢
          revert a b hs hf1; decide
        rw [hs', hSD2_zero _ hs']; decide
    obtain ⟨S₂', hal'⟩ := hBuild D.swapP2 S₁' hS1'_iff hS1'_12 hS1'_21
    exact ⟨D.swapP2, S₁', S₂', hal'⟩


lemma faceBdryMap_eq_zero_imp {H : BipGraph U W} (M : SphereBipMap H) (S : M.F → ZMod 2)
    (d : Dart H) (h : faceBdryMap M S d.edge = 0) : S (M.faceOf d) = S (M.faceOf (Dart.rev d)) := by
  have hsum : S (M.faceOf d) + S (M.faceOf (Dart.rev d)) = 0 := by rw [← faceBdryMap_dart_eq]; exact h
  generalize S (M.faceOf d) = a at hsum ⊢; generalize S (M.faceOf (Dart.rev d)) = b at hsum ⊢
  revert a b hsum; decide

/-! ### Chunk 5c: Side-1 Shrink Lemmas, Side-1 Outcome, not_pfaffian_of_H32b, and hbicW_strong -/

lemma altChain_congr_pm {H : BipGraph U W} {pm₁ pm₂ : U ≃ W} {s : U} {t : W} {L : List U}
    (hL : AltChain H pm₁ s t L) (hpm : ∀ u ∈ L, pm₁ u = pm₂ u) :
    AltChain H pm₂ s t L where
  nodup := hL.nodup
  empty_adj := hL.empty_adj
  head_adj hpos := by rw [← hpm _ (List.getElem_mem hpos)]; exact hL.head_adj hpos
  mid_adj i hi := by rw [← hpm _ (List.getElem_mem (by omega))]; exact hL.mid_adj i hi
  last_adj hpos := hL.last_adj hpos

lemma altChain_S_const_of_avoid {H : BipGraph U W} (M : SphereBipMap H)
    (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    (S : M.F → ZMod 2) (B : Set (U ⊕ W))
    (hS_rev : ∀ d : Dart H, d.tail ∉ B → S (M.faceOf d) = S (M.faceOf (Dart.rev d)))
    (hS_vtx : ∀ v : U ⊕ W, v ∉ B → ∀ d₁ d₂ : Dart H, d₁.tail = v → d₂.tail = v → S (M.faceOf d₁) = S (M.faceOf d₂))
    (s : U) (t : W) (P : List U) (hP : AltChain H pm s t P)
    (hP_av : ∀ u ∈ P, Sum.inl u ∉ B ∧ Sum.inr (pm u) ∉ B)
    (val : ZMod 2)
    (hstart : ∀ d : Dart H, d.1.1 = (s, feW pm t P) → S (M.faceOf d) = val) :
    ∀ u ∈ P, ∀ d : Dart H, d.tail = Sum.inl u → S (M.faceOf d) = val := by
  have hrec : ∀ (i : ℕ) (hi : i < P.length),
      ∀ d : Dart H, d.tail = Sum.inl (P[i]'hi) → S (M.faceOf d) = val := by
    intro i
    induction i with
    | zero =>
      intro hi d hd
      let hd_start : Dart H := ⟨((s, pm (P[0]'hi)), true), hP.head_adj hi⟩
      have h0 : S (M.faceOf hd_start) = val := hstart hd_start (by dsimp [hd_start]; rw [feW_eq_head _ _ _ hi])
      let hd_pm : Dart H := ⟨((P[0]'hi, pm (P[0]'hi)), true), hpm _⟩
      have h1 : S (M.faceOf hd_pm) = val := by
        rw [hS_vtx (Sum.inr (pm (P[0]'hi))) (hP_av _ (List.getElem_mem hi)).2 hd_pm hd_start rfl rfl]; exact h0
      have h2 : S (M.faceOf (Dart.rev hd_pm)) = val := by
        rw [← hS_rev hd_pm (hP_av _ (List.getElem_mem hi)).2]; exact h1
      rw [hS_vtx (Sum.inl (P[0]'hi)) (hP_av _ (List.getElem_mem hi)).1 d (Dart.rev hd_pm) hd rfl]; exact h2
    | succ i ih =>
      intro hi d hd
      have hi' : i < P.length := by omega
      have hprev := ih hi' ⟨((P[i]'hi', pm (P[i + 1]'hi)), false), hP.mid_adj i hi⟩ rfl
      have hrev : S (M.faceOf ⟨((P[i]'hi', pm (P[i + 1]'hi)), true), hP.mid_adj i hi⟩) = val := by
        have h := hS_rev ⟨((P[i]'hi', pm (P[i + 1]'hi)), false), hP.mid_adj i hi⟩ (hP_av _ (List.getElem_mem hi')).1
        exact h.symm.trans hprev
      let hd_pm : Dart H := ⟨((P[i + 1]'hi, pm (P[i + 1]'hi)), true), hpm _⟩
      have h1 : S (M.faceOf hd_pm) = val := by
        rw [hS_vtx (Sum.inr (pm (P[i + 1]'hi))) (hP_av _ (List.getElem_mem hi)).2 hd_pm
          ⟨((P[i]'hi', pm (P[i + 1]'hi)), true), hP.mid_adj i hi⟩ rfl rfl]; exact hrev
      have h2 : S (M.faceOf (Dart.rev hd_pm)) = val := by
        rw [← hS_rev hd_pm (hP_av _ (List.getElem_mem hi)).2]; exact h1
      rw [hS_vtx (Sum.inl (P[i + 1]'hi)) (hP_av _ (List.getElem_mem hi)).1 d (Dart.rev hd_pm) hd rfl]; exact h2
  intro u hu d hd
  rcases List.mem_iff_getElem.mp hu with ⟨i, hi, rfl⟩
  exact hrec i hi d hd

lemma h32b_aligned_P12_P22_S1_0
    {G : BipGraph U W} {u₀ u₁ u₂ c₁ c₂ : U} {w₀ : W}
    {hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂}
    {M : SphereBipMap (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂)}
    {D : H32bData G u₀ u₁ u₂ w₀ hdeg c₁ c₂} {S₁ S₂ : M.F → ZMod 2}
    (hHbr : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).IsBrace) (h4 : 4 ≤ Fintype.card {u : U // u ≠ u₂}) (hal : H32bAligned M D S₁ S₂) :
    (∀ u ∈ D.P12, ∀ d : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂), d.tail = Sum.inl u → S₁ (M.faceOf d) = 0) ∧
    (∀ u ∈ D.P22, ∀ d : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂), d.tail = Sum.inl u → S₁ (M.faceOf d) = 0) := by
  classical
  let H := bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂
  let v₁ : {u : U // u ≠ u₂} := ⟨u₁, hdeg.1⟩
  let v₀ : {u : U // u ≠ u₂} := ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩
  let B : Set ({u : U // u ≠ u₂} ⊕ {w : W // w ≠ w₀}) :=
    {v | (∃ u, (u = v₁ ∨ u = v₀ ∨ u ∈ D.P11 ∨ u ∈ D.P21) ∧ v = Sum.inl u) ∨
         (∃ w, (w = D.pm v₁ ∨ w = D.z₂ ∨ w = D.z₁ ∨ (∃ u ∈ D.P11, w = D.pm u) ∨ (∃ u ∈ D.P21, w = D.pm u)) ∧ v = Sum.inr w)}
  have hB_cover : ∀ d : Dart H, faceBdryMap M S₁ d.edge ≠ 0 → d.tail ∈ B := by
    intro d hd; rcases d with ⟨⟨⟨u, w⟩, b⟩, had⟩
    have h := (hal.hC1 ⟨((u, w), b), had⟩).mp hd
    cases b
    · left; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨x, hx, heq, _⟩ | ⟨x, hx, heq, _⟩
      · exact ⟨v₁, Or.inl rfl, rfl⟩
      · exact ⟨v₀, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨x, Or.inr (Or.inr (Or.inl hx)), congrArg Sum.inl heq⟩
      · exact ⟨x, Or.inr (Or.inr (Or.inr hx)), congrArg Sum.inl heq⟩
    · right; rcases h with ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨x, hx, _, rfl | ⟨i, hi, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩⟩ | ⟨x, hx, _, rfl | ⟨i, hi, _, ⟨_, rfl⟩ | ⟨hlt, rfl⟩⟩⟩
      · exact ⟨D.pm v₁, Or.inl rfl, rfl⟩
      · by_cases hp21 : D.P21.length = 0
        · exact ⟨D.z₂, Or.inr (Or.inl rfl), by simp [Dart.tail, feW_eq_nil _ _ _ hp21]⟩
        · have hpos : 0 < D.P21.length := by omega
          exact ⟨D.pm (D.P21[0]'hpos), Or.inr (Or.inr (Or.inr (Or.inr ⟨_, List.getElem_mem hpos, rfl⟩))), by simp [Dart.tail, feW_eq_head _ _ _ hpos]⟩
      · exact ⟨D.z₂, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨D.z₁, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
      · exact ⟨D.pm x, Or.inr (Or.inr (Or.inr (Or.inl ⟨x, hx, rfl⟩))), rfl⟩
      · exact ⟨D.pm v₁, Or.inl rfl, rfl⟩
      · exact ⟨D.pm (D.P11[i - 1]'(by omega)), Or.inr (Or.inr (Or.inr (Or.inl ⟨_, List.getElem_mem _, rfl⟩))), rfl⟩
      · exact ⟨D.pm x, Or.inr (Or.inr (Or.inr (Or.inr ⟨x, hx, rfl⟩))), rfl⟩
      · exact ⟨D.z₂, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨D.pm (D.P21[i + 1]'hlt), Or.inr (Or.inr (Or.inr (Or.inr ⟨_, List.getElem_mem _, rfl⟩))), rfl⟩
  have hS_rev : ∀ d : Dart H, d.tail ∉ B → S₁ (M.faceOf d) = S₁ (M.faceOf (Dart.rev d)) := fun d hd ↦
    faceBdryMap_eq_zero_imp M S₁ d (by by_contra hne; exact hd (hB_cover d hne))
  have hS_vtx : ∀ v, v ∉ B → ∀ d₁ d₂ : Dart H, d₁.tail = v → d₂.tail = v → S₁ (M.faceOf d₁) = S₁ (M.faceOf d₂) := by
    intro v hv d₁ d₂ h1 h2
    haveI : Nonempty ({u : U // u ≠ u₂} ⊕ {w : W // w ≠ w₀}) := ⟨Sum.inl v₁⟩
    haveI : Nonempty M.F := ⟨M.faceOf ⟨((v₁, D.pm v₁), false), D.hpm v₁⟩⟩
    have hprops := cycle_S_props M (isBipConnected_of_isBrace hHbr h4 D.pm D.hpm) (faceBdryMap M S₁) S₁ rfl
    exact hprops.2.2 B hB_cover (BipReachAvoiding.refl hv) d₁ d₂ h1 h2
  have hpm_ne_z1 : ∀ u, (u ≠ v₁ ∧ u ≠ v₀ ∧ u ∉ D.P11) → D.pm u ≠ D.z₁ := fun u hu h ↦ by
    cases hp11 : D.P11 with
    | nil => exact hu.1 (D.pm.injective (h.trans (D.hP11.empty_eq (by simp [hp11])).symm))
    | cons _ _ =>
      have hpos : 0 < D.P11.length := by simp [hp11]
      have hlast : D.pm (D.P11[D.P11.length - 1]'(by omega)) = D.z₁ := D.hP11.last_eq hpos
      exact hu.2.2 ((D.pm.injective (h.trans hlast.symm)) ▸ List.getElem_mem (by omega))
  refine ⟨altChain_S_const_of_avoid M D.pm D.hpm S₁ B hS_rev hS_vtx v₁ D.z₁ D.P12 D.hP12 ?_ 0 hal.hS1_d12,
          altChain_S_const_of_avoid M D.pm D.hpm S₁ B hS_rev hS_vtx v₁ D.z₂ D.P22 D.hP22 ?_ 0 hal.hS1_d22⟩
  · intro u hu; constructor
    · rintro (⟨x, h1 | h1 | h1 | h1, heq⟩ | ⟨_, _, heq⟩)
      · exact (D.hP12_av u hu).1 (Sum.inl.inj heq ▸ h1)
      · exact (D.hP12_av u hu).2 (Sum.inl.inj heq ▸ h1)
      · exact D.h11_12 x h1 (Sum.inl.inj heq ▸ hu)
      · exact D.h12_21 u hu (Sum.inl.inj heq ▸ h1)
      · exact absurd heq (by simp)
    · rintro (⟨_, _, heq⟩ | ⟨w, h1 | h1 | h1 | ⟨x, hx, h1⟩ | ⟨x, hx, h1⟩, heq⟩)
      · exact absurd heq (by simp)
      · exact (D.hP12_av u hu).1 (D.pm.injective ((Sum.inr.inj heq).trans h1))
      · exact (D.hP12_av u hu).2 (D.pm.injective ((Sum.inr.inj heq).trans (h1.trans D.hv0_pm.symm)))
      · exact hpm_ne_z1 u ⟨(D.hP12_av u hu).1, (D.hP12_av u hu).2, fun h ↦ D.h11_12 u h hu⟩ ((Sum.inr.inj heq).trans h1)
      · exact D.h11_12 x hx (D.pm.injective ((Sum.inr.inj heq).trans h1) ▸ hu)
      · exact D.h12_21 u hu (D.pm.injective ((Sum.inr.inj heq).trans h1) ▸ hx)
  · intro u hu; constructor
    · rintro (⟨x, h1 | h1 | h1 | h1, heq⟩ | ⟨_, _, heq⟩)
      · exact (D.hP22_av u hu).1 (Sum.inl.inj heq ▸ h1)
      · exact (D.hP22_av u hu).2 (Sum.inl.inj heq ▸ h1)
      · exact D.h11_22 x h1 (Sum.inl.inj heq ▸ hu)
      · exact D.h21_22 x h1 (Sum.inl.inj heq ▸ hu)
      · exact absurd heq (by simp)
    · rintro (⟨_, _, heq⟩ | ⟨w, h1 | h1 | h1 | ⟨x, hx, h1⟩ | ⟨x, hx, h1⟩, heq⟩)
      · exact absurd heq (by simp)
      · exact (D.hP22_av u hu).1 (D.pm.injective ((Sum.inr.inj heq).trans h1))
      · exact (D.hP22_av u hu).2 (D.pm.injective ((Sum.inr.inj heq).trans (h1.trans D.hv0_pm.symm)))
      · exact hpm_ne_z1 u ⟨(D.hP22_av u hu).1, (D.hP22_av u hu).2, fun h ↦ D.h11_22 u h hu⟩ ((Sum.inr.inj heq).trans h1)
      · exact D.h11_22 x hx (D.pm.injective ((Sum.inr.inj heq).trans h1) ▸ hu)
      · exact D.h21_22 x hx (D.pm.injective ((Sum.inr.inj heq).trans h1) ▸ hu)

lemma h32b_side1_shrink_P21
    {G : BipGraph U W} {u₀ u₁ u₂ c₁ c₂ : U} {w₀ : W}
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (M : SphereBipMap (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂))
    (D : H32bData G u₀ u₁ u₂ w₀ hdeg c₁ c₂)
    (S₁ S₂ : M.F → ZMod 2)
    (hHbr : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).IsBrace) (h4 : 4 ≤ Fintype.card {u : U // u ≠ u₂}) (hal : H32bAligned M D S₁ S₂)
    (d₀ : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂))
    (hd0_tail : d₀.tail = Sum.inl ⟨u₁, hdeg.1⟩)
    (hd0_out : ¬ isC1Edge D d₀)
    (hd0_side : S₁ (M.faceOf d₀) = 1)
    (hc2_d0 : G.adj c₂ d₀.1.1.2.1)
    (k : ℕ) (hk1 : 1 ≤ k) (hkt : k ≤ 1 + D.P21.length)
    (w_end : {w : W // w ≠ w₀})
    (hw_end : (k = 1 + D.P21.length ∧ w_end = D.z₂) ∨
      ∃ (j : ℕ) (hj : j < D.P21.length), k = 1 + j ∧ w_end = D.pm (D.P21[j]'hj))
    (L : List {u : U // u ≠ u₂})
    (hL : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) D.pm ⟨u₁, hdeg.1⟩ w_end L)
    (hfeL : feW D.pm w_end L = d₀.1.1.2)
    (hL_avC1 : ∀ u ∈ L, u ≠ ⟨u₁, hdeg.1⟩ ∧ u ≠ ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ ∧ u ∉ D.P11 ∧ u ∉ D.P21)
    (hL_side : ∀ u ∈ L, ∀ d : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂), d.tail = Sum.inl u → S₁ (M.faceOf d) = 1) :
    ∃ (D' : H32bData G u₀ u₁ u₂ w₀ hdeg c₁ c₂) (S₁' : M.F → ZMod 2),
      H32bAligned M D' S₁' S₂ ∧
      (Finset.univ.filter (fun f ↦ S₁' f = 1)).card < (Finset.univ.filter (fun f ↦ S₁ f = 1)).card := by
  classical
  let H := bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂
  let v₁ : {u : U // u ≠ u₂} := ⟨u₁, hdeg.1⟩
  let v₀ : {u : U // u ≠ u₂} := ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩
  have ⟨hP12_S1_0, hP22_S1_0⟩ := h32b_aligned_P12_P22_S1_0 hHbr h4 hal
  have hL_not12 : ∀ u ∈ L, u ∉ D.P12 := fun u hu h12 ↦ by
    have h0 := hP12_S1_0 u h12 ⟨((u, D.pm u), false), D.hpm u⟩ rfl
    have h1 := hL_side u hu ⟨((u, D.pm u), false), D.hpm u⟩ rfl
    rw [h0] at h1; exact absurd h1 (by decide)
  have hL_not22 : ∀ u ∈ L, u ∉ D.P22 := fun u hu h22 ↦ by
    have h0 := hP22_S1_0 u h22 ⟨((u, D.pm u), false), D.hpm u⟩ rfl
    have h1 := hL_side u hu ⟨((u, D.pm u), false), D.hpm u⟩ rfl
    rw [h0] at h1; exact absurd h1 (by decide)
  have hd0_u : d₀.1.1.1 = v₁ := by
    rcases d₀ with ⟨⟨⟨u, w⟩, b⟩, had⟩; cases b
    · exact Sum.inl.inj hd0_tail
    · exact absurd hd0_tail (by simp [Dart.tail])
  let P21' : List {u : U // u ≠ u₂} := if k = 1 + D.P21.length then L else L ++ D.P21.drop (k - 1)
  have hP21'_sub : ∀ u ∈ P21', u ∈ L ∨ u ∈ D.P21 := fun u hu ↦ by
    dsimp only [P21'] at hu; split_ifs at hu
    · exact Or.inl hu
    · rcases List.mem_append.mp hu with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (List.mem_of_mem_drop h2)
  have hP21'_ac : AltChain H D.pm v₁ D.z₂ P21' := by
    dsimp only [P21']; split_ifs with hkeq
    · rcases hw_end with ⟨_, rfl⟩ | ⟨j, hj, hkj, _⟩
      · exact hL
      · omega
    · rcases hw_end with ⟨h1, _⟩ | ⟨j, hj, hkj, rfl⟩
      · exact absurd h1 hkeq
      · have hk1' : k - 1 = j := by omega
        rw [hk1', List.drop_eq_getElem_cons hj]
        have hsuf : AltChain H D.pm (D.P21[j]'hj) D.z₂ (D.P21.drop (j + 1)) :=
          altChain_drop_after_G D.hP21 j hj
        exact altChain_concat hL hsuf
          (fun h ↦ (hL_avC1 _ h).2.2.2 (List.getElem_mem hj))
          (fun h ↦ by
            have hnd := D.hP21.nodup
            have h2 := List.nodup_iff_injective_getElem.mp hnd
            rcases List.mem_iff_getElem.mp h with ⟨m, hm, hget⟩
            simp only [List.length_drop, List.getElem_drop] at hm hget
            have heq : (⟨j, hj⟩ : Fin D.P21.length) = ⟨j + 1 + m, by omega⟩ :=
              h2 (by simpa using hget.symm)
            have hval := congrArg Fin.val heq; simp only [Fin.val_mk] at hval; omega)
          (fun u hu hdrop ↦ (hL_avC1 u hu).2.2.2 (List.mem_of_mem_drop hdrop))
  have hfe_P21' : feW D.pm D.z₂ P21' = d₀.1.1.2 := by
    dsimp only [P21']; split_ifs with hkeq
    · rcases hw_end with ⟨_, rfl⟩ | ⟨j, hj, hkj, _⟩
      · exact hfeL
      · omega
    · rcases hw_end with ⟨h1, _⟩ | ⟨j, hj, hkj, rfl⟩
      · exact absurd h1 hkeq
      · have hk1' : k - 1 = j := by omega
        rw [hk1', List.drop_eq_getElem_cons hj]
        cases hLc : L with
        | nil => simp only [hLc, List.nil_append, feW] at hfeL ⊢; exact hfeL
        | cons x xs => simp only [hLc, List.cons_append, feW] at hfeL ⊢; exact hfeL
  have he2' : feW D.pm D.z₂ P21' ≠ feW D.pm D.z₂ D.P22 := fun heq ↦ by
    have h0 := hal.hS1_d22 d₀ (Prod.ext hd0_u (hfe_P21'.symm.trans heq))
    rw [h0] at hd0_side; exact absurd hd0_side (by decide)
  let D' : H32bData G u₀ u₁ u₂ w₀ hdeg c₁ c₂ :=
    { hc_pair := D.hc_pair, pm := D.pm, hpm := D.hpm, z₁ := D.z₁, z₂ := D.z₂,
      hz12 := D.hz12, hv0_pm := D.hv0_pm, hv0_z1 := D.hv0_z1,
      P11 := D.P11, P12 := D.P12, P21 := P21', P22 := D.P22,
      hP11 := D.hP11, hP12 := D.hP12, hP21 := hP21'_ac, hP22 := D.hP22,
      hc11 := D.hc11, hc12 := D.hc12, hc21 := hfe_P21'.symm ▸ hc2_d0, hc22 := D.hc22,
      he1 := D.he1, he2 := he2',
      hP11_av := D.hP11_av, hP12_av := D.hP12_av,
      hP21_av := fun u hu ↦ by
        rcases hP21'_sub u hu with h | h
        · exact ⟨(hL_avC1 u h).1, (hL_avC1 u h).2.1⟩
        · exact D.hP21_av u h,
      hP22_av := D.hP22_av,
      h11_12 := D.h11_12,
      h11_21 := fun u hu hv ↦ by
        rcases hP21'_sub u hv with h | h; exact (hL_avC1 u h).2.2.1 hu; exact D.h11_21 u hu h,
      h11_22 := D.h11_22,
      h12_21 := fun u hu hv ↦ by
        rcases hP21'_sub u hv with h | h; exact hL_not12 u h hu; exact D.h12_21 u hu h,
      h12_22 := D.h12_22,
      h21_22 := fun u hu hv ↦ by
        rcases hP21'_sub u hu with h | h; exact hL_not22 u h hv; exact D.h21_22 u h hv }
  obtain ⟨xC1', _, _, hxC1'_mem, _, _, hxC1'_iff, _, _⟩ := h32b_cycles_exist D'
  have hnew_side1 : ∀ d : Dart H, xC1' d.edge ≠ 0 → faceBdryMap M S₁ d.edge = 0 → S₁ (M.faceOf d) = 1 := by
    intro d hd' h0
    have hnotC1 : ¬ isC1Edge D d := fun h ↦ ((hal.hC1 d).mpr h) h0
    have hC1' : isC1Edge D' d := (hxC1'_iff d).mp hd'
    rcases hC1' with ⟨hu, hw | hw⟩ | h0' | h11' | ⟨u, huP21', hu_d, hw⟩
    · exact absurd (Or.inl ⟨hu, Or.inl hw⟩) hnotC1
    · have hdeq : d.1.1 = d₀.1.1 := Prod.ext (hu.trans hd0_u.symm) (hw.trans hfe_P21')
      cases hb : d.1.2 with
      | false =>
        cases hb0 : d₀.1.2 with
        | false => have : d = d₀ := Subtype.ext (Prod.ext hdeq (by rw [hb, hb0])); rw [this]; exact hd0_side
        | true => exact absurd hd0_tail (by rcases d₀ with ⟨⟨⟨_, _⟩, b⟩, _⟩; simp [Dart.tail] at hb0 ⊢; simp [hb0])
      | true =>
        cases hb0 : d₀.1.2 with
        | false =>
          have hrev : Dart.rev d = d₀ := Subtype.ext (Prod.ext hdeq (by simp [Dart.rev, hb, hb0]))
          rw [faceBdryMap_eq_zero_imp M S₁ d h0, hrev]; exact hd0_side
        | true => exact absurd hd0_tail (by rcases d₀ with ⟨⟨⟨_, _⟩, b⟩, _⟩; simp [Dart.tail] at hb0 ⊢; simp [hb0])
    · exact absurd (Or.inr (Or.inl h0')) hnotC1
    · exact absurd (Or.inr (Or.inr (Or.inl h11'))) hnotC1
    · rcases hP21'_sub u huP21' with huL | huold
      · cases hb : d.1.2 with
        | false => exact hL_side u huL d (by rcases d with ⟨⟨⟨_, _⟩, b⟩, _⟩; simp [Dart.tail] at hb hu_d ⊢; simp [hb, hu_d])
        | true =>
          rw [faceBdryMap_eq_zero_imp M S₁ d h0]
          exact hL_side u huL (Dart.rev d) (by rcases d with ⟨⟨⟨_, _⟩, b⟩, _⟩; simp [Dart.rev, Dart.tail] at hb hu_d ⊢; simp [hb, hu_d])
      · rcases hw with hwd | ⟨i, hi, hu_eq, ⟨hi_last, hwd⟩ | ⟨hlt, hwd⟩⟩
        · exact absurd (Or.inr (Or.inr (Or.inr ⟨u, huold, hu_d, Or.inl hwd⟩))) hnotC1
        · have : ∃ (m : ℕ) (hm : m < D.P21.length), u = D.P21[m]'hm ∧ m + 1 = D.P21.length := by
            dsimp only [D', P21'] at hu_eq hi_last hi
            split_ifs at hu_eq hi_last hi with hkeq
            · exact absurd (hu_eq ▸ List.getElem_mem hi) (fun h ↦ (hL_avC1 u h).2.2.2 huold)
            · have hge : L.length ≤ i := by
                by_contra hltL; push Not at hltL
                rw [List.getElem_append_left hltL] at hu_eq
                exact (hL_avC1 u (hu_eq ▸ List.getElem_mem hltL)).2.2.2 huold
              rw [List.getElem_append_right hge, List.getElem_drop] at hu_eq
              simp only [List.length_append, List.length_drop] at hi_last hi
              exact ⟨k - 1 + (i - L.length), by omega, hu_eq, by omega⟩
          rcases this with ⟨m, hm, hum, hmlast⟩
          exact absurd (Or.inr (Or.inr (Or.inr ⟨u, huold, hu_d, Or.inr ⟨m, hm, hum, Or.inl ⟨hmlast, hwd⟩⟩⟩))) hnotC1
        · have : ∃ (m : ℕ) (hm : m < D.P21.length), u = D.P21[m]'hm ∧ ∃ hmlt : m + 1 < D.P21.length, D.P21[m + 1]'hmlt = P21'[i + 1]'hlt := by
            dsimp only [D', P21'] at hu_eq hi hlt ⊢
            split_ifs at hu_eq hi hlt ⊢ with hkeq
            · exact absurd (hu_eq ▸ List.getElem_mem hi) (fun h ↦ (hL_avC1 u h).2.2.2 huold)
            · have hge : L.length ≤ i := by
                by_contra hltL; push Not at hltL
                rw [List.getElem_append_left hltL] at hu_eq
                exact (hL_avC1 u (hu_eq ▸ List.getElem_mem hltL)).2.2.2 huold
              rw [List.getElem_append_right hge, List.getElem_drop] at hu_eq
              simp only [List.length_append, List.length_drop] at hi hlt
              refine ⟨k - 1 + (i - L.length), by omega, hu_eq, by omega, ?_⟩
              rw [List.getElem_append_right (by omega), List.getElem_drop]
              exact getElem_eq_of_idx_eq5 D.P21 _ _ (by omega)
          rcases this with ⟨m, hm, hum, hmlt, hnext⟩
          exact absurd (Or.inr (Or.inr (Or.inr ⟨u, huold, hu_d, Or.inr ⟨m, hm, hum, Or.inr ⟨hmlt, hwd.trans (congrArg D.pm hnext.symm)⟩⟩⟩))) hnotC1
  have hd0_on' : xC1' d₀.edge ≠ 0 := (hxC1'_iff d₀).mpr (Or.inl ⟨hd0_u, Or.inr hfe_P21'.symm⟩)
  have hd0_off : faceBdryMap M S₁ d₀.edge = 0 := by
    by_contra hne; exact hd0_out ((hal.hC1 d₀).mp hne)
  haveI : Nonempty ({u : U // u ≠ u₂} ⊕ {w : W // w ≠ w₀}) := ⟨Sum.inl v₁⟩
  haveI : Nonempty M.F := ⟨M.faceOf ⟨((v₁, D.pm v₁), false), D.hpm v₁⟩⟩
  have hv10 : v₁ ≠ v₀ := fun h ↦ (u0_ne_u1_u2_of_hasDegTwoW hdeg).1 (congrArg Subtype.val h).symm
  obtain ⟨uC, wC, huC_inj, hwC_inj, hpmC, hadj_next, hu0, hut, huP2, huP1⟩ := h32b_C1_cycle D
  have hS1_eq_xC : faceBdryMap M S₁ = altCycleVec D.pm D.hpm (1 + D.P21.length + 1 + D.P11.length) (by omega) uC wC hpmC hadj_next := by
    apply zmod2_vec_ext; intro e
    let d : Dart H := ⟨(e.1, false), e.2⟩
    change faceBdryMap M S₁ d.edge ≠ 0 ↔ altCycleVec D.pm D.hpm (1 + D.P21.length + 1 + D.P11.length) (by omega) uC wC hpmC hadj_next d.edge ≠ 0
    rw [hal.hC1 d, altCycleVec_C1_iff D.pm D.hpm v₁ v₀ hv10 D.z₁ D.z₂ D.hv0_pm D.hv0_z1 D.P11 D.P21 D.hP11 D.hP21
      (fun u hu ↦ ⟨(D.hP11_av u hu).2, (D.hP11_av u hu).1⟩)
      (fun u hu ↦ ⟨(D.hP21_av u hu).2, (D.hP21_av u hu).1⟩) D.h11_21 uC wC huC_inj hwC_inj hpmC hadj_next hu0 hut huP2 huP1.1 d]; rfl
  let d12 : Dart H := ⟨((v₁, feW D.pm D.z₁ D.P12), false), altChain_feW_adj D.hP12⟩
  obtain ⟨S₁', hS1'_bdry, hS1'_keep0, hS1'_lt⟩ :=
    face_side_card_lt_sub M (isBipConnected_of_isBrace hHbr h4 D.pm D.hpm)
      D.pm D.hpm (1 + D.P21.length + 1 + D.P11.length) (by omega) uC wC huC_inj hwC_inj hpmC hadj_next
      S₁ hS1_eq_xC 0 (M.faceOf d12) (hal.hS1_d12 d12 rfl) xC1' hxC1'_mem d₀
      (by rw [← hS1_eq_xC]; exact hd0_off) hd0_on' (by simpa using hd0_side)
      (fun d h1 h2 ↦ by
        by_contra hne
        have h0 : faceBdryMap M S₁ d.edge = 0 := by rw [faceBdryMap_dart_eq, h1, h2]; decide
        have := hnew_side1 d hne h0; rw [h1] at this; exact absurd this (by decide))
  refine ⟨D', S₁', ?_, hS1'_lt⟩
  exact
    { hC1 := fun d ↦ by rw [hS1'_bdry]; exact hxC1'_iff d
      hC2 := hal.hC2
      hS1_d12 := fun d hd ↦ hS1'_keep0 _ (hal.hS1_d12 d hd)
      hS1_d22 := fun d hd ↦ hS1'_keep0 _ (hal.hS1_d22 d hd)
      hS2_d11 := hal.hS2_d11
      hS2_d21 := fun d hd ↦ by
        have hdeq : d.1.1 = d₀.1.1 := hd.trans (Prod.ext hd0_u.symm hfe_P21')
        have h1 : S₁ (M.faceOf d) = 1 := by
          cases hb : d.1.2 with
          | false =>
            cases hb0 : d₀.1.2 with
            | false => have : d = d₀ := Subtype.ext (Prod.ext hdeq (by rw [hb, hb0])); rw [this]; exact hd0_side
            | true => exact absurd hd0_tail (by rcases d₀ with ⟨⟨⟨_, _⟩, b⟩, _⟩; simp [Dart.tail] at hb0 ⊢; simp [hb0])
          | true =>
            cases hb0 : d₀.1.2 with
            | false =>
              have hrev : Dart.rev d = d₀ := Subtype.ext (Prod.ext hdeq (by simp [Dart.rev, hb, hb0]))
              have hnotC1 : faceBdryMap M S₁ d.edge = 0 := by
                have : d.edge = (Dart.rev d).edge := rfl; rw [this, hrev]; exact hd0_off
              rw [faceBdryMap_eq_zero_imp M S₁ d hnotC1, hrev]; exact hd0_side
            | true => exact absurd hd0_tail (by rcases d₀ with ⟨⟨⟨_, _⟩, b⟩, _⟩; simp [Dart.tail] at hb0 ⊢; simp [hb0])
        by_contra hne
        have h2 : S₂ (M.faceOf d) = 1 := by generalize S₂ (M.faceOf d) = a at hne ⊢; revert a hne; decide
        have h0 := hal.hdisj (M.faceOf d) h1
        rw [h0] at h2; exact absurd h2 (by decide)
      hdisj := fun f hf1 ↦ by
        -- S₁' f = 1 → S₁ f = 1 (since S₁ f = 0 → S₁' f = 0 by hS1'_keep0) → S₂ f = 0 by hal.hdisj!
        have h1 : S₁ f = 1 := by
          by_contra hne
          have h0 : S₁ f = 0 := by generalize S₁ f = a at hne ⊢; revert a hne; decide
          have := hS1'_keep0 f h0; rw [this] at hf1; exact absurd hf1 (by decide)
        exact hal.hdisj f h1 }

end Case3O2Close5
end MathLean.Erdos151.D5.BicWCaseB

-- === Merged from hbicw_case3_o2_close6.lean ===
namespace MathLean.Erdos151.D5.BicWCaseB

open MathLean.Erdos151.D1 MathLean.Erdos151.D2 MathLean.Erdos151.D3 MathLean.Erdos151.D5
open MathLean.Erdos151.D5.SphereMap
open MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.CaseB2
open MathLean.Erdos151.D5.BicW

section Case3O2Close6

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]


/-- Helper: color dichotomy for any edge of H incident to v₁. -/
private lemma getElem_eq_of_idx_eq6 {α : Type*} (L : List α) {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (h : i = j) :
    L[i]'hi = L[j]'hj := by subst h; rfl

private lemma feW_eq_nil6 (pm : U ≃ W) (z : W) (L : List U) (h : L.length = 0) : feW pm z L = z := by
  cases L with | nil => rfl | cons _ _ => simp at h

private lemma feW_eq_head6 (pm : U ≃ W) (z : W) (L : List U) (h : 0 < L.length) : feW pm z L = pm (L[0]'h) := by
  cases L with | nil => simp at h | cons _ _ => rfl

private lemma h32b_v1_color {G : BipGraph U W} {u₀ u₁ u₂ c₁ c₂ : U} {w₀ : W}
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hpair : (c₁ = u₁ ∧ c₂ = u₂) ∨ (c₁ = u₂ ∧ c₂ = u₁))
    (w : {w : W // w ≠ w₀})
    (hadj : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj ⟨u₁, hdeg.1⟩ w) :
    G.adj c₁ w.1 ∨ G.adj c₂ w.1 := by
  have h : (deleteEdge G u₀ w₀).adj u₁ w.1 ∨ (deleteEdge G u₀ w₀).adj u₂ w.1 := by
    simpa [bicontractW, deleteEdge] using hadj
  rcases h with h1 | h2
  · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h1.1
    · exact Or.inr h1.1
  · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr h2.1
    · exact Or.inl h2.1

/-- Helper: AltChain in G is preserved when two liftPM_pair matchings agree on L. -/
private lemma altChain_G_congr_pm {G : BipGraph U W} {u₀ u₁ u₂ c₁ c₂ : U} {w₀ : W}
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hpair : (c₁ = u₁ ∧ c₂ = u₂) ∨ (c₁ = u₂ ∧ c₂ = u₁))
    {pm₁ pm₂ : {u : U // u ≠ u₂} ≃ {w : W // w ≠ w₀}}
    {x : U} {w : W} {L : List {u : U // u ≠ u₂}}
    (hL : AltChain G (liftPM_pair hdeg hpair pm₁) x w (L.map Subtype.val))
    (hav : ∀ u ∈ L, u.1 ≠ u₁)
    (heq : ∀ u ∈ L, pm₁ u = pm₂ u) :
    AltChain G (liftPM_pair hdeg hpair pm₂) x w (L.map Subtype.val) := by
  have hpm : ∀ u ∈ L, liftPM_pair hdeg hpair pm₂ u.1 = liftPM_pair hdeg hpair pm₁ u.1 := fun u hu ↦ by
    rw [liftPM_pair_ne hdeg hpair pm₂ u (hav u hu), liftPM_pair_ne hdeg hpair pm₁ u (hav u hu), heq u hu]
  refine ⟨hL.nodup, hL.empty_adj, ?_, ?_, hL.last_adj⟩
  · intro hpos
    have hpos' : 0 < L.length := by simpa using hpos
    simp only [List.getElem_map]
    rw [hpm _ (List.getElem_mem hpos')]
    simpa [List.getElem_map] using hL.head_adj hpos
  · intro k hk
    have hk' : k + 1 < L.length := by simpa using hk
    simp only [List.getElem_map]
    rw [hpm _ (List.getElem_mem hk')]
    simpa [List.getElem_map] using hL.mid_adj k hk

/-- Helper: shrinking side 1 when a side-1 c₁-dart at v₁ reaches P11. -/
lemma h32b_side1_shrink_P11
    {G : BipGraph U W} {u₀ u₁ u₂ c₁ c₂ : U} {w₀ : W}
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (M : SphereBipMap (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂))
    (D : H32bData G u₀ u₁ u₂ w₀ hdeg c₁ c₂)
    (S₁ S₂ : M.F → ZMod 2)
    (hHbr : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).IsBrace)
    (h4 : 4 ≤ Fintype.card {u : U // u ≠ u₂}) (hal : H32bAligned M D S₁ S₂)
    (d₀ : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂))
    (hd0_tail : d₀.tail = Sum.inl ⟨u₁, hdeg.1⟩)
    (hd0_out : ¬ isC1Edge D d₀)
    (hd0_side : S₁ (M.faceOf d₀) = 1)
    (hc1_d0 : G.adj c₁ d₀.1.1.2.1)
    (x_end : {u : U // u ≠ u₂}) (hx_end : x_end ∈ D.P11)
    (L : List {u : U // u ≠ u₂})
    (hL : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) D.pm ⟨u₁, hdeg.1⟩ (D.pm x_end) L)
    (hfeL : feW D.pm (D.pm x_end) L = d₀.1.1.2)
    (hL_avC1 : ∀ u ∈ L, u ≠ ⟨u₁, hdeg.1⟩ ∧ u ≠ ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ ∧ u ∉ D.P11 ∧ u ∉ D.P21)
    (hL_side : ∀ u ∈ L, ∀ d : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂), d.tail = Sum.inl u → S₁ (M.faceOf d) = 1) :
    ∃ (D' : H32bData G u₀ u₁ u₂ w₀ hdeg c₁ c₂) (S₁' : M.F → ZMod 2),
      H32bAligned M D' S₁' S₂ ∧
      (Finset.univ.filter (fun f ↦ S₁' f = 1)).card < (Finset.univ.filter (fun f ↦ S₁ f = 1)).card := by
  classical
  let H := bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂
  let v₁ : {u : U // u ≠ u₂} := ⟨u₁, hdeg.1⟩
  let v₀ : {u : U // u ≠ u₂} := ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩
  have hv10 : v₁ ≠ v₀ := fun h ↦ (u0_ne_u1_u2_of_hasDegTwoW hdeg).1 (congrArg Subtype.val h).symm
  have ⟨hP12_S1_0, hP22_S1_0⟩ := h32b_aligned_P12_P22_S1_0 hHbr h4 hal
  have hL_not12 : ∀ u ∈ L, u ∉ D.P12 := fun u hu h12 ↦ by
    have h0 := hP12_S1_0 u h12 ⟨((u, D.pm u), false), D.hpm u⟩ rfl
    have h1 := hL_side u hu ⟨((u, D.pm u), false), D.hpm u⟩ rfl
    rw [h0] at h1; exact absurd h1 (by decide)
  have hL_not22 : ∀ u ∈ L, u ∉ D.P22 := fun u hu h22 ↦ by
    have h0 := hP22_S1_0 u h22 ⟨((u, D.pm u), false), D.hpm u⟩ rfl
    have h1 := hL_side u hu ⟨((u, D.pm u), false), D.hpm u⟩ rfl
    rw [h0] at h1; exact absurd h1 (by decide)
  have hd0_u : d₀.1.1.1 = v₁ := by
    rcases d₀ with ⟨⟨⟨u, w⟩, b⟩, had⟩; cases b
    · exact Sum.inl.inj hd0_tail
    · exact absurd hd0_tail (by simp [Dart.tail])
  obtain ⟨pm', P11', hpm', hpm'_out, hpm'_v1, hP11'_mc, hP11'_sub, hpm'_P11', hP11'_step, hP11'_zero⟩ :=
    matchedChain_replace_by_altChain_exact D.pm D.hpm v₁ D.z₁ D.P11 L D.hP11
      (fun h ↦ (D.hP11_av v₁ h).1 rfl) x_end (Or.inr hx_end) hL
      (fun h ↦ (hL_avC1 v₁ h).1 rfl) (fun u hu ↦ (hL_avC1 u hu).2.2.1)
  have hpm'_v1_d0 : pm' v₁ = d₀.1.1.2 := hpm'_v1.trans hfeL
  have hpm'_v0 : pm' v₀ = D.z₂ := by
    rw [hpm'_out v₀ hv10.symm (fun h ↦ (hL_avC1 v₀ h).2.1 rfl) (fun h ↦ (D.hP11_av v₀ h).2 rfl), D.hv0_pm]
  have hpm'_P12 : ∀ u ∈ D.P12, pm' u = D.pm u := fun u hu ↦
    hpm'_out u (D.hP12_av u hu).1 (fun h ↦ hL_not12 u h hu) (fun h ↦ D.h11_12 u h hu)
  have hpm'_P21 : ∀ u ∈ D.P21, pm' u = D.pm u := fun u hu ↦
    hpm'_out u (D.hP21_av u hu).1 (fun h ↦ (hL_avC1 u h).2.2.2 hu) (fun h ↦ D.h11_21 u h hu)
  have hpm'_P22 : ∀ u ∈ D.P22, pm' u = D.pm u := fun u hu ↦
    hpm'_out u (D.hP22_av u hu).1 (fun h ↦ hL_not22 u h hu) (fun h ↦ D.h11_22 u h hu)
  have hfe_P12' : feW pm' D.z₁ D.P12 = feW D.pm D.z₁ D.P12 := by
    cases hp : D.P12 with | nil => rfl | cons x xs => simp [feW, hpm'_P12 x (by rw [hp]; simp)]
  have hfe_P21' : feW pm' D.z₂ D.P21 = feW D.pm D.z₂ D.P21 := by
    cases hp : D.P21 with | nil => rfl | cons x xs => simp [feW, hpm'_P21 x (by rw [hp]; simp)]
  have hfe_P22' : feW pm' D.z₂ D.P22 = feW D.pm D.z₂ D.P22 := by
    cases hp : D.P22 with | nil => rfl | cons x xs => simp [feW, hpm'_P22 x (by rw [hp]; simp)]
  have he1' : pm' v₁ ≠ feW pm' D.z₁ D.P12 := fun heq ↦ by
    have h0 := hal.hS1_d12 d₀ (Prod.ext hd0_u (hpm'_v1_d0.symm.trans (heq.trans hfe_P12')))
    rw [h0] at hd0_side; exact absurd hd0_side (by decide)
  let D' : H32bData G u₀ u₁ u₂ w₀ hdeg c₁ c₂ :=
    { hc_pair := D.hc_pair, pm := pm', hpm := hpm', z₁ := D.z₁, z₂ := D.z₂,
      hz12 := D.hz12, hv0_pm := hpm'_v0, hv0_z1 := D.hv0_z1,
      P11 := P11', P12 := D.P12, P21 := D.P21, P22 := D.P22,
      hP11 := hP11'_mc,
      hP12 := altChain_congr_pm D.hP12 (fun u hu ↦ (hpm'_P12 u hu).symm),
      hP21 := altChain_congr_pm D.hP21 (fun u hu ↦ (hpm'_P21 u hu).symm),
      hP22 := altChain_congr_pm D.hP22 (fun u hu ↦ (hpm'_P22 u hu).symm),
      hc11 := hpm'_v1_d0.symm ▸ hc1_d0,
      hc12 := hfe_P12'.symm ▸ D.hc12,
      hc21 := hfe_P21'.symm ▸ D.hc21,
      hc22 := hfe_P22'.symm ▸ D.hc22,
      he1 := he1', he2 := by rw [hfe_P21', hfe_P22']; exact D.he2,
      hP11_av := fun u hu ↦ by
        rcases hP11'_sub u hu with h | h
        · exact ⟨(hL_avC1 u h).1, (hL_avC1 u h).2.1⟩
        · exact D.hP11_av u h,
      hP12_av := D.hP12_av, hP21_av := D.hP21_av, hP22_av := D.hP22_av,
      h11_12 := fun u hu hv ↦ by
        rcases hP11'_sub u hu with h | h; exact hL_not12 u h hv; exact D.h11_12 u h hv,
      h11_21 := fun u hu hv ↦ by
        rcases hP11'_sub u hu with h | h; exact (hL_avC1 u h).2.2.2 hv; exact D.h11_21 u h hv,
      h11_22 := fun u hu hv ↦ by
        rcases hP11'_sub u hu with h | h; exact hL_not22 u h hv; exact D.h11_22 u h hv,
      h12_21 := D.h12_21, h12_22 := D.h12_22, h21_22 := D.h21_22 }
  obtain ⟨xC1', _, _, hxC1'_mem, _, _, hxC1'_iff, _, _⟩ := h32b_cycles_exist D'
  have hx_ne_v1 : x_end ≠ v₁ := (D.hP11_av x_end hx_end).1
  have hnew_side1 : ∀ d : Dart H, xC1' d.edge ≠ 0 → faceBdryMap M S₁ d.edge = 0 → S₁ (M.faceOf d) = 1 := by
    intro d hd' h0
    have hnotC1 : ¬ isC1Edge D d := fun h ↦ ((hal.hC1 d).mpr h) h0
    have hC1' : isC1Edge D' d := (hxC1'_iff d).mp hd'
    rcases hC1' with ⟨hu, hw | hw⟩ | h0' | ⟨u, huP11', hu_d, hw⟩ | ⟨u, huP21, hu_d, hw⟩
    · have hdeq : d.1.1 = d₀.1.1 := Prod.ext (hu.trans hd0_u.symm) (hw.trans hpm'_v1_d0)
      cases hb : d.1.2 with
      | false =>
        cases hb0 : d₀.1.2 with
        | false => have : d = d₀ := Subtype.ext (Prod.ext hdeq (by rw [hb, hb0])); rw [this]; exact hd0_side
        | true => exact absurd hd0_tail (by rcases d₀ with ⟨⟨⟨_, _⟩, b⟩, _⟩; simp [Dart.tail] at hb0 ⊢; simp [hb0])
      | true =>
        cases hb0 : d₀.1.2 with
        | false =>
          have hrev : Dart.rev d = d₀ := Subtype.ext (Prod.ext hdeq (by simp [Dart.rev, hb, hb0]))
          rw [faceBdryMap_eq_zero_imp M S₁ d h0, hrev]; exact hd0_side
        | true => exact absurd hd0_tail (by rcases d₀ with ⟨⟨⟨_, _⟩, b⟩, _⟩; simp [Dart.tail] at hb0 ⊢; simp [hb0])
    · exact absurd (Or.inl ⟨hu, Or.inr (hw.trans hfe_P21')⟩) hnotC1
    · exact absurd (Or.inr (Or.inl h0')) hnotC1
    · by_cases huL : u ∈ L
      · cases hb : d.1.2 with
        | false => exact hL_side u huL d (by rcases d with ⟨⟨⟨_, _⟩, b⟩, _⟩; simp [Dart.tail] at hb hu_d ⊢; simp [hb, hu_d])
        | true =>
          rw [faceBdryMap_eq_zero_imp M S₁ d h0]
          exact hL_side u huL (Dart.rev d) (by rcases d with ⟨⟨⟨_, _⟩, b⟩, _⟩; simp [Dart.rev, Dart.tail] at hb hu_d ⊢; simp [hb, hu_d])
      · have hu_pm : u ∈ D.P11 ∧ pm' u = D.pm u := by
          rcases hpm'_P11' u (Or.inr huP11') huL with ⟨rfl, _⟩ | h
          · exact absurd huP11' (fun h ↦ (D'.hP11_av v₁ h).1 rfl)
          · exact h
        rcases hw with hwd | ⟨i, hi, hu_eq, ⟨hi0, hwd⟩ | ⟨hpos, hwd⟩⟩
        · exact absurd (Or.inr (Or.inr (Or.inl ⟨u, hu_pm.1, hu_d, Or.inl (hwd.trans hu_pm.2)⟩))) hnotC1
        · dsimp only [D'] at hi hu_eq; have hu0 : u = P11'[0]'(by omega) := hu_eq.trans (by subst hi0; rfl)
          rcases hP11'_zero (by omega) with hL0 | ⟨_, hxv, _⟩ | ⟨hLnil, idx, hidx, hidx_eq, hidx1, h0_eq⟩
          · exact absurd (hu0 ▸ hL0) huL
          · exact absurd hxv hx_ne_v1
          · have hpmv1 : pm' v₁ = D.pm (D.P11[idx]'hidx) := by
              rw [hpm'_v1, hLnil]; simp only [feW, hidx_eq]
            exact absurd (Or.inr (Or.inr (Or.inl ⟨u, hu_pm.1, hu_d, Or.inr ⟨idx + 1, hidx1, hu0.trans h0_eq,
              Or.inr ⟨by omega, hwd.trans hpmv1⟩⟩⟩))) hnotC1
        · dsimp only [D'] at hi hu_eq hwd; rcases hP11'_step (i - 1) (by omega) with hLi | ⟨hxv, _⟩ | ⟨j, hj, hpm_j, hu_j⟩
          · have : P11'[i]'hi ∈ L := by
              have heq : P11'[i - 1 + 1]'(by omega) = P11'[i]'hi := by congr 1; omega
              rwa [← heq]
            exact absurd (hu_eq ▸ this) huL
          · exact absurd hxv hx_ne_v1
          · have hu_j' : u = D.P11[j + 1]'hj := by
              rw [hu_eq, ← hu_j]; congr 1; omega
            exact absurd (Or.inr (Or.inr (Or.inl ⟨u, hu_pm.1, hu_d, Or.inr ⟨j + 1, hj, hu_j',
              Or.inr ⟨by omega, hwd.trans hpm_j⟩⟩⟩))) hnotC1
    · rcases hw with hwd | ⟨i, hi, hu_eq, ⟨hi_last, hwd⟩ | ⟨hlt, hwd⟩⟩
      · exact absurd (Or.inr (Or.inr (Or.inr ⟨u, huP21, hu_d, Or.inl (hwd.trans (hpm'_P21 u huP21))⟩))) hnotC1
      · exact absurd (Or.inr (Or.inr (Or.inr ⟨u, huP21, hu_d, Or.inr ⟨i, hi, hu_eq, Or.inl ⟨hi_last, hwd⟩⟩⟩))) hnotC1
      · exact absurd (Or.inr (Or.inr (Or.inr ⟨u, huP21, hu_d, Or.inr ⟨i, hi, hu_eq, Or.inr ⟨hlt, hwd.trans (hpm'_P21 _ (List.getElem_mem hlt))⟩⟩⟩))) hnotC1
  have hd0_on' : xC1' d₀.edge ≠ 0 := (hxC1'_iff d₀).mpr (Or.inl ⟨hd0_u, Or.inl hpm'_v1_d0.symm⟩)
  have hd0_off : faceBdryMap M S₁ d₀.edge = 0 := by
    by_contra hne; exact hd0_out ((hal.hC1 d₀).mp hne)
  have : Nonempty ({u : U // u ≠ u₂} ⊕ {w : W // w ≠ w₀}) := ⟨Sum.inl v₁⟩
  have : Nonempty M.F := ⟨M.faceOf ⟨((v₁, D.pm v₁), false), D.hpm v₁⟩⟩
  obtain ⟨uC, wC, huC_inj, hwC_inj, hpmC, hadj_next, hu0, hut, huP2, huP1, _⟩ := h32b_C1_cycle D
  have hS1_eq_xC : faceBdryMap M S₁ = altCycleVec D.pm D.hpm (1 + D.P21.length + 1 + D.P11.length) (by omega) uC wC hpmC hadj_next := by
    apply zmod2_vec_ext; intro e
    let d : Dart H := ⟨(e.1, false), e.2⟩
    change faceBdryMap M S₁ d.edge ≠ 0 ↔ altCycleVec D.pm D.hpm (1 + D.P21.length + 1 + D.P11.length) (by omega) uC wC hpmC hadj_next d.edge ≠ 0
    rw [hal.hC1 d, altCycleVec_C1_iff D.pm D.hpm v₁ v₀ hv10 D.z₁ D.z₂ D.hv0_pm D.hv0_z1 D.P11 D.P21 D.hP11 D.hP21
      (fun u hu ↦ ⟨(D.hP11_av u hu).2, (D.hP11_av u hu).1⟩)
      (fun u hu ↦ ⟨(D.hP21_av u hu).2, (D.hP21_av u hu).1⟩) D.h11_21 uC wC huC_inj hwC_inj hpmC hadj_next hu0 hut huP2 huP1 d]; rfl
  have hd12_adj : H.adj v₁ (feW D.pm D.z₁ D.P12) := by
    by_cases h0 : D.P12.length = 0
    · rw [feW_eq_nil6 _ _ _ h0]; exact D.hP12.empty_adj h0
    · rw [feW_eq_head6 _ _ _ (by omega)]; exact D.hP12.head_adj (by omega)
  let d12 : Dart H := ⟨((v₁, feW D.pm D.z₁ D.P12), false), hd12_adj⟩
  obtain ⟨S₁', hS1'_bdry, hS1'_keep0, hS1'_lt⟩ :=
    face_side_card_lt_sub M (isBipConnected_of_isBrace hHbr h4 D.pm D.hpm)
      D.pm D.hpm (1 + D.P21.length + 1 + D.P11.length) (by omega) uC wC huC_inj hwC_inj hpmC hadj_next
      S₁ hS1_eq_xC 0 (M.faceOf d12) (hal.hS1_d12 d12 rfl) xC1' hxC1'_mem d₀
      (by rw [← hS1_eq_xC]; exact hd0_off) hd0_on' (by simpa using hd0_side)
      (fun d h1 h2 ↦ by
        by_contra hne
        have h0 : faceBdryMap M S₁ d.edge = 0 := by
          have hbd : faceBdryMap M S₁ d.edge = S₁ (M.faceOf d) + S₁ (M.faceOf (Dart.rev d)) := by
            rcases d with ⟨⟨⟨u, w⟩, b⟩, had⟩
            cases b
            · rfl
            · exact add_comm _ _
          rw [hbd, h1, h2]; decide
        have := hnew_side1 d hne h0; rw [h1] at this; exact absurd this (by decide))
  refine ⟨D', S₁', ?_, hS1'_lt⟩
  have hC2_eq : ∀ d : Dart H, isC2Edge D' d ↔ isC2Edge D d := fun d ↦ by
    dsimp only [isC2Edge, D']
    rw [hfe_P12', hfe_P22']
    constructor
    · rintro (h1 | h2 | ⟨u, hu, hu_d, hw | ⟨i, hi, hu_eq, ⟨hil, hw⟩ | ⟨hlt, hw⟩⟩⟩ | ⟨u, hu, hu_d, hw | ⟨i, hi, hu_eq, ⟨hil, hw⟩ | ⟨hlt, hw⟩⟩⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl ⟨u, hu, hu_d, Or.inl (hw.trans (hpm'_P12 u hu))⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨u, hu, hu_d, Or.inr ⟨i, hi, hu_eq, Or.inl ⟨hil, hw⟩⟩⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨u, hu, hu_d, Or.inr ⟨i, hi, hu_eq, Or.inr ⟨hlt, hw.trans (hpm'_P12 _ (List.getElem_mem hlt))⟩⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨u, hu, hu_d, Or.inl (hw.trans (hpm'_P22 u hu))⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨u, hu, hu_d, Or.inr ⟨i, hi, hu_eq, Or.inl ⟨hil, hw⟩⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨u, hu, hu_d, Or.inr ⟨i, hi, hu_eq, Or.inr ⟨hlt, hw.trans (hpm'_P22 _ (List.getElem_mem hlt))⟩⟩⟩))
    · rintro (h1 | h2 | ⟨u, hu, hu_d, hw | ⟨i, hi, hu_eq, ⟨hil, hw⟩ | ⟨hlt, hw⟩⟩⟩ | ⟨u, hu, hu_d, hw | ⟨i, hi, hu_eq, ⟨hil, hw⟩ | ⟨hlt, hw⟩⟩⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl ⟨u, hu, hu_d, Or.inl (hw.trans (hpm'_P12 u hu).symm)⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨u, hu, hu_d, Or.inr ⟨i, hi, hu_eq, Or.inl ⟨hil, hw⟩⟩⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨u, hu, hu_d, Or.inr ⟨i, hi, hu_eq, Or.inr ⟨hlt, hw.trans (hpm'_P12 _ (List.getElem_mem hlt)).symm⟩⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨u, hu, hu_d, Or.inl (hw.trans (hpm'_P22 u hu).symm)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨u, hu, hu_d, Or.inr ⟨i, hi, hu_eq, Or.inl ⟨hil, hw⟩⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨u, hu, hu_d, Or.inr ⟨i, hi, hu_eq, Or.inr ⟨hlt, hw.trans (hpm'_P22 _ (List.getElem_mem hlt)).symm⟩⟩⟩))
  exact
    { hC1 := fun d ↦ by rw [hS1'_bdry]; exact hxC1'_iff d
      hC2 := fun d ↦ (hal.hC2 d).trans (hC2_eq d).symm
      hS1_d12 := fun d hd ↦ hS1'_keep0 _ (hal.hS1_d12 d (by rwa [← hfe_P12']))
      hS1_d22 := fun d hd ↦ hS1'_keep0 _ (hal.hS1_d22 d (by rwa [← hfe_P22']))
      hS2_d11 := fun d hd ↦ by
        have hdeq : d.1.1 = d₀.1.1 := hd.trans (Prod.ext hd0_u.symm hpm'_v1_d0)
        have h1 : S₁ (M.faceOf d) = 1 := by
          cases hb : d.1.2 with
          | false =>
            cases hb0 : d₀.1.2 with
            | false => have : d = d₀ := Subtype.ext (Prod.ext hdeq (by rw [hb, hb0])); rw [this]; exact hd0_side
            | true => exact absurd hd0_tail (by rcases d₀ with ⟨⟨⟨_, _⟩, b⟩, _⟩; simp [Dart.tail] at hb0 ⊢; simp [hb0])
          | true =>
            cases hb0 : d₀.1.2 with
            | false =>
              have hrev : Dart.rev d = d₀ := Subtype.ext (Prod.ext hdeq (by simp [Dart.rev, hb, hb0]))
              have hnotC1 : faceBdryMap M S₁ d.edge = 0 := by
                have : d.edge = (Dart.rev d).edge := rfl; rw [this, hrev]; exact hd0_off
              rw [faceBdryMap_eq_zero_imp M S₁ d hnotC1, hrev]; exact hd0_side
            | true => exact absurd hd0_tail (by rcases d₀ with ⟨⟨⟨_, _⟩, b⟩, _⟩; simp [Dart.tail] at hb0 ⊢; simp [hb0])
        by_contra hne
        have h2 : S₂ (M.faceOf d) = 1 := by generalize S₂ (M.faceOf d) = a at hne ⊢; revert a hne; decide
        have h0 := hal.hdisj (M.faceOf d) h1
        rw [h0] at h2; exact absurd h2 (by decide)
      hS2_d21 := fun d hd ↦ hal.hS2_d21 d (by rwa [← hfe_P21'])
      hdisj := fun f hf1 ↦ by
        have h1 : S₁ f = 1 := by
          by_contra hne
          have h0 : S₁ f = 0 := by generalize S₁ f = a at hne ⊢; revert a hne; decide
          have := hS1'_keep0 f h0; rw [this] at hf1; exact absurd hf1 (by decide)
        exact hal.hdisj f h1 }

/-- Outcome on side 1 of an aligned H32b configuration: either side 1 strictly shrinks,
or side 1 has a (1→2) ear, or side 1 has a (2→1) ear. -/
lemma h32b_side1_outcome
    {G : BipGraph U W} {u₀ u₁ u₂ c₁ c₂ : U} {w₀ : W}
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hHbr : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).IsBrace)
    (h4 : 4 ≤ Fintype.card {u : U // u ≠ u₂})
    (M : SphereBipMap (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂))
    (hnc : ∀ d₁ d₀ : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂),
      M.faceOf d₁ = M.faceOf d₀ →
      d₁.tail = Sum.inl ⟨u₁, hdeg.1⟩ →
      d₀.head = Sum.inl ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ → False)
    (D : H32bData G u₀ u₁ u₂ w₀ hdeg c₁ c₂)
    (S₁ S₂ : M.F → ZMod 2) (hal : H32bAligned M D S₁ S₂) :
    (∃ (D' : H32bData G u₀ u₁ u₂ w₀ hdeg c₁ c₂) (S₁' : M.F → ZMod 2),
      H32bAligned M D' S₁' S₂ ∧
      (Finset.univ.filter (fun f ↦ S₁' f = 1)).card < (Finset.univ.filter (fun f ↦ S₁ f = 1)).card) ∨
    (∃ (x₁ : U) (w₁ : {w : W // w ≠ w₀}) (L₁ : List {u : U // u ≠ u₂}),
      (x₁ = c₁ ∨ ∃ k : ℕ, ∃ hk : k < D.P11.length, x₁ = (D.P11[k]'hk).1) ∧
      (w₁ = D.z₂ ∨ ∃ j : ℕ, ∃ hj : j < D.P21.length, w₁ = D.pm (D.P21[j]'hj)) ∧
      AltChain G (liftPM_pair hdeg D.hc_pair D.pm) x₁ w₁.1 (L₁.map Subtype.val) ∧
      (∀ u ∈ L₁, u.1 ≠ u₀ ∧ u.1 ≠ u₁ ∧ u ∉ D.P11 ∧ u ∉ D.P12 ∧ u ∉ D.P21 ∧ u ∉ D.P22) ∧
      (∀ u ∈ L₁, ∀ d : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂), d.tail = Sum.inl u → S₁ (M.faceOf d) = 1)) ∨
    (∃ (x₁ : U) (w₁ : {w : W // w ≠ w₀}) (L₁ : List {u : U // u ≠ u₂}),
      (x₁ = c₂ ∨ ∃ k : ℕ, ∃ hk : k < D.P21.length, x₁ = (D.P21[k]'hk).1) ∧
      (w₁ = D.pm ⟨u₁, hdeg.1⟩ ∨ ∃ j : ℕ, ∃ hj : j < D.P11.length, w₁ = D.pm (D.P11[j]'hj)) ∧
      AltChain G (liftPM_pair hdeg D.hc_pair D.pm) x₁ w₁.1 (L₁.map Subtype.val) ∧
      (∀ u ∈ L₁, u.1 ≠ u₀ ∧ u.1 ≠ u₁ ∧ u ∉ D.P11 ∧ u ∉ D.P12 ∧ u ∉ D.P21 ∧ u ∉ D.P22) ∧
      (∀ u ∈ L₁, ∀ d : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂), d.tail = Sum.inl u → S₁ (M.faceOf d) = 1)) := by
  classical
  let H := bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂
  let v₁ : {u : U // u ≠ u₂} := ⟨u₁, hdeg.1⟩
  let v₀ : {u : U // u ≠ u₂} := ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩
  have hv10 : v₁ ≠ v₀ := fun h ↦ (u0_ne_u1_u2_of_hasDegTwoW hdeg).1 (congrArg Subtype.val h).symm
  have : Nonempty ({u : U // u ≠ u₂} ⊕ {w : W // w ≠ w₀}) := ⟨Sum.inl v₁⟩
  have : Nonempty M.F := ⟨M.faceOf ⟨((v₁, D.pm v₁), false), D.hpm v₁⟩⟩
  have ⟨hP12_S1_0, hP22_S1_0⟩ := h32b_aligned_P12_P22_S1_0 hHbr h4 hal
  obtain ⟨uC, wC, huC_inj, hwC_inj, hpmC, hadj_next, hu0, hut, huP2, huP1, hu_iff⟩ := h32b_C1_cycle D
  let n := 1 + D.P21.length + 1 + D.P11.length
  let t := 1 + D.P21.length
  let xC := altCycleVec D.pm D.hpm n (by omega) uC wC hpmC hadj_next
  have hxC_iff := fun d ↦ altCycleVec_ne_zero_iff D.pm D.hpm n (by omega) uC wC huC_inj hwC_inj hpmC hadj_next d
  have hxC_eq_S1 : faceBdryMap M S₁ = xC := zmod2_vec_ext (fun e ↦ by
    let d : Dart H := ⟨(e.1, false), e.2⟩
    exact (hal.hC1 d).trans (altCycleVec_C1_iff D.pm D.hpm v₁ v₀ hv10 D.z₁ D.z₂ D.hv0_pm D.hv0_z1
      D.P11 D.P21 D.hP11 D.hP21 (fun u hu ↦ ⟨(D.hP11_av u hu).2, (D.hP11_av u hu).1⟩)
      (fun u hu ↦ ⟨(D.hP21_av u hu).2, (D.hP21_av u hu).1⟩) D.h11_21 uC wC huC_inj hwC_inj
      hpmC hadj_next hu0 hut huP2 huP1 d).symm)
  obtain ⟨hS1_rev, hS1_flip, hS1_avoid⟩ := cycle_S_props M (isBipConnected_of_isBrace hHbr h4 D.pm D.hpm) xC S₁ hxC_eq_S1
  have hL_av_full : ∀ (L : List {u : U // u ≠ u₂}),
      (∀ u ∈ L, ∀ r : Fin n, u ≠ uC r) →
      (∀ u ∈ L, ∀ d : Dart H, d.tail = Sum.inl u → S₁ (M.faceOf d) = 1) →
      ∀ u ∈ L, u.1 ≠ u₀ ∧ u.1 ≠ u₁ ∧ u ∉ D.P11 ∧ u ∉ D.P12 ∧ u ∉ D.P21 ∧ u ∉ D.P22 := by
    intro L hnoC hside u hu
    have hnot_uC : u ≠ v₁ ∧ u ≠ v₀ ∧ u ∉ D.P11 ∧ u ∉ D.P21 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h; exact hnoC u hu ⟨0, by omega⟩ (h.trans hu0.symm)
      · intro h; exact hnoC u hu ⟨t, by omega⟩ (h.trans hut.symm)
      · intro h11
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h11
        have hr := (huP1 (D.P11.length - 1 - i) (by omega)).trans
          (getElem_eq_of_idx_eq6 D.P11 (by omega) hi (by omega))
        exact hnoC _ hu ⟨1 + D.P21.length + 1 + (D.P11.length - 1 - i), by omega⟩ hr.symm
      · intro h21
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h21
        exact hnoC _ hu ⟨1 + i, by omega⟩ (huP2 i hi).symm
    have hnot12 : u ∉ D.P12 := fun h12 ↦ by
      have h0 := hP12_S1_0 u h12 ⟨((u, D.pm u), false), D.hpm u⟩ rfl
      have h1 := hside u hu ⟨((u, D.pm u), false), D.hpm u⟩ rfl
      rw [h0] at h1; exact absurd h1 (by decide)
    have hnot22 : u ∉ D.P22 := fun h22 ↦ by
      have h0 := hP22_S1_0 u h22 ⟨((u, D.pm u), false), D.hpm u⟩ rfl
      have h1 := hside u hu ⟨((u, D.pm u), false), D.hpm u⟩ rfl
      rw [h0] at h1; exact absurd h1 (by decide)
    exact ⟨fun h ↦ hnot_uC.2.1 (Subtype.ext h), fun h ↦ hnot_uC.1 (Subtype.ext h),
      hnot_uC.2.2.1, hnot12, hnot_uC.2.2.2, hnot22⟩
  by_cases hdart : ∃ d₀ : Dart H, d₀.tail = Sum.inl v₁ ∧ xC d₀.edge = 0 ∧ S₁ (M.faceOf d₀) = 1
  · rcases hdart with ⟨d₀, hd0_tail, hd0_out, hd0_side⟩
    have hd0_notC1 : ¬ isC1Edge D d₀ := fun h ↦ ((hal.hC1 d₀).mpr h) (by rw [hxC_eq_S1]; exact hd0_out)
    have hd0_u : d₀.1.1.1 = v₁ := by
      rcases d₀ with ⟨⟨⟨u, w⟩, b⟩, had⟩; cases b
      · exact Sum.inl.inj hd0_tail
      · exact absurd hd0_tail (by simp [Dart.tail])
    have hd0_adj : H.adj v₁ d₀.1.1.2 := hd0_u ▸ d₀.2
    obtain ⟨k, L, hk1, hL, hfeL, hL_noC, hL_side⟩ :=
      exists_altChain_to_cycle_of_dart hHbr h4 M D.pm D.hpm n (by omega) uC wC huC_inj hpmC
        xC hxC_iff S₁ hS1_rev hS1_avoid 1 d₀ (by rw [hu0]; exact hd0_tail) hd0_out hd0_side
    have hL' : AltChain H D.pm v₁ (wC k) L := by rwa [hu0] at hL
    have hL_av := hL_av_full L hL_noC hL_side
    have hL_avC1 : ∀ u ∈ L, u ≠ v₁ ∧ u ≠ v₀ ∧ u ∉ D.P11 ∧ u ∉ D.P21 := fun u hu ↦
      ⟨fun h ↦ (hL_av u hu).2.1 (congrArg Subtype.val h),
       fun h ↦ (hL_av u hu).1 (congrArg Subtype.val h),
       (hL_av u hu).2.2.1, (hL_av u hu).2.2.2.2.1⟩
    rcases h32b_v1_color hdeg D.hc_pair d₀.1.1.2 hd0_adj with hc1_d0 | hc2_d0
    · by_cases hkt : k.val ≤ t
      · right; left
        have hw_k : wC k = D.z₂ ∨ ∃ j : ℕ, ∃ hj : j < D.P21.length, wC k = D.pm (D.P21[j]'hj) := by
          by_cases hkeq : k.val = t
          · left
            have hk_eq : wC k = wC ⟨t, by omega⟩ := congrArg wC (Fin.ext hkeq)
            rw [hk_eq, ← hpmC, hut, D.hv0_pm]
          · right
            refine ⟨k.val - 1, by omega, ?_⟩
            have hk_eq : wC k = wC ⟨1 + (k.val - 1), by omega⟩ := congrArg wC (Fin.ext (by dsimp; omega))
            rw [hk_eq, ← hpmC, huP2 (k.val - 1) (by omega)]
        exact ⟨c₁, wC k, L, Or.inl rfl, hw_k,
          altChain_lift_pair_from_c hdeg D.hc_pair D.pm hL' (by rw [hfeL]; exact hc1_d0) (fun u hu ↦ (hL_av u hu).2.1),
          hL_av, hL_side⟩
      · left
        have hj : k.val - (t + 1) < D.P11.length := by omega
        have huk_eq : uC k = D.P11[D.P11.length - 1 - (k.val - (t + 1))]'(by omega) :=
          (congrArg uC (Fin.ext (by dsimp [t]; omega) : k = ⟨1 + D.P21.length + 1 + (k.val - (t + 1)), by omega⟩)).trans (huP1 (k.val - (t + 1)) hj)
        have hwk_eq : wC k = D.pm (uC k) := (hpmC k).symm
        exact h32b_side1_shrink_P11 hdeg M D S₁ S₂ hHbr h4 hal d₀ hd0_tail hd0_notC1 hd0_side hc1_d0
          (uC k) (huk_eq ▸ List.getElem_mem (by omega)) L (hwk_eq ▸ hL') (hwk_eq ▸ hfeL) hL_avC1 hL_side
    · by_cases hkt : k.val ≤ t
      · left
        have hw_k : (k.val = t ∧ wC k = D.z₂) ∨
            ∃ j : ℕ, ∃ hj : j < D.P21.length, k.val = 1 + j ∧ wC k = D.pm (D.P21[j]'hj) := by
          by_cases hkeq : k.val = t
          · left; refine ⟨hkeq, ?_⟩
            have hk_eq : wC k = wC ⟨t, by omega⟩ := congrArg wC (Fin.ext hkeq)
            rw [hk_eq, ← hpmC, hut, D.hv0_pm]
          · right; refine ⟨k.val - 1, by omega, by omega, ?_⟩
            have hk_eq : wC k = wC ⟨1 + (k.val - 1), by omega⟩ := congrArg wC (Fin.ext (by dsimp; omega))
            rw [hk_eq, ← hpmC, huP2 (k.val - 1) (by omega)]
        exact h32b_side1_shrink_P21 hdeg M D S₁ S₂ hHbr h4 hal d₀ hd0_tail hd0_notC1 hd0_side hc2_d0
          k.val hk1 hkt (wC k) hw_k L hL' hfeL hL_avC1 hL_side
      · right; right
        have hj : k.val - (t + 1) < D.P11.length := by omega
        have hw_k : wC k = D.pm v₁ ∨ ∃ j : ℕ, ∃ hj : j < D.P11.length, wC k = D.pm (D.P11[j]'hj) := by
          right; refine ⟨D.P11.length - 1 - (k.val - (t + 1)), by omega, ?_⟩
          have hk_eq : wC k = wC ⟨1 + D.P21.length + 1 + (k.val - (t + 1)), by omega⟩ := congrArg wC (Fin.ext (by dsimp [t]; omega))
          rw [hk_eq, ← hpmC, huP1 (k.val - (t + 1)) hj]
        exact ⟨c₂, wC k, L, Or.inl rfl, hw_k,
          altChain_lift_pair_from_c hdeg D.hc_pair D.pm hL' (by rw [hfeL]; exact hc2_d0) (fun u hu ↦ (hL_av u hu).2.1),
          hL_av, hL_side⟩
  · push Not at hdart
    have hno_v1 : ∀ d : Dart H, d.tail = Sum.inl (uC ⟨0, by omega⟩) → xC d.edge = 0 → S₁ (M.faceOf d) ≠ 1 := by
      rw [hu0]; exact hdart
    have hnc' : ∀ d₁ d₀ : Dart H, M.faceOf d₁ = M.faceOf d₀ →
        d₁.tail = Sum.inl (uC ⟨0, by omega⟩) → d₀.head = Sum.inl (uC ⟨t, by omega⟩) → False := by
      rw [hu0, hut]; exact hnc
    rcases lemma44_of_no_v1_dart hHbr h4 M D.pm D.hpm n (by omega) uC wC huC_inj hwC_inj hpmC hadj_next
        t (by omega) (by omega) hnc' xC hxC_iff S₁ hS1_rev hS1_flip hS1_avoid 1 hno_v1 with
      ⟨i, j, L, hi1, hit, hj_case, hL, hL_noC, hL_side, _⟩ |
      ⟨i, j, L, hit, hj1, hjt, hL, hL_noC, hL_side, _⟩
    · right; right
      have hL_av := hL_av_full L hL_noC hL_side
      have hui : uC i = D.P21[i.val - 1]'(by omega) :=
        (congrArg uC (Fin.ext (by dsimp; omega) : i = ⟨1 + (i.val - 1), by omega⟩)).trans (huP2 (i.val - 1) (by omega))
      have hui_ne_u1 : (uC i).1 ≠ u₁ := fun h ↦ (D.hP21_av (uC i) (hui ▸ List.getElem_mem (by omega))).1 (Subtype.ext h)
      have hwj : wC j = D.pm v₁ ∨ ∃ m : ℕ, ∃ hm : m < D.P11.length, wC j = D.pm (D.P11[m]'hm) := by
        rcases hj_case with hgt | hj0
        · right
          refine ⟨D.P11.length - 1 - (j.val - (t + 1)), by omega, ?_⟩
          have hj_eq : wC j = wC ⟨1 + D.P21.length + 1 + (j.val - (t + 1)), by omega⟩ := congrArg wC (Fin.ext (by dsimp [t]; omega))
          rw [hj_eq, ← hpmC, huP1 (j.val - (t + 1)) (by omega)]
        · left
          have hj_eq : wC j = wC ⟨0, by omega⟩ := congrArg wC (Fin.ext hj0)
          rw [hj_eq, ← hpmC, hu0]
      exact ⟨(uC i).1, wC j, L, Or.inr ⟨i.val - 1, by omega, congrArg Subtype.val hui⟩, hwj,
        altChain_lift_pair hdeg D.hc_pair D.pm hL hui_ne_u1 (fun u hu ↦ (hL_av u hu).2.1),
        hL_av, hL_side⟩
    · right; left
      have hL_av := hL_av_full L hL_noC hL_side
      have hui : uC i = D.P11[D.P11.length - 1 - (i.val - (t + 1))]'(by omega) :=
        (congrArg uC (Fin.ext (by dsimp [t]; omega) : i = ⟨1 + D.P21.length + 1 + (i.val - (t + 1)), by omega⟩)).trans (huP1 (i.val - (t + 1)) (by omega))
      have hui_ne_u1 : (uC i).1 ≠ u₁ := fun h ↦ (D.hP11_av (uC i) (hui ▸ List.getElem_mem (by omega))).1 (Subtype.ext h)
      have hwj : wC j = D.z₂ ∨ ∃ m : ℕ, ∃ hm : m < D.P21.length, wC j = D.pm (D.P21[m]'hm) := by
        by_cases hjeq : j.val = t
        · left
          have hj_eq : wC j = wC ⟨t, by omega⟩ := congrArg wC (Fin.ext hjeq)
          rw [hj_eq, ← hpmC, hut, D.hv0_pm]
        · right
          refine ⟨j.val - 1, by omega, ?_⟩
          have hj_eq : wC j = wC ⟨1 + (j.val - 1), by omega⟩ := congrArg wC (Fin.ext (by dsimp; omega))
          rw [hj_eq, ← hpmC, huP2 (j.val - 1) (by omega)]
      exact ⟨(uC i).1, wC j, L, Or.inr ⟨D.P11.length - 1 - (i.val - (t + 1)), by omega, congrArg Subtype.val hui⟩, hwj,
        altChain_lift_pair hdeg D.hc_pair D.pm hL hui_ne_u1 (fun u hu ↦ (hL_av u hu).2.1),
        hL_av, hL_side⟩

/-- Helper: for any face indicator S that doesn't cross any edge incident to v, S is constant on all darts with tail v. -/
private lemma side_const_at_tail_of_rev {H : BipGraph U W} (M : SphereBipMap H) (S : M.F → ZMod 2)
    (v : U ⊕ W) (hrev : ∀ d : Dart H, d.tail = v → S (M.faceOf d) = S (M.faceOf (Dart.rev d))) :
    ∀ d₁ d₂ : Dart H, d₁.tail = v → d₂.tail = v → S (M.faceOf d₁) = S (M.faceOf d₂) := by
  intro d₁ d₂ h1 h2
  have hσ_step : ∀ d : Dart H, d.tail = v → S (M.faceOf (M.σ d)) = S (M.faceOf d) := by
    intro d hd
    have hφ : M.φ (Dart.rev d) = M.σ d := by
      change M.σ (Dart.rev (Dart.rev d)) = M.σ d; rw [Dart.rev_rev]
    rw [← hφ, M.faceOf_φ (Dart.rev d)]
    exact (hrev d hd).symm
  obtain ⟨k, rfl⟩ := M.σ_trans d₁ d₂ (h1.trans h2.symm)
  clear h2
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk_tail : ((M.σ^[k]) d₁).tail = v := by
      clear ih
      induction k with
      | zero => exact h1
      | succ m ihm => rw [Function.iterate_succ_apply', M.tail_σ, ihm]
    rw [Function.iterate_succ_apply', hσ_step _ hk_tail, ih]

/-- Helper: along an AltChain Q avoiding B, if S doesn't cross darts with tail ∉ B, then S at the
first edge's head-dart equals S at the last edge's tail-dart (and equals S on all darts of Q). -/
private lemma altChain_S_end_eq_start {H : BipGraph U W} (M : SphereBipMap H)
    (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    (S : M.F → ZMod 2) (B : Set (U ⊕ W))
    (hS_rev : ∀ d : Dart H, d.tail ∉ B → S (M.faceOf d) = S (M.faceOf (Dart.rev d)))
    (a : U) (w_end : W) (Q : List U) (hQ : AltChain H pm a w_end Q)
    (hQ_av : ∀ u ∈ Q, Sum.inl u ∉ B ∧ Sum.inr (pm u) ∉ B) :
    ∀ (hpos : 0 < Q.length),
      let d_start : Dart H := ⟨((a, pm (Q[0]'hpos)), true), hQ.head_adj hpos⟩
      let d_end : Dart H := ⟨((Q[Q.length - 1]'(by omega), w_end), false), hQ.last_adj hpos⟩
      S (M.faceOf d_end) = S (M.faceOf d_start) ∧
      (∀ u ∈ Q, ∀ d : Dart H, d.tail = Sum.inl u → S (M.faceOf d) = S (M.faceOf d_start)) := by
  intro hpos d_start d_end
  have hS_vtx : ∀ v : U ⊕ W, v ∉ B → ∀ d₁ d₂ : Dart H, d₁.tail = v → d₂.tail = v → S (M.faceOf d₁) = S (M.faceOf d₂) :=
    fun v hv ↦ side_const_at_tail_of_rev M S v (fun d hd ↦ hS_rev d (hd.symm ▸ hv))
  have hall : ∀ u ∈ Q, ∀ d : Dart H, d.tail = Sum.inl u → S (M.faceOf d) = S (M.faceOf d_start) := by
    apply altChain_S_const_of_avoid M pm hpm S B hS_rev hS_vtx a w_end Q hQ hQ_av (S (M.faceOf d_start))
    intro d hd
    have hfe : feW pm w_end Q = pm (Q[0]'hpos) := feW_eq_head6 pm w_end Q hpos
    have hdeq : d.1.1 = d_start.1.1 := hd.trans (Prod.ext rfl hfe)
    cases hb : d.1.2 with
    | true =>
      have : d = d_start := Subtype.ext (Prod.ext hdeq hb)
      rw [this]
    | false =>
      have hrev : Dart.rev d = d_start := Subtype.ext (Prod.ext hdeq (by change (!d.1.2) = true; rw [hb]; rfl))
      have htail : (Dart.rev d).tail ∉ B := by
        rw [hrev]; simpa [d_start, Dart.tail] using (hQ_av _ (List.getElem_mem hpos)).2
      have hsr := hS_rev (Dart.rev d) htail
      rw [Dart.rev_rev] at hsr
      rw [← hrev, hsr.symm]
  exact ⟨hall _ (List.getElem_mem (by omega)) d_end rfl, hall⟩

/-- Helper: given an AltChain Q in H avoiding {v₁, v₀} ∪ P11 ∪ P12 ∪ P21 ∪ P22,
going between a ∈ P11 ∪ P12 and w_end ∈ {z₂} ∪ pm(P21 ∪ P22), OR between a ∈ P21 ∪ P22
and w_end ∈ {z₁, pm v₁} ∪ pm(P11 ∪ P12), Q lies wholly in S₁ = 1 or wholly in S₂ = 1! -/
private lemma h32b_Q_in_S1_or_S2
    {G : BipGraph U W} {u₀ u₁ u₂ c₁ c₂ : U} {w₀ : W}
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hHbr : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).IsBrace)
    (h4 : 4 ≤ Fintype.card {u : U // u ≠ u₂})
    (M : SphereBipMap (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂))
    (D : H32bData G u₀ u₁ u₂ w₀ hdeg c₁ c₂)
    (S₁ S₂ : M.F → ZMod 2) (hal : H32bAligned M D S₁ S₂)
    (a : {u : U // u ≠ u₂}) (w_end : {w : W // w ≠ w₀})
    (Q : List {u : U // u ≠ u₂})
    (hQ : AltChain (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) D.pm a w_end Q)
    (hQ_av : ∀ u ∈ Q, u ≠ ⟨u₁, hdeg.1⟩ ∧ u ≠ ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ ∧
      u ∉ D.P11 ∧ u ∉ D.P12 ∧ u ∉ D.P21 ∧ u ∉ D.P22)
    (hdir : ((a ∈ D.P11 ∨ a ∈ D.P12) ∧ (w_end = D.z₂ ∨ (∃ u ∈ D.P21, w_end = D.pm u) ∨ (∃ u ∈ D.P22, w_end = D.pm u))) ∨
            ((a ∈ D.P21 ∨ a ∈ D.P22) ∧ (w_end = D.z₁ ∨ w_end = D.pm ⟨u₁, hdeg.1⟩ ∨ (∃ u ∈ D.P11, w_end = D.pm u) ∨ (∃ u ∈ D.P12, w_end = D.pm u)))) :
    ((∀ d : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂), d.1.1 = (a, feW D.pm w_end Q) → S₁ (M.faceOf d) = 1) ∧
     (∀ u ∈ Q, ∀ d : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂), d.tail = Sum.inl u → S₁ (M.faceOf d) = 1) ∧
     (∀ (hpos : 0 < Q.length), S₁ (M.faceOf ⟨((Q[Q.length - 1]'(by omega), w_end), true), hQ.last_adj hpos⟩) = 1)) ∨
    ((∀ d : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂), d.1.1 = (a, feW D.pm w_end Q) → S₂ (M.faceOf d) = 1) ∧
     (∀ u ∈ Q, ∀ d : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂), d.tail = Sum.inl u → S₂ (M.faceOf d) = 1) ∧
     (∀ (hpos : 0 < Q.length), S₂ (M.faceOf ⟨((Q[Q.length - 1]'(by omega), w_end), true), hQ.last_adj hpos⟩) = 1)) := by
  classical
  let H := bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂
  let v₁ : {u : U // u ≠ u₂} := ⟨u₁, hdeg.1⟩
  let v₀ : {u : U // u ≠ u₂} := ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩
  have : Nonempty ({u : U // u ≠ u₂} ⊕ {w : W // w ≠ w₀}) := ⟨Sum.inl v₁⟩
  have : Nonempty M.F := ⟨M.faceOf ⟨((v₁, D.pm v₁), false), D.hpm v₁⟩⟩
  have hconn := isBipConnected_of_isBrace hHbr h4 D.pm D.hpm
  obtain ⟨S_D1, S_D2, hsum, hSD1_0, hSD2_0, hSD1_revU, hSD2_revU, hSD1_revW, hSD2_revW⟩ :=
    h32b_four_regions M hconn D S₁ S₂ hal
  let B : Set ({u : U // u ≠ u₂} ⊕ {w : W // w ≠ w₀}) :=
    { v | (∃ u, (u = v₁ ∨ u = v₀ ∨ u ∈ D.P11 ∨ u ∈ D.P12 ∨ u ∈ D.P21 ∨ u ∈ D.P22) ∧ v = Sum.inl u) ∨
          (∃ w, (w = D.z₁ ∨ w = D.z₂ ∨ w = D.pm v₁ ∨ (∃ u ∈ D.P11, w = D.pm u) ∨ (∃ u ∈ D.P12, w = D.pm u) ∨
            (∃ u ∈ D.P21, w = D.pm u) ∨ (∃ u ∈ D.P22, w = D.pm u)) ∧ v = Sum.inr w) }
  have hQ_avB : ∀ u ∈ Q, Sum.inl u ∉ B ∧ Sum.inr (D.pm u) ∉ B := fun u hu ↦ by
    have hav := hQ_av u hu
    refine ⟨?_, ?_⟩
    · rintro (⟨x, hx, heq⟩ | ⟨_, _, heq⟩)
      · have hxu : u = x := Sum.inl.inj heq; subst hxu
        rcases hx with rfl | rfl | h | h | h | h
        · exact hav.1 rfl
        · exact hav.2.1 rfl
        · exact hav.2.2.1 h
        · exact hav.2.2.2.1 h
        · exact hav.2.2.2.2.1 h
        · exact hav.2.2.2.2.2 h
      · exact Sum.inl_ne_inr heq
    · rintro (⟨_, _, heq⟩ | ⟨w, hw, heq⟩)
      · exact Sum.inr_ne_inl heq
      · have hwu : D.pm u = w := Sum.inr.inj heq; subst hwu
        rcases hw with hz1 | hz2 | hpmv1 | ⟨x, hx, hpmx⟩ | ⟨x, hx, hpmx⟩ | ⟨x, hx, hpmx⟩ | ⟨x, hx, hpmx⟩
        · by_cases hp11 : D.P11.length = 0
          · exact hav.1 (D.pm.injective (hz1.trans (D.hP11.empty_eq hp11).symm))
          · exact hav.2.2.1 ((D.pm.injective (hz1.trans (D.hP11.last_eq (by omega)).symm)) ▸ List.getElem_mem (by omega))
        · exact hav.2.1 (D.pm.injective (hz2.trans D.hv0_pm.symm))
        · exact hav.1 (D.pm.injective hpmv1)
        · exact hav.2.2.1 ((D.pm.injective hpmx) ▸ hx)
        · exact hav.2.2.2.1 ((D.pm.injective hpmx) ▸ hx)
        · exact hav.2.2.2.2.1 ((D.pm.injective hpmx) ▸ hx)
        · exact hav.2.2.2.2.2 ((D.pm.injective hpmx) ▸ hx)
  have hS1_rev : ∀ d : Dart H, d.tail ∉ B → S₁ (M.faceOf d) = S₁ (M.faceOf (Dart.rev d)) := fun d hd ↦ by
    apply faceBdryMap_eq_zero_imp M S₁ d
    by_contra hne
    have hc1 := (hal.hC1 d).mp hne
    rcases d with ⟨⟨⟨u, w⟩, b⟩, had⟩
    cases b
    · apply hd; left
      rcases hc1 with ⟨hu, _⟩ | ⟨hu, _⟩ | ⟨x, hx, hu, _⟩ | ⟨x, hx, hu, _⟩
      · exact ⟨v₁, Or.inl rfl, congrArg Sum.inl hu⟩
      · exact ⟨v₀, Or.inr (Or.inl rfl), congrArg Sum.inl hu⟩
      · exact ⟨x, Or.inr (Or.inr (Or.inl hx)), congrArg Sum.inl hu⟩
      · exact ⟨x, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx)))), congrArg Sum.inl hu⟩
    · apply hd; right
      rcases hc1 with ⟨_, rfl | hw⟩ | ⟨_, rfl | rfl⟩ | ⟨x, hx, _, rfl | ⟨i, hi, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩⟩ |
          ⟨x, hx, _, rfl | ⟨i, hi, _, ⟨_, rfl⟩ | ⟨hlt, rfl⟩⟩⟩
      · exact ⟨D.pm v₁, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
      · by_cases hp21 : D.P21.length = 0
        · exact ⟨D.z₂, Or.inr (Or.inl rfl), congrArg Sum.inr (hw.trans (feW_eq_nil6 _ _ _ hp21))⟩
        · exact ⟨D.pm (D.P21[0]'(by omega)), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, List.getElem_mem (by omega), rfl⟩))))), congrArg Sum.inr (hw.trans (feW_eq_head6 _ _ _ (by omega)))⟩
      · exact ⟨D.z₂, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨D.z₁, Or.inl rfl, rfl⟩
      · exact ⟨D.pm x, Or.inr (Or.inr (Or.inr (Or.inl ⟨x, hx, rfl⟩))), rfl⟩
      · exact ⟨D.pm v₁, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
      · exact ⟨D.pm (D.P11[i - 1]'(by omega)), Or.inr (Or.inr (Or.inr (Or.inl ⟨_, List.getElem_mem _, rfl⟩))), rfl⟩
      · exact ⟨D.pm x, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, hx, rfl⟩))))), rfl⟩
      · exact ⟨D.z₂, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨D.pm (D.P21[i + 1]'hlt), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, List.getElem_mem hlt, rfl⟩))))), rfl⟩
  have hS2_rev : ∀ d : Dart H, d.tail ∉ B → S₂ (M.faceOf d) = S₂ (M.faceOf (Dart.rev d)) := fun d hd ↦ by
    apply faceBdryMap_eq_zero_imp M S₂ d
    by_contra hne
    have hc2 := (hal.hC2 d).mp hne
    rcases d with ⟨⟨⟨u, w⟩, b⟩, had⟩
    cases b
    · apply hd; left
      rcases hc2 with ⟨hu, _⟩ | ⟨hu, _⟩ | ⟨x, hx, hu, _⟩ | ⟨x, hx, hu, _⟩
      · exact ⟨v₁, Or.inl rfl, congrArg Sum.inl hu⟩
      · exact ⟨v₀, Or.inr (Or.inl rfl), congrArg Sum.inl hu⟩
      · exact ⟨x, Or.inr (Or.inr (Or.inr (Or.inl hx))), congrArg Sum.inl hu⟩
      · exact ⟨x, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx)))), congrArg Sum.inl hu⟩
    · apply hd; right
      rcases hc2 with ⟨_, hw | hw⟩ | ⟨_, rfl | rfl⟩ | ⟨x, hx, _, rfl | ⟨i, hi, _, ⟨_, rfl⟩ | ⟨hlt, rfl⟩⟩⟩ |
          ⟨x, hx, _, rfl | ⟨i, hi, _, ⟨_, rfl⟩ | ⟨hlt, rfl⟩⟩⟩
      · by_cases hp12 : D.P12.length = 0
        · exact ⟨D.z₁, Or.inl rfl, congrArg Sum.inr (hw.trans (feW_eq_nil6 _ _ _ hp12))⟩
        · exact ⟨D.pm (D.P12[0]'(by omega)), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, List.getElem_mem (by omega), rfl⟩)))), congrArg Sum.inr (hw.trans (feW_eq_head6 _ _ _ (by omega)))⟩
      · by_cases hp22 : D.P22.length = 0
        · exact ⟨D.z₂, Or.inr (Or.inl rfl), congrArg Sum.inr (hw.trans (feW_eq_nil6 _ _ _ hp22))⟩
        · exact ⟨D.pm (D.P22[0]'(by omega)), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, List.getElem_mem (by omega), rfl⟩))))), congrArg Sum.inr (hw.trans (feW_eq_head6 _ _ _ (by omega)))⟩
      · exact ⟨D.z₂, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨D.z₁, Or.inl rfl, rfl⟩
      · exact ⟨D.pm x, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, hx, rfl⟩)))), rfl⟩
      · exact ⟨D.z₁, Or.inl rfl, rfl⟩
      · exact ⟨D.pm (D.P12[i + 1]'hlt), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, List.getElem_mem hlt, rfl⟩)))), rfl⟩
      · exact ⟨D.pm x, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x, hx, rfl⟩))))), rfl⟩
      · exact ⟨D.z₂, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨D.pm (D.P22[i + 1]'hlt), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, List.getElem_mem hlt, rfl⟩))))), rfl⟩
  have hSD1_rev : ∀ d : Dart H, d.tail ∉ B → S_D1 (M.faceOf d) = S_D1 (M.faceOf (Dart.rev d)) := fun d hd ↦ by
    rcases d with ⟨⟨⟨u, w⟩, b⟩, had⟩
    cases b
    · exact hSD1_revU _ (fun x hx ↦ by
        subst hx
        exact ⟨fun h ↦ hd (Or.inl ⟨u, Or.inl h, rfl⟩),
          fun h ↦ hd (Or.inl ⟨u, Or.inr (Or.inr (Or.inl h)), rfl⟩),
          fun h ↦ hd (Or.inl ⟨u, Or.inr (Or.inr (Or.inr (Or.inl h))), rfl⟩)⟩)
    · exact hSD1_revW _
        (fun h ↦ hd (Or.inr ⟨w, Or.inl h, rfl⟩))
        (fun h ↦ hd (Or.inr ⟨w, Or.inr (Or.inr (Or.inl h)), rfl⟩))
        (fun x hx h ↦ hd (Or.inr ⟨w, Or.inr (Or.inr (Or.inr (Or.inl ⟨x, hx, h⟩))), rfl⟩))
        (fun x hx h ↦ hd (Or.inr ⟨w, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, hx, h⟩)))), rfl⟩))
  have hSD2_rev : ∀ d : Dart H, d.tail ∉ B → S_D2 (M.faceOf d) = S_D2 (M.faceOf (Dart.rev d)) := fun d hd ↦ by
    rcases d with ⟨⟨⟨u, w⟩, b⟩, had⟩
    cases b
    · exact hSD2_revU _ (fun x hx ↦ by
        subst hx
        exact ⟨fun h ↦ hd (Or.inl ⟨u, Or.inl h, rfl⟩),
          fun h ↦ hd (Or.inl ⟨u, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))), rfl⟩),
          fun h ↦ hd (Or.inl ⟨u, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))), rfl⟩)⟩)
    · exact hSD2_revW _
        (fun h ↦ hd (Or.inr ⟨w, Or.inr (Or.inl h), rfl⟩))
        (fun x hx h ↦ hd (Or.inr ⟨w, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, hx, h⟩))))), rfl⟩))
        (fun x hx h ↦ hd (Or.inr ⟨w, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x, hx, h⟩))))), rfl⟩))
  have hnot_C1_C2_empty : Q = [] →
      (∀ d : Dart H, d.1.1 = (a, w_end) → ¬ isC1Edge D d ∧ ¬ isC2Edge D d) := by
    intro hQnil d hd
    have ha_ne_v1 : a ≠ v₁ := by
      rcases hdir with ⟨ha | ha, _⟩ | ⟨ha | ha, _⟩
      · exact (D.hP11_av a ha).1
      · exact (D.hP12_av a ha).1
      · exact (D.hP21_av a ha).1
      · exact (D.hP22_av a ha).1
    have ha_ne_v0 : a ≠ v₀ := by
      rcases hdir with ⟨ha | ha, _⟩ | ⟨ha | ha, _⟩
      · exact (D.hP11_av a ha).2
      · exact (D.hP12_av a ha).2
      · exact (D.hP21_av a ha).2
      · exact (D.hP22_av a ha).2
    have hdu : d.1.1.1 = a := congrArg Prod.fst hd
    have hdw : d.1.1.2 = w_end := congrArg Prod.snd hd
    have hdisj_w : ∀ x, (a ∈ D.P11 ∨ a ∈ D.P12) → (x = v₁ ∨ x ∈ D.P11 ∨ x ∈ D.P12) → w_end ≠ D.pm x := by
      intro x ha1 hx hweq
      rcases hdir with ⟨_, hw2⟩ | ⟨ha2, _⟩
      · rcases hw2 with rfl | ⟨y, hy, hwy⟩ | ⟨y, hy, hwy⟩
        · have hx0 : x = v₀ := D.pm.injective (hweq.symm.trans D.hv0_pm.symm)
          subst hx0
          rcases hx with h | h | h
          · exact (u0_ne_u1_u2_of_hasDegTwoW hdeg).1 (congrArg Subtype.val h)
          · exact (D.hP11_av v₀ h).2 rfl
          · exact (D.hP12_av v₀ h).2 rfl
        · have hxy : x = y := D.pm.injective (hweq.symm.trans hwy)
          subst hxy
          rcases hx with rfl | h | h
          · exact (D.hP21_av v₁ hy).1 rfl
          · exact D.h11_21 x h hy
          · exact D.h12_21 x h hy
        · have hxy : x = y := D.pm.injective (hweq.symm.trans hwy)
          subst hxy
          rcases hx with rfl | h | h
          · exact (D.hP22_av v₁ hy).1 rfl
          · exact D.h11_22 x h hy
          · exact D.h12_22 x h hy
      · rcases ha1 with h1 | h1 <;> rcases ha2 with h2 | h2
        · exact D.h11_21 a h1 h2
        · exact D.h11_22 a h1 h2
        · exact D.h12_21 a h1 h2
        · exact D.h12_22 a h1 h2
    have hdisj_z1 : (a ∈ D.P11 ∨ a ∈ D.P12) → w_end ≠ D.z₁ := fun ha1 hweq ↦ by
      by_cases hp11 : D.P11.length = 0
      · exact hdisj_w v₁ ha1 (Or.inl rfl) (hweq.trans (D.hP11.empty_eq hp11).symm)
      · exact hdisj_w _ ha1 (Or.inr (Or.inl (List.getElem_mem (by omega)))) (hweq.trans (D.hP11.last_eq (by omega)).symm)
    have hdisj_w2 : ∀ x, (a ∈ D.P21 ∨ a ∈ D.P22) → (x = v₀ ∨ x ∈ D.P21 ∨ x ∈ D.P22) → w_end ≠ D.pm x := by
      intro x ha2 hx hweq
      rcases hdir with ⟨ha1, _⟩ | ⟨_, hw1⟩
      · rcases ha1 with h1 | h1 <;> rcases ha2 with h2 | h2
        · exact D.h11_21 a h1 h2
        · exact D.h11_22 a h1 h2
        · exact D.h12_21 a h1 h2
        · exact D.h12_22 a h1 h2
      · have hnot_z1 : D.pm x ≠ D.z₁ := fun hxz1 ↦ by
          by_cases hp11 : D.P11.length = 0
          · have hxv1 : x = v₁ := D.pm.injective (hxz1.trans (D.hP11.empty_eq hp11).symm)
            subst hxv1
            rcases hx with h | h | h
            · exact (u0_ne_u1_u2_of_hasDegTwoW hdeg).1 (congrArg Subtype.val h).symm
            · exact (D.hP21_av v₁ h).1 rfl
            · exact (D.hP22_av v₁ h).1 rfl
          · have hxp : x ∈ D.P11 := (D.pm.injective (hxz1.trans (D.hP11.last_eq (by omega)).symm)) ▸ List.getElem_mem (by omega)
            rcases hx with rfl | h | h
            · exact (D.hP11_av v₀ hxp).2 rfl
            · exact D.h11_21 x hxp h
            · exact D.h11_22 x hxp h
        rcases hw1 with rfl | rfl | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
        · exact hnot_z1 hweq.symm
        · have hxv1 : x = v₁ := D.pm.injective hweq.symm
          subst hxv1
          rcases hx with h | h | h
          · exact (u0_ne_u1_u2_of_hasDegTwoW hdeg).1 (congrArg Subtype.val h).symm
          · exact (D.hP21_av v₁ h).1 rfl
          · exact (D.hP22_av v₁ h).1 rfl
        · have hxy : x = y := D.pm.injective hweq.symm
          subst hxy
          rcases hx with rfl | h | h
          · exact (D.hP11_av v₀ hy).2 rfl
          · exact D.h11_21 x hy h
          · exact D.h11_22 x hy h
        · have hxy : x = y := D.pm.injective hweq.symm
          subst hxy
          rcases hx with rfl | h | h
          · exact (D.hP12_av v₀ hy).2 rfl
          · exact D.h12_21 x hy h
          · exact D.h12_22 x hy h
    constructor
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨u, hu, hu_d, hw | ⟨i, hi, hu_eq, ⟨_, hw⟩ | ⟨_, hw⟩⟩⟩ |
          ⟨u, hu, hu_d, hw | ⟨i, hi, hu_eq, ⟨_, hw⟩ | ⟨hlt, hw⟩⟩⟩)
      · exact ha_ne_v1 (hdu.symm.trans h1)
      · exact ha_ne_v0 (hdu.symm.trans h1)
      · have hua : a = u := hdu.symm.trans hu_d; subst hua
        exact hdisj_w a (Or.inl hu) (Or.inr (Or.inl hu)) (hdw.symm.trans hw)
      · have hua : a = u := hdu.symm.trans hu_d; subst hua
        exact hdisj_w v₁ (Or.inl hu) (Or.inl rfl) (hdw.symm.trans hw)
      · have hua : a = u := hdu.symm.trans hu_d; subst hua
        exact hdisj_w _ (Or.inl hu) (Or.inr (Or.inl (List.getElem_mem _))) (hdw.symm.trans hw)
      · have hua : a = u := hdu.symm.trans hu_d; subst hua
        exact hdisj_w2 a (Or.inl hu) (Or.inr (Or.inl hu)) (hdw.symm.trans hw)
      · have hua : a = u := hdu.symm.trans hu_d; subst hua
        exact hdisj_w2 v₀ (Or.inl hu) (Or.inl rfl) (hdw.symm.trans (hw.trans D.hv0_pm.symm))
      · have hua : a = u := hdu.symm.trans hu_d; subst hua
        exact hdisj_w2 _ (Or.inl hu) (Or.inr (Or.inl (List.getElem_mem hlt))) (hdw.symm.trans hw)
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨u, hu, hu_d, hw | ⟨i, hi, hu_eq, ⟨_, hw⟩ | ⟨hlt, hw⟩⟩⟩ |
          ⟨u, hu, hu_d, hw | ⟨i, hi, hu_eq, ⟨_, hw⟩ | ⟨hlt, hw⟩⟩⟩)
      · exact ha_ne_v1 (hdu.symm.trans h1)
      · exact ha_ne_v0 (hdu.symm.trans h1)
      · have hua : a = u := hdu.symm.trans hu_d; subst hua
        exact hdisj_w a (Or.inr hu) (Or.inr (Or.inr hu)) (hdw.symm.trans hw)
      · have hua : a = u := hdu.symm.trans hu_d; subst hua
        exact hdisj_z1 (Or.inr hu) (hdw.symm.trans hw)
      · have hua : a = u := hdu.symm.trans hu_d; subst hua
        exact hdisj_w _ (Or.inr hu) (Or.inr (Or.inr (List.getElem_mem hlt))) (hdw.symm.trans hw)
      · have hua : a = u := hdu.symm.trans hu_d; subst hua
        exact hdisj_w2 a (Or.inr hu) (Or.inr (Or.inr hu)) (hdw.symm.trans hw)
      · have hua : a = u := hdu.symm.trans hu_d; subst hua
        exact hdisj_w2 v₀ (Or.inr hu) (Or.inl rfl) (hdw.symm.trans (hw.trans D.hv0_pm.symm))
      · have hua : a = u := hdu.symm.trans hu_d; subst hua
        exact hdisj_w2 _ (Or.inr hu) (Or.inr (Or.inr (List.getElem_mem hlt))) (hdw.symm.trans hw)
  by_cases hQlen : Q.length = 0
  ·
    have hQnil : Q = [] := List.eq_nil_of_length_eq_zero hQlen
    have hadj_aw : H.adj a w_end := hQ.empty_adj hQlen
    let d_f : Dart H := ⟨((a, w_end), false), hadj_aw⟩
    let d_t : Dart H := ⟨((a, w_end), true), hadj_aw⟩
    have hnot12 := hnot_C1_C2_empty hQnil d_f rfl
    have hS1_ft : S₁ (M.faceOf d_f) = S₁ (M.faceOf d_t) := by
      have h0 : faceBdryMap M S₁ d_f.edge = 0 := by
        by_contra hne; exact hnot12.1 ((hal.hC1 d_f).mp hne)
      exact faceBdryMap_eq_zero_imp M S₁ d_f h0
    have hS2_ft : S₂ (M.faceOf d_f) = S₂ (M.faceOf d_t) := by
      have h0 : faceBdryMap M S₂ d_f.edge = 0 := by
        by_contra hne; exact hnot12.2 ((hal.hC2 d_f).mp hne)
      exact faceBdryMap_eq_zero_imp M S₂ d_f h0
    have hSD1_dt : S_D1 (M.faceOf d_t) = 0 := by
      rcases hdir with ⟨_, hw2⟩ | ⟨ha2, _⟩
      · apply hSD1_0 d_t
        rcases hw2 with rfl | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl ⟨u, hu, Or.inr rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨u, hu, Or.inr rfl⟩))
      · have h0 : S_D1 (M.faceOf d_f) = 0 := by
          apply hSD1_0 d_f
          rcases ha2 with h | h
          · exact Or.inr (Or.inr (Or.inl ⟨a, h, Or.inl rfl⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨a, h, Or.inl rfl⟩))
        rw [← h0]; exact (hSD1_revU d_f (fun x hx ↦ by
          have hx' : a = x := hx; subst hx'
          rcases ha2 with h | h
          · exact ⟨(D.hP21_av a h).1, fun h11 ↦ D.h11_21 a h11 h, fun h12 ↦ D.h12_21 a h12 h⟩
          · exact ⟨(D.hP22_av a h).1, fun h11 ↦ D.h11_22 a h11 h, fun h12 ↦ D.h12_22 a h12 h⟩)).symm
    have hSD2_dt : S_D2 (M.faceOf d_t) = 0 := by
      rcases hdir with ⟨ha1, _⟩ | ⟨_, hw1⟩
      · have h0 : S_D2 (M.faceOf d_f) = 0 := by
          apply hSD2_0 d_f
          rcases ha1 with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, h, Or.inl rfl⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, h, Or.inl rfl⟩)))
        rw [← h0]; exact (hSD2_revU d_f (fun x hx ↦ by
          have hx' : a = x := hx; subst hx'
          rcases ha1 with h | h
          · exact ⟨(D.hP11_av a h).1, D.h11_21 a h, D.h11_22 a h⟩
          · exact ⟨(D.hP12_av a h).1, D.h12_21 a h, D.h12_22 a h⟩)).symm
      · apply hSD2_0 d_t
        rcases hw1 with rfl | rfl | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u, hu, Or.inr rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu, Or.inr rfl⟩)))
    have h12 : S₁ (M.faceOf d_t) = 1 ∨ S₂ (M.faceOf d_t) = 1 := by
      have hs := hsum (M.faceOf d_t)
      rw [hSD1_dt, hSD2_dt] at hs
      generalize S₁ (M.faceOf d_t) = x at hs ⊢
      generalize S₂ (M.faceOf d_t) = y at hs ⊢
      revert x y hs; decide
    rcases h12 with h1 | h2
    · left
      refine ⟨fun d hd ↦ ?_, fun u hu ↦ by simp [hQnil] at hu, fun hpos ↦ by omega⟩
      have hdeq : d.1.1 = (a, w_end) := hd.trans (Prod.ext rfl (by simp [hQnil, feW]))
      cases hb : d.1.2 with
      | false =>
        have : d = d_f := Subtype.ext (Prod.ext hdeq hb)
        rw [this, hS1_ft, h1]
      | true =>
        have : d = d_t := Subtype.ext (Prod.ext hdeq hb)
        rw [this, h1]
    · right
      refine ⟨fun d hd ↦ ?_, fun u hu ↦ by simp [hQnil] at hu, fun hpos ↦ by omega⟩
      have hdeq : d.1.1 = (a, w_end) := hd.trans (Prod.ext rfl (by simp [hQnil, feW]))
      cases hb : d.1.2 with
      | false =>
        have : d = d_f := Subtype.ext (Prod.ext hdeq hb)
        rw [this, hS2_ft, h2]
      | true =>
        have : d = d_t := Subtype.ext (Prod.ext hdeq hb)
        rw [this, h2]
  · have hpos : 0 < Q.length := by omega
    let d_start_f : Dart H := ⟨((a, D.pm (Q[0]'hpos)), false), hQ.head_adj hpos⟩
    let d_start_t : Dart H := ⟨((a, D.pm (Q[0]'hpos)), true), hQ.head_adj hpos⟩
    let d_end_f : Dart H := ⟨((Q[Q.length - 1]'(by omega), w_end), false), hQ.last_adj hpos⟩
    let d_end_t : Dart H := ⟨((Q[Q.length - 1]'(by omega), w_end), true), hQ.last_adj hpos⟩
    have hq0_notB := (hQ_avB _ (List.getElem_mem hpos)).2
    have hql_notB : d_end_f.tail ∉ B := (hQ_avB (Q[Q.length - 1]'(by omega)) (List.getElem_mem (by omega))).1
    have hS1_end := altChain_S_end_eq_start M D.pm D.hpm S₁ B hS1_rev a w_end Q hQ hQ_avB hpos
    have hS2_end := altChain_S_end_eq_start M D.pm D.hpm S₂ B hS2_rev a w_end Q hQ hQ_avB hpos
    have hSD1_end := altChain_S_end_eq_start M D.pm D.hpm S_D1 B hSD1_rev a w_end Q hQ hQ_avB hpos
    have hSD2_end := altChain_S_end_eq_start M D.pm D.hpm S_D2 B hSD2_rev a w_end Q hQ hQ_avB hpos
    have hSD1_0_st : S_D1 (M.faceOf d_start_t) = 0 := by
      rcases hdir with ⟨_, hw2⟩ | ⟨ha2, _⟩
      · rw [← hSD1_end.1, hSD1_rev d_end_f hql_notB]
        apply hSD1_0 d_end_t
        rcases hw2 with rfl | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl ⟨u, hu, Or.inr rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨u, hu, Or.inr rfl⟩))
      · rw [hSD1_rev d_start_t hq0_notB]
        apply hSD1_0 d_start_f
        rcases ha2 with h | h
        · exact Or.inr (Or.inr (Or.inl ⟨a, h, Or.inl rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨a, h, Or.inl rfl⟩))
    have hSD2_0_st : S_D2 (M.faceOf d_start_t) = 0 := by
      rcases hdir with ⟨ha1, _⟩ | ⟨_, hw1⟩
      · rw [hSD2_rev d_start_t hq0_notB]
        apply hSD2_0 d_start_f
        rcases ha1 with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, h, Or.inl rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, h, Or.inl rfl⟩)))
      · rw [← hSD2_end.1, hSD2_rev d_end_f hql_notB]
        apply hSD2_0 d_end_t
        rcases hw1 with rfl | rfl | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u, hu, Or.inr rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu, Or.inr rfl⟩)))
    have h12 : S₁ (M.faceOf d_start_t) = 1 ∨ S₂ (M.faceOf d_start_t) = 1 := by
      have hs := hsum (M.faceOf d_start_t)
      rw [hSD1_0_st, hSD2_0_st] at hs
      generalize S₁ (M.faceOf d_start_t) = x at hs ⊢
      generalize S₂ (M.faceOf d_start_t) = y at hs ⊢
      revert x y hs; decide
    rcases h12 with h1 | h2
    · left
      refine ⟨fun d hd ↦ ?_, fun u hu d hd ↦ (hS1_end.2 u hu d hd).trans h1, fun _ ↦ ?_⟩
      · have hdeq : d.1.1 = d_start_t.1.1 := hd.trans (Prod.ext rfl (feW_eq_head6 D.pm w_end Q hpos))
        cases hb : d.1.2 with
        | true => have : d = d_start_t := Subtype.ext (Prod.ext hdeq hb); rw [this, h1]
        | false =>
          have : d = Dart.rev d_start_t := Subtype.ext (Prod.ext hdeq (by change d.1.2 = !true; rw [hb]; rfl))
          rw [this, ← hS1_rev d_start_t hq0_notB, h1]
      · rw [show (⟨((Q[Q.length - 1]'(by omega), w_end), true), hQ.last_adj hpos⟩ : Dart H) = Dart.rev d_end_f from rfl,
          ← hS1_rev d_end_f hql_notB, hS1_end.1, h1]
    · right
      refine ⟨fun d hd ↦ ?_, fun u hu d hd ↦ (hS2_end.2 u hu d hd).trans h2, fun _ ↦ ?_⟩
      · have hdeq : d.1.1 = d_start_t.1.1 := hd.trans (Prod.ext rfl (feW_eq_head6 D.pm w_end Q hpos))
        cases hb : d.1.2 with
        | true => have : d = d_start_t := Subtype.ext (Prod.ext hdeq hb); rw [this, h2]
        | false =>
          have : d = Dart.rev d_start_t := Subtype.ext (Prod.ext hdeq (by change d.1.2 = !true; rw [hb]; rfl))
          rw [this, ← hS2_rev d_start_t hq0_notB, h2]
      · rw [show (⟨((Q[Q.length - 1]'(by omega), w_end), true), hQ.last_adj hpos⟩ : Dart H) = Dart.rev d_end_f from rfl,
          ← hS2_rev d_end_f hql_notB, hS2_end.1, h2]

/-- Helper: S₁ = 0 on all darts with tail in Sum.inr (D.pm u) for u ∈ D.P12 ∪ D.P22. -/
private lemma h32b_S1_zero_at_P12_P22_W
    {G : BipGraph U W} {u₀ u₁ u₂ c₁ c₂ : U} {w₀ : W}
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hHbr : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).IsBrace)
    (h4 : 4 ≤ Fintype.card {u : U // u ≠ u₂})
    (M : SphereBipMap (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂))
    (D : H32bData G u₀ u₁ u₂ w₀ hdeg c₁ c₂)
    (S₁ S₂ : M.F → ZMod 2) (hal : H32bAligned M D S₁ S₂)
    (u : {u : U // u ≠ u₂}) (hu : u ∈ D.P12 ∨ u ∈ D.P22) :
    ∀ d : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂),
      d.tail = Sum.inr (D.pm u) → S₁ (M.faceOf d) = 0 := by
  let H := bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂
  let v₁ : {u : U // u ≠ u₂} := ⟨u₁, hdeg.1⟩
  let v₀ : {u : U // u ≠ u₂} := ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩
  have ⟨hP12_0, hP22_0⟩ := h32b_aligned_P12_P22_S1_0 hHbr h4 hal
  have hu_ne : u ≠ v₁ ∧ u ≠ v₀ ∧ u ∉ D.P11 ∧ u ∉ D.P21 := by
    rcases hu with h | h
    · exact ⟨(D.hP12_av u h).1, (D.hP12_av u h).2, fun h11 ↦ D.h11_12 u h11 h, D.h12_21 u h⟩
    · exact ⟨(D.hP22_av u h).1, (D.hP22_av u h).2, fun h11 ↦ D.h11_22 u h11 h, fun h21 ↦ D.h21_22 u h21 h⟩
  have hpm_not_C1 : ∀ d' : Dart H, d'.tail = Sum.inr (D.pm u) → faceBdryMap M S₁ d'.edge = 0 := by
    intro d' hd'
    by_contra hne
    have hc1 := (hal.hC1 d').mp hne
    have hdw : d'.1.1.2 = D.pm u := by
      rcases d' with ⟨⟨⟨x, y⟩, b⟩, _⟩; cases b <;> simp [Dart.tail] at hd'; exact hd'
    rcases hc1 with ⟨_, hw | hw⟩ | ⟨_, hw | hw⟩ | ⟨x, hx, _, hw | ⟨i, hi, _, ⟨_, hw⟩ | ⟨_, hw⟩⟩⟩ |
        ⟨x, hx, _, hw | ⟨i, hi, _, ⟨_, hw⟩ | ⟨hlt, hw⟩⟩⟩
    · exact hu_ne.1 (D.pm.injective (hdw.symm.trans hw))
    · cases hp21 : D.P21 with
      | nil =>
        have : D.pm u = D.z₂ := hdw.symm.trans (by simpa [hp21, feW] using hw)
        exact hu_ne.2.1 (D.pm.injective (this.trans D.hv0_pm.symm))
      | cons y ys =>
        have : D.pm u = D.pm y := hdw.symm.trans (by simpa [hp21, feW] using hw)
        exact hu_ne.2.2.2 ((D.pm.injective this) ▸ (by simp [hp21]))
    · exact hu_ne.2.1 (D.pm.injective ((hdw.symm.trans hw).trans D.hv0_pm.symm))
    · by_cases hp11 : D.P11.length = 0
      · exact hu_ne.1 (D.pm.injective ((hdw.symm.trans hw).trans (D.hP11.empty_eq hp11).symm))
      · exact hu_ne.2.2.1 ((D.pm.injective ((hdw.symm.trans hw).trans (D.hP11.last_eq (by omega)).symm)) ▸ List.getElem_mem (by omega))
    · exact hu_ne.2.2.1 ((D.pm.injective (hdw.symm.trans hw)) ▸ hx)
    · exact hu_ne.1 (D.pm.injective (hdw.symm.trans hw))
    · exact hu_ne.2.2.1 ((D.pm.injective (hdw.symm.trans hw)) ▸ List.getElem_mem _)
    · exact hu_ne.2.2.2 ((D.pm.injective (hdw.symm.trans hw)) ▸ hx)
    · exact hu_ne.2.1 (D.pm.injective ((hdw.symm.trans hw).trans D.hv0_pm.symm))
    · exact hu_ne.2.2.2 ((D.pm.injective (hdw.symm.trans hw)) ▸ List.getElem_mem hlt)
  have hconst := side_const_at_tail_of_rev M S₁ (Sum.inr (D.pm u))
    (fun d' hd' ↦ faceBdryMap_eq_zero_imp M S₁ d' (hpm_not_C1 d' hd'))
  intro d hd
  let d_pm_t : Dart H := ⟨((u, D.pm u), true), D.hpm u⟩
  let d_pm_f : Dart H := ⟨((u, D.pm u), false), D.hpm u⟩
  rw [hconst d d_pm_t hd rfl, faceBdryMap_eq_zero_imp M S₁ d_pm_t (hpm_not_C1 d_pm_t rfl)]
  rcases hu with h | h
  · exact hP12_0 u h d_pm_f rfl
  · exact hP22_0 u h d_pm_f rfl

/-- Main H32b contradiction: No Pfaffian graph G admits an H32bData configuration! -/
theorem not_pfaffian_of_H32b
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    (h5 : 5 ≤ Fintype.card U) (hpf : HasBipartitePfaffianSigning G) (hadj : G.adj u₀ w₀)
    (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hHbr : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).IsBrace)
    (M : SphereBipMap (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂))
    (hnc : ∀ d₁ d₀ : Dart (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂),
      M.faceOf d₁ = M.faceOf d₀ →
      d₁.tail = Sum.inl ⟨u₁, hdeg.1⟩ →
      d₀.head = Sum.inl ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩ → False)
    (c₁ c₂ : U) (D_init : H32bData G u₀ u₁ u₂ w₀ hdeg c₁ c₂) : False := by
  classical
  let H := bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂
  let v₁ : {u : U // u ≠ u₂} := ⟨u₁, hdeg.1⟩
  let v₀ : {u : U // u ≠ u₂} := ⟨u₀, (u0_ne_u1_u2_of_hasDegTwoW hdeg).2⟩
  have hv10 : v₁ ≠ v₀ := fun h ↦ (u0_ne_u1_u2_of_hasDegTwoW hdeg).1 (congrArg Subtype.val h).symm
  have h4 : 4 ≤ Fintype.card {u : U // u ≠ u₂} := by
    rw [Fintype.card_subtype_compl]; simp; omega
  have : Nonempty ({u : U // u ≠ u₂} ⊕ {w : W // w ≠ w₀}) := ⟨Sum.inl v₁⟩
  have : Nonempty M.F := ⟨M.faceOf ⟨((v₁, D_init.pm v₁), false), D_init.hpm v₁⟩⟩
  have hconn := isBipConnected_of_isBrace hHbr h4 D_init.pm D_init.hpm
  obtain ⟨D₀, S₁₀, S₂₀, hal₀⟩ := h32b_initial_align M hconn D_init
  suffices hInd : ∀ (N : ℕ) (D : H32bData G u₀ u₁ u₂ w₀ hdeg c₁ c₂) (S₁ S₂ : M.F → ZMod 2),
      H32bAligned M D S₁ S₂ →
      (Finset.univ.filter (fun f ↦ S₁ f = 1)).card + (Finset.univ.filter (fun f ↦ S₂ f = 1)).card ≤ N →
      False from
    hInd _ D₀ S₁₀ S₂₀ hal₀ (le_refl _)
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro D S₁ S₂ hal hN
    obtain ⟨D', hz1', hz2', hP11', hP12', hP21', hP22', hpm'_out, hpm'_P12, hpm'_v1, hpm_P11, hpm_v1, hal'⟩ :=
      hal.flipD1
    have hdisj_S12 : ∀ (L₁ L₂ : List {u : U // u ≠ u₂}),
        (∀ u ∈ L₁, ∀ d : Dart H, d.tail = Sum.inl u → S₁ (M.faceOf d) = 1) →
        (∀ u ∈ L₂, ∀ d : Dart H, d.tail = Sum.inl u → S₂ (M.faceOf d) = 1) →
        ∀ u ∈ L₁, u ∉ L₂ := fun L₁ L₂ h1 h2 u hu1 hu2 ↦ by
      have hf1 := h1 u hu1 ⟨((u, D.pm u), false), D.hpm u⟩ rfl
      have hf2 := h2 u hu2 ⟨((u, D.pm u), false), D.hpm u⟩ rfl
      have hf0 := hal.hdisj _ hf1
      rw [hf0] at hf2; exact absurd hf2 (by decide)
    have hClose_12_21 :
        (∃ (x₁ : U) (w₁ : {w : W // w ≠ w₀}) (L₁ : List {u : U // u ≠ u₂}),
          (x₁ = c₁ ∨ ∃ k : ℕ, ∃ hk : k < D.P11.length, x₁ = (D.P11[k]'hk).1) ∧
          (w₁ = D.z₂ ∨ ∃ j : ℕ, ∃ hj : j < D.P21.length, w₁ = D.pm (D.P21[j]'hj)) ∧
          AltChain G (liftPM_pair hdeg D.hc_pair D.pm) x₁ w₁.1 (L₁.map Subtype.val) ∧
          (∀ u ∈ L₁, u.1 ≠ u₀ ∧ u.1 ≠ u₁ ∧ u ∉ D.P11 ∧ u ∉ D.P12 ∧ u ∉ D.P21 ∧ u ∉ D.P22) ∧
          (∀ u ∈ L₁, ∀ d : Dart H, d.tail = Sum.inl u → S₁ (M.faceOf d) = 1)) →
        (∃ (x₂ : U) (w₂ : {w : W // w ≠ w₀}) (L₂ : List {u : U // u ≠ u₂}),
          (x₂ = c₂ ∨ ∃ k : ℕ, ∃ hk : k < D'.P21.length, x₂ = (D'.P21[k]'hk).1) ∧
          (w₂ = D'.pm v₁ ∨ ∃ j : ℕ, ∃ hj : j < D'.P11.length, w₂ = D'.pm (D'.P11[j]'hj)) ∧
          AltChain G (liftPM_pair hdeg D'.hc_pair D'.pm) x₂ w₂.1 (L₂.map Subtype.val) ∧
          (∀ u ∈ L₂, u.1 ≠ u₀ ∧ u.1 ≠ u₁ ∧ u ∉ D'.P11 ∧ u ∉ D'.P12 ∧ u ∉ D'.P21 ∧ u ∉ D'.P22) ∧
          (∀ u ∈ L₂, ∀ d : Dart H, d.tail = Sum.inl u → S₂ (M.faceOf d) = 1)) → False := by
      rintro ⟨x₁, w₁, L₁, hx1, hw1, hL1, hL1_av, hL1_side⟩ ⟨x₂, w₂, L₂, hx2, hw2, hL2, hL2_av, hL2_side⟩
      have hx2' : x₂ = c₂ ∨ ∃ k : ℕ, ∃ hk : k < D.P22.length, x₂ = (D.P22[k]'hk).1 := by
        rwa [hP21'] at hx2
      have hw2' : w₂ = D.z₁ ∨ ∃ j : ℕ, ∃ hj : j < D.P12.length, w₂ = D.pm (D.P12[j]'hj) := by
        rcases hw2 with rfl | ⟨j, hj, rfl⟩
        · exact hpm'_v1
        · have hj' : j < D.P12.length := by rwa [hP11'] at hj
          have hget : D'.P11[j]'hj = D.P12[j]'hj' := by
            have := congrArg (fun L ↦ L[j]?) hP11'
            simp [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'] at this
            exact this
          rw [hget]; exact hpm'_P12 j hj'
      have hL2_av' : ∀ u ∈ L₂, u.1 ≠ u₀ ∧ u.1 ≠ u₁ ∧ u ∉ D.P11 ∧ u ∉ D.P12 ∧ u ∉ D.P21 ∧ u ∉ D.P22 := fun u hu ↦ by
        have h := hL2_av u hu
        rw [hP11', hP12', hP21', hP22'] at h
        exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩
      have hL2' : AltChain G (liftPM_pair hdeg D.hc_pair D.pm) x₂ w₂.1 (L₂.map Subtype.val) :=
        altChain_G_congr_pm hdeg D.hc_pair hL2 (fun u hu ↦ (hL2_av' u hu).2.1)
          (fun u hu ↦ hpm'_out u (fun h ↦ (hL2_av' u hu).2.1 (congrArg Subtype.val h)) (hL2_av' u hu).2.2.1 (hL2_av' u hu).2.2.2.1)
      exact not_pfaffian_of_H32b_opp hpf hadj hdeg D x₁ hx1 w₁ hw1 L₁ hL1 hL1_av x₂ hx2' w₂ hw2' L₂ hL2' hL2_av'
        (hdisj_S12 L₁ L₂ hL1_side hL2_side)
    have hClose_21_12 :
        (∃ (x₁ : U) (w₁ : {w : W // w ≠ w₀}) (L₁ : List {u : U // u ≠ u₂}),
          (x₁ = c₂ ∨ ∃ k : ℕ, ∃ hk : k < D.P21.length, x₁ = (D.P21[k]'hk).1) ∧
          (w₁ = D.pm v₁ ∨ ∃ j : ℕ, ∃ hj : j < D.P11.length, w₁ = D.pm (D.P11[j]'hj)) ∧
          AltChain G (liftPM_pair hdeg D.hc_pair D.pm) x₁ w₁.1 (L₁.map Subtype.val) ∧
          (∀ u ∈ L₁, u.1 ≠ u₀ ∧ u.1 ≠ u₁ ∧ u ∉ D.P11 ∧ u ∉ D.P12 ∧ u ∉ D.P21 ∧ u ∉ D.P22) ∧
          (∀ u ∈ L₁, ∀ d : Dart H, d.tail = Sum.inl u → S₁ (M.faceOf d) = 1)) →
        (∃ (x₂ : U) (w₂ : {w : W // w ≠ w₀}) (L₂ : List {u : U // u ≠ u₂}),
          (x₂ = c₁ ∨ ∃ k : ℕ, ∃ hk : k < D'.P11.length, x₂ = (D'.P11[k]'hk).1) ∧
          (w₂ = D'.z₂ ∨ ∃ j : ℕ, ∃ hj : j < D'.P21.length, w₂ = D'.pm (D'.P21[j]'hj)) ∧
          AltChain G (liftPM_pair hdeg D'.hc_pair D'.pm) x₂ w₂.1 (L₂.map Subtype.val) ∧
          (∀ u ∈ L₂, u.1 ≠ u₀ ∧ u.1 ≠ u₁ ∧ u ∉ D'.P11 ∧ u ∉ D'.P12 ∧ u ∉ D'.P21 ∧ u ∉ D'.P22) ∧
          (∀ u ∈ L₂, ∀ d : Dart H, d.tail = Sum.inl u → S₂ (M.faceOf d) = 1)) → False := by
      rintro ⟨x₁, w₁, L₁, hx1, hw1, hL1, hL1_av, hL1_side⟩ ⟨x₂, w₂, L₂, hx2, hw2, hL2, hL2_av, hL2_side⟩
      have hx1' : x₁ = c₂ ∨ ∃ k : ℕ, ∃ hk : k < D'.P22.length, x₁ = (D'.P22[k]'hk).1 := by
        rwa [hP22']
      have hw1' : w₁ = D'.z₁ ∨ ∃ j : ℕ, ∃ hj : j < D'.P12.length, w₁ = D'.pm (D'.P12[j]'hj) := by
        have h : w₁ = D'.z₁ ∨ ∃ j : ℕ, ∃ hj : j < D.P11.length, w₁ = D'.pm (D.P11[j]'hj) := by
          rcases hw1 with rfl | ⟨j, hj, rfl⟩
          · exact hpm_v1
          · exact hpm_P11 j hj
        rcases h with rfl | ⟨j, hj, rfl⟩
        · exact Or.inl rfl
        · right
          have hj' : j < D'.P12.length := by rwa [hP12']
          refine ⟨j, hj', ?_⟩
          have hget : D'.P12[j]'hj' = D.P11[j]'hj := by
            have := congrArg (fun L ↦ L[j]?) hP12'
            simp [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'] at this
            exact this
          rw [hget]
      have hL1_av' : ∀ u ∈ L₁, u.1 ≠ u₀ ∧ u.1 ≠ u₁ ∧ u ∉ D'.P11 ∧ u ∉ D'.P12 ∧ u ∉ D'.P21 ∧ u ∉ D'.P22 := fun u hu ↦ by
        have h := hL1_av u hu
        rw [hP11', hP12', hP21', hP22']
        exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩
      have hL1' : AltChain G (liftPM_pair hdeg D'.hc_pair D'.pm) x₁ w₁.1 (L₁.map Subtype.val) :=
        altChain_G_congr_pm hdeg D'.hc_pair hL1 (fun u hu ↦ (hL1_av u hu).2.1)
          (fun u hu ↦ (hpm'_out u (fun h ↦ (hL1_av u hu).2.1 (congrArg Subtype.val h)) (hL1_av u hu).2.2.1 (hL1_av u hu).2.2.2.1).symm)
      exact not_pfaffian_of_H32b_opp hpf hadj hdeg D' x₂ hx2 w₂ hw2 L₂ hL2 hL2_av x₁ hx1' w₁ hw1' L₁ hL1' hL1_av'
        (fun u hu2 hu1 ↦ hdisj_S12 L₁ L₂ hL1_side hL2_side u hu1 hu2)
    rcases h32b_side1_outcome hdeg hHbr h4 M hnc D S₁ S₂ hal with
      ⟨D1, S1', hal1, hlt1⟩ | hE1_12 | hE1_21
    · exact ih ((Finset.univ.filter (fun f ↦ S1' f = 1)).card + (Finset.univ.filter (fun f ↦ S₂ f = 1)).card) (by omega) D1 S1' S₂ hal1 (le_refl _)
    · rcases h32b_side1_outcome hdeg hHbr h4 M hnc D' S₂ S₁ hal' with
        ⟨D2, S2', hal2, hlt2⟩ | hE2_12 | hE2_21
      · exact ih ((Finset.univ.filter (fun f ↦ S2' f = 1)).card + (Finset.univ.filter (fun f ↦ S₁ f = 1)).card) (by omega) D2 S2' S₁ hal2 (le_refl _)
      · obtain ⟨pmC, hpmC, hpmC_out, hpmC_v0, _, _, _, _, hP11_0, hP11_succ⟩ :=
          flip_P1_P2_exact D.pm D.hpm v₁ v₀ hv10 D.z₁ D.z₂ D.hv0_pm D.hv0_z1
            D.P11 D.P21 D.hP11 D.hP21
            (fun u hu ↦ ⟨(D.hP11_av u hu).2, (D.hP11_av u hu).1⟩)
            (fun u hu ↦ ⟨(D.hP21_av u hu).2, (D.hP21_av u hu).1⟩)
            D.h11_21
        let A : Finset {u : U // u ≠ u₂} := (D.P21 ++ D.P22).toFinset
        let B : Finset {u : U // u ≠ u₂} := insert v₀ (D.P11 ++ D.P12).toFinset
        have hA_ne : A.Nonempty := by
          by_contra hne
          rw [Finset.not_nonempty_iff_eq_empty] at hne
          have h21 : D.P21 = [] := by
            cases hp : D.P21 with | nil => rfl | cons x xs =>
              have : x ∈ A := List.mem_toFinset.mpr (List.mem_append_left _ (by simp [hp]))
              rw [hne] at this; exact absurd this (Finset.notMem_empty _)
          have h22 : D.P22 = [] := by
            cases hp : D.P22 with | nil => rfl | cons x xs =>
              have : x ∈ A := List.mem_toFinset.mpr (List.mem_append_right _ (by simp [hp]))
              rw [hne] at this; exact absurd this (Finset.notMem_empty _)
          exact D.he2 (by simp [h21, h22, feW])
        have hB_ne : B.Nonempty := ⟨v₀, Finset.mem_insert_self _ _⟩
        have hvA : v₁ ∉ A := fun h ↦ by
          rcases List.mem_append.mp (List.mem_toFinset.mp h) with h1 | h2
          · exact (D.hP21_av v₁ h1).1 rfl
          · exact (D.hP22_av v₁ h2).1 rfl
        have hvB : v₁ ∉ B := fun h ↦ by
          rcases Finset.mem_insert.mp h with h0 | h1
          · exact hv10 h0
          · rcases List.mem_append.mp (List.mem_toFinset.mp h1) with h11 | h12
            · exact (D.hP11_av v₁ h11).1 rfl
            · exact (D.hP12_av v₁ h12).1 rfl
        have hAB : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦ by
          rcases List.mem_append.mp (List.mem_toFinset.mp hxA) with h21 | h22
          · rcases Finset.mem_insert.mp hxB with rfl | h1
            · exact (D.hP21_av v₀ h21).2 rfl
            · rcases List.mem_append.mp (List.mem_toFinset.mp h1) with h11 | h12
              · exact D.h11_21 x h11 h21
              · exact D.h12_21 x h12 h21
          · rcases Finset.mem_insert.mp hxB with rfl | h1
            · exact (D.hP22_av v₀ h22).2 rfl
            · rcases List.mem_append.mp (List.mem_toFinset.mp h1) with h11 | h12
              · exact D.h11_22 x h11 h22
              · exact D.h12_22 x h12 h22
        obtain ⟨a, b, Q, haA, hbB, hQ_pmC, hQ_avAB⟩ :=
          exists_altChain_avoiding_one hHbr h4 pmC hpmC v₁ A B hA_ne hB_ne hvA hvB hAB
        have hQ_av : ∀ u ∈ Q, u ≠ v₁ ∧ u ≠ v₀ ∧ u ∉ D.P11 ∧ u ∉ D.P12 ∧ u ∉ D.P21 ∧ u ∉ D.P22 := fun u hu ↦ by
          have h := hQ_avAB u hu
          refine ⟨h.1, fun h0 ↦ h.2.2 (h0 ▸ Finset.mem_insert_self _ _),
            fun h11 ↦ h.2.2 (Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_append_left _ h11))),
            fun h12 ↦ h.2.2 (Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_append_right _ h12))),
            fun h21 ↦ h.2.1 (List.mem_toFinset.mpr (List.mem_append_left _ h21)),
            fun h22 ↦ h.2.1 (List.mem_toFinset.mpr (List.mem_append_right _ h22))⟩
        have hQ_Dpm : AltChain H D.pm a (pmC b) Q :=
          altChain_congr_pm hQ_pmC (fun u hu ↦ hpmC_out u (hQ_av u hu).2.1 (hQ_av u hu).1 (hQ_av u hu).2.2.1 (hQ_av u hu).2.2.2.2.1)
        have ha2 : a ∈ D.P21 ∨ a ∈ D.P22 := List.mem_append.mp (List.mem_toFinset.mp haA)
        have hwb1 : pmC b = D.z₁ ∨ pmC b = D.pm v₁ ∨ (∃ u ∈ D.P11, pmC b = D.pm u) ∨ (∃ u ∈ D.P12, pmC b = D.pm u) := by
          rcases Finset.mem_insert.mp hbB with rfl | hb1
          · exact Or.inl hpmC_v0
          · rcases List.mem_append.mp (List.mem_toFinset.mp hb1) with h11 | h12
            · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h11
              by_cases hi0 : i = 0
              · right; left; subst hi0; exact hP11_0 hi
              · right; right; left
                refine ⟨D.P11[i - 1]'(by omega), List.getElem_mem (by omega), ?_⟩
                have h := hP11_succ (i - 1) (by omega)
                have heq : D.P11[i - 1 + 1]'(by omega) = D.P11[i]'hi := by congr 1; omega
                rwa [← heq]
            · right; right; right
              exact ⟨b, h12, hpmC_out b (D.hP12_av b h12).2 (D.hP12_av b h12).1
                (fun h ↦ D.h11_12 b h h12) (D.h12_21 b h12)⟩
        have ⟨hP12_S1_0, hP22_S1_0⟩ := h32b_aligned_P12_P22_S1_0 hHbr h4 hal
        have ⟨hP11_S2_0, hP21_S2_0⟩ := h32b_aligned_P12_P22_S1_0 hHbr h4 hal'
        rw [hP12'] at hP11_S2_0; rw [hP22'] at hP21_S2_0
        have ha_ne_u1 : a.1 ≠ u₁ := by
          rcases ha2 with h | h
          · exact fun e ↦ (D.hP21_av a h).1 (Subtype.ext e)
          · exact fun e ↦ (D.hP22_av a h).1 (Subtype.ext e)
        have hQ_av_G : ∀ u ∈ Q, u.1 ≠ u₀ ∧ u.1 ≠ u₁ ∧ u ∉ D.P11 ∧ u ∉ D.P12 ∧ u ∉ D.P21 ∧ u ∉ D.P22 := fun u hu ↦
          ⟨fun e ↦ (hQ_av u hu).2.1 (Subtype.ext e), fun e ↦ (hQ_av u hu).1 (Subtype.ext e),
           (hQ_av u hu).2.2.1, (hQ_av u hu).2.2.2.1, (hQ_av u hu).2.2.2.2.1, (hQ_av u hu).2.2.2.2.2⟩
        rcases h32b_Q_in_S1_or_S2 hdeg hHbr h4 M D S₁ S₂ hal a (pmC b) Q hQ_Dpm hQ_av (Or.inr ⟨ha2, hwb1⟩) with
          ⟨hQ_st1, hQ_S1, hQ_end1⟩ | ⟨hQ_st2, hQ_S2, hQ_end2⟩
        · have ha21 : a ∈ D.P21 := by
            rcases ha2 with h | h
            · exact h
            · exfalso
              have hadj_fe : H.adj a (feW D.pm (pmC b) Q) := by
                cases hQlen : Q.length with
                | zero => rw [feW_eq_nil6 _ _ _ hQlen]; exact hQ_Dpm.empty_adj hQlen
                | succ k => rw [feW_eq_head6 _ _ _ (by omega)]; exact hQ_Dpm.head_adj (by omega)
              have h0 := hP22_S1_0 a h ⟨((a, feW D.pm (pmC b) Q), false), hadj_fe⟩ rfl
              have h1 := hQ_st1 ⟨((a, feW D.pm (pmC b) Q), false), hadj_fe⟩ rfl
              rw [h0] at h1; exact absurd h1 (by decide)
          have hwb11 : pmC b = D.pm v₁ ∨ ∃ j : ℕ, ∃ hj : j < D.P11.length, pmC b = D.pm (D.P11[j]'hj) := by
            rcases hwb1 with hz1 | hpmv1 | ⟨u, hu, heq⟩ | ⟨u, hu, heq⟩
            · by_cases hp11 : D.P11.length = 0
              · left; exact hz1.trans (D.hP11.empty_eq hp11).symm
              · right; exact ⟨D.P11.length - 1, by omega, hz1.trans (D.hP11.last_eq (by omega)).symm⟩
            · exact Or.inl hpmv1
            · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
              exact Or.inr ⟨j, hj, heq⟩
            · exfalso
              cases hQlen : Q.length with
              | zero =>
                have hadj_aw : H.adj a (pmC b) := hQ_Dpm.empty_adj hQlen
                have h0' := h32b_S1_zero_at_P12_P22_W hdeg hHbr h4 M D S₁ S₂ hal u (Or.inl hu)
                  ⟨((a, pmC b), true), hadj_aw⟩ (by simp [Dart.tail, heq])
                have h1' := hQ_st1 ⟨((a, pmC b), true), hadj_aw⟩ (by simp [feW_eq_nil6 _ _ _ hQlen])
                rw [h0'] at h1'; exact absurd h1' (by decide)
              | succ k =>
                have h0' := h32b_S1_zero_at_P12_P22_W hdeg hHbr h4 M D S₁ S₂ hal u (Or.inl hu)
                  ⟨((Q[Q.length - 1]'(by omega), pmC b), true), hQ_Dpm.last_adj (by omega)⟩ (by simp [Dart.tail, heq])
                have h1' := hQ_end1 (by omega)
                rw [h0'] at h1'; exact absurd h1' (by decide)
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha21
          exact hClose_21_12
            ⟨(D.P21[k]'hk).1, pmC b, Q, Or.inr ⟨k, hk, rfl⟩, hwb11,
              altChain_lift_pair hdeg D.hc_pair D.pm hQ_Dpm ha_ne_u1 (fun u hu ↦ (hQ_av_G u hu).2.1),
              hQ_av_G, hQ_S1⟩
            hE2_12
        · have ha22 : a ∈ D.P22 := by
            rcases ha2 with h | h
            · exfalso
              have hadj_fe : H.adj a (feW D.pm (pmC b) Q) := by
                cases hQlen : Q.length with
                | zero => rw [feW_eq_nil6 _ _ _ hQlen]; exact hQ_Dpm.empty_adj hQlen
                | succ k => rw [feW_eq_head6 _ _ _ (by omega)]; exact hQ_Dpm.head_adj (by omega)
              have h0 := hP21_S2_0 a h ⟨((a, feW D.pm (pmC b) Q), false), hadj_fe⟩ rfl
              have h1 := hQ_st2 ⟨((a, feW D.pm (pmC b) Q), false), hadj_fe⟩ rfl
              rw [h0] at h1; exact absurd h1 (by decide)
            · exact h
          have hwb12 : pmC b = D.z₁ ∨ ∃ j : ℕ, ∃ hj : j < D.P12.length, pmC b = D.pm (D.P12[j]'hj) := by
            rcases hwb1 with hz1 | hpmv1 | ⟨u, hu, heq⟩ | ⟨u, hu, heq⟩
            · exact Or.inl hz1
            · by_cases hp11 : D.P11.length = 0
              · exact Or.inl (hpmv1.trans (D.hP11.empty_eq hp11))
              · exfalso
                have hpm'_u : ∃ u' ∈ D'.P12, D.pm v₁ = D'.pm u' := by
                  rcases hpm_v1 with hz | ⟨j, hj, heq⟩
                  · exact absurd (hz.trans hz1') (by
                      intro h; have hv1_eq : v₁ = D.P11[D.P11.length - 1]'(by omega) := D.pm.injective (h.trans (D.hP11.last_eq (by omega)).symm)
                      exact (D.hP11_av v₁ (hv1_eq ▸ List.getElem_mem (by omega))).1 rfl)
                  · exact ⟨D.P11[j]'hj, hP12'.symm ▸ List.getElem_mem hj, heq⟩
                rcases hpm'_u with ⟨u', hu', hpm'_eq⟩
                cases hQlen : Q.length with
                | zero =>
                  have hadj_aw : H.adj a (pmC b) := hQ_Dpm.empty_adj hQlen
                  have h0' := h32b_S1_zero_at_P12_P22_W hdeg hHbr h4 M D' S₂ S₁ hal' u' (Or.inl hu')
                    ⟨((a, pmC b), true), hadj_aw⟩ (by simp [Dart.tail, hpmv1, hpm'_eq])
                  have h1' := hQ_st2 ⟨((a, pmC b), true), hadj_aw⟩ (by simp [feW_eq_nil6 _ _ _ hQlen])
                  rw [h0'] at h1'; exact absurd h1' (by decide)
                | succ k =>
                  have h0' := h32b_S1_zero_at_P12_P22_W hdeg hHbr h4 M D' S₂ S₁ hal' u' (Or.inl hu')
                    ⟨((Q[Q.length - 1]'(by omega), pmC b), true), hQ_Dpm.last_adj (by omega)⟩ (by simp [Dart.tail, hpmv1, hpm'_eq])
                  have h1' := hQ_end2 (by omega)
                  rw [h0'] at h1'; exact absurd h1' (by decide)
            · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
              rcases hpm_P11 i hi with hz | ⟨j, hj, heq'⟩
              · exact Or.inl (heq.trans (hz.trans hz1'))
              · exfalso
                cases hQlen : Q.length with
                | zero =>
                  have hadj_aw : H.adj a (pmC b) := hQ_Dpm.empty_adj hQlen
                  have h0' := h32b_S1_zero_at_P12_P22_W hdeg hHbr h4 M D' S₂ S₁ hal' (D.P11[j]'hj) (Or.inl (hP12'.symm ▸ List.getElem_mem hj))
                    ⟨((a, pmC b), true), hadj_aw⟩ (by simp [Dart.tail, heq, heq'])
                  have h1' := hQ_st2 ⟨((a, pmC b), true), hadj_aw⟩ (by simp [feW_eq_nil6 _ _ _ hQlen])
                  rw [h0'] at h1'; exact absurd h1' (by decide)
                | succ k =>
                  have h0' := h32b_S1_zero_at_P12_P22_W hdeg hHbr h4 M D' S₂ S₁ hal' (D.P11[j]'hj) (Or.inl (hP12'.symm ▸ List.getElem_mem hj))
                    ⟨((Q[Q.length - 1]'(by omega), pmC b), true), hQ_Dpm.last_adj (by omega)⟩ (by simp [Dart.tail, heq, heq'])
                  have h1' := hQ_end2 (by omega)
                  rw [h0'] at h1'; exact absurd h1' (by decide)
            · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
              exact Or.inr ⟨j, hj, heq⟩
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha22
          rcases hE1_12 with ⟨x₁, w₁, L₁, hx1, hw1, hL1, hL1_av, hL1_side⟩
          exact not_pfaffian_of_H32b_opp hpf hadj hdeg D x₁ hx1 w₁ hw1 L₁ hL1 hL1_av
            (D.P22[k]'hk).1 (Or.inr ⟨k, hk, rfl⟩) (pmC b) hwb12 Q
            (altChain_lift_pair hdeg D.hc_pair D.pm hQ_Dpm ha_ne_u1 (fun u hu ↦ (hQ_av_G u hu).2.1))
            hQ_av_G (hdisj_S12 L₁ Q hL1_side hQ_S2)
      · exact hClose_12_21 hE1_12 hE2_21
    · rcases h32b_side1_outcome hdeg hHbr h4 M hnc D' S₂ S₁ hal' with
        ⟨D2, S2', hal2, hlt2⟩ | hE2_12 | hE2_21
      · exact ih ((Finset.univ.filter (fun f ↦ S2' f = 1)).card + (Finset.univ.filter (fun f ↦ S₁ f = 1)).card) (by omega) D2 S2' S₁ hal2 (le_refl _)
      · exact hClose_21_12 hE1_21 hE2_12
      · let A : Finset {u : U // u ≠ u₂} := (D.P11 ++ D.P12).toFinset
        let B : Finset {u : U // u ≠ u₂} := insert v₀ (D.P21 ++ D.P22).toFinset
        have hA_ne : A.Nonempty := by
          by_contra hne
          rw [Finset.not_nonempty_iff_eq_empty] at hne
          have h11 : D.P11 = [] := by
            cases hp : D.P11 with | nil => rfl | cons x xs =>
              have : x ∈ A := List.mem_toFinset.mpr (List.mem_append_left _ (by simp [hp]))
              rw [hne] at this; exact absurd this (Finset.notMem_empty _)
          have h12 : D.P12 = [] := by
            cases hp : D.P12 with | nil => rfl | cons x xs =>
              have : x ∈ A := List.mem_toFinset.mpr (List.mem_append_right _ (by simp [hp]))
              rw [hne] at this; exact absurd this (Finset.notMem_empty _)
          exact D.he1 ((D.hP11.empty_eq (by simp [h11])).trans (by simp [h12, feW]))
        have hB_ne : B.Nonempty := ⟨v₀, Finset.mem_insert_self _ _⟩
        have hvA : v₁ ∉ A := fun h ↦ by
          rcases List.mem_append.mp (List.mem_toFinset.mp h) with h1 | h2
          · exact (D.hP11_av v₁ h1).1 rfl
          · exact (D.hP12_av v₁ h2).1 rfl
        have hvB : v₁ ∉ B := fun h ↦ by
          rcases Finset.mem_insert.mp h with h0 | h1
          · exact hv10 h0
          · rcases List.mem_append.mp (List.mem_toFinset.mp h1) with h21 | h22
            · exact (D.hP21_av v₁ h21).1 rfl
            · exact (D.hP22_av v₁ h22).1 rfl
        have hAB : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦ by
          rcases List.mem_append.mp (List.mem_toFinset.mp hxA) with h11 | h12
          · rcases Finset.mem_insert.mp hxB with rfl | h2
            · exact (D.hP11_av v₀ h11).2 rfl
            · rcases List.mem_append.mp (List.mem_toFinset.mp h2) with h21 | h22
              · exact D.h11_21 x h11 h21
              · exact D.h11_22 x h11 h22
          · rcases Finset.mem_insert.mp hxB with rfl | h2
            · exact (D.hP12_av v₀ h12).2 rfl
            · rcases List.mem_append.mp (List.mem_toFinset.mp h2) with h21 | h22
              · exact D.h12_21 x h12 h21
              · exact D.h12_22 x h12 h22
        obtain ⟨a, b, Q, haA, hbB, hQ_Dpm, hQ_avAB⟩ :=
          exists_altChain_avoiding_one hHbr h4 D.pm D.hpm v₁ A B hA_ne hB_ne hvA hvB hAB
        have hQ_av : ∀ u ∈ Q, u ≠ v₁ ∧ u ≠ v₀ ∧ u ∉ D.P11 ∧ u ∉ D.P12 ∧ u ∉ D.P21 ∧ u ∉ D.P22 := fun u hu ↦ by
          have h := hQ_avAB u hu
          refine ⟨h.1, fun h0 ↦ h.2.2 (h0 ▸ Finset.mem_insert_self _ _),
            fun h11 ↦ h.2.1 (List.mem_toFinset.mpr (List.mem_append_left _ h11)),
            fun h12 ↦ h.2.1 (List.mem_toFinset.mpr (List.mem_append_right _ h12)),
            fun h21 ↦ h.2.2 (Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_append_left _ h21))),
            fun h22 ↦ h.2.2 (Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_append_right _ h22)))⟩
        have ha1 : a ∈ D.P11 ∨ a ∈ D.P12 := List.mem_append.mp (List.mem_toFinset.mp haA)
        have hwb2 : D.pm b = D.z₂ ∨ (∃ u ∈ D.P21, D.pm b = D.pm u) ∨ (∃ u ∈ D.P22, D.pm b = D.pm u) := by
          rcases Finset.mem_insert.mp hbB with rfl | hb2
          · exact Or.inl D.hv0_pm
          · rcases List.mem_append.mp (List.mem_toFinset.mp hb2) with h21 | h22
            · exact Or.inr (Or.inl ⟨b, h21, rfl⟩)
            · exact Or.inr (Or.inr ⟨b, h22, rfl⟩)
        have ⟨hP12_S1_0, hP22_S1_0⟩ := h32b_aligned_P12_P22_S1_0 hHbr h4 hal
        have ⟨hP11_S2_0, hP21_S2_0⟩ := h32b_aligned_P12_P22_S1_0 hHbr h4 hal'
        rw [hP12'] at hP11_S2_0; rw [hP22'] at hP21_S2_0
        have ha_ne_u1 : a.1 ≠ u₁ := by
          rcases ha1 with h | h
          · exact fun e ↦ (D.hP11_av a h).1 (Subtype.ext e)
          · exact fun e ↦ (D.hP12_av a h).1 (Subtype.ext e)
        have hQ_av_G : ∀ u ∈ Q, u.1 ≠ u₀ ∧ u.1 ≠ u₁ ∧ u ∉ D.P11 ∧ u ∉ D.P12 ∧ u ∉ D.P21 ∧ u ∉ D.P22 := fun u hu ↦
          ⟨fun e ↦ (hQ_av u hu).2.1 (Subtype.ext e), fun e ↦ (hQ_av u hu).1 (Subtype.ext e),
           (hQ_av u hu).2.2.1, (hQ_av u hu).2.2.2.1, (hQ_av u hu).2.2.2.2.1, (hQ_av u hu).2.2.2.2.2⟩
        rcases h32b_Q_in_S1_or_S2 hdeg hHbr h4 M D S₁ S₂ hal a (D.pm b) Q hQ_Dpm hQ_av (Or.inl ⟨ha1, hwb2⟩) with
          ⟨hQ_st1, hQ_S1, hQ_end1⟩ | ⟨hQ_st2, hQ_S2, hQ_end2⟩
        · have ha11 : a ∈ D.P11 := by
            rcases ha1 with h | h
            · exact h
            · exfalso
              have hadj_fe : H.adj a (feW D.pm (D.pm b) Q) := by
                cases hQlen : Q.length with
                | zero => rw [feW_eq_nil6 _ _ _ hQlen]; exact hQ_Dpm.empty_adj hQlen
                | succ k => rw [feW_eq_head6 _ _ _ (by omega)]; exact hQ_Dpm.head_adj (by omega)
              have h0 := hP12_S1_0 a h ⟨((a, feW D.pm (D.pm b) Q), false), hadj_fe⟩ rfl
              have h1 := hQ_st1 ⟨((a, feW D.pm (D.pm b) Q), false), hadj_fe⟩ rfl
              rw [h0] at h1; exact absurd h1 (by decide)
          have hwb21 : D.pm b = D.z₂ ∨ ∃ j : ℕ, ∃ hj : j < D.P21.length, D.pm b = D.pm (D.P21[j]'hj) := by
            rcases hwb2 with hz2 | ⟨u, hu, heq⟩ | ⟨u, hu, heq⟩
            · exact Or.inl hz2
            · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
              exact Or.inr ⟨j, hj, heq⟩
            · exfalso
              cases hQlen : Q.length with
              | zero =>
                have hadj_aw : H.adj a (D.pm b) := hQ_Dpm.empty_adj hQlen
                have h0' := h32b_S1_zero_at_P12_P22_W hdeg hHbr h4 M D S₁ S₂ hal u (Or.inr hu)
                  ⟨((a, D.pm b), true), hadj_aw⟩ (by simp [Dart.tail, heq])
                have h1' := hQ_st1 ⟨((a, D.pm b), true), hadj_aw⟩ (by simp [feW_eq_nil6 _ _ _ hQlen])
                rw [h0'] at h1'; exact absurd h1' (by decide)
              | succ k =>
                have h0' := h32b_S1_zero_at_P12_P22_W hdeg hHbr h4 M D S₁ S₂ hal u (Or.inr hu)
                  ⟨((Q[Q.length - 1]'(by omega), D.pm b), true), hQ_Dpm.last_adj (by omega)⟩ (by simp [Dart.tail, heq])
                have h1' := hQ_end1 (by omega)
                rw [h0'] at h1'; exact absurd h1' (by decide)
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha11
          exact hClose_12_21
            ⟨(D.P11[k]'hk).1, D.pm b, Q, Or.inr ⟨k, hk, rfl⟩, hwb21,
              altChain_lift_pair hdeg D.hc_pair D.pm hQ_Dpm ha_ne_u1 (fun u hu ↦ (hQ_av_G u hu).2.1),
              hQ_av_G, hQ_S1⟩
            hE2_21
        · have ha12 : a ∈ D.P12 := by
            rcases ha1 with h | h
            · exfalso
              have hadj_fe : H.adj a (feW D.pm (D.pm b) Q) := by
                cases hQlen : Q.length with
                | zero => rw [feW_eq_nil6 _ _ _ hQlen]; exact hQ_Dpm.empty_adj hQlen
                | succ k => rw [feW_eq_head6 _ _ _ (by omega)]; exact hQ_Dpm.head_adj (by omega)
              have h0 := hP11_S2_0 a h ⟨((a, feW D.pm (D.pm b) Q), false), hadj_fe⟩ rfl
              have h1 := hQ_st2 ⟨((a, feW D.pm (D.pm b) Q), false), hadj_fe⟩ rfl
              rw [h0] at h1; exact absurd h1 (by decide)
            · exact h
          have hwb22 : D.pm b = D'.z₂ ∨ ∃ j : ℕ, ∃ hj : j < D'.P21.length, D.pm b = D'.pm (D'.P21[j]'hj) := by
            rcases hwb2 with hz2 | ⟨u, hu, heq⟩ | ⟨u, hu, heq⟩
            · exact Or.inl (hz2.trans hz2'.symm)
            · exfalso
              have hpm'_u : D'.pm u = D.pm u :=
                hpm'_out u (D.hP21_av u hu).1 (fun h11 ↦ D.h11_21 u h11 hu) (fun h12 ↦ D.h12_21 u h12 hu)
              cases hQlen : Q.length with
              | zero =>
                have hadj_aw : H.adj a (D.pm b) := hQ_Dpm.empty_adj hQlen
                have h0' := h32b_S1_zero_at_P12_P22_W hdeg hHbr h4 M D' S₂ S₁ hal' u (Or.inr (hP22'.symm ▸ hu))
                  ⟨((a, D.pm b), true), hadj_aw⟩ (by simp [Dart.tail, heq, hpm'_u])
                have h1' := hQ_st2 ⟨((a, D.pm b), true), hadj_aw⟩ (by simp [feW_eq_nil6 _ _ _ hQlen])
                rw [h0'] at h1'; exact absurd h1' (by decide)
              | succ k =>
                have h0' := h32b_S1_zero_at_P12_P22_W hdeg hHbr h4 M D' S₂ S₁ hal' u (Or.inr (hP22'.symm ▸ hu))
                  ⟨((Q[Q.length - 1]'(by omega), D.pm b), true), hQ_Dpm.last_adj (by omega)⟩ (by simp [Dart.tail, heq, hpm'_u])
                have h1' := hQ_end2 (by omega)
                rw [h0'] at h1'; exact absurd h1' (by decide)
            · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
              have hj' : j < D'.P21.length := by rwa [hP21']
              refine Or.inr ⟨j, hj', ?_⟩
              have hget : D'.P21[j]'hj' = D.P22[j]'hj := by
                have := congrArg (fun L ↦ L[j]?) hP21'
                simp [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'] at this
                exact this
              rw [hget, hpm'_out _ (D.hP22_av _ (List.getElem_mem hj)).1
                (fun h11 ↦ D.h11_22 _ h11 (List.getElem_mem hj))
                (fun h12 ↦ D.h12_22 _ h12 (List.getElem_mem hj))]
              exact heq
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha12
          have hk' : k < D'.P11.length := by rwa [hP11']
          have hgetk : D'.P11[k]'hk' = D.P12[k]'hk := by
            have := congrArg (fun L ↦ L[k]?) hP11'
            simp [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk'] at this
            exact this
          have hQ_av_D' : ∀ u ∈ Q, u.1 ≠ u₀ ∧ u.1 ≠ u₁ ∧ u ∉ D'.P11 ∧ u ∉ D'.P12 ∧ u ∉ D'.P21 ∧ u ∉ D'.P22 := fun u hu ↦ by
            have h := hQ_av_G u hu
            rw [hP11', hP12', hP21', hP22']
            exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩
          have hQ_D' : AltChain G (liftPM_pair hdeg D'.hc_pair D'.pm) (D.P12[k]'hk).1 (D.pm b).1 (Q.map Subtype.val) :=
            altChain_G_congr_pm hdeg D'.hc_pair
              (altChain_lift_pair hdeg D.hc_pair D.pm hQ_Dpm ha_ne_u1 (fun u hu ↦ (hQ_av_G u hu).2.1))
              (fun u hu ↦ (hQ_av_G u hu).2.1)
              (fun u hu ↦ (hpm'_out u (hQ_av u hu).1 (hQ_av u hu).2.2.1 (hQ_av u hu).2.2.2.1).symm)
          exact hClose_21_12 hE1_21
            ⟨(D.P12[k]'hk).1, D.pm b, Q, Or.inr ⟨k, hk', congrArg Subtype.val hgetk.symm⟩, hwb22,
              hQ_D', hQ_av_D', hQ_S2⟩

/-- Unconditional hbicW_strong: discharges hO2 in hbicW_strong_of_o2 via
hO2_of_H32b_and_H32h, not_pfaffian_of_H32b, and not_pfaffian_of_H32h! -/
theorem hbicW_strong
    {G : BipGraph U W} (u₀ u₁ u₂ : U) (w₀ : W)
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hnoH : ¬ HasMatchingMinor MathLean.Erdos151.C4.HeawoodGraph.toBipGraph G)
    (hnp : ¬ IsMcCuaigPrimitiveBrace G)
    (hadj : G.adj u₀ w₀) (hdeg : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hHbr : (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).IsBrace)
    (hHD : StrongPfaffianDichotomyAt (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂)) :
    StrongPfaffianDichotomyAt G :=
  hbicW_strong_of_o2 u₀ u₁ u₂ w₀ h5 hGbr hpf hnoH hnp hadj hdeg hHbr hHD
    (fun u₁' u₂' hdeg' hHbr' M'' hnc d_v1 hd1 m hm hper hmin a b c d hab hbc hcd ha hb hc hd ↦
      hO2_of_H32b_and_H32h h5 hpf hadj hdeg' hHbr' M'' d_v1 hd1 m hm hper hmin a b c d hab hbc hcd ha hb hc hd
        (not_pfaffian_of_H32b h5 hpf hadj hdeg' hHbr' M'' hnc)
        (not_pfaffian_of_H32h h5 hpf hadj hdeg' hHbr' M'' hnc))

end Case3O2Close6
end MathLean.Erdos151.D5.BicWCaseB
