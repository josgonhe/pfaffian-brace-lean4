module

public import MathLean.Erdos151.D5.BicBoth_Case5_Part2

@[expose] public section
-- === Merged from hbicBoth_caseB_case5_part18.lean ===
set_option maxHeartbeats 800000

open MathLean.Erdos151.C4 MathLean.Erdos151.D1 MathLean.Erdos151.D2 MathLean.Erdos151.D3
open MathLean.Erdos151.D4 MathLean.Erdos151.D5 MathLean.Erdos151.D5.SphereMap MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.CaseB2 MathLean.Erdos151.D5.BicW MathLean.Erdos151.D5.BicWCaseB

namespace MathLean.Erdos151.D5.BicBoth

open scoped Classical

section Case5GeneralPart18

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- Helper: flipping the cycle `C_x = x :: (Q ++ P0.drop iz)` where `z = P0[iz]` and
`Q : AltChain H pm x (pm z)` produces a new matching `pm'` and chain `P0' = P0.take iz ++ Q.reverse`
such that:
- `pm'` agrees with `pm` outside `C_x`,
- `pm'.symm y = pm.symm y`, `pm' x ≠ y`,
- `pm' x = if h : Q = [] then pm z else pm (Q.head h)`,
- `AltChain H pm' (pm'.symm y) (pm' x) P0'`,
- `P0' ⊆ P0 ∪ Q`, and if `iw < iz` then `P0[iw]` appears at index `iw` in `P0'` with
  `P0'.take (iw + 1) = P0.take (iw + 1)`. -/
lemma threeFan_flip_Cx {H : BipGraph U W} (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    {x : U} {y : W} (hxy : pm x ≠ y)
    (P0 Q : List U) (iz : ℕ) (hiz : iz < P0.length)
    (hP0 : AltChain H pm (pm.symm y) (pm x) P0)
    (hQ : AltChain H pm x (pm (P0[iz]'hiz)) Q)
    (hP0_av : ∀ u ∈ P0, u ≠ x ∧ u ≠ pm.symm y)
    (hQ_av : ∀ u ∈ Q, u ≠ x ∧ u ≠ pm.symm y ∧ u ∉ P0) :
    ∃ (pm' : U ≃ W),
      (∀ u, H.adj u (pm' u)) ∧
      (∀ u, u ≠ x → u ∉ Q → u ∉ P0.drop iz → pm' u = pm u) ∧
      pm'.symm y = pm.symm y ∧
      pm' x ≠ y ∧
      (∀ _hQ0 : Q = [], pm' x = pm (P0[iz]'hiz)) ∧
      (∀ hQne : Q ≠ [], pm' x = pm (Q.head hQne)) ∧
      AltChain H pm' (pm'.symm y) (pm' x) (P0.take iz ++ Q.reverse) ∧
      (∀ u ∈ P0.take iz ++ Q.reverse, u ≠ x ∧ u ≠ pm'.symm y) ∧
      pm' (P0[P0.length - 1]'(by omega)) = pm x ∧
      (∀ k (_hk : iz ≤ k) (hk1 : k + 1 < P0.length), pm' (P0[k]'(by omega)) = pm (P0[k + 1]'hk1)) := by
  let z : U := P0[iz]'hiz
  let C : List U := x :: (Q ++ P0.drop iz)
  have hdrop_ne : P0.drop iz ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hdrop_hd : (P0.drop iz).head hdrop_ne = z := by
    rw [List.head_eq_getElem_zero]; simp [z]
  have hC_nd : C.Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_append, not_or]
      exact ⟨fun hx ↦ (hQ_av x hx).1 rfl, fun hx ↦ (hP0_av x (List.mem_of_mem_drop hx)).1 rfl⟩
    · rw [List.nodup_append]
      refine ⟨hQ.nodup, hP0.nodup.drop, fun u huQ v huD h ↦ (hQ_av u huQ).2.2 (h ▸ List.mem_of_mem_drop huD)⟩
  have hdrop_len : (P0.drop iz).length = P0.length - iz := List.length_drop
  have hC_len : 2 ≤ C.length := by simp [C, hdrop_len]; omega
  have hC_adj : ∀ i (hi : i < C.length),
      H.adj (C[i]'hi) (pm (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))) := by
    intro i hi
    have hP0_last_adj : H.adj (P0[P0.length - 1]'(by omega)) (pm x) := hP0.last_adj (by omega)
    by_cases hi0 : i = 0
    · subst hi0
      have hmod : (0 + 1) % C.length = 1 := Nat.mod_eq_of_lt (by omega)
      have h1 : C[(0 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = (Q ++ P0.drop iz)[0]'(by simp; omega) := by
        simp only [hmod]; rfl
      rw [h1]; change H.adj x (pm ((Q ++ P0.drop iz)[0]'(by simp; omega)))
      by_cases hQnil : Q = []
      · subst hQnil; simp only [List.nil_append, List.getElem_drop, Nat.add_zero]
        exact hQ.empty_adj rfl
      · have hQpos : 0 < Q.length := List.length_pos_iff_ne_nil.mpr hQnil
        rw [List.getElem_append_left hQpos]
        exact hQ.head_adj hQpos
    · by_cases hiQ : i ≤ Q.length
      · have hlt : i - 1 < Q.length := by omega
        have hCi : C[i]'hi = Q[i - 1]'hlt := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
          change (Q ++ P0.drop iz)[k]'(by simp; omega) = Q[k]'(by omega)
          rw [List.getElem_append_left (by omega)]
        rw [hCi]
        have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt (by simp [C]; omega)
        have hCnext : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = (Q ++ P0.drop iz)[i]'(by simp; omega) := by
          simp only [hmod]; rfl
        rw [hCnext]
        by_cases hlt2 : i < Q.length
        · rw [List.getElem_append_left hlt2]
          have := hQ.mid_adj (i - 1) (by omega)
          have heq : i - 1 + 1 = i := by omega
          simpa [heq] using this
        · have heq : i = Q.length := by omega
          rw [List.getElem_append_right (by omega)]
          have h0 : i - Q.length = 0 := by omega
          have hz_eq : (P0.drop iz)[i - Q.length]'(by simp; omega) = z := by
            simp [h0, z]
          rw [hz_eq]
          have hlast := hQ.last_adj (by omega)
          have : i - 1 = Q.length - 1 := by omega
          simpa [this] using hlast
      · have hj : i - 1 - Q.length < (P0.drop iz).length := by simp [C, hdrop_len] at hi; omega
        have hCi : C[i]'hi = P0[iz + (i - 1 - Q.length)]'(by rw [hdrop_len] at hj; omega) := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
          change (Q ++ P0.drop iz)[k]'(by simp [C, hdrop_len] at hi; simp [hdrop_len]; omega) = _
          rw [List.getElem_append_right (by omega), List.getElem_drop]; rfl
        rw [hCi]
        by_cases hlast : i + 1 < C.length
        · have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt hlast
          have hCnext : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) =
              P0[iz + (i - 1 - Q.length) + 1]'(by simp [C, hdrop_len] at hlast; omega) := by
            have h1 : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = (Q ++ P0.drop iz)[i]'(by simp [C, hdrop_len] at hlast; simp [hdrop_len]; omega) := by
              simp only [hmod]; rfl
            rw [h1, List.getElem_append_right (by omega), List.getElem_drop]
            congr 1; omega
          rw [hCnext]
          exact hP0.mid_adj (iz + (i - 1 - Q.length)) (by simp [C] at hlast; omega)
        · have hmod : (i + 1) % C.length = 0 := by
            have : i + 1 = C.length := by omega
            rw [this, Nat.mod_self]
          have hCnext : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = x := by
            simp only [hmod]; rfl
          rw [hCnext]
          have heq : iz + (i - 1 - Q.length) = P0.length - 1 := by simp [C] at hi hlast; omega
          simpa [heq] using hP0_last_adj
  obtain ⟨hpm'_adj, hpm'_out, hpm'_C, _⟩ := altCycle_flip_backwards pm hpm C hC_nd hC_len hC_adj
  have hC_ne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
  let pm' : U ≃ W := (cycPermList C hC_nd hC_ne).trans pm
  have hpm'_out' : ∀ u, u ≠ x → u ∉ Q → u ∉ P0.drop iz → pm' u = pm u := by
    intro u hux huQ huD
    apply hpm'_out
    simp only [C, List.mem_cons, List.mem_append, not_or]
    exact ⟨hux, huQ, huD⟩
  have hsy_notC : pm.symm y ∉ C := by
    simp only [C, List.mem_cons, List.mem_append, not_or]
    refine ⟨fun h ↦ hxy (by rw [← h, pm.apply_symm_apply]),
      fun h ↦ (hQ_av _ h).2.1 rfl,
      fun h ↦ (hP0_av _ (List.mem_of_mem_drop h)).2 rfl⟩
  have hpm'_sy : pm'.symm y = pm.symm y := by
    apply pm'.injective
    rw [pm'.apply_symm_apply, hpm'_out (pm.symm y) hsy_notC, pm.apply_symm_apply]
  have hpm'_x_eq : pm' x = pm ((Q ++ P0.drop iz)[0]'(by simp; omega)) := by
    have h0 := hpm'_C 0 (by omega)
    have hmod : (0 + 1) % C.length = 1 := Nat.mod_eq_of_lt (by omega)
    have h1 : C[(0 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = (Q ++ P0.drop iz)[0]'(by simp; omega) := by
      simp only [hmod]; rfl
    rw [h1] at h0; exact h0
  have hpm'_x_nil : ∀ hQ0 : Q = [], pm' x = pm z := by
    intro hQ0; rw [hpm'_x_eq]; subst hQ0; simp [z]
  have hpm'_x_ne : ∀ hQne : Q ≠ [], pm' x = pm (Q.head hQne) := by
    intro hQne; rw [hpm'_x_eq]
    have hQpos : 0 < Q.length := List.length_pos_iff_ne_nil.mpr hQne
    rw [List.getElem_append_left hQpos, List.head_eq_getElem_zero]
  have hxy' : pm' x ≠ y := by
    rw [hpm'_x_eq]; intro h
    have heq : (Q ++ P0.drop iz)[0]'(by simp; omega) = pm.symm y := pm.injective (h.trans (pm.apply_symm_apply y).symm)
    have hmem : pm.symm y ∈ Q ++ P0.drop iz := heq ▸ List.getElem_mem _
    rcases List.mem_append.mp hmem with hQmem | hDmem
    · exact (hQ_av _ hQmem).2.1 rfl
    · exact (hP0_av _ (List.mem_of_mem_drop hDmem)).2 rfl
  -- Now prove AltChain H pm' (pm'.symm y) (pm' x) (P0.take iz ++ Q.reverse)!
  let P0' := P0.take iz ++ Q.reverse
  have htake_notC : ∀ u ∈ P0.take iz, u ∉ C := by
    intro u hu
    simp only [C, List.mem_cons, List.mem_append, not_or]
    refine ⟨(hP0_av u (List.mem_of_mem_take hu)).1,
      fun hQmem ↦ (hQ_av u hQmem).2.2 (List.mem_of_mem_take hu),
      fun hDmem ↦ ?_⟩
    have hnd := hP0.nodup
    rw [← List.take_append_drop iz P0, List.nodup_append] at hnd
    exact hnd.2.2 u hu u hDmem rfl
  have hP0'_nd : P0'.Nodup := by
    rw [List.nodup_append]
    refine ⟨hP0.nodup.take, List.nodup_reverse.mpr hQ.nodup, fun u hu1 v hu2 h ↦ ?_⟩
    exact (hQ_av u (List.mem_reverse.mp (h ▸ hu2))).2.2 (List.mem_of_mem_take hu1)
  have hP0'_av : ∀ u ∈ P0', u ≠ x ∧ u ≠ pm'.symm y := by
    intro u hu; rw [hpm'_sy]
    rcases List.mem_append.mp hu with h1 | h2
    · exact hP0_av u (List.mem_of_mem_take h1)
    · have := hQ_av u (List.mem_reverse.mp h2); exact ⟨this.1, this.2.1⟩
  have hP0'_chain : AltChain H pm' (pm'.symm y) (pm' x) P0' := by
    rw [hpm'_sy]
    refine ⟨hP0'_nd, ?_, ?_, ?_, ?_⟩
    · intro hnil
      have hnil' : P0' = [] := List.eq_nil_of_length_eq_zero hnil
      have htake0 : P0.take iz = [] := (List.append_eq_nil_iff.mp hnil').1
      have hQ0 : Q = [] := List.reverse_eq_nil_iff.mp (List.append_eq_nil_iff.mp hnil').2
      have hiz0 : iz = 0 := by
        have := congrArg List.length htake0; rw [List.length_take, Nat.min_eq_left (by omega)] at this; exact this
      rw [hpm'_x_nil hQ0]
      have hz0 : z = P0[0]'(by omega) := by dsimp [z]; congr 1
      rw [hz0]; exact hP0.head_adj (by omega)
    · intro hpos
      by_cases hiz0 : iz = 0
      · have hQne : Q ≠ [] := by intro h; simp [P0', hiz0, h] at hpos
        have hQpos : 0 < Q.length := List.length_pos_iff_ne_nil.mpr hQne
        have hhd : P0'[0]'hpos = Q[Q.length - 1]'(by omega) := by
          simp [P0', hiz0, List.getElem_reverse]
        rw [hhd]
        have hpm'_qlast : pm' (Q[Q.length - 1]'(by omega)) = pm z := by
          have hidx : Q.length < C.length := by simp [C, hdrop_len]
          have h1 := hpm'_C Q.length hidx
          have hCq : C[Q.length]'hidx = Q[Q.length - 1]'(by omega) := by
            have hqe : Q.length = (Q.length - 1) + 1 := by omega
            trans C[(Q.length - 1) + 1]'(by omega)
            · congr 1
            · change (Q ++ P0.drop iz)[Q.length - 1]'(by simp [hdrop_len]; omega) = _
              rw [List.getElem_append_left (by omega)]
          have hmod : (Q.length + 1) % C.length = Q.length + 1 := Nat.mod_eq_of_lt (by simp [C, hdrop_len]; omega)
          have hCnext : C[(Q.length + 1) % C.length]'(Nat.mod_lt _ (by omega)) = z := by
            have : C[(Q.length + 1) % C.length]'(Nat.mod_lt _ (by omega)) = (Q ++ P0.drop iz)[Q.length]'(by simp [hdrop_len]; omega) := by
              simp only [hmod]; rfl
            rw [this, List.getElem_append_right (le_refl _)]; simp [z]
          rw [hCq, hCnext] at h1; exact h1
        rw [hpm'_qlast]
        have hz0 : z = P0[0]'(by omega) := by dsimp [z]; congr 1
        rw [hz0]; exact hP0.head_adj (by omega)
      · have hlt : 0 < (P0.take iz).length := by simp; omega
        have hhd : P0'[0]'hpos = P0[0]'(by omega) := by
          dsimp [P0']; rw [List.getElem_append_left hlt]; simp
        have h0mem : P0[0]'(by omega) ∈ P0.take iz := by
          have : P0[0]'(by omega) = (P0.take iz)[0]'hlt := (List.getElem_take (xs := P0) (j := iz) (i := 0) (h := hlt)).symm
          rw [this]; exact List.getElem_mem hlt
        rw [hhd, hpm'_out _ (htake_notC _ h0mem)]
        exact hP0.head_adj (by omega)
    · intro i hi
      have hlen_take : (P0.take iz).length = iz := List.length_take_of_le (by omega)
      by_cases hi1 : i + 1 < iz
      · have h1 : P0'[i]'(by omega) = P0[i]'(by omega) := by
          dsimp [P0']; rw [List.getElem_append_left (by omega), List.getElem_take]
        have h2 : P0'[i + 1]'hi = P0[i + 1]'(by omega) := by
          dsimp [P0']; rw [List.getElem_append_left (by omega), List.getElem_take]
        have hmem : P0[i + 1]'(by omega) ∈ P0.take iz := by
          have : P0[i + 1]'(by omega) = (P0.take iz)[i + 1]'(by omega) := (List.getElem_take (xs := P0) (j := iz) (i := i + 1) (h := by omega)).symm
          rw [this]; exact List.getElem_mem (by omega)
        rw [h1, h2, hpm'_out _ (htake_notC _ hmem)]
        exact hP0.mid_adj i (by omega)
      · by_cases hi_eq : i + 1 = iz
        · -- Step from P0[iz - 1] to Q.reverse[0] = Q.last!
          have hQne : Q ≠ [] := by intro h; simp [P0', hlen_take, h] at hi; omega
          have hQpos : 0 < Q.length := List.length_pos_iff_ne_nil.mpr hQne
          have h1 : P0'[i]'(by omega) = P0[iz - 1]'(by omega) := by
            dsimp [P0']; rw [List.getElem_append_left (by omega), List.getElem_take]; congr 1; omega
          have h2 : P0'[i + 1]'hi = Q[Q.length - 1]'(by omega) := by
            dsimp [P0']; rw [List.getElem_append_right (by omega), List.getElem_reverse]
            congr 1; simp [hlen_take]; omega
          rw [h1, h2]
          have hpm'_qlast : pm' (Q[Q.length - 1]'(by omega)) = pm z := by
            have hidx : Q.length < C.length := by simp [C, hdrop_len]
            have hC1 := hpm'_C Q.length hidx
            have hCq : C[Q.length]'hidx = Q[Q.length - 1]'(by omega) := by
              have hqe : Q.length = (Q.length - 1) + 1 := by omega
              trans C[(Q.length - 1) + 1]'(by omega)
              · congr 1
              · change (Q ++ P0.drop iz)[Q.length - 1]'(by simp [hdrop_len]; omega) = _
                rw [List.getElem_append_left (by omega)]
            have hmod : (Q.length + 1) % C.length = Q.length + 1 := Nat.mod_eq_of_lt (by simp [C, hdrop_len]; omega)
            have hCnext : C[(Q.length + 1) % C.length]'(Nat.mod_lt _ (by omega)) = z := by
              have : C[(Q.length + 1) % C.length]'(Nat.mod_lt _ (by omega)) = (Q ++ P0.drop iz)[Q.length]'(by simp [hdrop_len]; omega) := by
                simp only [hmod]; rfl
              rw [this, List.getElem_append_right (le_refl _)]; simp [z]
            rw [hCq, hCnext] at hC1; exact hC1
          rw [hpm'_qlast]
          have := hP0.mid_adj (iz - 1) (by omega)
          have heq : iz - 1 + 1 = iz := by omega
          simpa [heq, z] using this
        · -- Step inside Q.reverse: from Q[j + 1] to pm' (Q[j]) = pm (Q[j + 1])!
          have hi_ge : iz ≤ i := by omega
          have hj_lt : Q.length - 1 - (i + 1 - iz) + 1 < Q.length := by simp [P0', hlen_take] at hi; omega
          let j := Q.length - 1 - (i + 1 - iz)
          have h1 : P0'[i]'(by omega) = Q[j + 1]'hj_lt := by
            dsimp [P0']; rw [List.getElem_append_right (by omega), List.getElem_reverse]
            have hhi : i + 1 < iz + Q.length := by simpa [P0', hlen_take] using hi
            congr 1; simp [j, hlen_take]; omega
          have h2 : P0'[i + 1]'hi = Q[j]'(by omega) := by
            dsimp [P0']; rw [List.getElem_append_right (by omega), List.getElem_reverse]
            congr 1; simp [j, hlen_take]
          rw [h1, h2]
          have hpm'_qj : pm' (Q[j]'(by omega)) = pm (Q[j + 1]'hj_lt) := by
            have hidx : j + 1 < C.length := by simp [C, hdrop_len]; omega
            have hC1 := hpm'_C (j + 1) hidx
            have hCq : C[j + 1]'hidx = Q[j]'(by omega) := by
              change (Q ++ P0.drop iz)[j]'(by simp [hdrop_len]; omega) = _; rw [List.getElem_append_left (by omega)]
            have hmod : (j + 1 + 1) % C.length = j + 2 := Nat.mod_eq_of_lt (by simp [C, hdrop_len]; omega)
            have hCnext : C[(j + 1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = Q[j + 1]'hj_lt := by
              have : C[(j + 1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = (Q ++ P0.drop iz)[j + 1]'(by simp [hdrop_len]; omega) := by
                simp only [hmod]; rfl
              rw [this, List.getElem_append_left hj_lt]
            rw [hCq, hCnext] at hC1; exact hC1
          rw [hpm'_qj]; exact hpm _
    · intro hpos
      have hlen_take : (P0.take iz).length = iz := List.length_take_of_le (by omega)
      by_cases hQnil : Q = []
      · rw [hpm'_x_nil hQnil]
        have hlast : P0'[P0'.length - 1]'(by omega) = P0[iz - 1]'(by omega) := by
          simp [P0', hQnil, List.getElem_take, Nat.min_eq_left (Nat.le_of_lt hiz)]
        rw [hlast]
        have hiz_pos : 0 < iz := by simp [P0', hQnil, hlen_take] at hpos; omega
        have := hP0.mid_adj (iz - 1) (by omega)
        have heq : iz - 1 + 1 = iz := by omega
        simpa [heq, z] using this
      · rw [hpm'_x_ne hQnil]
        have hQpos : 0 < Q.length := List.length_pos_iff_ne_nil.mpr hQnil
        have hlast : P0'[P0'.length - 1]'(by omega) = Q[0]'hQpos := by
          dsimp [P0']; rw [List.getElem_append_right (by simp [hlen_take]; omega), List.getElem_reverse]
          congr 1; simp [hlen_take]; omega
        rw [hlast, List.head_eq_getElem_zero]; exact hpm _
  have hC_drop : ∀ k (hk : iz ≤ k) (hklt : k < P0.length),
      C[1 + Q.length + (k - iz)]'(by simp [C, hdrop_len]; omega) = P0[k]'hklt := by
    intro k hk hklt
    have hidx : 1 + Q.length + (k - iz) = (Q.length + (k - iz)) + 1 := by omega
    trans C[(Q.length + (k - iz)) + 1]'(by simp [C, hdrop_len]; omega)
    · congr 1
    · change (Q ++ P0.drop iz)[Q.length + (k - iz)]'(by simp [hdrop_len]; omega) = _
      rw [List.getElem_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left, List.getElem_drop]
      congr 1; omega
  have hpm'_last : pm' (P0[P0.length - 1]'(by omega)) = pm x := by
    have h1 := hpm'_C (C.length - 1) (by omega)
    have hidx : C.length - 1 = 1 + Q.length + (P0.length - 1 - iz) := by simp [C, hdrop_len]; omega
    have hCl : C[C.length - 1]'(by omega) = P0[P0.length - 1]'(by omega) := by
      trans C[1 + Q.length + (P0.length - 1 - iz)]'(by simp [C, hdrop_len]; omega)
      · congr 1
      · exact hC_drop (P0.length - 1) (by omega) (by omega)
    have hmod : (C.length - 1 + 1) % C.length = 0 := by
      have : C.length - 1 + 1 = C.length := by omega
      rw [this, Nat.mod_self]
    have hC0 : C[(C.length - 1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = x := by
      simp only [hmod]; rfl
    rw [hCl, hC0] at h1; exact h1
  have hpm'_step : ∀ k (hk : iz ≤ k) (hk1 : k + 1 < P0.length), pm' (P0[k]'(by omega)) = pm (P0[k + 1]'hk1) := by
    intro k hk hk1
    have h1 := hpm'_C (1 + Q.length + (k - iz)) (by simp [C, hdrop_len]; omega)
    have hmod : (1 + Q.length + (k - iz) + 1) % C.length = 1 + Q.length + (k + 1 - iz) := by
      rw [Nat.mod_eq_of_lt (by simp [C, hdrop_len]; omega)]; omega
    have hCn : C[(1 + Q.length + (k - iz) + 1) % C.length]'(Nat.mod_lt _ (by omega)) = P0[k + 1]'hk1 := by
      trans C[1 + Q.length + (k + 1 - iz)]'(by simp [C, hdrop_len]; omega)
      · congr 1
      · exact hC_drop (k + 1) (by omega) hk1
    rw [hC_drop k hk (by omega), hCn] at h1; exact h1
  exact ⟨pm', hpm'_adj, hpm'_out', hpm'_sy, hxy', hpm'_x_nil, hpm'_x_ne, hP0'_chain, hP0'_av, hpm'_last, hpm'_step⟩

/-- Dual of `threeFan_flip_Cx`: flipping the cycle `C_y = pm.symm y :: (P0.take (iw + 1) ++ P)`
where `w = P0[iw]` and `P : AltChain H pm w y P` produces a new matching `pm'` and chain
`P0' = if P = [] then P0.drop (iw + 1) else P.dropLast.reverse ++ w :: P0.drop (iw + 1)`
such that:
- `pm'` agrees with `pm` outside `C_y`,
- `pm' x = pm x`, `pm' x ≠ y`,
- `pm'.symm y = if h : P = [] then w else P.getLast h`,
- `AltChain H pm' (pm'.symm y) (pm' x) P0'`.
AND if `iz ≤ iw` and `Q : AltChain H pm x (pm (P0[iz])) Q` avoids `{x, pm.symm y} ∪ P0 ∪ P`,
then `P3 = Q ++ (pm.symm y :: P0.take iz).reverse` is a NEW `AltChain H pm' x y P3`
disjoint from `P0'`! -/
lemma threeFan_flip_Cy {H : BipGraph U W} (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    {x : U} {y : W} (hxy : pm x ≠ y)
    (P0 P : List U) (iw : ℕ) (hiw : iw < P0.length)
    (hP0 : AltChain H pm (pm.symm y) (pm x) P0)
    (hP : AltChain H pm (P0[iw]'hiw) y P)
    (hP0_av : ∀ u ∈ P0, u ≠ x ∧ u ≠ pm.symm y)
    (hP_av : ∀ u ∈ P, u ≠ x ∧ u ≠ pm.symm y ∧ u ∉ P0) :
    let w : U := P0[iw]'hiw
    let P0' : List U := if P = [] then P0.drop (iw + 1) else P.dropLast.reverse ++ w :: P0.drop (iw + 1)
    ∃ (pm' : U ≃ W),
      (∀ u, H.adj u (pm' u)) ∧
      (∀ u, u ≠ pm.symm y → u ∉ P0.take (iw + 1) → u ∉ P → pm' u = pm u) ∧
      pm' x = pm x ∧
      pm' x ≠ y ∧
      (∀ _hP0nil : P = [], pm'.symm y = w) ∧
      (∀ hPne : P ≠ [], pm'.symm y = P.getLast hPne) ∧
      AltChain H pm' (pm'.symm y) (pm' x) P0' ∧
      (∀ u ∈ P0', u ≠ x ∧ u ≠ pm'.symm y) ∧
      (∀ (Q : List U) (iz : ℕ) (hiz : iz ≤ iw),
        AltChain H pm x (pm (P0[iz]'(by omega))) Q →
        (∀ u ∈ Q, u ≠ x ∧ u ≠ pm.symm y ∧ u ∉ P0 ∧ u ∉ P) →
        AltChain H pm' x y (Q ++ (pm.symm y :: P0.take iz).reverse) ∧
        (Q ++ (pm.symm y :: P0.take iz).reverse) ≠ [] ∧
        (∀ u ∈ Q ++ (pm.symm y :: P0.take iz).reverse, u ≠ x ∧ u ≠ pm'.symm y ∧ u ∉ P0') ∧
        pm' ((pm.symm y :: P0.take iz).reverse.head (by simp)) = pm (P0[iz]'(by omega))) := by
  let w : U := P0[iw]'hiw
  let P0' : List U := if P = [] then P0.drop (iw + 1) else P.dropLast.reverse ++ w :: P0.drop (iw + 1)
  let C : List U := pm.symm y :: (P0.take (iw + 1) ++ P)
  have htake_len : (P0.take (iw + 1)).length = iw + 1 := List.length_take_of_le (by omega)
  have hC_nd : C.Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_append, not_or]
      exact ⟨fun h ↦ (hP0_av _ (List.mem_of_mem_take h)).2 rfl, fun h ↦ (hP_av _ h).2.1 rfl⟩
    · rw [List.nodup_append]
      exact ⟨hP0.nodup.take, hP.nodup, fun u hu1 v hu2 h ↦ (hP_av u (h ▸ hu2)).2.2 (List.mem_of_mem_take hu1)⟩
  have hC_len : 2 ≤ C.length := by simp [C, htake_len]; omega
  have hC_adj : ∀ i (hi : i < C.length),
      H.adj (C[i]'hi) (pm (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))) := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      have hmod : (0 + 1) % C.length = 1 := Nat.mod_eq_of_lt (by omega)
      have h1 : C[(0 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = P0[0]'(by omega) := by
        have : C[(0 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = (P0.take (iw + 1) ++ P)[0]'(by simp [htake_len]) := by
          simp only [hmod]; rfl
        rw [this, List.getElem_append_left (by omega), List.getElem_take]
      rw [h1]; exact hP0.head_adj (by omega)
    · by_cases hiw_le : i ≤ iw + 1
      · have hlt : i - 1 < iw + 1 := by omega
        have hCi : C[i]'hi = P0[i - 1]'(by omega) := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
          change (P0.take (iw + 1) ++ P)[k]'(by simp [htake_len]; omega) = _
          rw [List.getElem_append_left (by omega), List.getElem_take]; rfl
        rw [hCi]
        by_cases hi_lt : i < iw + 1
        · have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt (by simp [C, htake_len]; omega)
          have hCnext : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = P0[i]'(by omega) := by
            have : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = (P0.take (iw + 1) ++ P)[i]'(by simp [htake_len]; omega) := by
              simp only [hmod]; rfl
            rw [this, List.getElem_append_left (by omega), List.getElem_take]
          rw [hCnext]
          have := hP0.mid_adj (i - 1) (by omega)
          have heq : i - 1 + 1 = i := by omega
          simpa [heq] using this
        · have hieq : i = iw + 1 := by omega
          have hP0_w : P0[i - 1]'(by omega) = w := by dsimp [w]; congr 1; omega
          rw [hP0_w]
          by_cases hPnil : P = []
          · have hmod : (i + 1) % C.length = 0 := by
              have : i + 1 = C.length := by simp [C, htake_len, hPnil]; omega
              rw [this, Nat.mod_self]
            have hCnext : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = pm.symm y := by
              simp only [hmod]; rfl
            rw [hCnext, pm.apply_symm_apply]; exact hP.empty_adj (by simp [hPnil])
          · have hPpos : 0 < P.length := List.length_pos_iff_ne_nil.mpr hPnil
            have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt (by simp [C, htake_len]; omega)
            have hCnext : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = P[0]'hPpos := by
              have : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = (P0.take (iw + 1) ++ P)[iw + 1]'(by simp [htake_len]; omega) := by
                have hm : (i + 1) % C.length = (iw + 1) + 1 := by rw [hmod, hieq]
                simp only [hm]; rfl
              rw [this, List.getElem_append_right (by omega)]; simp [htake_len]
            rw [hCnext]; exact hP.head_adj hPpos
      · have hj : i - 1 - (iw + 1) < P.length := by simp [C, htake_len] at hi; omega
        have hCi : C[i]'hi = P[i - 1 - (iw + 1)]'hj := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
          change (P0.take (iw + 1) ++ P)[k]'(by simp [htake_len]; omega) = _
          rw [List.getElem_append_right (by omega)]; simp [htake_len]
        rw [hCi]
        by_cases hlast : i + 1 < C.length
        · have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt hlast
          have hCnext : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) =
              P[i - 1 - (iw + 1) + 1]'(by simp [C, htake_len] at hlast; omega) := by
            have : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = (P0.take (iw + 1) ++ P)[i]'(by simp [C, htake_len] at hlast; simp [htake_len]; omega) := by
              simp only [hmod]; rfl
            rw [this, List.getElem_append_right (by omega)]; congr 1; omega
          rw [hCnext]
          exact hP.mid_adj (i - 1 - (iw + 1)) (by simp [C, htake_len] at hlast; omega)
        · have hmod : (i + 1) % C.length = 0 := by
            have : i + 1 = C.length := by omega
            rw [this, Nat.mod_self]
          have hCnext : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = pm.symm y := by
            simp only [hmod]; rfl
          rw [hCnext, pm.apply_symm_apply]
          have heq : i - 1 - (iw + 1) = P.length - 1 := by simp [C, htake_len] at hi hlast; omega
          simpa [heq] using hP.last_adj (by omega)
  obtain ⟨hpm'_adj, hpm'_out, hpm'_C, _⟩ := altCycle_flip_backwards pm hpm C hC_nd hC_len hC_adj
  have hC_ne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
  let pm' : U ≃ W := (cycPermList C hC_nd hC_ne).trans pm
  have hpm'_out' : ∀ u, u ≠ pm.symm y → u ∉ P0.take (iw + 1) → u ∉ P → pm' u = pm u := by
    intro u h1 h2 h3; apply hpm'_out
    simp only [C, List.mem_cons, List.mem_append, not_or]; exact ⟨h1, h2, h3⟩
  have hx_notC : x ∉ C := by
    simp only [C, List.mem_cons, List.mem_append, not_or]
    exact ⟨fun h ↦ hxy (by rw [h, pm.apply_symm_apply]),
      fun h ↦ (hP0_av _ (List.mem_of_mem_take h)).1 rfl,
      fun h ↦ (hP_av _ h).1 rfl⟩
  have hpm'_x : pm' x = pm x := hpm'_out x hx_notC
  have hxy' : pm' x ≠ y := hpm'_x.symm ▸ hxy
  have hpm'_Clast : pm' (C[C.length - 1]'(by omega)) = y := by
    have h1 := hpm'_C (C.length - 1) (by omega)
    have hmod : (C.length - 1 + 1) % C.length = 0 := by
      have : C.length - 1 + 1 = C.length := by omega
      rw [this, Nat.mod_self]
    have h0 : C[(C.length - 1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = pm.symm y := by
      simp only [hmod]; rfl
    rw [h0, pm.apply_symm_apply] at h1; exact h1
  have hsy_nil : ∀ hPnil : P = [], pm'.symm y = w := by
    intro hPnil; apply pm'.injective; rw [pm'.apply_symm_apply]
    have : C[C.length - 1]'(by omega) = w := by
      have hlenC : C.length - 1 = iw + 1 := by simp [C, htake_len, hPnil]
      trans C[iw + 1]'(by simp [C, htake_len, hPnil])
      · congr 1
      · change (P0.take (iw + 1) ++ P)[iw]'(by simp [htake_len]; omega) = _
        rw [List.getElem_append_left (by omega), List.getElem_take]
    rw [← this]; exact hpm'_Clast.symm
  have hsy_ne : ∀ hPne : P ≠ [], pm'.symm y = P.getLast hPne := by
    intro hPne; apply pm'.injective; rw [pm'.apply_symm_apply]
    have hPpos : 0 < P.length := List.length_pos_iff_ne_nil.mpr hPne
    have : C[C.length - 1]'(by omega) = P.getLast hPne := by
      have hlenC : C.length - 1 = (iw + 1 + P.length - 1) + 1 := by simp [C, htake_len]; omega
      trans C[(iw + 1 + P.length - 1) + 1]'(by simp [C, htake_len])
      · congr 1
      · change (P0.take (iw + 1) ++ P)[iw + 1 + P.length - 1]'(by simp [htake_len]) = _
        rw [List.getElem_append_right (by omega), List.getLast_eq_getElem]
        congr 1; omega
    rw [← this]; exact hpm'_Clast.symm
  have hdrop_notC : ∀ u ∈ P0.drop (iw + 1), u ∉ C := by
    intro u hu
    simp only [C, List.mem_cons, List.mem_append, not_or]
    refine ⟨(hP0_av u (List.mem_of_mem_drop hu)).2, ?_, fun hPmem ↦ (hP_av u hPmem).2.2 (List.mem_of_mem_drop hu)⟩
    intro htake
    have hnd := hP0.nodup
    rw [← List.take_append_drop (iw + 1) P0, List.nodup_append] at hnd
    exact hnd.2.2 u htake u hu rfl
  -- Helper: for any k with 1 ≤ k < C.length, pm' (C[k - 1]) = pm (C[k])!
  have hpm'_C_prev : ∀ k (hk : k < C.length), 1 ≤ k → pm' (C[k - 1]'(by omega)) = pm (C[k]'hk) := by
    intro k hk hk1
    have h1 := hpm'_C (k - 1) (by omega)
    have hmod : (k - 1 + 1) % C.length = k := by
      have : k - 1 + 1 = k := by omega
      rw [this, Nat.mod_eq_of_lt hk]
    have hidx : C[(k - 1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = C[k]'hk := by simp only [hmod]
    rw [hidx] at h1; exact h1
  -- Prove AltChain H pm' (pm'.symm y) (pm' x) P0'!
  have hP0'_chain : AltChain H pm' (pm'.symm y) (pm' x) P0' := by
    rw [hpm'_x]
    by_cases hPnil : P = []
    · have hP0'_eq : P0' = P0.drop (iw + 1) := by simp [P0', hPnil]
      rw [hP0'_eq, hsy_nil hPnil]
      refine ⟨hP0.nodup.drop, ?_, ?_, ?_, ?_⟩
      · intro hdnil
        have heq : iw = P0.length - 1 := by simp at hdnil; omega
        simpa [w, heq] using hP0.last_adj (by omega)
      · intro hpos
        have hmem : P0[iw + 1 + 0]'(by simp at hpos; omega) ∈ P0.drop (iw + 1) := by
          have : P0[iw + 1 + 0]'(by simp at hpos; omega) = (P0.drop (iw + 1))[0]'hpos := (List.getElem_drop).symm
          rw [this]; exact List.getElem_mem hpos
        rw [List.getElem_drop, hpm'_out _ (hdrop_notC _ hmem)]
        simpa [w] using hP0.mid_adj iw (by simp at hpos; omega)
      · intro i hi
        have hmem : P0[iw + 1 + (i + 1)]'(by simp at hi; omega) ∈ P0.drop (iw + 1) := by
          have : P0[iw + 1 + (i + 1)]'(by simp at hi; omega) = (P0.drop (iw + 1))[i + 1]'hi := (List.getElem_drop).symm
          rw [this]; exact List.getElem_mem hi
        rw [List.getElem_drop, List.getElem_drop, hpm'_out _ (hdrop_notC _ hmem)]
        have := hP0.mid_adj (iw + 1 + i) (by simp at hi; omega)
        have heq : iw + 1 + i + 1 = iw + 1 + (i + 1) := by omega
        simpa [heq] using this
      · intro hpos
        rw [List.getElem_drop]
        have heq : iw + 1 + ((P0.drop (iw + 1)).length - 1) = P0.length - 1 := by simp at hpos ⊢; omega
        have hlast := hP0.last_adj (by omega)
        have hget : P0[iw + 1 + ((P0.drop (iw + 1)).length - 1)]'(by simp at hpos; omega) = P0[P0.length - 1]'(by omega) := by congr 1
        rw [hget]; exact hlast
    · have hPpos : 0 < P.length := List.length_pos_iff_ne_nil.mpr hPnil
      have hP0'_eq : P0' = P.dropLast.reverse ++ w :: P0.drop (iw + 1) := by simp [P0', hPnil]
      rw [hP0'_eq, hsy_ne hPnil]
      have hdl_len : P.dropLast.length = P.length - 1 := by simp
      have hP0'_nd : (P.dropLast.reverse ++ w :: P0.drop (iw + 1)).Nodup := by
        rw [List.nodup_append]
        refine ⟨List.nodup_reverse.mpr (hP.nodup.sublist (List.dropLast_sublist P)), ?_, fun u hu1 v hu2 h ↦ ?_⟩
        · rw [List.nodup_cons]
          refine ⟨fun hwD ↦ ?_, hP0.nodup.drop⟩
          have hnd := hP0.nodup
          rw [← List.take_append_drop (iw + 1) P0, List.nodup_append] at hnd
          have hwT : w ∈ P0.take (iw + 1) := by
            have : w = (P0.take (iw + 1))[iw]'(by omega) := by rw [List.getElem_take]
            rw [this]; exact List.getElem_mem _
          exact hnd.2.2 w hwT w hwD rfl
        · subst h
          have huP : u ∈ P := List.dropLast_subset P (List.mem_reverse.mp hu1)
          rcases List.mem_cons.mp hu2 with rfl | huD
          · exact (hP_av w huP).2.2 (List.getElem_mem hiw)
          · exact (hP_av u huP).2.2 (List.mem_of_mem_drop huD)
      -- Helper: C[iw + 1 + j] = P[j - 1] for 1 ≤ j ≤ P.length, and C[iw + 1] = w!
      have hC_w : C[iw + 1]'(by simp [C, htake_len]) = w := by
        change (P0.take (iw + 1) ++ P)[iw]'(by simp [htake_len]; omega) = _
        rw [List.getElem_append_left (by omega), List.getElem_take]
      have hC_P : ∀ j (hj : j < P.length), C[iw + 2 + j]'(by simp [C, htake_len]; omega) = P[j]'hj := by
        intro j hj
        have hidx : iw + 2 + j = (iw + 1 + j) + 1 := by omega
        trans C[(iw + 1 + j) + 1]'(by simp [C, htake_len]; omega)
        · congr 1
        · change (P0.take (iw + 1) ++ P)[iw + 1 + j]'(by simp [htake_len]; omega) = _
          rw [List.getElem_append_right (by omega)]; congr 1; omega
      refine ⟨hP0'_nd, ?_, ?_, ?_, ?_⟩
      · intro h; simp at h
      · intro hpos
        by_cases hP1 : P.length = 1
        · have hhd : (P.dropLast.reverse ++ w :: P0.drop (iw + 1))[0]'hpos = w := by
            have hdl0 : P.dropLast = [] := List.eq_nil_of_length_eq_zero (by simp [hP1])
            simp [hdl0]
          rw [hhd, List.getLast_eq_getElem]
          have h1 := hpm'_C_prev (iw + 2) (by simp [C, htake_len]; omega) (by omega)
          have hprev : C[iw + 2 - 1]'(by simp [C, htake_len]) = w := hC_w
          have hcur : C[iw + 2]'(by simp [C, htake_len]; omega) = P[0]'hPpos := hC_P 0 hPpos
          rw [hprev, hcur] at h1
          have heq : P.length - 1 = 0 := by omega
          simpa [heq, h1] using hpm (P[0]'hPpos)
        · have hdl_pos : 0 < P.dropLast.reverse.length := by simp; omega
          have hhd : (P.dropLast.reverse ++ w :: P0.drop (iw + 1))[0]'hpos = P[P.length - 2]'(by omega) := by
            rw [List.getElem_append_left hdl_pos, List.getElem_reverse, List.getElem_dropLast]
            congr 1; simp; omega
          rw [hhd, List.getLast_eq_getElem]
          have h1 := hpm'_C_prev (iw + 2 + (P.length - 1)) (by simp [C, htake_len]; omega) (by omega)
          have hprev : C[iw + 2 + (P.length - 1) - 1]'(by simp [C, htake_len]) = P[P.length - 2]'(by omega) := by
            have : iw + 2 + (P.length - 1) - 1 = iw + 2 + (P.length - 2) := by omega
            trans C[iw + 2 + (P.length - 2)]'(by simp [C, htake_len]; omega)
            · congr 1
            · exact hC_P (P.length - 2) (by omega)
          rw [hprev, hC_P (P.length - 1) (by omega)] at h1
          rw [h1]; exact hpm _
      · intro i hi
        by_cases hi1 : i + 1 < P.length - 1
        · let j := P.length - 2 - (i + 1)
          have h1 : (P.dropLast.reverse ++ w :: P0.drop (iw + 1))[i]'(by omega) = P[j + 1]'(by omega) := by
            rw [List.getElem_append_left (by simp; omega), List.getElem_reverse, List.getElem_dropLast]
            congr 1; simp [j]; omega
          have h2 : (P.dropLast.reverse ++ w :: P0.drop (iw + 1))[i + 1]'hi = P[j]'(by omega) := by
            rw [List.getElem_append_left (by simp; omega), List.getElem_reverse, List.getElem_dropLast]
            congr 1; simp [j]; omega
          rw [h1, h2]
          have hpm_eq := hpm'_C_prev (iw + 2 + (j + 1)) (by simp [C, htake_len]; omega) (by omega)
          have hprev : C[iw + 2 + (j + 1) - 1]'(by simp [C, htake_len]; omega) = P[j]'(by omega) := by
            have : iw + 2 + (j + 1) - 1 = iw + 2 + j := by omega
            trans C[iw + 2 + j]'(by simp [C, htake_len]; omega)
            · congr 1
            · exact hC_P j (by omega)
          rw [hprev, hC_P (j + 1) (by omega)] at hpm_eq
          rw [hpm_eq]; exact hpm _
        · by_cases hi2 : i + 1 = P.length - 1
          · -- Step from P[0] to w: pm' w = pm P[0]!
            have h1 : (P.dropLast.reverse ++ w :: P0.drop (iw + 1))[i]'(by omega) = P[0]'hPpos := by
              rw [List.getElem_append_left (by simp; omega), List.getElem_reverse, List.getElem_dropLast]
              congr 1; simp; omega
            have h2 : (P.dropLast.reverse ++ w :: P0.drop (iw + 1))[i + 1]'hi = w := by
              rw [List.getElem_append_right (by simp; omega)]
              have h0 : i + 1 - P.dropLast.reverse.length = 0 := by simp; omega
              simp only [h0]; rfl
            rw [h1, h2]
            have hpm_eq := hpm'_C_prev (iw + 2) (by simp [C, htake_len]; omega) (by omega)
            have hprev : C[iw + 2 - 1]'(by simp [C, htake_len]) = w := hC_w
            rw [hprev, hC_P 0 hPpos] at hpm_eq
            rw [hpm_eq]; exact hpm _
          · by_cases hi3 : i = P.length - 1
            · -- Step from w to P0[iw + 1]!
              have h1 : (P.dropLast.reverse ++ w :: P0.drop (iw + 1))[i]'(by omega) = w := by
                rw [List.getElem_append_right (by simp; omega)]
                have h0 : i - P.dropLast.reverse.length = 0 := by simp; omega
                simp only [h0]; rfl
              have hlt_d : 0 < (P0.drop (iw + 1)).length := by simp at hi ⊢; omega
              have h2 : (P.dropLast.reverse ++ w :: P0.drop (iw + 1))[i + 1]'hi = P0[iw + 1]'(by simp at hlt_d; omega) := by
                rw [List.getElem_append_right (by simp; omega)]
                have h1' : i + 1 - P.dropLast.reverse.length = 1 := by simp; omega
                simp only [h1', List.getElem_cons_succ, List.getElem_drop, Nat.add_zero]
              rw [h1, h2, hpm'_out _ (hdrop_notC _ (by
                have : P0[iw + 1]'(by simp at hlt_d; omega) = (P0.drop (iw + 1))[0]'hlt_d := by simp
                rw [this]; exact List.getElem_mem hlt_d))]
              exact hP0.mid_adj iw (by simp at hlt_d; omega)
            · -- Step inside P0.drop (iw + 1)!
              let k := i - P.length
              have hk : k + 1 < (P0.drop (iw + 1)).length := by simp [k] at hi ⊢; omega
              have h1 : (P.dropLast.reverse ++ w :: P0.drop (iw + 1))[i]'(by omega) = P0[iw + 1 + k]'(by simp at hk; omega) := by
                rw [List.getElem_append_right (by simp; omega)]
                have h1' : i - P.dropLast.reverse.length = k + 1 := by simp [k]; omega
                simp only [h1', List.getElem_cons_succ, List.getElem_drop]
              have h2 : (P.dropLast.reverse ++ w :: P0.drop (iw + 1))[i + 1]'hi = P0[iw + 1 + (k + 1)]'(by simp at hk; omega) := by
                rw [List.getElem_append_right (by simp; omega)]
                have h1' : i + 1 - P.dropLast.reverse.length = (k + 1) + 1 := by simp [k]; omega
                simp only [h1', List.getElem_cons_succ, List.getElem_drop]
              rw [h1, h2, hpm'_out _ (hdrop_notC _ (by
                have : P0[iw + 1 + (k + 1)]'(by simp at hk; omega) = (P0.drop (iw + 1))[k + 1]'hk := by simp
                rw [this]; exact List.getElem_mem hk))]
              have := hP0.mid_adj (iw + 1 + k) (by simp at hk; omega)
              have heq : iw + 1 + k + 1 = iw + 1 + (k + 1) := by omega
              simpa [heq] using this
      · intro hpos
        by_cases hd_nil : P0.drop (iw + 1) = []
        · have heq : iw = P0.length - 1 := by
            have := congrArg List.length hd_nil; simp at this; omega
          have hlast : (P.dropLast.reverse ++ w :: P0.drop (iw + 1))[(P.dropLast.reverse ++ w :: P0.drop (iw + 1)).length - 1]'(by omega) = w := by
            rw [List.getElem_append_right (by simp [hd_nil])]
            have h0 : (P.dropLast.reverse ++ w :: P0.drop (iw + 1)).length - 1 - P.dropLast.reverse.length = 0 := by simp [hd_nil]
            simp only [h0]; rfl
          rw [hlast]; simpa [w, heq] using hP0.last_adj (by omega)
        · have hd_pos : 0 < (P0.drop (iw + 1)).length := List.length_pos_iff_ne_nil.mpr hd_nil
          have hlast : (P.dropLast.reverse ++ w :: P0.drop (iw + 1))[(P.dropLast.reverse ++ w :: P0.drop (iw + 1)).length - 1]'(by omega) = P0[P0.length - 1]'(by omega) := by
            rw [List.getElem_append_right (by simp)]
            have hlen_eq : (P.dropLast.reverse ++ w :: P0.drop (iw + 1)).length - 1 - P.dropLast.reverse.length = (P0.drop (iw + 1)).length := by simp
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (P0.drop (iw + 1)).length ≠ 0)
            have hget1 : (w :: P0.drop (iw + 1))[(P.dropLast.reverse ++ w :: P0.drop (iw + 1)).length - 1 - P.dropLast.reverse.length]'(by simp) =
                (P0.drop (iw + 1))[m]'(by omega) := by
              have hidx : (P.dropLast.reverse ++ w :: P0.drop (iw + 1)).length - 1 - P.dropLast.reverse.length = m + 1 := by rw [hlen_eq, hm]
              simp only [hidx]; rfl
            rw [hget1, List.getElem_drop]; congr 1; simp at hm; omega
          rw [hlast]; exact hP0.last_adj (by omega)
  have hP0'_av : ∀ u ∈ P0', u ≠ x ∧ u ≠ pm'.symm y := by
    intro u hu
    by_cases hPnil : P = []
    · have hP0'_eq : P0' = P0.drop (iw + 1) := by simp [P0', hPnil]
      rw [hP0'_eq] at hu; rw [hsy_nil hPnil]
      refine ⟨(hP0_av u (List.mem_of_mem_drop hu)).1, fun h ↦ ?_⟩
      subst h
      have hnd := hP0.nodup
      rw [← List.take_append_drop (iw + 1) P0, List.nodup_append] at hnd
      have hwT : w ∈ P0.take (iw + 1) := by
        have : w = (P0.take (iw + 1))[iw]'(by omega) := by rw [List.getElem_take]
        rw [this]; exact List.getElem_mem _
      exact hnd.2.2 w hwT w hu rfl
    · have hP0'_eq : P0' = P.dropLast.reverse ++ w :: P0.drop (iw + 1) := by simp [P0', hPnil]
      rw [hP0'_eq] at hu; rw [hsy_ne hPnil]
      rcases List.mem_append.mp hu with h1 | h2
      · have huP : u ∈ P := List.dropLast_subset P (List.mem_reverse.mp h1)
        refine ⟨(hP_av u huP).1, fun heq ↦ ?_⟩
        have hnd := hP.nodup
        rw [← List.dropLast_append_getLast hPnil, List.nodup_append] at hnd
        exact hnd.2.2 u (List.mem_reverse.mp h1) (P.getLast hPnil) (by simp) heq
      · rcases List.mem_cons.mp h2 with rfl | huD
        · exact ⟨(hP0_av w (List.getElem_mem hiw)).1, fun h ↦ (hP_av _ (List.getLast_mem hPnil)).2.2 (h ▸ List.getElem_mem hiw)⟩
        · exact ⟨(hP0_av u (List.mem_of_mem_drop huD)).1, fun h ↦ (hP_av _ (List.getLast_mem hPnil)).2.2 (h ▸ List.mem_of_mem_drop huD)⟩
  -- Finally, the H35d bonus: P3 = Q ++ (pm.symm y :: P0.take iz).reverse!
  refine ⟨pm', hpm'_adj, hpm'_out', hpm'_x, hxy', hsy_nil, hsy_ne, hP0'_chain, hP0'_av, ?_⟩
  intro Q iz hiz hQ hQ_av
  let A : List U := pm.symm y :: P0.take iz
  let P3 : List U := Q ++ A.reverse
  have hQ_notC : ∀ u ∈ Q, u ∉ C := by
    intro u hu
    simp only [C, List.mem_cons, List.mem_append, not_or]
    have := hQ_av u hu
    exact ⟨this.2.1, fun h ↦ this.2.2.1 (List.mem_of_mem_take h), this.2.2.2⟩
  have hA_nd : A.Nodup := by
    rw [List.nodup_cons]
    exact ⟨fun h ↦ (hP0_av _ (List.mem_of_mem_take h)).2 rfl, hP0.nodup.take⟩
  have hP3_nd : P3.Nodup := by
    rw [List.nodup_append]
    refine ⟨hQ.nodup, List.nodup_reverse.mpr hA_nd, fun u huQ v huA h ↦ ?_⟩
    have huA' := List.mem_reverse.mp (h ▸ huA)
    rcases List.mem_cons.mp huA' with rfl | htake
    · exact (hQ_av _ huQ).2.1 rfl
    · exact (hQ_av u huQ).2.2.1 (List.mem_of_mem_take htake)
  have hP3_ne : P3 ≠ [] := by simp [P3, A]
  have hA_len : A.length = iz + 1 := by simp [A, List.length_take_of_le (by omega : iz ≤ P0.length)]
  have hC_A : ∀ k (hk : k < iz + 1), C[k]'(by simp [C, htake_len]; omega) = A[k]'(by omega) := by
    intro k hk
    cases k with
    | zero => rfl
    | succ m =>
      change (P0.take (iw + 1) ++ P)[m]'(by simp [htake_len]; omega) = (P0.take iz)[m]'(by simp [List.length_take_of_le (by omega : iz ≤ P0.length)]; omega)
      rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_take]
  have hpm'_A_last : pm' (A[iz]'(by omega)) = pm (P0[iz]'(by omega)) := by
    have h1 := hpm'_C iz (by simp [C, htake_len]; omega)
    have hmod : (iz + 1) % C.length = iz + 1 := Nat.mod_eq_of_lt (by simp [C, htake_len]; omega)
    have hCiz : C[iz]'(by simp [C, htake_len]; omega) = A[iz]'(by omega) := hC_A iz (by omega)
    have hCnext : C[(iz + 1) % C.length]'(Nat.mod_lt _ (by omega)) = P0[iz]'(by omega) := by
      have : C[(iz + 1) % C.length]'(Nat.mod_lt _ (by omega)) = (P0.take (iw + 1) ++ P)[iz]'(by simp [htake_len]; omega) := by
        simp only [hmod]; rfl
      rw [this, List.getElem_append_left (by omega), List.getElem_take]
    rw [hCiz, hCnext] at h1; exact h1
  have hP3_chain : AltChain H pm' x y P3 := by
    refine ⟨hP3_nd, fun h ↦ absurd (List.eq_nil_of_length_eq_zero h) hP3_ne, ?_, ?_, ?_⟩
    · intro hpos
      by_cases hQnil : Q = []
      · have hhd : P3[0]'hpos = A[iz]'(by omega) := by
          simp [P3, hQnil, List.getElem_reverse, hA_len]
        rw [hhd, hpm'_A_last]; exact hQ.empty_adj (by simp [hQnil])
      · have hQpos : 0 < Q.length := List.length_pos_iff_ne_nil.mpr hQnil
        have hhd : P3[0]'hpos = Q[0]'hQpos := by dsimp [P3]; rw [List.getElem_append_left hQpos]
        rw [hhd, hpm'_out _ (hQ_notC _ (List.getElem_mem hQpos))]
        exact hQ.head_adj hQpos
    · intro i hi
      by_cases hi1 : i + 1 < Q.length
      · have h1 : P3[i]'(by omega) = Q[i]'(by omega) := by dsimp [P3]; rw [List.getElem_append_left (by omega)]
        have h2 : P3[i + 1]'hi = Q[i + 1]'hi1 := by dsimp [P3]; rw [List.getElem_append_left hi1]
        rw [h1, h2, hpm'_out _ (hQ_notC _ (List.getElem_mem hi1))]
        exact hQ.mid_adj i hi1
      · by_cases hi2 : i + 1 = Q.length
        · have h1 : P3[i]'(by omega) = Q[Q.length - 1]'(by omega) := by
            dsimp [P3]; rw [List.getElem_append_left (by omega)]; congr 1; omega
          have h2 : P3[i + 1]'hi = A[iz]'(by omega) := by
            dsimp [P3]; rw [List.getElem_append_right (by omega), List.getElem_reverse]
            congr 1; simp [hA_len]; omega
          rw [h1, h2, hpm'_A_last]; exact hQ.last_adj (by omega)
        · let j := iz - (i + 1 - Q.length)
          have hj : j + 1 < iz + 1 := by simp [P3, hA_len] at hi; omega
          have h1 : P3[i]'(by omega) = A[j + 1]'(by omega) := by
            have hhi : i + 1 < Q.length + (iz + 1) := by simpa [P3, hA_len] using hi
            dsimp [P3]; rw [List.getElem_append_right (by omega), List.getElem_reverse]
            congr 1; simp [j, hA_len]; omega
          have h2 : P3[i + 1]'hi = A[j]'(by omega) := by
            dsimp [P3]; rw [List.getElem_append_right (by omega), List.getElem_reverse]
            congr 1; simp [j, hA_len]
          rw [h1, h2]
          have hpm_eq := hpm'_C_prev (j + 1) (by simp [C, htake_len]; omega) (by omega)
          have hprev : C[j + 1 - 1]'(by simp [C, htake_len]; omega) = A[j]'(by omega) := hC_A j (by omega)
          rw [hprev, hC_A (j + 1) hj] at hpm_eq
          rw [hpm_eq]; exact hpm _
    · intro hpos
      have hlast : P3[P3.length - 1]'(by omega) = pm.symm y := by
        dsimp [P3]; rw [List.getElem_append_right (by simp [hA_len]), List.getElem_reverse]
        have : A.length - 1 - (P3.length - 1 - Q.length) = 0 := by simp [P3, hA_len]
        have hget : A[A.length - 1 - (P3.length - 1 - Q.length)]'(by simp [P3, hA_len]) = A[0]'(by omega) := by congr 1
        rw [hget]; rfl
      rw [hlast]; have h := hpm (pm.symm y); rw [pm.apply_symm_apply] at h; exact h
  have hP3_av : ∀ u ∈ P3, u ≠ x ∧ u ≠ pm'.symm y ∧ u ∉ P0' := by
    intro u hu
    have hnd := hP0.nodup
    rw [← List.take_append_drop iz P0, List.nodup_append] at hnd
    have hsub_drop : ∀ v ∈ P0.drop (iw + 1), v ∈ P0.drop iz := by
      intro v hv
      rcases List.getElem_of_mem hv with ⟨k, hk, rfl⟩
      rw [List.getElem_drop]
      have : P0[iw + 1 + k]'(by simp at hk; omega) = (P0.drop iz)[(iw + 1 - iz) + k]'(by simp at hk ⊢; omega) := by
        rw [List.getElem_drop]; congr 1; omega
      rw [this]; exact List.getElem_mem _
    have hw_in_drop : w ∈ P0.drop iz := by
      have : w = (P0.drop iz)[iw - iz]'(by simp; omega) := by rw [List.getElem_drop]; dsimp [w]; congr 1; omega
      rw [this]; exact List.getElem_mem _
    rcases List.mem_append.mp hu with huQ | huA
    · have hav := hQ_av u huQ
      refine ⟨hav.1, ?_, ?_⟩
      · by_cases hPnil : P = []
        · rw [hsy_nil hPnil]; exact fun h ↦ hav.2.2.1 (h ▸ List.getElem_mem hiw)
        · rw [hsy_ne hPnil]; exact fun h ↦ hav.2.2.2 (h ▸ List.getLast_mem hPnil)
      · intro huP0'
        by_cases hPnil : P = []
        · simp [P0', hPnil] at huP0'; exact hav.2.2.1 (List.mem_of_mem_drop huP0')
        · simp [P0', hPnil] at huP0'
          rcases huP0' with h1 | rfl | h2
          · exact hav.2.2.2 (List.dropLast_subset P h1)
          · exact hav.2.2.1 (List.getElem_mem hiw)
          · exact hav.2.2.1 (List.mem_of_mem_drop h2)
    · have huA' := List.mem_reverse.mp huA
      rcases List.mem_cons.mp huA' with rfl | htake
      · refine ⟨fun h ↦ hxy (by rw [← h, pm.apply_symm_apply]), ?_, ?_⟩
        · by_cases hPnil : P = []
          · rw [hsy_nil hPnil]; exact (hP0_av w (List.getElem_mem hiw)).2.symm
          · rw [hsy_ne hPnil]; exact (hP_av _ (List.getLast_mem hPnil)).2.1.symm
        · intro huP0'
          by_cases hPnil : P = []
          · simp [P0', hPnil] at huP0'; exact (hP0_av _ (List.mem_of_mem_drop huP0')).2 rfl
          · simp [P0', hPnil] at huP0'
            rcases huP0' with h1 | h2 | h3
            · exact (hP_av _ (List.dropLast_subset P h1)).2.1 rfl
            · exact (hP0_av w (List.getElem_mem hiw)).2 h2.symm
            · exact (hP0_av _ (List.mem_of_mem_drop h3)).2 rfl
      · refine ⟨(hP0_av u (List.mem_of_mem_take htake)).1, ?_, ?_⟩
        · by_cases hPnil : P = []
          · rw [hsy_nil hPnil]; exact fun h ↦ hnd.2.2 u htake w hw_in_drop h
          · rw [hsy_ne hPnil]; exact fun h ↦ (hP_av _ (List.getLast_mem hPnil)).2.2 (h ▸ List.mem_of_mem_take htake)
        · intro huP0'
          by_cases hPnil : P = []
          · simp [P0', hPnil] at huP0'; exact hnd.2.2 u htake u (hsub_drop u huP0') rfl
          · simp [P0', hPnil] at huP0'
            rcases huP0' with h1 | rfl | h2
            · exact (hP_av u (List.dropLast_subset P h1)).2.2 (List.mem_of_mem_take htake)
            · exact hnd.2.2 w htake w hw_in_drop rfl
            · exact hnd.2.2 _ htake _ (hsub_drop _ h2) rfl
  have hA_hd : pm' ((pm.symm y :: P0.take iz).reverse.head (by simp)) = pm (P0[iz]'(by omega)) := by
    have hhd : (pm.symm y :: P0.take iz).reverse.head (by simp) = A[iz]'(by omega) := by
      rw [List.head_eq_getElem_zero]; simp only [A, List.getElem_reverse]; congr 1; simp [List.length_take_of_le (by omega : iz ≤ P0.length)]
    rw [hhd]; exact hpm'_A_last
  exact ⟨hP3_chain, hP3_ne, hP3_av, hA_hd⟩

end Case5GeneralPart18

end MathLean.Erdos151.D5.BicBoth

-- === Merged from hbicBoth_caseB_case5_part19.lean ===
set_option maxHeartbeats 800000

open MathLean.Erdos151.C4 MathLean.Erdos151.D1 MathLean.Erdos151.D2 MathLean.Erdos151.D3
open MathLean.Erdos151.D4 MathLean.Erdos151.D5 MathLean.Erdos151.D5.SphereMap MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.CaseB2 MathLean.Erdos151.D5.BicW MathLean.Erdos151.D5.BicWCaseB

namespace MathLean.Erdos151.D5.BicBoth

open scoped Classical

section Case5GeneralPart19

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- Re-index an `AltChain` from `pm` to `pm'` when `pm'` agrees with `pm` on all vertices of `L`
(and on `b` if `b = pm v`). -/
lemma altChain_congr_pm {H : BipGraph U W} {pm pm' : U → W} {a : U} {b : W} {L : List U}
    (hL : AltChain H pm a b L) (heq : ∀ u ∈ L, pm' u = pm u) :
    AltChain H pm' a b L := by
  refine ⟨hL.nodup, hL.empty_adj, ?_, ?_, hL.last_adj⟩
  · intro hpos; rw [heq _ (List.getElem_mem hpos)]; exact hL.head_adj hpos
  · intro i hi; rw [heq _ (List.getElem_mem hi)]; exact hL.mid_adj i hi

/-- Dualize an `AltChain H pm a b L` into `AltChain H.dual pm.symm b a (L.reverse.map pm)`. -/
lemma altChain_to_dual {H : BipGraph U W} {pm : U ≃ W} {a : U} {b : W} {L : List U}
    (hL : AltChain H pm a b L) :
    AltChain H.dual pm.symm b a (L.reverse.map pm) := by
  have hnd : (L.reverse.map pm).Nodup := (List.nodup_reverse.mpr hL.nodup).map pm.injective
  refine ⟨hnd, fun h0 ↦ hL.empty_adj (by simpa using h0), fun hpos ↦ ?_, fun i hi ↦ ?_, fun hpos ↦ ?_⟩
  · have hLp : 0 < L.length := by simpa using hpos
    simp only [List.getElem_map, List.getElem_reverse, Equiv.symm_apply_apply]
    have heq : L[L.length - 1 - 0]'(by omega) = L[L.length - 1]'(by omega) := by congr 1
    rw [heq]; exact hL.last_adj hLp
  · simp only [List.length_map, List.length_reverse] at hi
    simp only [List.getElem_map, List.getElem_reverse, Equiv.symm_apply_apply]
    have hst := hL.mid_adj (L.length - 2 - i) (by omega)
    have heq1 : L[L.length - 1 - (i + 1)]'(by omega) = L[L.length - 2 - i]'(by omega) := by congr 1; omega
    have heq2 : L[L.length - 1 - i]'(by omega) = L[L.length - 2 - i + 1]'(by omega) := by congr 1; omega
    change H.adj (L[L.length - 1 - (i + 1)]'(by omega)) (pm (L[L.length - 1 - i]'(by omega)))
    rw [heq1, heq2]; exact hst
  · have hLp : 0 < L.length := by simpa using hpos
    simp only [List.length_map, List.length_reverse, List.getElem_map, List.getElem_reverse]
    have heq : L[L.length - 1 - (L.length - 1)]'(by omega) = L[0]'hLp := by congr 1; omega
    rw [heq]; exact hL.head_adj hLp

/-- Un-dualize an `AltChain H.dual pm.symm b a Ld` back into `AltChain H pm a b (Ld.reverse.map pm.symm)`. -/
lemma altChain_of_dual {H : BipGraph U W} {pm : U ≃ W} {a : U} {b : W} {Ld : List W}
    (hL : AltChain H.dual pm.symm b a Ld) :
    AltChain H pm a b (Ld.reverse.map pm.symm) := by
  have h1 := altChain_to_dual (H := H.dual) (pm := pm.symm) hL
  simpa [BipGraph.dual] using h1

/-- Splice two intersecting ears `Q : AltChain H pm x (pm z)` and `P : AltChain H pm w y`
into a 4th `(x, y)`-path `P3 : AltChain H pm x y P3` (when `∃ v ∈ Q, v ∈ P`). -/
lemma splice_Q_P_of_inter {H : BipGraph U W} {pm : U ≃ W} {x z w : U} {y : W} {Q P : List U}
    (hQ : AltChain H pm x (pm z) Q) (hP : AltChain H pm w y P)
    (hinter : ∃ v ∈ Q, v ∈ P) :
    ∃ P3 : List U, AltChain H pm x y P3 ∧ P3 ≠ [] ∧ (∀ u ∈ P3, u ∈ Q ∨ u ∈ P) := by
  obtain ⟨v, Q1, hvP, hvQ, hQ1, hQ1_sub, hQ1_disj⟩ := altChain_truncate_at_list hQ hinter
  obtain ⟨_, hP2⟩ := altChain_split hP hvP
  let P2 := P.drop (P.idxOf v + 1)
  have hv_not_P2 : v ∉ P2 := by
    intro hv2
    have hnd := hP.nodup
    rw [← List.take_append_drop (P.idxOf v + 1) P, List.nodup_append] at hnd
    have hv1 : v ∈ P.take (P.idxOf v + 1) := by
      have hi : P.idxOf v < P.length := List.idxOf_lt_length_of_mem hvP
      exact List.mem_iff_getElem.mpr ⟨P.idxOf v, by simp; omega, by rw [List.getElem_take, List.getElem_idxOf]⟩
    exact hnd.2.2 v hv1 v hv2 rfl
  have h12 : ∀ u ∈ Q1, u ∉ P2 := fun u hu h2 ↦ hQ1_disj u hu (List.mem_of_mem_drop h2)
  have hP3 := altChain_append_mid hQ1 hP2 (fun h ↦ hQ1_disj v h hvP) hv_not_P2 h12
  refine ⟨Q1 ++ v :: P2, hP3, by simp, fun u hu ↦ ?_⟩
  rcases List.mem_append.mp hu with h1 | h2
  · exact Or.inl (hQ1_sub u h1)
  · rcases List.mem_cons.mp h2 with rfl | h2'
    · exact Or.inl hvQ
    · exact Or.inr (List.mem_of_mem_drop h2')

/-- **H35e Killer:** Given an `H35a` 3-fan `(P0 : (uB, wA), P1 : (uA, wA), P2 : (uB, wB))`
plus a `uA`-ear `Q` from `x` to `pm (P0[iz])` and a `wB`-ear `P` from `P0[iw]` to `y`
(both disjoint from `P0, P1, P2`), `G` contains the Heawood graph as a matching minor! -/
theorem hbicBoth_H35e_false
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (hpf : HasBipartitePfaffianSigning G) (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (h4 : 4 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
    (M : SphereBipMap (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    [Nonempty ({u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ⊕ {w : {w : W // w ≠ w₀} // w ≠ w₂})]
    [Nonempty M.F]
    (hnonadj : ¬(bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩)
    (hnc : ¬∃ d1 d2, d1.tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧
      d2.tail = Sum.inr ⟨w₁, hdegU.1⟩ ∧ M.faceOf d1 = M.faceOf d2)
    (hu1_2 : ∃ wA wB : {w : {w : W // w ≠ w₀} // w ≠ w₂}, wA ≠ wB ∧
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ wA ∧ G.adj u₁ wA.1.1 ∧
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ wB ∧ G.adj u₁ wB.1.1)
    (hu2_2 : ∃ wA wB : {w : {w : W // w ≠ w₀} // w ≠ w₂}, wA ≠ wB ∧
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ wA ∧ G.adj u₂ wA.1.1 ∧
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ wB ∧ G.adj u₂ wB.1.1)
    (hw1_2 : ∃ uA uB : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}, uA ≠ uB ∧
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj uA ⟨w₁, hdegU.1⟩ ∧ G.adj uA.1.1 w₁.1 ∧
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj uB ⟨w₁, hdegU.1⟩ ∧ G.adj uB.1.1 w₁.1)
    (hw2_2 : ∃ uA uB : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}, uA ≠ uB ∧
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj uA ⟨w₁, hdegU.1⟩ ∧ G.adj uA.1.1 w₂.1 ∧
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj uB ⟨w₁, hdegU.1⟩ ∧ G.adj uB.1.1 w₂.1)
    (pm : ({u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) ≃ ({w : {w : W // w ≠ w₀} // w ≠ w₂}))
    (hpm : ∀ u, (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj u (pm u))
    (hxy : pm ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ≠ ⟨w₁, hdegU.1⟩)
    (uA uB : U) (huAB : (uA = u₁ ∧ uB = u₂) ∨ (uA = u₂ ∧ uB = u₁))
    (wA wB : W) (hwAB : (wA = w₁.1 ∧ wB = w₂.1) ∨ (wA = w₂.1 ∧ wB = w₁.1))
    (P0 P1 P2 Q P : List {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
    (iz iw : ℕ) (hiz : iz < P0.length) (hiw : iw < P0.length)
    (hP0 : AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) pm
      (pm.symm ⟨w₁, hdegU.1⟩) (pm ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩) P0)
    (hP1 : AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) pm
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩ P1)
    (hP2 : AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) pm
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩ P2)
    (hP1_ne : P1 ≠ []) (hP2_ne : P2 ≠ [])
    (hQ : AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) pm
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ (pm (P0[iz]'hiz)) Q)
    (hP : AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) pm (P0[iw]'hiw) ⟨w₁, hdegU.1⟩ P)
    (hTx : G.adj uB (pm ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩).1.1)
    (hTy : G.adj (pm.symm ⟨w₁, hdegU.1⟩).1.1 wA)
    (hAx : G.adj uA (pm (P1.head hP1_ne)).1.1) (hAy : G.adj (P1.getLast hP1_ne).1.1 wA)
    (hBx : G.adj uB (pm (P2.head hP2_ne)).1.1) (hBy : G.adj (P2.getLast hP2_ne).1.1 wB)
    (hQx : (Q = [] → G.adj uA (pm (P0[iz]'hiz)).1.1) ∧ (∀ hne : Q ≠ [], G.adj uA (pm (Q.head hne)).1.1))
    (hPy : (P = [] → G.adj (P0[iw]'hiw).1.1 wB) ∧ (∀ hne : P ≠ [], G.adj (P.getLast hne).1.1 wB))
    (hP0_av : ∀ u ∈ P0, u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧ u ≠ pm.symm ⟨w₁, hdegU.1⟩)
    (hP1_av : ∀ u ∈ P1, u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧ u ≠ pm.symm ⟨w₁, hdegU.1⟩)
    (hP2_av : ∀ u ∈ P2, u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧ u ≠ pm.symm ⟨w₁, hdegU.1⟩)
    (hQ_av : ∀ u ∈ Q, u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧ u ≠ pm.symm ⟨w₁, hdegU.1⟩ ∧ u ∉ P0 ∧ u ∉ P1 ∧ u ∉ P2)
    (hP_av : ∀ u ∈ P, u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧ u ≠ pm.symm ⟨w₁, hdegU.1⟩ ∧ u ∉ P0 ∧ u ∉ P1 ∧ u ∉ P2)
    (h01 : ∀ u ∈ P0, u ∉ P1) (h02 : ∀ u ∈ P0, u ∉ P2) (h12 : ∀ u ∈ P1, u ∉ P2) :
    HasMatchingMinor HeawoodGraph.toBipGraph G := by
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  -- Case 1: Q and P share a vertex -> splice into 4-fan -> Heawood!
  by_cases hQP : ∃ v ∈ Q, v ∈ P
  · obtain ⟨P3, hP3, hP3_ne, hP3_sub⟩ := splice_Q_P_of_inter hQ hP hQP
    let K : WellFittedFourFan H x y :=
      { pm := pm, hpm := hpm, hxy := hxy, P0 := P0, P1 := P1, P2 := P2, P3 := P3
        hP0 := hP0, hP1 := hP1, hP2 := hP2, hP3 := hP3
        hP1_ne := hP1_ne, hP2_ne := hP2_ne, hP3_ne := hP3_ne
        hP0_av := hP0_av, hP1_av := hP1_av, hP2_av := hP2_av
        hP3_av := fun u hu ↦ by
          rcases hP3_sub u hu with h | h
          · exact ⟨(hQ_av u h).1, (hQ_av u h).2.1⟩
          · exact ⟨(hP_av u h).1, (hP_av u h).2.1⟩
        h01 := h01, h02 := h02
        h03 := fun u hu0 hu3 ↦ by
          rcases hP3_sub u hu3 with h | h
          · exact (hQ_av u h).2.2.1 hu0
          · exact (hP_av u h).2.2.1 hu0
        h12 := h12
        h13 := fun u hu1 hu3 ↦ by
          rcases hP3_sub u hu3 with h | h
          · exact (hQ_av u h).2.2.2.1 hu1
          · exact (hP_av u h).2.2.2.1 hu1
        h23 := fun u hu2 hu3 ↦ by
          rcases hP3_sub u hu3 with h | h
          · exact (hQ_av u h).2.2.2.2 hu2
          · exact (hP_av u h).2.2.2.2 hu2 }
    exact hbicBoth_case5_fourFan hpf hadj hdegW hdegU hbr h4 M hnonadj hnc hu1_2 hu2_2 hw1_2 hw2_2 K
  have hQP_disj : ∀ u ∈ Q, u ∉ P := fun u hu hp ↦ hQP ⟨u, hu, hp⟩
  -- Case 2: iz ≤ iw -> threeFan_flip_Cy bonus gives a 4-fan -> Heawood!
  by_cases hle : iz ≤ iw
  · obtain ⟨pm', hpm'_adj, hpm'_out, hpm'_x, hxy', hsy_nil, hsy_ne, hP0'_chain, hP0'_av, hbonus⟩ :=
      threeFan_flip_Cy pm hpm hxy P0 P iw hiw hP0 hP hP0_av
        (fun u hu ↦ ⟨(hP_av u hu).1, (hP_av u hu).2.1, (hP_av u hu).2.2.1⟩)
    obtain ⟨hP3_chain, hP3_ne, hP3_av, _⟩ := hbonus Q iz hle hQ
      (fun u hu ↦ ⟨(hQ_av u hu).1, (hQ_av u hu).2.1, (hQ_av u hu).2.2.1, hQP_disj u hu⟩)
    let w := P0[iw]'hiw
    let P0' := if P = [] then P0.drop (iw + 1) else P.dropLast.reverse ++ w :: P0.drop (iw + 1)
    let P3 := Q ++ (pm.symm y :: P0.take iz).reverse
    have hP0'_sub : ∀ u ∈ P0', u ∈ P0 ∨ u ∈ P := by
      intro u hu
      by_cases hPnil : P = []
      · simp [P0', hPnil] at hu; exact Or.inl (List.mem_of_mem_drop hu)
      · simp [P0', hPnil] at hu
        rcases hu with h1 | rfl | h2
        · exact Or.inr (List.dropLast_subset P h1)
        · exact Or.inl (List.getElem_mem hiw)
        · exact Or.inl (List.mem_of_mem_drop h2)
    have hP1_eq : ∀ u ∈ P1, pm' u = pm u := fun u hu ↦
      hpm'_out u (hP1_av u hu).2 (fun h ↦ h01 u (List.mem_of_mem_take h) hu) (fun h ↦ (hP_av u h).2.2.2.1 hu)
    have hP2_eq : ∀ u ∈ P2, pm' u = pm u := fun u hu ↦
      hpm'_out u (hP2_av u hu).2 (fun h ↦ h02 u (List.mem_of_mem_take h) hu) (fun h ↦ (hP_av u h).2.2.2.2 hu)
    have hP1_av' : ∀ u ∈ P1, u ≠ x ∧ u ≠ pm'.symm y := by
      intro u hu; refine ⟨(hP1_av u hu).1, fun h ↦ ?_⟩
      by_cases hPnil : P = []
      · rw [hsy_nil hPnil] at h; exact h01 _ (List.getElem_mem hiw) (h ▸ hu)
      · rw [hsy_ne hPnil] at h; exact (hP_av _ (List.getLast_mem hPnil)).2.2.2.1 (h ▸ hu)
    have hP2_av' : ∀ u ∈ P2, u ≠ x ∧ u ≠ pm'.symm y := by
      intro u hu; refine ⟨(hP2_av u hu).1, fun h ↦ ?_⟩
      by_cases hPnil : P = []
      · rw [hsy_nil hPnil] at h; exact h02 _ (List.getElem_mem hiw) (h ▸ hu)
      · rw [hsy_ne hPnil] at h; exact (hP_av _ (List.getLast_mem hPnil)).2.2.2.2 (h ▸ hu)
    let K : WellFittedFourFan H x y :=
      { pm := pm', hpm := hpm'_adj, hxy := hxy', P0 := P0', P1 := P1, P2 := P2, P3 := P3
        hP0 := hP0'_chain, hP1 := altChain_congr_pm hP1 hP1_eq, hP2 := altChain_congr_pm hP2 hP2_eq, hP3 := hP3_chain
        hP1_ne := hP1_ne, hP2_ne := hP2_ne, hP3_ne := hP3_ne
        hP0_av := hP0'_av, hP1_av := hP1_av', hP2_av := hP2_av'
        hP3_av := fun u hu ↦ ⟨(hP3_av u hu).1, (hP3_av u hu).2.1⟩
        h01 := fun u hu0 hu1 ↦ by
          rcases hP0'_sub u hu0 with h | h
          · exact h01 u h hu1
          · exact (hP_av u h).2.2.2.1 hu1
        h02 := fun u hu0 hu2 ↦ by
          rcases hP0'_sub u hu0 with h | h
          · exact h02 u h hu2
          · exact (hP_av u h).2.2.2.2 hu2
        h03 := fun u hu0 hu3 ↦ (hP3_av u hu3).2.2 hu0
        h12 := h12
        h13 := fun u hu1 hu3 ↦ by
          rcases List.mem_append.mp hu3 with hq | ha
          · exact (hQ_av u hq).2.2.2.1 hu1
          · rcases List.mem_cons.mp (List.mem_reverse.mp ha) with rfl | ht
            · exact (hP1_av _ hu1).2 rfl
            · exact h01 u (List.mem_of_mem_take ht) hu1
        h23 := fun u hu2 hu3 ↦ by
          rcases List.mem_append.mp hu3 with hq | ha
          · exact (hQ_av u hq).2.2.2.2 hu2
          · rcases List.mem_cons.mp (List.mem_reverse.mp ha) with rfl | ht
            · exact (hP2_av _ hu2).2 rfl
            · exact h02 u (List.mem_of_mem_take ht) hu2 }
    exact hbicBoth_case5_fourFan hpf hadj hdegW hdegU hbr h4 M hnonadj hnc hu1_2 hu2_2 hw1_2 hw2_2 K
  -- Case 3: iw < iz -> threeFan_ear_between_P1_P2 -> Forward (H29i) or Backward (flip Cx + flip Cy -> H29i)!
  have hiw_lt : iw < iz := by omega
  exfalso
  obtain ⟨D, dB, hD_Q, hD_P, hEar⟩ :=
    threeFan_ear_between_P1_P2 hbr h4 M hnonadj hnc pm hpm hxy P0 P1 P2
      hP0 hP1 hP1_ne hP2 hP2_ne hP0_av hP1_av hP2_av h01 h02 h12
  rcases hEar with ⟨a, v_b, L, ha, hvb, hL, hL_av⟩ | ⟨v_b, a, L, hvb, ha, hL, hL_av, hL_D⟩
  · -- Forward ear a ∈ P1 -> pm v_b (v_b ∈ P2): direct H29i contradiction!
    exact not_pfaffian_bicBoth_H29i_of_H hpf hadj hdegW hdegU pm hpm hxy uA uB huAB wA wB hwAB
      P0 P1 P2 L hP0 hP1 hP2 hP1_ne hP2_ne a v_b ha hvb hL hTx hTy hAx hAy hBx hBy
      hP0_av hP1_av hP2_av (fun u hu ↦ ⟨(hL_av u hu).1, (hL_av u hu).2.1⟩)
      h01 h02 (fun u hu0 huL ↦ (hL_av u huL).2.2.1 hu0)
      h12 (fun u hu1 huL ↦ (hL_av u huL).2.2.2.1 hu1) (fun u hu2 huL ↦ (hL_av u huL).2.2.2.2 hu2)
  · -- Backward ear v_b ∈ P2 -> pm a (a ∈ P1) with D ≠ dB -> automatically disjoint from Q and P!
    have hL_notQ : ∀ u ∈ L, u ∉ Q := by
      intro u huL huQ
      let d : Dart H := ⟨((u, pm u), false), hpm u⟩
      have h1 := hD_Q Q (P0[iz]'hiz) (List.getElem_mem hiz) hQ hQ_av u huQ d rfl
      have h2 := hL_D u huL d rfl
      exact h2 h1
    have hL_notP : ∀ u ∈ L, u ∉ P := by
      intro u huL huP
      let d : Dart H := ⟨((u, pm u), false), hpm u⟩
      have h1 := hD_P P (P0[iw]'hiw) (List.getElem_mem hiw) hP hP_av u huP d rfl
      have h2 := hL_D u huL d rfl
      exact h2 h1
    -- Flip Cx along (P0, Q, iz): pm1 has uA at x, wA at y, P0_1 = P0.take iz ++ Q.reverse
    obtain ⟨pm1, hpm1_adj, hpm1_out, hpm1_sy, hxy1, hpm1_x0, hpm1_xne, hP0_1, hP0_1_av, _, _⟩ :=
      threeFan_flip_Cx pm hpm hxy P0 Q iz hiz hP0 hQ hP0_av
        (fun u hu ↦ ⟨(hQ_av u hu).1, (hQ_av u hu).2.1, (hQ_av u hu).2.2.1⟩)
    let P0_1 := P0.take iz ++ Q.reverse
    have hpm1_x_uA : G.adj uA (pm1 x).1.1 := by
      by_cases hQ0 : Q = []
      · rw [hpm1_x0 hQ0]; exact hQx.1 hQ0
      · rw [hpm1_xne hQ0]; exact hQx.2 hQ0
    have hiw1 : iw < P0_1.length := by
      simp [P0_1, List.length_take_of_le (Nat.le_of_lt hiz)]; omega
    have hP0_1_iw : P0_1[iw]'hiw1 = P0[iw]'hiw := by
      dsimp [P0_1]; rw [List.getElem_append_left (by simp [List.length_take_of_le (Nat.le_of_lt hiz)]; omega), List.getElem_take]
    have hP_pm1 : AltChain H pm1 (P0_1[iw]'hiw1) y P := by
      rw [hP0_1_iw]
      exact altChain_congr_pm hP (fun u hu ↦ hpm1_out u (hP_av u hu).1 (fun hq ↦ hQP_disj u hq hu)
        (fun hd ↦ (hP_av u hu).2.2.1 (List.mem_of_mem_drop hd)))
    have hP_av1 : ∀ u ∈ P, u ≠ x ∧ u ≠ pm1.symm y ∧ u ∉ P0_1 := by
      intro u hu
      refine ⟨(hP_av u hu).1, hpm1_sy.symm ▸ (hP_av u hu).2.1, fun h1 ↦ ?_⟩
      rcases List.mem_append.mp h1 with ht | hq
      · exact (hP_av u hu).2.2.1 (List.mem_of_mem_take ht)
      · exact hQP_disj u (List.mem_reverse.mp hq) hu
    -- Flip Cy along (P0_1, P, iw): pm2 has uA at x, wB at y!
    obtain ⟨pm2, hpm2_adj, hpm2_out, hpm2_x, hxy2, hpm2_sy0, hpm2_syne, hP0_2, hP0_2_av, _⟩ :=
      threeFan_flip_Cy pm1 hpm1_adj hxy1 P0_1 P iw hiw1 hP0_1 hP_pm1 hP0_1_av hP_av1
    let P0_2 := if P = [] then P0_1.drop (iw + 1) else P.dropLast.reverse ++ (P0_1[iw]'hiw1) :: P0_1.drop (iw + 1)
    have hP0_2_sub : ∀ u ∈ P0_2, u ∈ P0 ∨ u ∈ Q ∨ u ∈ P := by
      intro u hu
      have hsub1 : ∀ v ∈ P0_1, v ∈ P0 ∨ v ∈ Q := fun v hv ↦ by
        rcases List.mem_append.mp hv with h1 | h2
        · exact Or.inl (List.mem_of_mem_take h1)
        · exact Or.inr (List.mem_reverse.mp h2)
      by_cases hPnil : P = []
      · simp [P0_2, hPnil] at hu
        rcases hsub1 u (List.mem_of_mem_drop hu) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · simp only [P0_2, hPnil, ite_false, List.mem_append, List.mem_cons, List.mem_reverse] at hu
        rcases hu with h1 | heq | h2
        · exact Or.inr (Or.inr (List.dropLast_subset P h1))
        · rw [heq, hP0_1_iw]; exact Or.inl (List.getElem_mem hiw)
        · rcases hsub1 u (List.mem_of_mem_drop h2) with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
    have hpm2_eq : ∀ u, u ≠ x → u ≠ pm.symm y → u ∉ P0 → u ∉ Q → u ∉ P → pm2 u = pm u := by
      intro u hux huy hu0 huQ huP
      have h1 : pm2 u = pm1 u := hpm2_out u (hpm1_sy.symm ▸ huy) (fun ht ↦ by
        rcases List.mem_append.mp (List.mem_of_mem_take ht) with h | h
        · exact hu0 (List.mem_of_mem_take h)
        · exact huQ (List.mem_reverse.mp h)) huP
      rw [h1]
      exact hpm1_out u hux huQ (fun hd ↦ hu0 (List.mem_of_mem_drop hd))
    have hpm2_sy_wB : G.adj (pm2.symm y).1.1 wB := by
      by_cases hPnil : P = []
      · rw [hpm2_sy0 hPnil, hP0_1_iw]; exact hPy.1 hPnil
      · rw [hpm2_syne hPnil]; exact hPy.2 hPnil
    have hpm2_x_uA : G.adj uA (pm2 x).1.1 := hpm2_x.symm ▸ hpm1_x_uA
    have hP1_eq2 : ∀ u ∈ P1, pm2 u = pm u := fun u hu ↦
      hpm2_eq u (hP1_av u hu).1 (hP1_av u hu).2 (fun h ↦ h01 u h hu) (fun h ↦ (hQ_av u h).2.2.2.1 hu) (fun h ↦ (hP_av u h).2.2.2.1 hu)
    have hP2_eq2 : ∀ u ∈ P2, pm2 u = pm u := fun u hu ↦
      hpm2_eq u (hP2_av u hu).1 (hP2_av u hu).2 (fun h ↦ h02 u h hu) (fun h ↦ (hQ_av u h).2.2.2.2 hu) (fun h ↦ (hP_av u h).2.2.2.2 hu)
    have hL_eq2 : ∀ u ∈ L, pm2 u = pm u := fun u hu ↦
      hpm2_eq u (hL_av u hu).1 (hL_av u hu).2.1 (hL_av u hu).2.2.1 (hL_notQ u hu) (hL_notP u hu)
    have hpm2_sy_sub : pm2.symm y ∈ P0 ∨ pm2.symm y ∈ P := by
      by_cases hPnil : P = []
      · rw [hpm2_sy0 hPnil, hP0_1_iw]; exact Or.inl (List.getElem_mem hiw)
      · rw [hpm2_syne hPnil]; exact Or.inr (List.getLast_mem hPnil)
    have hP1_av2 : ∀ u ∈ P1, u ≠ x ∧ u ≠ pm2.symm y := fun u hu ↦ ⟨(hP1_av u hu).1, fun h ↦ by
      rcases hpm2_sy_sub with h0 | hp
      · exact h01 _ h0 (h ▸ hu)
      · exact (hP_av _ hp).2.2.2.1 (h ▸ hu)⟩
    have hP2_av2 : ∀ u ∈ P2, u ≠ x ∧ u ≠ pm2.symm y := fun u hu ↦ ⟨(hP2_av u hu).1, fun h ↦ by
      rcases hpm2_sy_sub with h0 | hp
      · exact h02 _ h0 (h ▸ hu)
      · exact (hP_av _ hp).2.2.2.2 (h ▸ hu)⟩
    have hL_av2 : ∀ u ∈ L, u ≠ x ∧ u ≠ pm2.symm y := fun u hu ↦ ⟨(hL_av u hu).1, fun h ↦ by
      rcases hpm2_sy_sub with h0 | hp
      · exact (hL_av _ (h ▸ hu)).2.2.1 h0
      · exact hL_notP _ (h ▸ hu) hp⟩
    -- Apply H29i with SWAPPED (uB, uA), (wB, wA), (P2, P1) and forward ear L : v_b ∈ P2 -> pm2 a (a ∈ P1)!
    exact not_pfaffian_bicBoth_H29i_of_H hpf hadj hdegW hdegU pm2 hpm2_adj hxy2
      uB uA (by rcases huAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩)
      wB wA (by rcases hwAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩)
      P0_2 P2 P1 L hP0_2 (altChain_congr_pm hP2 hP2_eq2) (altChain_congr_pm hP1 hP1_eq2) hP2_ne hP1_ne
      v_b a hvb ha (by rw [hP1_eq2 a ha]; exact altChain_congr_pm hL hL_eq2)
      hpm2_x_uA hpm2_sy_wB
      (by rw [hP2_eq2 _ (List.head_mem hP2_ne)]; exact hBx) hBy
      (by rw [hP1_eq2 _ (List.head_mem hP1_ne)]; exact hAx) hAy
      hP0_2_av hP2_av2 hP1_av2 hL_av2
      (fun u hu0 hu2 ↦ by
        rcases hP0_2_sub u hu0 with h | h | h
        · exact h02 u h hu2
        · exact (hQ_av u h).2.2.2.2 hu2
        · exact (hP_av u h).2.2.2.2 hu2)
      (fun u hu0 hu1 ↦ by
        rcases hP0_2_sub u hu0 with h | h | h
        · exact h01 u h hu1
        · exact (hQ_av u h).2.2.2.1 hu1
        · exact (hP_av u h).2.2.2.1 hu1)
      (fun u hu0 huL ↦ by
        rcases hP0_2_sub u hu0 with h | h | h
        · exact (hL_av u huL).2.2.1 h
        · exact hL_notQ u huL h
        · exact hL_notP u huL h)
      (fun u hu2 hu1 ↦ h12 u hu1 hu2)
      (fun u hu2 huL ↦ (hL_av u huL).2.2.2.2 hu2)
      (fun u hu1 huL ↦ (hL_av u huL).2.2.2.1 hu1)


/-- Add a new edge `(x, w_new)` to a 3-fan `(P0, P1, P2)` in a brace `H`:
either produces a 4-fan, or an ear `Q : AltChain H pm x (pm z)` starting at `v = pm.symm w_new`
and landing on `P0`, `P1`, or `P2` (disjoint from `P0, P1, P2`). -/
lemma threeFan_add_x {H : BipGraph U W} (hbr : H.IsBrace)
    (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u)) {x : U} {y : W} (hxy : pm x ≠ y)
    (P0 P1 P2 : List U)
    (hP0 : AltChain H pm (pm.symm y) (pm x) P0)
    (hP1 : AltChain H pm x y P1) (hP1_ne : P1 ≠ [])
    (hP2 : AltChain H pm x y P2) (hP2_ne : P2 ≠ [])
    (hP0_av : ∀ u ∈ P0, u ≠ x ∧ u ≠ pm.symm y)
    (hP1_av : ∀ u ∈ P1, u ≠ x ∧ u ≠ pm.symm y)
    (hP2_av : ∀ u ∈ P2, u ≠ x ∧ u ≠ pm.symm y)
    (h01 : ∀ u ∈ P0, u ∉ P1) (h02 : ∀ u ∈ P0, u ∉ P2) (h12 : ∀ u ∈ P1, u ∉ P2)
    (w_new : W) (hw_adj : H.adj x w_new) (hw_ne_x : w_new ≠ pm x) (hw_ne_y : w_new ≠ y) :
    let v := pm.symm w_new
    (∃ (iz : ℕ) (hiz : iz < P0.length) (Q : List U),
      AltChain H pm x (pm (P0[iz]'hiz)) Q ∧
      (Q = [] → v = P0[iz]'hiz) ∧ (∀ hne : Q ≠ [], Q.head hne = v) ∧
      (∀ u ∈ Q, u ≠ x ∧ u ≠ pm.symm y ∧ u ∉ P0 ∧ u ∉ P1 ∧ u ∉ P2)) ∨
    (∃ (iz : ℕ) (hiz : iz < P1.length) (Q : List U),
      AltChain H pm x (pm (P1[iz]'hiz)) Q ∧
      (Q = [] → v = P1[iz]'hiz) ∧ (∀ hne : Q ≠ [], Q.head hne = v) ∧
      (∀ u ∈ Q, u ≠ x ∧ u ≠ pm.symm y ∧ u ∉ P0 ∧ u ∉ P1 ∧ u ∉ P2)) ∨
    (∃ (iz : ℕ) (hiz : iz < P2.length) (Q : List U),
      AltChain H pm x (pm (P2[iz]'hiz)) Q ∧
      (Q = [] → v = P2[iz]'hiz) ∧ (∀ hne : Q ≠ [], Q.head hne = v) ∧
      (∀ u ∈ Q, u ≠ x ∧ u ≠ pm.symm y ∧ u ∉ P0 ∧ u ∉ P1 ∧ u ∉ P2)) ∨
    Nonempty (WellFittedFourFan H x y) := by
  let v := pm.symm w_new
  have hv_pm : pm v = w_new := pm.apply_symm_apply w_new
  have hv_ne_x : v ≠ x := fun h ↦ hw_ne_x (by rw [← hv_pm, h])
  have hv_ne_y : v ≠ pm.symm y := fun h ↦ hw_ne_y (by rw [← hv_pm, h, pm.apply_symm_apply])
  have hv_adj : H.adj x (pm v) := hv_pm.symm ▸ hw_adj
  by_cases hv0 : v ∈ P0
  · obtain ⟨iz, hiz, hv_eq⟩ := List.mem_iff_getElem.mp hv0
    left
    refine ⟨iz, hiz, [], ⟨List.nodup_nil, fun _ ↦ hv_eq ▸ hv_adj, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩,
      fun _ ↦ hv_eq.symm, fun h ↦ (h rfl).elim, fun _ h ↦ by simp at h⟩
  by_cases hv1 : v ∈ P1
  · obtain ⟨iz, hiz, hv_eq⟩ := List.mem_iff_getElem.mp hv1
    right; left
    refine ⟨iz, hiz, [], ⟨List.nodup_nil, fun _ ↦ hv_eq ▸ hv_adj, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩,
      fun _ ↦ hv_eq.symm, fun h ↦ (h rfl).elim, fun _ h ↦ by simp at h⟩
  by_cases hv2 : v ∈ P2
  · obtain ⟨iz, hiz, hv_eq⟩ := List.mem_iff_getElem.mp hv2
    right; right; left
    refine ⟨iz, hiz, [], ⟨List.nodup_nil, fun _ ↦ hv_eq ▸ hv_adj, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩,
      fun _ ↦ hv_eq.symm, fun h ↦ (h rfl).elim, fun _ h ↦ by simp at h⟩
  -- v ∉ P0 ∪ P1 ∪ P2: find DirPath from {v} to {pm.symm y} ∪ P0 ∪ P1 ∪ P2 avoiding x!
  let target : Finset U := (pm.symm y :: (P0 ++ P1 ++ P2)).toFinset
  have hdisj : Disjoint ({v} : Finset U) target := by
    rw [Finset.disjoint_singleton_left]; simp [target, hv_ne_y, hv0, hv1, hv2]
  have hskip_t : x ∉ target := by
    simp only [target, List.mem_toFinset, List.mem_cons, List.mem_append, not_or]
    exact ⟨fun h ↦ hxy (by rw [h, pm.apply_symm_apply]),
      ⟨⟨fun h ↦ (hP0_av x h).1 rfl, fun h ↦ (hP1_av x h).1 rfl⟩, fun h ↦ (hP2_av x h).1 rfl⟩⟩
  obtain ⟨T, hThd, hTlast, hTlen, hTint⟩ := exists_dirPath_to_target_of_isBrace hbr pm hpm {v} target x
    (Finset.singleton_nonempty v) hdisj (by simp [hv_ne_x.symm]) hskip_t ⟨pm.symm y, by simp [target]⟩
  have hThd_eq : T.head = v := Finset.mem_singleton.mp hThd
  let L := T.verts.tail.dropLast
  have hL : AltChain H pm v (pm T.last) L := hThd_eq ▸ dirPath_to_altChain T hTlen
  have hL_av : ∀ u ∈ L, u ≠ x ∧ u ≠ pm.symm y ∧ u ∉ P0 ∧ u ∉ P1 ∧ u ∉ P2 := by
    intro u hu
    have hi := hTint u hu
    have ht : u ∉ target := hi.2.1
    simp only [target, List.mem_toFinset, List.mem_cons, List.mem_append, not_or] at ht
    exact ⟨hi.2.2, ht.1, ht.2.1.1, ht.2.1.2, ht.2.2⟩
  have hv_notL : v ∉ L := fun h ↦ (hTint v h).1 (Finset.mem_singleton_self v)
  let Q : List U := v :: L
  have hQ : AltChain H pm x (pm T.last) Q := by
    have h0 : AltChain H pm x (pm v) [] := ⟨List.nodup_nil, fun _ ↦ hv_adj, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
    simpa [Q] using altChain_append_mid h0 hL (by simp) hv_notL (fun _ h ↦ by simp at h)
  have hQ_av : ∀ u ∈ Q, u ≠ x ∧ u ≠ pm.symm y ∧ u ∉ P0 ∧ u ∉ P1 ∧ u ∉ P2 := by
    intro u hu; rcases List.mem_cons.mp hu with rfl | huL
    · exact ⟨hv_ne_x, hv_ne_y, hv0, hv1, hv2⟩
    · exact hL_av u huL
  simp only [target, List.mem_toFinset, List.mem_cons, List.mem_append] at hTlast
  rcases hTlast with hty | ((ht0 | ht1) | ht2)
  · right; right; right
    rw [hty, pm.apply_symm_apply] at hQ
    exact ⟨{
      pm := pm, hpm := hpm, hxy := hxy, P0 := P0, P1 := P1, P2 := P2, P3 := Q,
      hP0 := hP0, hP1 := hP1, hP2 := hP2, hP3 := hQ,
      hP1_ne := hP1_ne, hP2_ne := hP2_ne, hP3_ne := List.cons_ne_nil _ _,
      hP0_av := hP0_av, hP1_av := hP1_av, hP2_av := hP2_av,
      hP3_av := fun u hu ↦ ⟨(hQ_av u hu).1, (hQ_av u hu).2.1⟩,
      h01 := h01, h02 := h02, h03 := fun u h0 h3 ↦ (hQ_av u h3).2.2.1 h0,
      h12 := h12, h13 := fun u h1 h3 ↦ (hQ_av u h3).2.2.2.1 h1,
      h23 := fun u h2 h3 ↦ (hQ_av u h3).2.2.2.2 h2 }⟩
  · obtain ⟨iz, hiz, heq⟩ := List.mem_iff_getElem.mp ht0
    left; exact ⟨iz, hiz, Q, heq ▸ hQ, fun h ↦ (List.cons_ne_nil _ _ h).elim, fun _ ↦ rfl, hQ_av⟩
  · obtain ⟨iz, hiz, heq⟩ := List.mem_iff_getElem.mp ht1
    right; left; exact ⟨iz, hiz, Q, heq ▸ hQ, fun h ↦ (List.cons_ne_nil _ _ h).elim, fun _ ↦ rfl, hQ_av⟩
  · obtain ⟨iz, hiz, heq⟩ := List.mem_iff_getElem.mp ht2
    right; right; left; exact ⟨iz, hiz, Q, heq ▸ hQ, fun h ↦ (List.cons_ne_nil _ _ h).elim, fun _ ↦ rfl, hQ_av⟩

/-- Dual of `threeFan_add_x`: add a new edge `(u_new, y)` at `y` to a 3-fan `(P0, P1, P2)` in a brace `H`. -/
lemma threeFan_add_y {H : BipGraph U W} (hbr : H.IsBrace)
    (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u)) {x : U} {y : W} (hxy : pm x ≠ y)
    (P0 P1 P2 : List U)
    (hP0 : AltChain H pm (pm.symm y) (pm x) P0)
    (hP1 : AltChain H pm x y P1) (hP1_ne : P1 ≠ [])
    (hP2 : AltChain H pm x y P2) (hP2_ne : P2 ≠ [])
    (hP0_av : ∀ u ∈ P0, u ≠ x ∧ u ≠ pm.symm y)
    (hP1_av : ∀ u ∈ P1, u ≠ x ∧ u ≠ pm.symm y)
    (hP2_av : ∀ u ∈ P2, u ≠ x ∧ u ≠ pm.symm y)
    (h01 : ∀ u ∈ P0, u ∉ P1) (h02 : ∀ u ∈ P0, u ∉ P2) (h12 : ∀ u ∈ P1, u ∉ P2)
    (u_new : U) (hu_adj : H.adj u_new y) (hu_ne_y : u_new ≠ pm.symm y) (hu_ne_x : u_new ≠ x) :
    (∃ (iw : ℕ) (hiw : iw < P0.length) (P : List U),
      AltChain H pm (P0[iw]'hiw) y P ∧
      (P = [] → u_new = P0[iw]'hiw) ∧ (∀ hne : P ≠ [], P.getLast hne = u_new) ∧
      (∀ u ∈ P, u ≠ x ∧ u ≠ pm.symm y ∧ u ∉ P0 ∧ u ∉ P1 ∧ u ∉ P2)) ∨
    (∃ (iw : ℕ) (hiw : iw < P1.length) (P : List U),
      AltChain H pm (P1[iw]'hiw) y P ∧
      (P = [] → u_new = P1[iw]'hiw) ∧ (∀ hne : P ≠ [], P.getLast hne = u_new) ∧
      (∀ u ∈ P, u ≠ x ∧ u ≠ pm.symm y ∧ u ∉ P0 ∧ u ∉ P1 ∧ u ∉ P2)) ∨
    (∃ (iw : ℕ) (hiw : iw < P2.length) (P : List U),
      AltChain H pm (P2[iw]'hiw) y P ∧
      (P = [] → u_new = P2[iw]'hiw) ∧ (∀ hne : P ≠ [], P.getLast hne = u_new) ∧
      (∀ u ∈ P, u ≠ x ∧ u ≠ pm.symm y ∧ u ∉ P0 ∧ u ∉ P1 ∧ u ∉ P2)) ∨
    Nonempty (WellFittedFourFan H x y) := by
  have hbr_d : H.dual.IsBrace := isBrace_dual hbr
  have hpm_d : ∀ w, H.dual.adj w (pm.symm w) := fun w ↦ by
    change H.adj (pm.symm w) w; simpa using hpm (pm.symm w)
  have hyx_d : pm.symm y ≠ x := fun h ↦ hxy (by rw [← h, pm.apply_symm_apply])
  let P0d := P0.reverse.map pm
  let P1d := P1.reverse.map pm
  let P2d := P2.reverse.map pm
  have hmem_d : ∀ (L : List U) (w : W), w ∈ L.reverse.map pm ↔ pm.symm w ∈ L := by
    intro L w; simp only [List.mem_map, List.mem_reverse]
    constructor
    · rintro ⟨u, hu, rfl⟩; simpa using hu
    · intro h; exact ⟨pm.symm w, h, pm.apply_symm_apply w⟩
  have hP0d : AltChain H.dual pm.symm (pm.symm.symm x) (pm.symm y) P0d := by
    simpa [P0d] using altChain_to_dual hP0
  have hP1d : AltChain H.dual pm.symm y x P1d := altChain_to_dual hP1
  have hP2d : AltChain H.dual pm.symm y x P2d := altChain_to_dual hP2
  have hP1d_ne : P1d ≠ [] := by simp [P1d, hP1_ne]
  have hP2d_ne : P2d ≠ [] := by simp [P2d, hP2_ne]
  have hav_d : ∀ (L : List U), (∀ u ∈ L, u ≠ x ∧ u ≠ pm.symm y) →
      ∀ w ∈ L.reverse.map pm, w ≠ y ∧ w ≠ pm.symm.symm x := by
    intro L hL w hw
    have hu := (hmem_d L w).mp hw
    exact ⟨fun h ↦ (hL _ hu).2 (h ▸ rfl), fun h ↦ (hL _ hu).1 (by simp [h])⟩
  have hdisj_d : ∀ (L1 L2 : List U), (∀ u ∈ L1, u ∉ L2) →
      ∀ w ∈ L1.reverse.map pm, w ∉ L2.reverse.map pm := fun L1 L2 h w h1 h2 ↦
    h _ ((hmem_d L1 w).mp h1) ((hmem_d L2 w).mp h2)
  have hres := threeFan_add_x hbr_d pm.symm hpm_d hyx_d P0d P1d P2d hP0d hP1d hP1d_ne hP2d hP2d_ne
    (hav_d P0 hP0_av) (hav_d P1 hP1_av) (hav_d P2 hP2_av)
    (hdisj_d P0 P1 h01) (hdisj_d P0 P2 h02) (hdisj_d P1 P2 h12)
    u_new hu_adj hu_ne_y hu_ne_x
  have hunpack : ∀ (L : List U) (iz : ℕ) (hiz : iz < (L.reverse.map pm).length) (Qd : List W),
      AltChain H.dual pm.symm y (pm.symm ((L.reverse.map pm)[iz]'hiz)) Qd →
      (Qd = [] → pm u_new = (L.reverse.map pm)[iz]'hiz) →
      (∀ hne : Qd ≠ [], Qd.head hne = pm u_new) →
      (∀ w ∈ Qd, w ≠ y ∧ w ≠ pm.symm.symm x ∧ w ∉ P0d ∧ w ∉ P1d ∧ w ∉ P2d) →
      ∃ (iw : ℕ) (hiw : iw < L.length) (P : List U),
        AltChain H pm (L[iw]'hiw) y P ∧
        (P = [] → u_new = L[iw]'hiw) ∧ (∀ hne : P ≠ [], P.getLast hne = u_new) ∧
        (∀ u ∈ P, u ≠ x ∧ u ≠ pm.symm y ∧ u ∉ P0 ∧ u ∉ P1 ∧ u ∉ P2) := by
    intro L iz hiz Qd hQd hQd0 hQd_hd hQd_av
    have hLlen : iz < L.length := by simpa using hiz
    let iw := L.length - 1 - iz
    have hiw : iw < L.length := by omega
    have hget : (L.reverse.map pm)[iz]'hiz = pm (L[iw]'hiw) := by
      simp only [List.getElem_map, List.getElem_reverse]; rfl
    rw [hget, pm.symm_apply_apply] at hQd
    let P := Qd.reverse.map pm.symm
    have hP : AltChain H pm (L[iw]'hiw) y P := altChain_of_dual hQd
    refine ⟨iw, hiw, P, hP, ?_, ?_, ?_⟩
    · intro hP0; have hQd_nil : Qd = [] := by simpa [P] using hP0
      have := hQd0 hQd_nil; rw [hget] at this; exact pm.injective this
    · intro hPne
      have hQdne : Qd ≠ [] := by intro h; simp [P, h] at hPne
      have h1 : P.getLast hPne = pm.symm (Qd.head hQdne) := by
        simp [P, List.getLast_reverse]
      rw [h1, hQd_hd hQdne, pm.symm_apply_apply]
    · intro u hu
      have hw : pm u ∈ Qd := by
        simp only [P, List.mem_map, List.mem_reverse] at hu
        rcases hu with ⟨w, hw, rfl⟩; simpa using hw
      have hav := hQd_av (pm u) hw
      exact ⟨fun h ↦ hav.2.1 (by simpa using congrArg pm h),
        fun h ↦ hav.1 (by rw [h, pm.apply_symm_apply]),
        fun h ↦ hav.2.2.1 ((hmem_d P0 (pm u)).mpr (by simpa using h)),
        fun h ↦ hav.2.2.2.1 ((hmem_d P1 (pm u)).mpr (by simpa using h)),
        fun h ↦ hav.2.2.2.2 ((hmem_d P2 (pm u)).mpr (by simpa using h))⟩
  rcases hres with ⟨iz, hiz, Qd, hQd, h0, hhd, hav⟩ | ⟨iz, hiz, Qd, hQd, h0, hhd, hav⟩ |
      ⟨iz, hiz, Qd, hQd, h0, hhd, hav⟩ | hKd
  · left; exact hunpack P0 iz hiz Qd hQd h0 hhd hav
  · right; left; exact hunpack P1 iz hiz Qd hQd h0 hhd hav
  · right; right; left; exact hunpack P2 iz hiz Qd hQd h0 hhd hav
  · right; right; right
    obtain ⟨Kd⟩ := hKd
    have hinv : ∀ (L : List W), (∀ w ∈ L, w ≠ y ∧ w ≠ Kd.pm.symm x) →
        ∀ u ∈ L.reverse.map Kd.pm, u ≠ x ∧ u ≠ Kd.pm y := by
      intro L hL u hu
      simp only [List.mem_map, List.mem_reverse] at hu
      rcases hu with ⟨w, hw, rfl⟩
      exact ⟨fun h ↦ (hL w hw).2 (by exact (Kd.pm.symm_apply_eq.mpr h.symm).symm), fun h ↦ (hL w hw).1 (Kd.pm.injective h)⟩
    have hdisjK : ∀ (L1 L2 : List W), (∀ w ∈ L1, w ∉ L2) →
        ∀ u ∈ L1.reverse.map Kd.pm, u ∉ L2.reverse.map Kd.pm := by
      intro L1 L2 h u h1 h2
      simp only [List.mem_map, List.mem_reverse] at h1 h2
      rcases h1 with ⟨w1, hw1, rfl⟩; rcases h2 with ⟨w2, hw2, heq⟩
      exact h w1 hw1 ((Kd.pm.injective heq) ▸ hw2)
    exact ⟨{
      pm := Kd.pm.symm,
      hpm := fun u ↦ by have := Kd.hpm (Kd.pm.symm u); rw [Equiv.apply_symm_apply] at this; exact this,
      hxy := fun h ↦ Kd.hxy ((Kd.pm.eq_symm_apply).mp h.symm),
      P0 := Kd.P0.reverse.map Kd.pm, P1 := Kd.P1.reverse.map Kd.pm,
      P2 := Kd.P2.reverse.map Kd.pm, P3 := Kd.P3.reverse.map Kd.pm,
      hP0 := by simpa using altChain_of_dual (pm := Kd.pm.symm) (by simpa using Kd.hP0),
      hP1 := altChain_of_dual (pm := Kd.pm.symm) (by simpa using Kd.hP1),
      hP2 := altChain_of_dual (pm := Kd.pm.symm) (by simpa using Kd.hP2),
      hP3 := altChain_of_dual (pm := Kd.pm.symm) (by simpa using Kd.hP3),
      hP1_ne := by simp [Kd.hP1_ne], hP2_ne := by simp [Kd.hP2_ne], hP3_ne := by simp [Kd.hP3_ne],
      hP0_av := hinv Kd.P0 Kd.hP0_av, hP1_av := hinv Kd.P1 Kd.hP1_av,
      hP2_av := hinv Kd.P2 Kd.hP2_av, hP3_av := hinv Kd.P3 Kd.hP3_av,
      h01 := hdisjK Kd.P0 Kd.P1 Kd.h01, h02 := hdisjK Kd.P0 Kd.P2 Kd.h02,
      h03 := hdisjK Kd.P0 Kd.P3 Kd.h03, h12 := hdisjK Kd.P1 Kd.P2 Kd.h12,
      h13 := hdisjK Kd.P1 Kd.P3 Kd.h13, h23 := hdisjK Kd.P2 Kd.P3 Kd.h23 }⟩

/-- Swap `P0` and `P1` in a 3-fan `(pm, P0, P1, P2)` by flipping the alternating cycle
`C = pm.symm y :: (P0 ++ x :: P1)` backwards. -/
lemma threeFan_swap_P0_P1 {H : BipGraph U W} (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    {x : U} {y : W} (hxy : pm x ≠ y)
    (P0 P1 : List U)
    (hP0 : AltChain H pm (pm.symm y) (pm x) P0)
    (hP1 : AltChain H pm x y P1) (hP1_ne : P1 ≠ [])
    (hP0_av : ∀ u ∈ P0, u ≠ x ∧ u ≠ pm.symm y)
    (hP1_av : ∀ u ∈ P1, u ≠ x ∧ u ≠ pm.symm y)
    (h01 : ∀ u ∈ P0, u ∉ P1) :
    let P0' : List U := P1.dropLast.reverse
    let P1' : List U := (pm.symm y :: P0).reverse
    ∃ (pm' : U ≃ W),
      (∀ u, H.adj u (pm' u)) ∧
      (∀ u, u ≠ x → u ≠ pm.symm y → u ∉ P0 → u ∉ P1 → pm' u = pm u) ∧
      pm' x = pm (P1.head hP1_ne) ∧
      pm'.symm y = P1.getLast hP1_ne ∧
      pm' x ≠ y ∧
      AltChain H pm' (pm'.symm y) (pm' x) P0' ∧
      AltChain H pm' x y P1' ∧
      P1' ≠ [] ∧
      pm' (P1'.head (by simp [P1'])) = pm x ∧
      P1'.getLast (by simp [P1']) = pm.symm y ∧
      (∀ u ∈ P0', u ≠ x ∧ u ≠ pm'.symm y) ∧
      (∀ u ∈ P1', u ≠ x ∧ u ≠ pm'.symm y) ∧
      (∀ u ∈ P0', u ∉ P1') ∧
      (∀ k (hk : k + 1 < P1.length), pm' (P1[k]'(by omega)) = pm (P1[k + 1]'hk)) := by
  let P0' : List U := P1.dropLast.reverse
  let P1' : List U := (pm.symm y :: P0).reverse
  let C : List U := pm.symm y :: (P0 ++ x :: P1)
  have hsy_ne_x : pm.symm y ≠ x := fun h ↦ hxy (by rw [← h, pm.apply_symm_apply])
  have hP1_pos : 0 < P1.length := List.length_pos_iff_ne_nil.mpr hP1_ne
  have hC_nd : C.Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_append, List.mem_cons, not_or]
      exact ⟨fun h ↦ (hP0_av _ h).2 rfl, hsy_ne_x, fun h ↦ (hP1_av _ h).2 rfl⟩
    · rw [List.nodup_append]
      refine ⟨hP0.nodup, List.nodup_cons.mpr ⟨fun h ↦ (hP1_av x h).1 rfl, hP1.nodup⟩, fun u hu0 v hv1 h ↦ ?_⟩
      subst h; rcases List.mem_cons.mp hv1 with rfl | hu1
      · exact (hP0_av _ hu0).1 rfl
      · exact h01 u hu0 hu1
  have hC_len : 2 ≤ C.length := by simp [C]; omega
  have hC_ne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hC_0 : C[0]'(by omega) = pm.symm y := rfl
  have hC_P0 : ∀ j (hj : j < P0.length), C[j + 1]'(by simp [C]; omega) = P0[j]'hj := by
    intro j hj; change (P0 ++ x :: P1)[j]'(by simp; omega) = _; rw [List.getElem_append_left hj]
  have hC_x : C[P0.length + 1]'(by simp [C]) = x := by
    change (P0 ++ x :: P1)[P0.length]'(by simp) = _
    rw [List.getElem_append_right (le_refl _)]; simp
  have hC_P1 : ∀ j (hj : j < P1.length), C[P0.length + 2 + j]'(by simp [C]; omega) = P1[j]'hj := by
    intro j hj
    have hidx : P0.length + 2 + j = (P0.length + 1 + j) + 1 := by omega
    trans C[(P0.length + 1 + j) + 1]'(by simp [C]; omega)
    · congr 1
    · change (P0 ++ x :: P1)[P0.length + 1 + j]'(by simp; omega) = _
      rw [List.getElem_append_right (by omega)]
      have hsub : P0.length + 1 + j - P0.length = j + 1 := by omega
      simp only [hsub, List.getElem_cons_succ]
  have hC_adj : ∀ i (hi : i < C.length),
      H.adj (C[i]'hi) (pm (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))) := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      have hmod : (0 + 1) % C.length = 1 := Nat.mod_eq_of_lt (by omega)
      rw [hC_0]
      by_cases hP0nil : P0 = []
      · have h1 : C[(0 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = x := by
          exact Eq.trans (by congr 1; simp [hmod, hP0nil]) hC_x
        rw [h1]; exact hP0.empty_adj (by simp [hP0nil])
      · have hP0pos : 0 < P0.length := List.length_pos_iff_ne_nil.mpr hP0nil
        have h1 : C[(0 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = P0[0]'hP0pos := by
          exact Eq.trans (by simp only [hmod]) (hC_P0 0 hP0pos)
        rw [h1]; exact hP0.head_adj hP0pos
    · by_cases hiP0 : i < P0.length + 1
      · have h1 : C[i]'hi = P0[i - 1]'(by omega) := by
          exact Eq.trans (by congr 1; omega) (hC_P0 (i - 1) (by omega))
        have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt (by simp [C]; omega)
        rw [h1]
        by_cases hlast : i = P0.length
        · have h2 : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = x := by
            exact Eq.trans (by congr 1; omega) hC_x
          rw [h2]; simpa [hlast] using hP0.last_adj (by omega)
        · have h2 : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = P0[i]'(by omega) := by
            exact Eq.trans (by simp only [hmod]) (hC_P0 i (by omega))
          rw [h2]; have hmid := hP0.mid_adj (i - 1) (by omega)
          have hget : P0[i - 1 + 1]'(by omega) = P0[i]'(by omega) := by congr 1; omega
          rwa [hget] at hmid
      · by_cases hix : i = P0.length + 1
        · have h1 : C[i]'hi = x := Eq.trans (by simp only [hix]) hC_x
          have hmod : (i + 1) % C.length = P0.length + 2 + 0 := by rw [Nat.mod_eq_of_lt (by simp [C]; omega)]; omega
          have h2 : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = P1[0]'hP1_pos := by
            exact Eq.trans (by simp only [hmod]) (hC_P1 0 hP1_pos)
          rw [h1, h2]; exact hP1.head_adj hP1_pos
        · let j := i - (P0.length + 2)
          have hj : j < P1.length := by simp [C] at hi; omega
          have h1 : C[i]'hi = P1[j]'hj := by
            exact Eq.trans (by congr 1; omega) (hC_P1 j hj)
          rw [h1]
          by_cases hlast : j + 1 < P1.length
          · have hmod : (i + 1) % C.length = P0.length + 2 + (j + 1) := by rw [Nat.mod_eq_of_lt (by simp [C]; omega)]; omega
            have h2 : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = P1[j + 1]'hlast := by
              exact Eq.trans (by simp only [hmod]) (hC_P1 (j + 1) hlast)
            rw [h2]; exact hP1.mid_adj j hlast
          · have hmod : (i + 1) % C.length = 0 := by
              have : i + 1 = C.length := by simp [C] at hi ⊢; omega
              rw [this, Nat.mod_self]
            have h2 : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = pm.symm y := by simp only [hmod]; rfl
            rw [h2, pm.apply_symm_apply]
            have heq : j = P1.length - 1 := by omega
            simpa [heq] using hP1.last_adj hP1_pos
  obtain ⟨hpm'_adj, hpm'_out, hpm'_C, _⟩ := altCycle_flip_backwards pm hpm C hC_nd hC_len hC_adj
  let pm' : U ≃ W := (cycPermList C hC_nd hC_ne).trans pm
  have hpm'_out' : ∀ u, u ≠ x → u ≠ pm.symm y → u ∉ P0 → u ∉ P1 → pm' u = pm u := by
    intro u h1 h2 h3 h4; apply hpm'_out
    simp only [C, List.mem_cons, List.mem_append, not_or]; exact ⟨h2, h3, h1, h4⟩
  have hpm'_x : pm' x = pm (P1.head hP1_ne) := by
    have h1 := hpm'_C (P0.length + 1) (by simp [C])
    have hmod : (P0.length + 1 + 1) % C.length = P0.length + 2 + 0 := by rw [Nat.mod_eq_of_lt (by simp [C]; omega)]
    have h2 : C[(P0.length + 1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = P1[0]'hP1_pos := by
      exact Eq.trans (by simp only [hmod]) (hC_P1 0 hP1_pos)
    rw [hC_x, h2, ← List.head_eq_getElem_zero hP1_ne] at h1; exact h1
  have hpm'_P1_last : pm' (P1.getLast hP1_ne) = y := by
    have h1 := hpm'_C (C.length - 1) (by omega)
    have hCl : C[C.length - 1]'(by omega) = P1.getLast hP1_ne := by
      rw [List.getLast_eq_getElem]
      trans C[P0.length + 2 + (P1.length - 1)]'(by simp [C]; omega)
      · congr 1; simp [C]; omega
      · exact hC_P1 (P1.length - 1) (by omega)
    have hmod : (C.length - 1 + 1) % C.length = 0 := by
      have : C.length - 1 + 1 = C.length := by omega
      rw [this, Nat.mod_self]
    have hC0 : C[(C.length - 1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = pm.symm y := by simp only [hmod]; rfl
    rw [hCl, hC0, pm.apply_symm_apply] at h1; exact h1
  have hpm'_sy : pm'.symm y = P1.getLast hP1_ne := by
    apply pm'.injective; rw [pm'.apply_symm_apply, hpm'_P1_last]
  have hxy' : pm' x ≠ y := by
    rw [hpm'_x]; intro h
    have : P1.head hP1_ne = pm.symm y := pm.injective (by rw [h, pm.apply_symm_apply])
    exact (hP1_av _ (List.head_mem hP1_ne)).2 this
  have hpm'_P1_step : ∀ k (hk : k + 1 < P1.length), pm' (P1[k]'(by omega)) = pm (P1[k + 1]'hk) := by
    intro k hk
    have h1 := hpm'_C (P0.length + 2 + k) (by simp [C]; omega)
    have hmod : (P0.length + 2 + k + 1) % C.length = P0.length + 2 + (k + 1) := by
      rw [Nat.mod_eq_of_lt (by simp [C]; omega)]; omega
    have h2 : C[(P0.length + 2 + k + 1) % C.length]'(Nat.mod_lt _ (by omega)) = P1[k + 1]'hk := by
      exact Eq.trans (by simp only [hmod]) (hC_P1 (k + 1) hk)
    rw [hC_P1 k (by omega), h2] at h1; exact h1
  have hP0'_chain : AltChain H pm' (pm'.symm y) (pm' x) P0' := by
    rw [hpm'_sy, hpm'_x]
    refine ⟨List.nodup_reverse.mpr (hP1.nodup.sublist (List.dropLast_sublist P1)), ?_, ?_, ?_, ?_⟩
    · intro h0
      have hlen1 : P1.length = 1 := by simp [P0'] at h0; omega
      rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
      have : P1[P1.length - 1]'(by omega) = P1[0]'hP1_pos := by congr 1; omega
      rw [this]; exact hpm _
    · intro hpos
      have hlen2 : 2 ≤ P1.length := by simp [P0'] at hpos; omega
      have hhd : P0'[0]'hpos = P1[P1.length - 2]'(by omega) := by
        simp only [P0', List.getElem_reverse, List.getElem_dropLast]; congr 1; simp; omega
      rw [hhd, List.getLast_eq_getElem, hpm'_P1_step (P1.length - 2) (by omega)]
      have heq : P1.length - 2 + 1 = P1.length - 1 := by omega
      simpa [heq] using hpm _
    · intro i hi
      have hlen2 : i + 1 < P1.length - 1 := by simpa [P0'] using hi
      let j := P1.length - 2 - (i + 1)
      have h1 : P0'[i]'(by omega) = P1[j + 1]'(by omega) := by
        simp only [P0', List.getElem_reverse, List.getElem_dropLast]; congr 1; simp [j]; omega
      have h2 : P0'[i + 1]'hi = P1[j]'(by omega) := by
        simp only [P0', List.getElem_reverse, List.getElem_dropLast]; congr 1; simp [j]; omega
      rw [h1, h2, hpm'_P1_step j (by omega)]; exact hpm _
    · intro hpos
      have hlast : P0'[P0'.length - 1]'(by omega) = P1[0]'hP1_pos := by
        simp only [P0', List.getElem_reverse, List.getElem_dropLast]; congr 1; simp
      rw [hlast, List.head_eq_getElem_zero]; exact hpm _
  have hP1'_ne : P1' ≠ [] := by simp [P1']
  have hA_C : ∀ k (hk : k < P0.length + 1), C[k]'(by simp [C]; omega) = (pm.symm y :: P0)[k]'(by simp; omega) := by
    intro k hk; cases k with | zero => rfl | succ m => exact hC_P0 m (by omega)
  have hpm'_A_step : ∀ k (hk : k < P0.length), pm' ((pm.symm y :: P0)[k]'(by simp; omega)) = pm (P0[k]'hk) := by
    intro k hk
    have h1 := hpm'_C k (by simp [C]; omega)
    have hmod : (k + 1) % C.length = k + 1 := Nat.mod_eq_of_lt (by simp [C]; omega)
    have h2 : C[(k + 1) % C.length]'(Nat.mod_lt _ (by omega)) = P0[k]'hk := by
      exact Eq.trans (by simp only [hmod]) (hC_P0 k hk)
    rw [hA_C k (by omega), h2] at h1; exact h1
  have hpm'_P1'_hd : pm' (P1'.head hP1'_ne) = pm x := by
    have h1 := hpm'_C P0.length (by simp [C])
    have hmod : (P0.length + 1) % C.length = P0.length + 1 := Nat.mod_eq_of_lt (by simp [C])
    have h2 : C[(P0.length + 1) % C.length]'(Nat.mod_lt _ (by omega)) = x := by
      exact Eq.trans (by simp only [hmod]) hC_x
    have hhd : P1'.head hP1'_ne = (pm.symm y :: P0)[P0.length]'(by simp) := by
      rw [List.head_eq_getElem_zero]; simp only [P1', List.getElem_reverse]; congr 1
    rw [hA_C P0.length (by omega), h2, ← hhd] at h1; exact h1
  have hP1'_last : P1'.getLast hP1'_ne = pm.symm y := by simp [P1']
  have hP1'_chain : AltChain H pm' x y P1' := by
    have hnd : P1'.Nodup := List.nodup_reverse.mpr (List.nodup_cons.mpr ⟨fun h ↦ (hP0_av _ h).2 rfl, hP0.nodup⟩)
    refine ⟨hnd, fun h0 ↦ by simp [P1'] at h0, ?_, ?_, ?_⟩
    · intro hpos; rw [← List.head_eq_getElem_zero hP1'_ne, hpm'_P1'_hd]; exact hpm x
    · intro i hi
      have hi' : i + 1 < P0.length + 1 := by simpa [P1'] using hi
      let j := P0.length - (i + 1)
      have h1 : P1'[i]'(by omega) = P0[j]'(by omega) := by
        simp only [P1', List.getElem_reverse]
        have hidx : (pm.symm y :: P0).length - 1 - i = j + 1 := by simp [j]; omega
        simp only [hidx, List.getElem_cons_succ]
      have h2 : P1'[i + 1]'hi = (pm.symm y :: P0)[j]'(by simp; omega) := by
        simp only [P1', List.getElem_reverse]; congr 1
      rw [h1, h2, hpm'_A_step j (by omega)]; exact hpm _
    · intro hpos; rw [← List.getLast_eq_getElem hP1'_ne, hP1'_last]
      have h := hpm (pm.symm y); rw [pm.apply_symm_apply] at h; exact h
  have hP0'_av : ∀ u ∈ P0', u ≠ x ∧ u ≠ pm'.symm y := by
    intro u hu; rw [hpm'_sy]
    have hu1 : u ∈ P1 := List.dropLast_subset P1 (List.mem_reverse.mp hu)
    refine ⟨(hP1_av u hu1).1, fun heq ↦ ?_⟩
    have hnd := hP1.nodup
    rw [← List.dropLast_append_getLast hP1_ne, List.nodup_append] at hnd
    exact hnd.2.2 u (List.mem_reverse.mp hu) (P1.getLast hP1_ne) (by simp) heq
  have hP1'_av : ∀ u ∈ P1', u ≠ x ∧ u ≠ pm'.symm y := by
    intro u hu; rw [hpm'_sy]
    rcases List.mem_cons.mp (List.mem_reverse.mp hu) with rfl | hu0
    · exact ⟨hsy_ne_x, fun h ↦ (hP1_av _ (List.getLast_mem hP1_ne)).2 h.symm⟩
    · exact ⟨(hP0_av u hu0).1, fun h ↦ h01 u hu0 (h ▸ List.getLast_mem hP1_ne)⟩
  have h01' : ∀ u ∈ P0', u ∉ P1' := by
    intro u hu0 hu1
    have h1 : u ∈ P1 := List.dropLast_subset P1 (List.mem_reverse.mp hu0)
    rcases List.mem_cons.mp (List.mem_reverse.mp hu1) with rfl | h0
    · exact (hP1_av _ h1).2 rfl
    · exact h01 u h0 h1
  exact ⟨pm', hpm'_adj, hpm'_out', hpm'_x, hpm'_sy, hxy', hP0'_chain, hP1'_chain,
    hP1'_ne, hpm'_P1'_hd, hP1'_last, hP0'_av, hP1'_av, h01', hpm'_P1_step⟩


/-- **Universal Brace-Escape Lemma (`threeFan_ear_out_of_P0`):**
Given a 3-fan `(pm, P0, P1, P2)` in a brace `H`, an extra forbidden list `B`, a color predicate
`cX : W → Prop` satisfied by `pm x`, and a `cX`-ear `Q : AltChain H pm x (pm (P0[iz])) Q`,
by strong induction on `iz` we either get a `WellFittedFourFan H x y`, or an updated 3-fan
`(pm', P0', P1, P2)` (fixing `pm` on `P1, P2, B` and keeping `pm'.symm y = pm.symm y` and `cX (pm' x)`)
with a `cX`-ear `Q'` to `P0'[iz']` AND an escaping ear to some `t ∈ P1 ∪ P2 ∪ B` either from `x` (with `cX`)
or from some `P0'[ia]` with `iz' ≤ ia` (disjoint from `Q'`). -/
lemma threeFan_ear_out_of_P0 {H : BipGraph U W} (hbr : H.IsBrace)
    {x : U} {y : W} (cX : W → Prop) (P1 P2 B : List U)
    (hP1_ne : P1 ≠ []) (hP2_ne : P2 ≠ []) (h12 : ∀ u ∈ P1, u ∉ P2) :
    ∀ (iz : ℕ) (pm : U ≃ W) (_hpm : ∀ u, H.adj u (pm u)) (_hxy : pm x ≠ y)
      (P0 Q : List U) (hiz : iz < P0.length)
      (_hP0 : AltChain H pm (pm.symm y) (pm x) P0)
      (_hP1 : AltChain H pm x y P1) (_hP2 : AltChain H pm x y P2)
      (_hP0_av : ∀ u ∈ P0, u ≠ x ∧ u ≠ pm.symm y ∧ u ∉ P1 ∧ u ∉ P2 ∧ u ∉ B)
      (_hP1_av : ∀ u ∈ P1, u ≠ x ∧ u ≠ pm.symm y)
      (_hP2_av : ∀ u ∈ P2, u ≠ x ∧ u ≠ pm.symm y)
      (_hB_av : ∀ u ∈ B, u ≠ x ∧ u ≠ pm.symm y ∧ u ∉ P1 ∧ u ∉ P2)
      (_hc0 : cX (pm x))
      (_hQ : AltChain H pm x (pm (P0[iz]'hiz)) Q)
      (_hQc : (Q = [] → cX (pm (P0[iz]'hiz))) ∧ (∀ hne : Q ≠ [], cX (pm (Q.head hne))))
      (_hQ_av : ∀ u ∈ Q, u ≠ x ∧ u ≠ pm.symm y ∧ u ∉ P0 ∧ u ∉ P1 ∧ u ∉ P2 ∧ u ∉ B),
      Nonempty (WellFittedFourFan H x y) ∨
      ∃ (pm' : U ≃ W) (P0' Q' : List U) (iz' : ℕ) (hiz' : iz' < P0'.length),
        (∀ u, H.adj u (pm' u)) ∧
        (∀ u ∈ P1 ++ P2 ++ B, pm' u = pm u) ∧
        pm'.symm y = pm.symm y ∧
        pm' x ≠ y ∧
        cX (pm' x) ∧
        AltChain H pm' (pm'.symm y) (pm' x) P0' ∧
        (∀ u ∈ P0', u ≠ x ∧ u ≠ pm'.symm y ∧ u ∉ P1 ∧ u ∉ P2 ∧ u ∉ B) ∧
        AltChain H pm' x (pm' (P0'[iz']'hiz')) Q' ∧
        ((Q' = [] → cX (pm' (P0'[iz']'hiz'))) ∧ (∀ hne : Q' ≠ [], cX (pm' (Q'.head hne)))) ∧
        (∀ u ∈ Q', u ≠ x ∧ u ≠ pm'.symm y ∧ u ∉ P0' ∧ u ∉ P1 ∧ u ∉ P2 ∧ u ∉ B) ∧
        ∃ (t : U), (t ∈ P1 ∨ t ∈ P2 ∨ t ∈ B) ∧
          ((∃ Qe : List U, AltChain H pm' x (pm' t) Qe ∧
              ((Qe = [] → cX (pm' t)) ∧ (∀ hne : Qe ≠ [], cX (pm' (Qe.head hne)))) ∧
              (∀ u ∈ Qe, u ≠ x ∧ u ≠ pm'.symm y ∧ u ∉ P0' ∧ u ∉ P1 ∧ u ∉ P2 ∧ u ∉ B)) ∨
           (∃ (ia : ℕ) (hia : ia < P0'.length) (_ : iz' ≤ ia) (L : List U),
              AltChain H pm' (P0'[ia]'hia) (pm' t) L ∧
              (∀ u ∈ L, u ≠ x ∧ u ≠ pm'.symm y ∧ u ∉ P0' ∧ u ∉ P1 ∧ u ∉ P2 ∧ u ∉ B ∧ u ∉ Q'))) := by
  intro iz
  induction iz using Nat.strong_induction_on with
  | ind iz ih =>
    intro pm hpm hxy P0 Q hiz hP0 hP1 hP2 hP0_av hP1_av hP2_av hB_av hc0 hQ hQc hQ_av
    let U_src : Finset U := (Q ++ P0.drop iz).toFinset
    let target : Finset U := (pm.symm y :: (P0.take iz ++ P1 ++ P2 ++ B)).toFinset
    have hU_ne : U_src.Nonempty := ⟨P0[iz]'hiz, by
      simp only [U_src, List.mem_toFinset, List.mem_append]; right
      exact List.mem_iff_getElem.mpr ⟨0, by simp; omega, by simp⟩⟩
    have hdisj : Disjoint U_src target := by
      rw [Finset.disjoint_left]; intro u hu ht
      simp only [U_src, List.mem_toFinset, List.mem_append] at hu
      simp only [target, List.mem_toFinset, List.mem_cons, List.mem_append] at ht
      rcases hu with huQ | huD
      · have hav := hQ_av u huQ
        rcases ht with rfl | (((h1 | h2) | h3) | h4)
        · exact hav.2.1 rfl
        · exact hav.2.2.1 (List.mem_of_mem_take h1)
        · exact hav.2.2.2.1 h2
        · exact hav.2.2.2.2.1 h3
        · exact hav.2.2.2.2.2 h4
      · have hav := hP0_av u (List.mem_of_mem_drop huD)
        rcases ht with rfl | (((h1 | h2) | h3) | h4)
        · exact hav.2.1 rfl
        · have hnd := hP0.nodup
          rw [← List.take_append_drop iz P0, List.nodup_append] at hnd
          exact hnd.2.2 u h1 u huD rfl
        · exact hav.2.2.1 h2
        · exact hav.2.2.2.1 h3
        · exact hav.2.2.2.2 h4
    have hskip_U : x ∉ U_src := by
      simp only [U_src, List.mem_toFinset, List.mem_append, not_or]
      exact ⟨fun h ↦ (hQ_av x h).1 rfl, fun h ↦ (hP0_av x (List.mem_of_mem_drop h)).1 rfl⟩
    have hskip_t : x ∉ target := by
      simp only [target, List.mem_toFinset, List.mem_cons, List.mem_append, not_or]
      exact ⟨fun h ↦ hxy (by rw [h, pm.apply_symm_apply]),
        ⟨⟨⟨fun h ↦ (hP0_av x (List.mem_of_mem_take h)).1 rfl, fun h ↦ (hP1_av x h).1 rfl⟩,
          fun h ↦ (hP2_av x h).1 rfl⟩, fun h ↦ (hB_av x h).1 rfl⟩⟩
    obtain ⟨T, hThd, hTlast, hTlen, hTint⟩ := exists_dirPath_to_target_of_isBrace hbr pm hpm U_src target x
      hU_ne hdisj hskip_U hskip_t ⟨pm.symm y, by simp [target]⟩
    let L := T.verts.tail.dropLast
    have hL : AltChain H pm T.head (pm T.last) L := dirPath_to_altChain T hTlen
    have hL_av : ∀ u ∈ L, u ≠ x ∧ u ≠ pm.symm y ∧ u ∉ P0 ∧ u ∉ P1 ∧ u ∉ P2 ∧ u ∉ B ∧ u ∉ Q := by
      intro u hu
      have hi := hTint u hu
      have huU : u ∉ U_src := hi.1
      have huT : u ∉ target := hi.2.1
      simp only [U_src, List.mem_toFinset, List.mem_append, not_or] at huU
      simp only [target, List.mem_toFinset, List.mem_cons, List.mem_append, not_or] at huT
      have hu0 : u ∉ P0 := fun h ↦ by
        rw [← List.take_append_drop iz P0, List.mem_append] at h
        rcases h with h1 | h2; exact huT.2.1.1.1 h1; exact huU.2 h2
      exact ⟨hi.2.2, huT.1, hu0, huT.2.1.1.2, huT.2.1.2, huT.2.2, huU.1⟩
    simp only [U_src, List.mem_toFinset, List.mem_append] at hThd
    simp only [target, List.mem_toFinset, List.mem_cons, List.mem_append] at hTlast
    -- Helper: if T.head ∈ Q, build Qe = Q.take (Q.idxOf T.head) ++ T.head :: L : x → pm T.last
    have hFromQ : ∀ hsQ : T.head ∈ Q,
        ∃ (Qe : List U) (hQe_ne : Qe ≠ []), AltChain H pm x (pm T.last) Qe ∧
          cX (pm (Qe.head hQe_ne)) ∧
          (∀ u ∈ Qe, u ∈ Q ∨ u ∈ L) := by
      intro hsQ
      obtain ⟨hQ1, _⟩ := altChain_split hQ hsQ
      let Q1 := Q.take (Q.idxOf T.head)
      have hs_not_Q1 : T.head ∉ Q1 := by
        intro h
        have hnd := hQ.nodup
        rw [← List.take_append_drop (Q.idxOf T.head) Q, List.nodup_append] at hnd
        have hsD : T.head ∈ Q.drop (Q.idxOf T.head) := List.mem_iff_getElem.mpr
          ⟨0, by simp; exact List.idxOf_lt_length_of_mem hsQ, by simp [List.getElem_idxOf]⟩
        exact hnd.2.2 T.head h T.head hsD rfl
      have hs_not_L : T.head ∉ L := fun h ↦ (hL_av T.head h).2.2.2.2.2.2 hsQ
      have h12 : ∀ u ∈ Q1, u ∉ L := fun u hu hLmem ↦ (hL_av u hLmem).2.2.2.2.2.2 (List.mem_of_mem_take hu)
      have hQe := altChain_append_mid hQ1 hL hs_not_Q1 hs_not_L h12
      have hQe_ne : Q1 ++ T.head :: L ≠ [] := by simp
      have hQ_ne : Q ≠ [] := List.ne_nil_of_mem hsQ
      have hQe_hd : (Q1 ++ T.head :: L).head hQe_ne = Q.head hQ_ne := by
        by_cases hQ1_0 : Q1 = []
        · have hi0 : Q.idxOf T.head = 0 := by
            have := congrArg List.length hQ1_0; rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt (List.idxOf_lt_length_of_mem hsQ))] at this; exact this
          simp only [hQ1_0, List.nil_append, List.head_eq_getElem_zero]
          have := List.getElem_idxOf (List.idxOf_lt_length_of_mem hsQ)
          simpa [hi0] using this.symm
        · have hQ1_pos : 0 < Q1.length := List.length_pos_iff_ne_nil.mpr hQ1_0
          rw [List.head_eq_getElem_zero, List.getElem_append_left hQ1_pos]
          simp [Q1, List.head_eq_getElem_zero]
      refine ⟨Q1 ++ T.head :: L, hQe_ne, hQe, by rw [hQe_hd]; exact hQc.2 hQ_ne, fun u hu ↦ ?_⟩
      rcases List.mem_append.mp hu with h1 | h2
      · exact Or.inl (List.mem_of_mem_take h1)
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · exact Or.inl hsQ
        · exact Or.inr h2'
    -- Case split on T.last!
    rcases hTlast with hty | (((ht0 | ht1) | ht2) | htB)
    · -- T.last = pm.symm y -> 4-fan!
      left
      rw [hty, pm.apply_symm_apply] at hL
      rcases hThd with hsQ | hsD
      · obtain ⟨Qe, hQe_ne, hQe, _, hQe_sub⟩ := hFromQ hsQ
        rw [hty, pm.apply_symm_apply] at hQe
        exact ⟨{
          pm := pm, hpm := hpm, hxy := hxy, P0 := P0, P1 := P1, P2 := P2, P3 := Qe,
          hP0 := hP0, hP1 := hP1, hP2 := hP2, hP3 := hQe,
          hP1_ne := hP1_ne, hP2_ne := hP2_ne, hP3_ne := hQe_ne,
          hP0_av := fun u hu ↦ ⟨(hP0_av u hu).1, (hP0_av u hu).2.1⟩, hP1_av := hP1_av, hP2_av := hP2_av,
          hP3_av := fun u hu ↦ by
            rcases hQe_sub u hu with h | h
            · exact ⟨(hQ_av u h).1, (hQ_av u h).2.1⟩
            · exact ⟨(hL_av u h).1, (hL_av u h).2.1⟩,
          h01 := fun u h0 h1 ↦ (hP0_av u h0).2.2.1 h1, h02 := fun u h0 h2 ↦ (hP0_av u h0).2.2.2.1 h2,
          h03 := fun u h0 h3 ↦ by
            rcases hQe_sub u h3 with h | h
            · exact (hQ_av u h).2.2.1 h0
            · exact (hL_av u h).2.2.1 h0,
          h12 := h12,
          h13 := fun u h1 h3 ↦ by
            rcases hQe_sub u h3 with h | h
            · exact (hQ_av u h).2.2.2.1 h1
            · exact (hL_av u h).2.2.2.1 h1,
          h23 := fun u h2 h3 ↦ by
            rcases hQe_sub u h3 with h | h
            · exact (hQ_av u h).2.2.2.2.1 h2
            · exact (hL_av u h).2.2.2.2.1 h2 }⟩
      · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hsD
        rw [List.length_drop] at hk; rw [List.getElem_drop] at hget
        let ia := iz + k
        have hia : ia < P0.length := by omega
        have hia_eq : P0[ia]'hia = T.head := hget
        rw [← hia_eq] at hL
        obtain ⟨pm', hpm'_adj, hpm'_out, hpm'_x, hxy', hsy_nil, hsy_ne, hP0'_chain, hP0'_av, hbonus⟩ :=
          threeFan_flip_Cy pm hpm hxy P0 L ia hia hP0 hL
            (fun u hu ↦ ⟨(hP0_av u hu).1, (hP0_av u hu).2.1⟩)
            (fun u hu ↦ ⟨(hL_av u hu).1, (hL_av u hu).2.1, (hL_av u hu).2.2.1⟩)
        obtain ⟨hP3_chain, hP3_ne, hP3_av, _⟩ := hbonus Q iz (by omega) hQ
          (fun u hu ↦ ⟨(hQ_av u hu).1, (hQ_av u hu).2.1, (hQ_av u hu).2.2.1, fun hLmem ↦ (hL_av u hLmem).2.2.2.2.2.2 hu⟩)
        let w := P0[ia]'hia
        let P0' := if L = [] then P0.drop (ia + 1) else L.dropLast.reverse ++ w :: P0.drop (ia + 1)
        let P3 := Q ++ (pm.symm y :: P0.take iz).reverse
        have hP0'_sub : ∀ u ∈ P0', u ∈ P0 ∨ u ∈ L := fun u hu ↦ by
          by_cases hLnil : L = []
          · simp [P0', hLnil] at hu; exact Or.inl (List.mem_of_mem_drop hu)
          · simp only [P0', hLnil, ite_false, List.mem_append, List.mem_cons, List.mem_reverse] at hu
            rcases hu with h1 | rfl | h2
            · exact Or.inr (List.dropLast_subset L h1)
            · exact Or.inl (List.getElem_mem hia)
            · exact Or.inl (List.mem_of_mem_drop h2)
        have hP1_eq : ∀ u ∈ P1, pm' u = pm u := fun u hu ↦
          hpm'_out u (hP1_av u hu).2 (fun h ↦ (hP0_av u (List.mem_of_mem_take h)).2.2.1 hu) (fun h ↦ (hL_av u h).2.2.2.1 hu)
        have hP2_eq : ∀ u ∈ P2, pm' u = pm u := fun u hu ↦
          hpm'_out u (hP2_av u hu).2 (fun h ↦ (hP0_av u (List.mem_of_mem_take h)).2.2.2.1 hu) (fun h ↦ (hL_av u h).2.2.2.2.1 hu)
        have hsy_sub : pm'.symm y ∈ P0 ∨ pm'.symm y ∈ L := by
          by_cases hLnil : L = []
          · rw [hsy_nil hLnil]; exact Or.inl (List.getElem_mem hia)
          · rw [hsy_ne hLnil]; exact Or.inr (List.getLast_mem hLnil)
        exact ⟨{
          pm := pm', hpm := hpm'_adj, hxy := hxy', P0 := P0', P1 := P1, P2 := P2, P3 := P3,
          hP0 := hP0'_chain, hP1 := altChain_congr_pm hP1 hP1_eq, hP2 := altChain_congr_pm hP2 hP2_eq, hP3 := hP3_chain,
          hP1_ne := hP1_ne, hP2_ne := hP2_ne, hP3_ne := hP3_ne,
          hP0_av := hP0'_av,
          hP1_av := fun u hu ↦ ⟨(hP1_av u hu).1, fun h ↦ by
            rcases hsy_sub with h0 | hl; exact (hP0_av _ h0).2.2.1 (h ▸ hu); exact (hL_av _ hl).2.2.2.1 (h ▸ hu)⟩,
          hP2_av := fun u hu ↦ ⟨(hP2_av u hu).1, fun h ↦ by
            rcases hsy_sub with h0 | hl; exact (hP0_av _ h0).2.2.2.1 (h ▸ hu); exact (hL_av _ hl).2.2.2.2.1 (h ▸ hu)⟩,
          hP3_av := fun u hu ↦ ⟨(hP3_av u hu).1, (hP3_av u hu).2.1⟩,
          h01 := fun u h0 h1 ↦ by rcases hP0'_sub u h0 with h | h; exact (hP0_av u h).2.2.1 h1; exact (hL_av u h).2.2.2.1 h1,
          h02 := fun u h0 h2 ↦ by rcases hP0'_sub u h0 with h | h; exact (hP0_av u h).2.2.2.1 h2; exact (hL_av u h).2.2.2.2.1 h2,
          h03 := fun u h0 h3 ↦ (hP3_av u h3).2.2 h0,
          h12 := h12,
          h13 := fun u h1 h3 ↦ by
            rcases List.mem_append.mp h3 with hq | ha
            · exact (hQ_av u hq).2.2.2.1 h1
            · rcases List.mem_cons.mp (List.mem_reverse.mp ha) with rfl | ht
              · exact (hP1_av _ h1).2 rfl
              · exact (hP0_av u (List.mem_of_mem_take ht)).2.2.1 h1,
          h23 := fun u h2 h3 ↦ by
            rcases List.mem_append.mp h3 with hq | ha
            · exact (hQ_av u hq).2.2.2.2.1 h2
            · rcases List.mem_cons.mp (List.mem_reverse.mp ha) with rfl | ht
              · exact (hP2_av _ h2).2 rfl
              · exact (hP0_av u (List.mem_of_mem_take ht)).2.2.2.1 h2 }⟩
    · -- T.last ∈ P0.take iz -> STRICTLY SMALLER iz' < iz! Recurse!
      obtain ⟨iz', hiz'_lt, ht_eq⟩ := List.mem_iff_getElem.mp ht0
      rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hiz)] at hiz'_lt
      rw [List.getElem_take] at ht_eq
      have hiz'_P0 : iz' < P0.length := by omega
      rcases hThd with hsQ | hsD
      · obtain ⟨Qe, hQe_ne, hQe, hQe_c, hQe_sub⟩ := hFromQ hsQ
        rw [← ht_eq] at hQe
        exact ih iz' hiz'_lt pm hpm hxy P0 Qe hiz'_P0 hP0 hP1 hP2 hP0_av hP1_av hP2_av hB_av hc0
          hQe ⟨fun h ↦ (hQe_ne h).elim, fun _ ↦ hQe_c⟩
          (fun u hu ↦ by rcases hQe_sub u hu with h | h; exact hQ_av u h; exact ⟨(hL_av u h).1, (hL_av u h).2.1, (hL_av u h).2.2.1, (hL_av u h).2.2.2.1, (hL_av u h).2.2.2.2.1, (hL_av u h).2.2.2.2.2.1⟩)
      · -- T.head ∈ P0.drop iz -> flip Cx along (P0, Q, iz) and build Q' = (P0.drop ia).reverse ++ L!
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hsD
        rw [List.length_drop] at hk; rw [List.getElem_drop] at hget
        let ia := iz + k
        have hia : ia < P0.length := by omega
        have hia_eq : P0[ia]'hia = T.head := hget
        obtain ⟨pm1, hpm1_adj, hpm1_out, hpm1_sy, hxy1, hpm1_x0, hpm1_xne, hP0_1, hP0_1_av, hpm1_last, hpm1_step⟩ :=
          threeFan_flip_Cx pm hpm hxy P0 Q iz hiz hP0 hQ
            (fun u hu ↦ ⟨(hP0_av u hu).1, (hP0_av u hu).2.1⟩)
            (fun u hu ↦ ⟨(hQ_av u hu).1, (hQ_av u hu).2.1, (hQ_av u hu).2.2.1⟩)
        let P0_1 := P0.take iz ++ Q.reverse
        have hpm1_eq_rest : ∀ u ∈ P1 ++ P2 ++ B, pm1 u = pm u := by
          intro u hu
          simp only [List.mem_append] at hu
          rcases hu with (h1 | h2) | hB
          · exact hpm1_out u (hP1_av u h1).1 (fun h ↦ (hQ_av u h).2.2.2.1 h1) (fun h ↦ (hP0_av u (List.mem_of_mem_drop h)).2.2.1 h1)
          · exact hpm1_out u (hP2_av u h2).1 (fun h ↦ (hQ_av u h).2.2.2.2.1 h2) (fun h ↦ (hP0_av u (List.mem_of_mem_drop h)).2.2.2.1 h2)
          · exact hpm1_out u (hB_av u hB).1 (fun h ↦ (hQ_av u h).2.2.2.2.2 hB) (fun h ↦ (hP0_av u (List.mem_of_mem_drop h)).2.2.2.2 hB)
        have hiz'_1 : iz' < P0_1.length := by simp [P0_1, List.length_take_of_le (Nat.le_of_lt hiz)]; omega
        have hP0_1_iz' : P0_1[iz']'hiz'_1 = P0[iz']'hiz'_P0 := by
          dsimp [P0_1]; rw [List.getElem_append_left (by simp [List.length_take_of_le (Nat.le_of_lt hiz)]; omega), List.getElem_take]
        have hpm1_iz' : pm1 (P0_1[iz']'hiz'_1) = pm (P0[iz']'hiz'_P0) := by
          rw [hP0_1_iz']
          refine hpm1_out _ (hP0_av _ (List.getElem_mem hiz'_P0)).1 (fun h ↦ (hQ_av _ h).2.2.1 (List.getElem_mem hiz'_P0)) (fun hD ↦ ?_)
          have hnd := hP0.nodup
          rw [← List.take_append_drop iz P0, List.nodup_append] at hnd
          exact hnd.2.2 _ (List.mem_iff_getElem.mpr ⟨iz', by simp [List.length_take_of_le (Nat.le_of_lt hiz)]; omega, by rw [List.getElem_take]⟩) _ hD rfl
        -- Build Q1 = (P0.drop (ia + 1)).reverse ++ P0[ia] :: L : AltChain H pm1 x (pm1 P0_1[iz']) Q1!
        let D1 := (P0.drop (ia + 1)).reverse
        have hD1_chain : AltChain H pm1 x (pm1 (P0[ia]'hia)) D1 := by
          refine ⟨List.nodup_reverse.mpr hP0.nodup.drop, ?_, ?_, ?_, ?_⟩
          · intro h0
            have hlen1 : ia = P0.length - 1 := by simp [D1] at h0; omega
            have : P0[ia]'hia = P0[P0.length - 1]'(by omega) := by congr 1
            rw [this, hpm1_last]; exact hpm x
          · intro hpos
            have hlt : ia + 1 < P0.length := by simp [D1] at hpos; omega
            have hhd : D1[0]'hpos = P0[P0.length - 1]'(by omega) := by
              simp only [D1, List.getElem_reverse, List.getElem_drop]; congr 1; simp; omega
            rw [hhd, hpm1_last]; exact hpm x
          · intro i hi
            have hi' : i + 1 < P0.length - (ia + 1) := by simpa [D1] using hi
            let j := P0.length - 1 - (i + 1)
            have h1 : D1[i]'(by omega) = P0[j + 1]'(by omega) := by
              simp only [D1, List.getElem_reverse, List.getElem_drop]; congr 1; simp [j]; omega
            have h2 : D1[i + 1]'hi = P0[j]'(by omega) := by
              simp only [D1, List.getElem_reverse, List.getElem_drop]; congr 1; simp [j]; omega
            rw [h1, h2, hpm1_step j (by omega) (by omega)]; exact hpm _
          · intro hpos
            have hlt : ia + 1 < P0.length := by simp [D1] at hpos; omega
            have hlast : D1[D1.length - 1]'(by omega) = P0[ia + 1]'hlt := by
              simp only [D1, List.getElem_reverse, List.getElem_drop]; congr 1; simp
            rw [hlast, hpm1_step ia (by omega) hlt]; exact hpm _
        have hL_pm1 : AltChain H pm1 (P0[ia]'hia) (pm1 (P0_1[iz']'hiz'_1)) L := by
          rw [hpm1_iz', hia_eq, ht_eq]
          exact altChain_congr_pm hL (fun u hu ↦ hpm1_out u (hL_av u hu).1 (hL_av u hu).2.2.2.2.2.2
            (fun hd ↦ (hL_av u hu).2.2.1 (List.mem_of_mem_drop hd)))
        have hia_not_D1 : P0[ia]'hia ∉ D1 := by
          intro h
          have hnd := hP0.nodup
          rw [← List.take_append_drop (ia + 1) P0, List.nodup_append] at hnd
          have hmem1 : P0[ia]'hia ∈ P0.take (ia + 1) :=
            List.mem_iff_getElem.mpr ⟨ia, by simp [List.length_take_of_le (by omega : ia + 1 ≤ P0.length)], by rw [List.getElem_take]⟩
          exact hnd.2.2 _ hmem1 _ (List.mem_reverse.mp h) rfl
        have hia_not_L : P0[ia]'hia ∉ L := fun h ↦ (hL_av _ h).2.2.1 (List.getElem_mem hia)
        have hD1_L : ∀ u ∈ D1, u ∉ L := fun u hu hLmem ↦ (hL_av u hLmem).2.2.1 (List.mem_of_mem_drop (List.mem_reverse.mp hu))
        let Q1 := D1 ++ P0[ia]'hia :: L
        have hQ1 : AltChain H pm1 x (pm1 (P0_1[iz']'hiz'_1)) Q1 := altChain_append_mid hD1_chain hL_pm1 hia_not_D1 hia_not_L hD1_L
        have hQ1_ne : Q1 ≠ [] := by simp [Q1]
        have hQ1_hd : pm1 (Q1.head hQ1_ne) = pm x := by
          by_cases hD1_0 : D1 = []
          · have hlen1 : ia = P0.length - 1 := by
              have := congrArg List.length hD1_0; simp [D1] at this; omega
            have : Q1.head hQ1_ne = P0[P0.length - 1]'(by omega) := by
              simp only [Q1, hD1_0, List.nil_append, List.head_cons]; congr 1
            rw [this, hpm1_last]
          · have hD1_pos : 0 < D1.length := List.length_pos_iff_ne_nil.mpr hD1_0
            have hlt : ia + 1 < P0.length := by simp [D1] at hD1_pos; omega
            have : Q1.head hQ1_ne = P0[P0.length - 1]'(by omega) := by
              rw [List.head_eq_getElem_zero]; dsimp [Q1]; rw [List.getElem_append_left hD1_pos]
              simp only [D1, List.getElem_reverse, List.getElem_drop]; congr 1; simp; omega
            rw [this, hpm1_last]
        have hQ1_av : ∀ u ∈ Q1, u ≠ x ∧ u ≠ pm1.symm y ∧ u ∉ P0_1 ∧ u ∉ P1 ∧ u ∉ P2 ∧ u ∉ B := by
          intro u hu
          have hsubD : ∀ v ∈ P0.drop iz, v ∉ P0_1 := by
            intro v hv hv1
            rcases List.mem_append.mp hv1 with ht | hq
            · have hnd := hP0.nodup; rw [← List.take_append_drop iz P0, List.nodup_append] at hnd
              exact hnd.2.2 v ht v hv rfl
            · exact (hQ_av v (List.mem_reverse.mp hq)).2.2.1 (List.mem_of_mem_drop hv)
          rcases List.mem_append.mp hu with hd1 | h2
          · have hd_ia : u ∈ P0.drop (ia + 1) := List.mem_reverse.mp hd1
            have hd_iz : u ∈ P0.drop iz := by
              obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hd_ia
              rw [List.length_drop] at hm; rw [List.getElem_drop]
              exact List.mem_iff_getElem.mpr ⟨ia + 1 - iz + m, by simp; omega, by rw [List.getElem_drop]; congr 1; omega⟩
            have hav := hP0_av u (List.mem_of_mem_drop hd_ia)
            exact ⟨hav.1, hpm1_sy.symm ▸ hav.2.1, hsubD u hd_iz, hav.2.2.1, hav.2.2.2.1, hav.2.2.2.2⟩
          · rcases List.mem_cons.mp h2 with rfl | huL
            · have hd_iz : P0[ia]'hia ∈ P0.drop iz :=
                List.mem_iff_getElem.mpr ⟨k, by simp; omega, by rw [List.getElem_drop]⟩
              have hav := hP0_av _ (List.getElem_mem hia)
              exact ⟨hav.1, hpm1_sy.symm ▸ hav.2.1, hsubD _ hd_iz, hav.2.2.1, hav.2.2.2.1, hav.2.2.2.2⟩
            · have hav := hL_av u huL
              refine ⟨hav.1, hpm1_sy.symm ▸ hav.2.1, fun h1 ↦ ?_, hav.2.2.2.1, hav.2.2.2.2.1, hav.2.2.2.2.2.1⟩
              rcases List.mem_append.mp h1 with ht | hq
              · exact hav.2.2.1 (List.mem_of_mem_take ht)
              · exact hav.2.2.2.2.2.2 (List.mem_reverse.mp hq)
        have hP0_1_av' : ∀ u ∈ P0_1, u ≠ x ∧ u ≠ pm1.symm y ∧ u ∉ P1 ∧ u ∉ P2 ∧ u ∉ B := by
          intro u hu
          rcases List.mem_append.mp hu with ht | hq
          · have hav := hP0_av u (List.mem_of_mem_take ht)
            exact ⟨hav.1, hpm1_sy.symm ▸ hav.2.1, hav.2.2.1, hav.2.2.2.1, hav.2.2.2.2⟩
          · have hav := hQ_av u (List.mem_reverse.mp hq)
            exact ⟨hav.1, hpm1_sy.symm ▸ hav.2.1, hav.2.2.2.1, hav.2.2.2.2.1, hav.2.2.2.2.2⟩
        have hc1 : cX (pm1 x) := by
          by_cases hQ0 : Q = []
          · rw [hpm1_x0 hQ0]; exact hQc.1 hQ0
          · rw [hpm1_xne hQ0]; exact hQc.2 hQ0
        have hrec := ih iz' hiz'_lt pm1 hpm1_adj hxy1 P0_1 Q1 hiz'_1 hP0_1
          (altChain_congr_pm hP1 (fun u hu ↦ hpm1_eq_rest u (by simp [hu])))
          (altChain_congr_pm hP2 (fun u hu ↦ hpm1_eq_rest u (by simp [hu])))
          hP0_1_av'
          (fun u hu ↦ ⟨(hP1_av u hu).1, hpm1_sy.symm ▸ (hP1_av u hu).2⟩)
          (fun u hu ↦ ⟨(hP2_av u hu).1, hpm1_sy.symm ▸ (hP2_av u hu).2⟩)
          (fun u hu ↦ ⟨(hB_av u hu).1, hpm1_sy.symm ▸ (hB_av u hu).2.1, (hB_av u hu).2.2.1, (hB_av u hu).2.2.2⟩)
          hc1 hQ1 ⟨fun h ↦ (hQ1_ne h).elim, fun _ ↦ by rw [hQ1_hd]; exact hc0⟩ hQ1_av
        rcases hrec with h4 | ⟨pm', P0', Q', iz'', hiz'', hpm'_adj, hpm'_rest, hpm'_sy, hxy', hc', hP0', hP0'_av', hQ', hQc', hQ'_av', ht⟩
        · exact Or.inl h4
        · exact Or.inr ⟨pm', P0', Q', iz'', hiz'', hpm'_adj,
            fun u hu ↦ (hpm'_rest u hu).trans (hpm1_eq_rest u hu),
            hpm'_sy.trans hpm1_sy, hxy', hc', hP0', hP0'_av', hQ', hQc', hQ'_av', ht⟩
    · -- T.last ∈ P1!
      right
      refine ⟨pm, P0, Q, iz, hiz, hpm, fun _ _ ↦ rfl, rfl, hxy, hc0, hP0, hP0_av, hQ, hQc, hQ_av, T.last, Or.inl ht1, ?_⟩
      rcases hThd with hsQ | hsD
      · obtain ⟨Qe, hQe_ne, hQe, hQe_c, hQe_sub⟩ := hFromQ hsQ
        left; exact ⟨Qe, hQe, ⟨fun h ↦ (hQe_ne h).elim, fun _ ↦ hQe_c⟩, fun u hu ↦ by
          rcases hQe_sub u hu with h | h; exact hQ_av u h; exact ⟨(hL_av u h).1, (hL_av u h).2.1, (hL_av u h).2.2.1, (hL_av u h).2.2.2.1, (hL_av u h).2.2.2.2.1, (hL_av u h).2.2.2.2.2.1⟩⟩
      · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hsD
        rw [List.length_drop] at hk; rw [List.getElem_drop] at hget
        right; exact ⟨iz + k, by omega, by omega, L, by simpa [hget] using hL, hL_av⟩
    · -- T.last ∈ P2!
      right
      refine ⟨pm, P0, Q, iz, hiz, hpm, fun _ _ ↦ rfl, rfl, hxy, hc0, hP0, hP0_av, hQ, hQc, hQ_av, T.last, Or.inr (Or.inl ht2), ?_⟩
      rcases hThd with hsQ | hsD
      · obtain ⟨Qe, hQe_ne, hQe, hQe_c, hQe_sub⟩ := hFromQ hsQ
        left; exact ⟨Qe, hQe, ⟨fun h ↦ (hQe_ne h).elim, fun _ ↦ hQe_c⟩, fun u hu ↦ by
          rcases hQe_sub u hu with h | h; exact hQ_av u h; exact ⟨(hL_av u h).1, (hL_av u h).2.1, (hL_av u h).2.2.1, (hL_av u h).2.2.2.1, (hL_av u h).2.2.2.2.1, (hL_av u h).2.2.2.2.2.1⟩⟩
      · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hsD
        rw [List.length_drop] at hk; rw [List.getElem_drop] at hget
        right; exact ⟨iz + k, by omega, by omega, L, by simpa [hget] using hL, hL_av⟩
    · -- T.last ∈ B!
      right
      refine ⟨pm, P0, Q, iz, hiz, hpm, fun _ _ ↦ rfl, rfl, hxy, hc0, hP0, hP0_av, hQ, hQc, hQ_av, T.last, Or.inr (Or.inr htB), ?_⟩
      rcases hThd with hsQ | hsD
      · obtain ⟨Qe, hQe_ne, hQe, hQe_c, hQe_sub⟩ := hFromQ hsQ
        left; exact ⟨Qe, hQe, ⟨fun h ↦ (hQe_ne h).elim, fun _ ↦ hQe_c⟩, fun u hu ↦ by
          rcases hQe_sub u hu with h | h; exact hQ_av u h; exact ⟨(hL_av u h).1, (hL_av u h).2.1, (hL_av u h).2.2.1, (hL_av u h).2.2.2.1, (hL_av u h).2.2.2.2.1, (hL_av u h).2.2.2.2.2.1⟩⟩
      · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hsD
        rw [List.length_drop] at hk; rw [List.getElem_drop] at hget
        right; exact ⟨iz + k, by omega, by omega, L, by simpa [hget] using hL, hL_av⟩

end Case5GeneralPart19

end MathLean.Erdos151.D5.BicBoth

-- === Merged from hbicBoth_caseB_case5_part20.lean ===
set_option maxHeartbeats 800000

open MathLean.Erdos151.C4 MathLean.Erdos151.D1 MathLean.Erdos151.D2 MathLean.Erdos151.D3
open MathLean.Erdos151.D4 MathLean.Erdos151.D5 MathLean.Erdos151.D5.SphereMap MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.CaseB2 MathLean.Erdos151.D5.BicW MathLean.Erdos151.D5.BicWCaseB

namespace MathLean.Erdos151.D5.BicBoth

open scoped Classical

section Case5GeneralPart20

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- Packaged well-fitted 3-fan in `H` with `¬ H.adj x y` (using `AltChain`). -/
structure ThreeFan (H : BipGraph U W) (x : U) (y : W) where
  pm : U ≃ W
  hpm : ∀ u, H.adj u (pm u)
  hxy : pm x ≠ y
  P0 : List U
  P1 : List U
  P2 : List U
  hP0 : AltChain H pm (pm.symm y) (pm x) P0
  hP1 : AltChain H pm x y P1
  hP2 : AltChain H pm x y P2
  hP1_ne : P1 ≠ []
  hP2_ne : P2 ≠ []
  hP0_av : ∀ u ∈ P0, u ≠ x ∧ u ≠ pm.symm y
  hP1_av : ∀ u ∈ P1, u ≠ x ∧ u ≠ pm.symm y
  hP2_av : ∀ u ∈ P2, u ≠ x ∧ u ≠ pm.symm y
  h01 : ∀ u ∈ P0, u ∉ P1
  h02 : ∀ u ∈ P0, u ∉ P2
  h12 : ∀ u ∈ P1, u ∉ P2

/-- Convert `WellFittedThreeFan H x y` (with `¬ H.adj x y`) into `ThreeFan H x y`. -/
def ThreeFan.ofWellFitted {H : BipGraph U W} {x : U} {y : W} (hnonadj : ¬ H.adj x y)
    (K : WellFittedThreeFan H x y) : ThreeFan H x y :=
  have hxy : K.pm x ≠ y := fun h ↦ hnonadj (h ▸ K.hpm x)
  have hP_spec' := K.hP_spec.resolve_left (fun h ↦ hxy h.1)
  { pm := K.pm, hpm := K.hpm, hxy := hxy, P0 := K.P_int, P1 := K.Q_int, P2 := K.R_int,
    hP0 := ⟨K.hP_nd, fun h0 ↦ hP_spec'.2.1 (List.eq_nil_of_length_eq_zero h0),
      hP_spec'.2.2.1, hP_spec'.2.2.2.1, hP_spec'.2.2.2.2⟩,
    hP1 := ⟨K.hQ_nd, fun h0 ↦ K.hQ_spec.1 (List.eq_nil_of_length_eq_zero h0),
      K.hQ_spec.2.1, K.hQ_spec.2.2.1, K.hQ_spec.2.2.2⟩,
    hP2 := ⟨K.hR_nd, fun h0 ↦ K.hR_spec.1 (List.eq_nil_of_length_eq_zero h0),
      K.hR_spec.2.1, K.hR_spec.2.2.1, K.hR_spec.2.2.2⟩,
    hP1_ne := fun h ↦ hnonadj (K.hQ_spec.1 h),
    hP2_ne := fun h ↦ hnonadj (K.hR_spec.1 h),
    hP0_av := K.hP_av, hP1_av := K.hQ_av, hP2_av := K.hR_av,
    h01 := K.hPQ, h02 := K.hPR, h12 := K.hQR }

/-- Swap `P1` and `P2` in a `ThreeFan`. -/
def ThreeFan.swap12 {H : BipGraph U W} {x : U} {y : W} (F : ThreeFan H x y) : ThreeFan H x y :=
  { pm := F.pm, hpm := F.hpm, hxy := F.hxy, P0 := F.P0, P1 := F.P2, P2 := F.P1,
    hP0 := F.hP0, hP1 := F.hP2, hP2 := F.hP1, hP1_ne := F.hP2_ne, hP2_ne := F.hP1_ne,
    hP0_av := F.hP0_av, hP1_av := F.hP2_av, hP2_av := F.hP1_av,
    h01 := F.h02, h02 := F.h01, h12 := fun u h2 h1 ↦ F.h12 u h1 h2 }

/-- Replace `P1` by `Q ++ P1.drop iz` when `Q : AltChain H pm x (pm (P1[iz])) Q` avoids `P0, P1, P2`. -/
lemma threeFan_replace_P1_x {H : BipGraph U W} {x : U} {y : W} (F : ThreeFan H x y)
    (iz : ℕ) (hiz : iz < F.P1.length) (Q : List U)
    (hQ : AltChain H F.pm x (F.pm (F.P1[iz]'hiz)) Q)
    (hQ_av : ∀ u ∈ Q, u ≠ x ∧ u ≠ F.pm.symm y ∧ u ∉ F.P0 ∧ u ∉ F.P1 ∧ u ∉ F.P2) :
    let P1' := Q ++ F.P1.drop iz
    ∃ (F' : ThreeFan H x y),
      F'.pm = F.pm ∧ F'.P0 = F.P0 ∧ F'.P2 = F.P2 ∧ F'.P1 = P1' ∧
      (Q = [] → F'.P1.head F'.hP1_ne = F.P1[iz]'hiz) ∧
      (∀ hne : Q ≠ [], F'.P1.head F'.hP1_ne = Q.head hne) ∧
      F'.P1.getLast F'.hP1_ne = F.P1.getLast F.hP1_ne := by
  let z := F.P1[iz]'hiz
  have hz : z ∈ F.P1 := List.getElem_mem hiz
  have hidx : F.P1.idxOf z = iz := by
    have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hz)
    exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp F.hP1.nodup)
      (a₁ := ⟨F.P1.idxOf z, List.idxOf_lt_length_of_mem hz⟩) (a₂ := ⟨iz, hiz⟩) h1)
  obtain ⟨_, hP1_drop⟩ := altChain_split F.hP1 hz
  rw [hidx] at hP1_drop
  have hz_not_drop : z ∉ F.P1.drop (iz + 1) := by
    intro h
    have hnd := F.hP1.nodup
    rw [← List.take_append_drop (iz + 1) F.P1, List.nodup_append] at hnd
    have hmem1 : z ∈ F.P1.take (iz + 1) :=
      List.mem_iff_getElem.mpr ⟨iz, by simp [List.length_take_of_le (by omega : iz + 1 ≤ F.P1.length)], by rw [List.getElem_take]⟩
    exact hnd.2.2 z hmem1 z h rfl
  have hdrop_eq : F.P1.drop iz = z :: F.P1.drop (iz + 1) := List.drop_eq_getElem_cons hiz
  have hP1'_chain : AltChain H F.pm x y (Q ++ F.P1.drop iz) := by
    rw [hdrop_eq]
    exact altChain_append_mid hQ hP1_drop (fun h ↦ (hQ_av z h).2.2.2.1 hz) hz_not_drop
      (fun u hu hd ↦ (hQ_av u hu).2.2.2.1 (List.mem_of_mem_drop hd))
  have hP1'_ne : Q ++ F.P1.drop iz ≠ [] := by rw [hdrop_eq]; simp
  let F' : ThreeFan H x y :=
    { pm := F.pm, hpm := F.hpm, hxy := F.hxy, P0 := F.P0, P1 := Q ++ F.P1.drop iz, P2 := F.P2,
      hP0 := F.hP0, hP1 := hP1'_chain, hP2 := F.hP2, hP1_ne := hP1'_ne, hP2_ne := F.hP2_ne,
      hP0_av := F.hP0_av,
      hP1_av := fun u hu ↦ by
        rcases List.mem_append.mp hu with hq | hd
        · exact ⟨(hQ_av u hq).1, (hQ_av u hq).2.1⟩
        · exact F.hP1_av u (List.mem_of_mem_drop hd),
      hP2_av := F.hP2_av,
      h01 := fun u h0 h1 ↦ by
        rcases List.mem_append.mp h1 with hq | hd
        · exact (hQ_av u hq).2.2.1 h0
        · exact F.h01 u h0 (List.mem_of_mem_drop hd),
      h02 := F.h02,
      h12 := fun u h1 h2 ↦ by
        rcases List.mem_append.mp h1 with hq | hd
        · exact (hQ_av u hq).2.2.2.2 h2
        · exact F.h12 u (List.mem_of_mem_drop hd) h2 }
  refine ⟨F', rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro hQ0; change (Q ++ F.P1.drop iz).head hP1'_ne = z; simp only [hQ0, List.nil_append, hdrop_eq, List.head_cons]
  · intro hQne
    have hQpos : 0 < Q.length := List.length_pos_iff_ne_nil.mpr hQne
    change (Q ++ F.P1.drop iz).head hP1'_ne = Q.head hQne
    rw [List.head_eq_getElem_zero, List.getElem_append_left hQpos, List.head_eq_getElem_zero]
  · change (Q ++ F.P1.drop iz).getLast hP1'_ne = F.P1.getLast F.hP1_ne
    have hd_ne : F.P1.drop iz ≠ [] := by rw [hdrop_eq]; simp
    rw [List.getLast_append_of_ne_nil _ hd_ne, List.getLast_eq_getElem, List.getLast_eq_getElem, List.getElem_drop]
    congr 1; simp; omega

/-- Replace `P1` by `P1.take (iw + 1) ++ P` when `P : AltChain H pm (P1[iw]) y P` avoids `P0, P1, P2`. -/
lemma threeFan_replace_P1_y {H : BipGraph U W} {x : U} {y : W} (F : ThreeFan H x y)
    (iw : ℕ) (hiw : iw < F.P1.length) (P : List U)
    (hP : AltChain H F.pm (F.P1[iw]'hiw) y P)
    (hP_av : ∀ u ∈ P, u ≠ x ∧ u ≠ F.pm.symm y ∧ u ∉ F.P0 ∧ u ∉ F.P1 ∧ u ∉ F.P2) :
    let P1' := F.P1.take (iw + 1) ++ P
    ∃ (F' : ThreeFan H x y),
      F'.pm = F.pm ∧ F'.P0 = F.P0 ∧ F'.P2 = F.P2 ∧ F'.P1 = P1' ∧
      F'.P1.head F'.hP1_ne = F.P1.head F.hP1_ne ∧
      (P = [] → F'.P1.getLast F'.hP1_ne = F.P1[iw]'hiw) ∧
      (∀ hne : P ≠ [], F'.P1.getLast F'.hP1_ne = P.getLast hne) := by
  let w := F.P1[iw]'hiw
  have hw : w ∈ F.P1 := List.getElem_mem hiw
  have hidx : F.P1.idxOf w = iw := by
    have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hw)
    exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp F.hP1.nodup)
      (a₁ := ⟨F.P1.idxOf w, List.idxOf_lt_length_of_mem hw⟩) (a₂ := ⟨iw, hiw⟩) h1)
  obtain ⟨hP1_take, _⟩ := altChain_split F.hP1 hw
  rw [hidx] at hP1_take
  have hw_not_take : w ∉ F.P1.take iw := by
    intro h
    have hnd := F.hP1.nodup
    rw [← List.take_append_drop iw F.P1, List.nodup_append] at hnd
    have hmem2 : w ∈ F.P1.drop iw := List.mem_iff_getElem.mpr ⟨0, by simp; omega, by simp [w]⟩
    exact hnd.2.2 w h w hmem2 rfl
  have htake_eq : F.P1.take (iw + 1) = F.P1.take iw ++ [w] := List.take_succ_eq_append_getElem hiw
  have hP1'_chain : AltChain H F.pm x y (F.P1.take (iw + 1) ++ P) := by
    rw [htake_eq, List.append_assoc, List.singleton_append]
    exact altChain_append_mid hP1_take hP hw_not_take (fun h ↦ (hP_av w h).2.2.2.1 hw)
      (fun u hu hp ↦ (hP_av u hp).2.2.2.1 (List.mem_of_mem_take hu))
  have hP1'_ne : F.P1.take (iw + 1) ++ P ≠ [] := by rw [htake_eq]; simp
  let F' : ThreeFan H x y :=
    { pm := F.pm, hpm := F.hpm, hxy := F.hxy, P0 := F.P0, P1 := F.P1.take (iw + 1) ++ P, P2 := F.P2,
      hP0 := F.hP0, hP1 := hP1'_chain, hP2 := F.hP2, hP1_ne := hP1'_ne, hP2_ne := F.hP2_ne,
      hP0_av := F.hP0_av,
      hP1_av := fun u hu ↦ by
        rcases List.mem_append.mp hu with ht | hp
        · exact F.hP1_av u (List.mem_of_mem_take ht)
        · exact ⟨(hP_av u hp).1, (hP_av u hp).2.1⟩,
      hP2_av := F.hP2_av,
      h01 := fun u h0 h1 ↦ by
        rcases List.mem_append.mp h1 with ht | hp
        · exact F.h01 u h0 (List.mem_of_mem_take ht)
        · exact (hP_av u hp).2.2.1 h0,
      h02 := F.h02,
      h12 := fun u h1 h2 ↦ by
        rcases List.mem_append.mp h1 with ht | hp
        · exact F.h12 u (List.mem_of_mem_take ht) h2
        · exact (hP_av u hp).2.2.2.2 h2 }
  refine ⟨F', rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · change (F.P1.take (iw + 1) ++ P).head hP1'_ne = F.P1.head F.hP1_ne
    have ht_pos : 0 < (F.P1.take (iw + 1)).length := by simp; omega
    rw [List.head_eq_getElem_zero, List.getElem_append_left ht_pos, List.getElem_take, List.head_eq_getElem_zero]
  · intro hP0; change (F.P1.take (iw + 1) ++ P).getLast hP1'_ne = w
    simp [hP0, htake_eq]
  · intro hPne; change (F.P1.take (iw + 1) ++ P).getLast hP1'_ne = P.getLast hPne
    exact List.getLast_append_of_ne_nil _ hPne

/-- Packaged `H35a` configuration: a `ThreeFan H x y` with colors `P0 : (uB, wA)`,
`P1 : (uA, wA)`, `P2 : (uB, wB)`. -/
structure H35aConfig (G : BipGraph U W) (u₀ u₁ u₂ : U) (w₀ : W) (hu₀ : u₀ ≠ u₂)
    (w₁ w₂ : {w : W // w ≠ w₀}) (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂) where
  uA : U
  uB : U
  huAB : (uA = u₁ ∧ uB = u₂) ∨ (uA = u₂ ∧ uB = u₁)
  wA : W
  wB : W
  hwAB : (wA = w₁.1 ∧ wB = w₂.1) ∨ (wA = w₂.1 ∧ wB = w₁.1)
  F : ThreeFan (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂)
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩
  hTx : G.adj uB (F.pm ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩).1.1
  hTy : G.adj (F.pm.symm ⟨w₁, hdegU.1⟩).1.1 wA
  hAx : G.adj uA (F.pm (F.P1.head F.hP1_ne)).1.1
  hAy : G.adj (F.P1.getLast F.hP1_ne).1.1 wA
  hBx : G.adj uB (F.pm (F.P2.head F.hP2_ne)).1.1
  hBy : G.adj (F.P2.getLast F.hP2_ne).1.1 wB

/-- In a brace `G` with `5 ≤ |U|` and `¬ H.adj x y`, each of `u₁, u₂` has ≥ 2 neighbors of `x` in `H`,
and each of `w₁, w₂` has ≥ 2 neighbors of `y` in `H`. -/
lemma bicBoth_two_edges_each_color
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hnonadj : ¬(bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩) :
    let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
    let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
    let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
    (∃ wA wB, wA ≠ wB ∧ H.adj x wA ∧ G.adj u₁ wA.1.1 ∧ H.adj x wB ∧ G.adj u₁ wB.1.1) ∧
    (∃ wA wB, wA ≠ wB ∧ H.adj x wA ∧ G.adj u₂ wA.1.1 ∧ H.adj x wB ∧ G.adj u₂ wB.1.1) ∧
    (∃ uA uB, uA ≠ uB ∧ H.adj uA y ∧ G.adj uA.1.1 w₁.1 ∧ H.adj uB y ∧ G.adj uB.1.1 w₁.1) ∧
    (∃ uA uB, uA ≠ uB ∧ H.adj uA y ∧ G.adj uA.1.1 w₂.1 ∧ H.adj uB y ∧ G.adj uB.1.1 w₂.1) := by
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  have hno_cross : ¬ G.adj u₁ w₁.1 ∧ ¬ G.adj u₁ w₂.1 ∧ ¬ G.adj u₂ w₁.1 ∧ ¬ G.adj u₂ w₂.1 := by
    have h := (bicBoth_adj_iff hdegW x y).not.mp hnonadj
    simp [x, y] at h
    exact ⟨h.1.1, h.2.1, h.1.2, h.2.2⟩
  have hu_side : ∀ u : U, (u = u₁ ∨ u = u₂) →
      ∃ wA wB : {w : {w : W // w ≠ w₀} // w ≠ w₂}, wA ≠ wB ∧ H.adj x wA ∧ G.adj u wA.1.1 ∧ H.adj x wB ∧ G.adj u wB.1.1 := by
    intro u hu
    have hbr := hGbr.2 {u} (Finset.singleton_nonempty u) (by simp; omega)
    simp only [Finset.card_singleton] at hbr
    let S : Finset W := (nbrU G {u}).erase w₀
    have hS : 2 ≤ S.card := by
      have hge := Finset.pred_card_le_card_erase (a := w₀) (s := nbrU G {u})
      change 2 ≤ ((nbrU G {u}).erase w₀).card
      change 1 + 2 ≤ (nbrU G {u}).card at hbr
      omega
    obtain ⟨wa, hwa, wb, hwb, hwab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hwa_ne : wa ≠ w₀ := (Finset.mem_erase.mp hwa).1
    have hwb_ne : wb ≠ w₀ := (Finset.mem_erase.mp hwb).1
    have hwa_adj : G.adj u wa := by
      have := (Finset.mem_filter.mp (Finset.mem_erase.mp hwa).2).2
      rcases this with ⟨u', hu', hadj'⟩; rw [Finset.mem_singleton.mp hu'] at hadj'; exact hadj'
    have hwb_adj : G.adj u wb := by
      have := (Finset.mem_filter.mp (Finset.mem_erase.mp hwb).2).2
      rcases this with ⟨u', hu', hadj'⟩; rw [Finset.mem_singleton.mp hu'] at hadj'; exact hadj'
    have hwa_ne2 : (⟨wa, hwa_ne⟩ : {w : W // w ≠ w₀}) ≠ w₂ := fun h ↦ by
      have heq : wa = w₂.1 := congrArg Subtype.val h
      rcases hu with rfl | rfl
      · exact hno_cross.2.1 (heq ▸ hwa_adj)
      · exact hno_cross.2.2.2 (heq ▸ hwa_adj)
    have hwb_ne2 : (⟨wb, hwb_ne⟩ : {w : W // w ≠ w₀}) ≠ w₂ := fun h ↦ by
      have heq : wb = w₂.1 := congrArg Subtype.val h
      rcases hu with rfl | rfl
      · exact hno_cross.2.1 (heq ▸ hwb_adj)
      · exact hno_cross.2.2.2 (heq ▸ hwb_adj)
    let wA : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨⟨wa, hwa_ne⟩, hwa_ne2⟩
    let wB : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨⟨wb, hwb_ne⟩, hwb_ne2⟩
    have hA_H : H.adj x wA := by
      rw [bicBoth_adj_iff hdegW x wA]; simp only [x, ite_true]
      have hne1 : (wA : { w // w ≠ w₀ }) ≠ w₁ := fun h ↦ by
        have : wa = w₁.1 := congrArg Subtype.val h
        rcases hu with rfl | rfl; exact hno_cross.1 (this ▸ hwa_adj); exact hno_cross.2.2.1 (this ▸ hwa_adj)
      simp only [hne1, ↓reduceIte]; rcases hu with rfl | rfl; exact Or.inl hwa_adj; exact Or.inr hwa_adj
    have hB_H : H.adj x wB := by
      rw [bicBoth_adj_iff hdegW x wB]; simp only [x, ite_true]
      have hne1 : (wB : { w // w ≠ w₀ }) ≠ w₁ := fun h ↦ by
        have : wb = w₁.1 := congrArg Subtype.val h
        rcases hu with rfl | rfl; exact hno_cross.1 (this ▸ hwb_adj); exact hno_cross.2.2.1 (this ▸ hwb_adj)
      simp only [hne1, ↓reduceIte]; rcases hu with rfl | rfl; exact Or.inl hwb_adj; exact Or.inr hwb_adj
    exact ⟨wA, wB, fun h ↦ hwab (congrArg (fun z : {w : {w : W // w ≠ w₀} // w ≠ w₂} ↦ z.1.1) h),
      hA_H, hwa_adj, hB_H, hwb_adj⟩
  have hw_side : ∀ w : {w : W // w ≠ w₀}, (w = w₁ ∨ w = w₂) →
      ∃ uA uB : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}, uA ≠ uB ∧ H.adj uA y ∧ G.adj uA.1.1 w.1 ∧ H.adj uB y ∧ G.adj uB.1.1 w.1 := by
    intro w hw
    have hGd := isBrace_dual hGbr
    have hbr := hGd.2 {w.1} (Finset.singleton_nonempty w.1) (by simp; rw [← hGbr.1]; omega)
    simp only [Finset.card_singleton] at hbr
    let S : Finset U := (nbrU G.dual {w.1}).erase u₀
    have hS : 2 ≤ S.card := by
      have hge := Finset.pred_card_le_card_erase (a := u₀) (s := nbrU G.dual {w.1})
      change 2 ≤ ((nbrU G.dual {w.1}).erase u₀).card
      change 1 + 2 ≤ (nbrU G.dual {w.1}).card at hbr
      omega
    obtain ⟨ua, hua, ub, hub, huab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hua_ne0 : ua ≠ u₀ := (Finset.mem_erase.mp hua).1
    have hub_ne0 : ub ≠ u₀ := (Finset.mem_erase.mp hub).1
    have hua_adj : G.adj ua w.1 := by
      have := (Finset.mem_filter.mp (Finset.mem_erase.mp hua).2).2
      rcases this with ⟨w', hw', hadj'⟩; rw [Finset.mem_singleton.mp hw'] at hadj'; exact hadj'
    have hub_adj : G.adj ub w.1 := by
      have := (Finset.mem_filter.mp (Finset.mem_erase.mp hub).2).2
      rcases this with ⟨w', hw', hadj'⟩; rw [Finset.mem_singleton.mp hw'] at hadj'; exact hadj'
    have hua_ne2 : ua ≠ u₂ := fun h ↦ by
      rcases hw with rfl | rfl
      · exact hno_cross.2.2.1 (h ▸ hua_adj)
      · exact hno_cross.2.2.2 (h ▸ hua_adj)
    have hub_ne2 : ub ≠ u₂ := fun h ↦ by
      rcases hw with rfl | rfl
      · exact hno_cross.2.2.1 (h ▸ hub_adj)
      · exact hno_cross.2.2.2 (h ▸ hub_adj)
    let uA : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨ua, hua_ne2⟩, fun h ↦ hua_ne0 (congrArg Subtype.val h)⟩
    let uB : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨ub, hub_ne2⟩, fun h ↦ hub_ne0 (congrArg Subtype.val h)⟩
    have hA_H : H.adj uA y := by
      rw [bicBoth_adj_iff hdegW uA y]; simp only [y, ite_true]
      have hne1 : uA.1.1 ≠ u₁ := fun h ↦ by
        rcases hw with rfl | rfl; exact hno_cross.1 (h ▸ hua_adj); exact hno_cross.2.1 (h ▸ hua_adj)
      simp only [hne1, ↓reduceIte]; rcases hw with rfl | rfl; exact Or.inl hua_adj; exact Or.inr hua_adj
    have hB_H : H.adj uB y := by
      rw [bicBoth_adj_iff hdegW uB y]; simp only [y, ite_true]
      have hne1 : uB.1.1 ≠ u₁ := fun h ↦ by
        rcases hw with rfl | rfl; exact hno_cross.1 (h ▸ hub_adj); exact hno_cross.2.1 (h ▸ hub_adj)
      simp only [hne1, ↓reduceIte]; rcases hw with rfl | rfl; exact Or.inl hub_adj; exact Or.inr hub_adj
    exact ⟨uA, uB, fun h ↦ huab (congrArg (fun z : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ z.1.1) h),
      hA_H, hua_adj, hB_H, hub_adj⟩
  exact ⟨hu_side u₁ (Or.inl rfl), hu_side u₂ (Or.inr rfl), hw_side w₁ (Or.inl rfl), hw_side w₂ (Or.inr rfl)⟩


/-- Helper: construct `H35aConfig` from ANY 3-fan where `P0 = (uA, wA)`, `P1 = (uB, wA)`, `P2 = (uA, wB)`. -/
private def h35a_of_AA_BA_AB
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (uA uB : U) (huAB : (uA = u₁ ∧ uB = u₂) ∨ (uA = u₂ ∧ uB = u₁))
    (wA wB : W) (hwAB : (wA = w₁.1 ∧ wB = w₂.1) ∨ (wA = w₂.1 ∧ wB = w₁.1))
    (F : ThreeFan (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂)
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩)
    (h0x : G.adj uA (F.pm ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩).1.1)
    (h0y : G.adj (F.pm.symm ⟨w₁, hdegU.1⟩).1.1 wA)
    (h1x : G.adj uB (F.pm (F.P1.head F.hP1_ne)).1.1) (h1y : G.adj (F.P1.getLast F.hP1_ne).1.1 wA)
    (h2x : G.adj uA (F.pm (F.P2.head F.hP2_ne)).1.1) (h2y : G.adj (F.P2.getLast F.hP2_ne).1.1 wB) :
    H35aConfig G u₀ u₁ u₂ w₀ hu₀ w₁ w₂ hdegW hdegU :=
  { uA := uB, uB := uA,
    huAB := by rcases huAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩,
    wA := wA, wB := wB, hwAB := hwAB,
    F := F, hTx := h0x, hTy := h0y, hAx := h1x, hAy := h1y, hBx := h2x, hBy := h2y }

/-- Helper: construct `H35aConfig` from `P0 = (uA, wB)`, `P1 = (uA, wA)`, `P2 = (uB, wA)` via `threeFan_swap_P0_P1`. -/
private lemma h35a_of_AB_AA_BA
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (uA uB : U) (huAB : (uA = u₁ ∧ uB = u₂) ∨ (uA = u₂ ∧ uB = u₁))
    (wA wB : W) (hwAB : (wA = w₁.1 ∧ wB = w₂.1) ∨ (wA = w₂.1 ∧ wB = w₁.1))
    (F : ThreeFan (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂)
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩)
    (h0x : G.adj uA (F.pm ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩).1.1)
    (h0y : G.adj (F.pm.symm ⟨w₁, hdegU.1⟩).1.1 wB)
    (h1x : G.adj uA (F.pm (F.P1.head F.hP1_ne)).1.1) (h1y : G.adj (F.P1.getLast F.hP1_ne).1.1 wA)
    (h2x : G.adj uB (F.pm (F.P2.head F.hP2_ne)).1.1) (h2y : G.adj (F.P2.getLast F.hP2_ne).1.1 wA) :
    Nonempty (H35aConfig G u₀ u₁ u₂ w₀ hu₀ w₁ w₂ hdegW hdegU) := by
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  obtain ⟨pm', hpm'_adj, hpm'_out, hpm'_x, hpm'_sy, hxy', hP0', hP1', hP1'_ne, hP1'_hd, hP1'_last,
    hP0'_av, hP1'_av, h01', _⟩ :=
    threeFan_swap_P0_P1 F.pm F.hpm F.hxy F.P0 F.P1 F.hP0 F.hP1 F.hP1_ne F.hP0_av F.hP1_av F.h01
  have hP2_eq : ∀ u ∈ F.P2, pm' u = F.pm u := fun u hu ↦
    hpm'_out u (F.hP2_av u hu).1 (F.hP2_av u hu).2 (fun h ↦ F.h02 u h hu) (fun h ↦ F.h12 u h hu)
  let F' : ThreeFan H x y :=
    { pm := pm', hpm := hpm'_adj, hxy := hxy',
      P0 := F.P1.dropLast.reverse, P1 := F.P2, P2 := (F.pm.symm y :: F.P0).reverse,
      hP0 := hP0', hP1 := altChain_congr_pm F.hP2 hP2_eq, hP2 := hP1',
      hP1_ne := F.hP2_ne, hP2_ne := hP1'_ne,
      hP0_av := hP0'_av,
      hP1_av := fun u hu ↦ ⟨(F.hP2_av u hu).1, by rw [hpm'_sy]; exact fun h ↦ F.h12 _ (List.getLast_mem F.hP1_ne) (h ▸ hu)⟩,
      hP2_av := hP1'_av,
      h01 := fun u h0 h2 ↦ F.h12 u (List.dropLast_subset F.P1 (List.mem_reverse.mp h0)) h2,
      h02 := h01',
      h12 := fun u h2 h1 ↦ by
        rcases List.mem_cons.mp (List.mem_reverse.mp h1) with rfl | h0
        · exact (F.hP2_av _ h2).2 rfl
        · exact F.h02 u h0 h2 }
  exact ⟨h35a_of_AA_BA_AB hdegW hdegU uA uB huAB wA wB hwAB F'
    (by change G.adj uA (pm' x).1.1; rw [hpm'_x]; exact h1x)
    (by change G.adj (pm'.symm y).1.1 wA; rw [hpm'_sy]; exact h1y)
    (by change G.adj uB (pm' (F.P2.head F.hP2_ne)).1.1; rw [hP2_eq _ (List.head_mem F.hP2_ne)]; exact h2x)
    h2y
    (by change G.adj uA (pm' ((F.pm.symm y :: F.P0).reverse.head hP1'_ne)).1.1; rw [hP1'_hd]; exact h0x)
    (by change G.adj ((F.pm.symm y :: F.P0).reverse.getLast hP1'_ne).1.1 wB; rw [hP1'_last]; exact h0y)⟩

/-- Helper: Case 4 (`P0 = (uA, wB)`, `P1 = (uB, wA)`, `P2 = (uB, wA)`) -> either `H35aConfig` or `WellFittedFourFan`. -/
private lemma exists_H35a_or_fourFan_of_case4
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (hnonadj : ¬(bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩)
    (uA uB : U) (huAB : (uA = u₁ ∧ uB = u₂) ∨ (uA = u₂ ∧ uB = u₁))
    (wA wB : W) (hwAB : (wA = w₁.1 ∧ wB = w₂.1) ∨ (wA = w₂.1 ∧ wB = w₁.1))
    (huA_2 : ∃ w1 w2 : {w : {w : W // w ≠ w₀} // w ≠ w₂}, w1 ≠ w2 ∧
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ w1 ∧ G.adj uA w1.1.1 ∧
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ w2 ∧ G.adj uA w2.1.1)
    (F : ThreeFan (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂)
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩)
    (h0x : G.adj uA (F.pm ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩).1.1)
    (h0y : G.adj (F.pm.symm ⟨w₁, hdegU.1⟩).1.1 wB)
    (h1x : G.adj uB (F.pm (F.P1.head F.hP1_ne)).1.1) (h1y : G.adj (F.P1.getLast F.hP1_ne).1.1 wA)
    (h2x : G.adj uB (F.pm (F.P2.head F.hP2_ne)).1.1) (h2y : G.adj (F.P2.getLast F.hP2_ne).1.1 wA) :
    Nonempty (H35aConfig G u₀ u₁ u₂ w₀ hu₀ w₁ w₂ hdegW hdegU) ∨
    Nonempty (WellFittedFourFan (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂)
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩) := by
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  -- Pick a uA-edge w_new ≠ F.pm x!
  obtain ⟨wa, wb, hwab, hwa_H, hwa_G, hwb_H, hwb_G⟩ := huA_2
  obtain ⟨w_new, hw_ne_x, hw_H, hw_G⟩ : ∃ w_new, w_new ≠ F.pm x ∧ H.adj x w_new ∧ G.adj uA w_new.1.1 := by
    by_cases h : wa = F.pm x
    · exact ⟨wb, fun h' ↦ hwab (h.trans h'.symm), hwb_H, hwb_G⟩
    · exact ⟨wa, h, hwa_H, hwa_G⟩
  have hw_ne_y : w_new ≠ y := fun h ↦ hnonadj (by simpa [x, y, H, h] using hw_H)
  -- Helper: given any ThreeFan F1 with (uA, wB), (uB, wA), (uB, wA) and a uA-ear Qe to P1 -> H35a!
  have hFromEarP1 : ∀ (F1 : ThreeFan H x y),
      G.adj uA (F1.pm x).1.1 → G.adj (F1.pm.symm y).1.1 wB →
      G.adj uB (F1.pm (F1.P1.head F1.hP1_ne)).1.1 → G.adj (F1.P1.getLast F1.hP1_ne).1.1 wA →
      G.adj uB (F1.pm (F1.P2.head F1.hP2_ne)).1.1 → G.adj (F1.P2.getLast F1.hP2_ne).1.1 wA →
      ∀ (iz : ℕ) (hiz : iz < F1.P1.length) (Qe : List _),
        AltChain H F1.pm x (F1.pm (F1.P1[iz]'hiz)) Qe →
        ((Qe = [] → G.adj uA (F1.pm (F1.P1[iz]'hiz)).1.1) ∧ (∀ hne : Qe ≠ [], G.adj uA (F1.pm (Qe.head hne)).1.1)) →
        (∀ u ∈ Qe, u ≠ x ∧ u ≠ F1.pm.symm y ∧ u ∉ F1.P0 ∧ u ∉ F1.P1 ∧ u ∉ F1.P2) →
        Nonempty (H35aConfig G u₀ u₁ u₂ w₀ hu₀ w₁ w₂ hdegW hdegU) := by
    intro F1 f0x f0y _ f1y f2x f2y iz hiz Qe hQe hQec hQe_av
    obtain ⟨F2, hpm2, hP02, hP22, _, hhd0, hhdne, hlast2⟩ := threeFan_replace_P1_x F1 iz hiz Qe hQe hQe_av
    have h1x' : G.adj uA (F2.pm (F2.P1.head F2.hP1_ne)).1.1 := by
      rw [hpm2]
      by_cases hQ0 : Qe = []
      · rw [hhd0 hQ0]; exact hQec.1 hQ0
      · rw [hhdne hQ0]; exact hQec.2 hQ0
    have h2x' : G.adj uB (F2.pm (F2.P2.head F2.hP2_ne)).1.1 := by
      have : F2.P2.head F2.hP2_ne = F1.P2.head F1.hP2_ne := by simp [hP22]
      rw [hpm2, this]; exact f2x
    have h2y' : G.adj (F2.P2.getLast F2.hP2_ne).1.1 wA := by
      have : F2.P2.getLast F2.hP2_ne = F1.P2.getLast F1.hP2_ne := by simp [hP22]
      rw [this]; exact f2y
    exact h35a_of_AB_AA_BA hdegW hdegU uA uB huAB wA wB hwAB F2
      (hpm2.symm ▸ f0x) (hpm2.symm ▸ f0y) h1x' (hlast2.symm ▸ f1y) h2x' h2y'
  -- Helper: given ThreeFan F1 with (uA, wB), (uB, wA), (uB, wA), uA-ear Q' to P0[iz'], and L from P0[ia] (iz' ≤ ia) to P1[it] -> H35a!
  have hFromBridgeP1 : ∀ (F1 : ThreeFan H x y),
      G.adj uA (F1.pm x).1.1 → G.adj (F1.pm.symm y).1.1 wB →
      G.adj (F1.P1.getLast F1.hP1_ne).1.1 wA →
      G.adj uB (F1.pm (F1.P2.head F1.hP2_ne)).1.1 → G.adj (F1.P2.getLast F1.hP2_ne).1.1 wA →
      ∀ (iz' ia : ℕ) (hiz' : iz' < F1.P0.length) (hia : ia < F1.P0.length) (hle : iz' ≤ ia)
        (Q' L : List _) (t : _) (ht : t ∈ F1.P1),
        AltChain H F1.pm x (F1.pm (F1.P0[iz']'hiz')) Q' →
        ((Q' = [] → G.adj uA (F1.pm (F1.P0[iz']'hiz')).1.1) ∧ (∀ hne : Q' ≠ [], G.adj uA (F1.pm (Q'.head hne)).1.1)) →
        (∀ u ∈ Q', u ≠ x ∧ u ≠ F1.pm.symm y ∧ u ∉ F1.P0 ∧ u ∉ F1.P1 ∧ u ∉ F1.P2) →
        AltChain H F1.pm (F1.P0[ia]'hia) (F1.pm t) L →
        (∀ u ∈ L, u ≠ x ∧ u ≠ F1.pm.symm y ∧ u ∉ F1.P0 ∧ u ∉ F1.P1 ∧ u ∉ F1.P2 ∧ u ∉ Q') →
        Nonempty (H35aConfig G u₀ u₁ u₂ w₀ hu₀ w₁ w₂ hdegW hdegU) := by
    intro F1 f0x f0y f1y f2x f2y iz' ia hiz' hia hle Q' L t ht hQ' hQ'c hQ'_av hL hL_av
    obtain ⟨_, hP1_drop⟩ := altChain_split F1.hP1 ht
    let P_ear := L ++ t :: F1.P1.drop (F1.P1.idxOf t + 1)
    have ht_not_drop : t ∉ F1.P1.drop (F1.P1.idxOf t + 1) := by
      intro h
      have hnd := F1.hP1.nodup
      rw [← List.take_append_drop (F1.P1.idxOf t + 1) F1.P1, List.nodup_append] at hnd
      have hm1 : t ∈ F1.P1.take (F1.P1.idxOf t + 1) :=
        List.mem_iff_getElem.mpr ⟨F1.P1.idxOf t, by simp [List.length_take_of_le (Nat.succ_le_of_lt (List.idxOf_lt_length_of_mem ht))],
          by rw [List.getElem_take, List.getElem_idxOf]⟩
      exact hnd.2.2 t hm1 t h rfl
    have hP_ear : AltChain H F1.pm (F1.P0[ia]'hia) y P_ear :=
      altChain_append_mid hL (by convert hP1_drop) (fun h ↦ (hL_av t h).2.2.2.1 ht) ht_not_drop
        (fun u hu hd ↦ (hL_av u hu).2.2.2.1 (List.mem_of_mem_drop hd))
    have hP_ear_ne : P_ear ≠ [] := by simp [P_ear]
    have hP_ear_sub : ∀ u ∈ P_ear, u ∈ L ∨ u ∈ F1.P1 := fun u hu ↦ by
      rcases List.mem_append.mp hu with h1 | h2
      · exact Or.inl h1
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · exact Or.inr ht
        · exact Or.inr (List.mem_of_mem_drop h2')
    have hP_ear_last : P_ear.getLast hP_ear_ne = F1.P1.getLast F1.hP1_ne := by
      dsimp [P_ear]
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      have hdrop_eq : t :: F1.P1.drop (F1.P1.idxOf t + 1) = F1.P1.drop (F1.P1.idxOf t) := by
        rw [List.drop_eq_getElem_cons (List.idxOf_lt_length_of_mem ht), List.getElem_idxOf]
      have hd_ne : F1.P1.drop (F1.P1.idxOf t) ≠ [] := by rw [← hdrop_eq]; simp
      have : (t :: F1.P1.drop (F1.P1.idxOf t + 1)).getLast (List.cons_ne_nil _ _) =
          (F1.P1.drop (F1.P1.idxOf t)).getLast hd_ne := by simp [hdrop_eq]
      rw [this, List.getLast_eq_getElem, List.getLast_eq_getElem, List.getElem_drop]
      have hlt_t := List.idxOf_lt_length_of_mem ht; congr 1; simp; omega
    have hP_ear_av : ∀ u ∈ P_ear, u ≠ x ∧ u ≠ F1.pm.symm y ∧ u ∉ F1.P0 := fun u hu ↦ by
      rcases hP_ear_sub u hu with h | h
      · exact ⟨(hL_av u h).1, (hL_av u h).2.1, (hL_av u h).2.2.1⟩
      · exact ⟨(F1.hP1_av u h).1, (F1.hP1_av u h).2, fun h0 ↦ F1.h01 u h0 h⟩
    obtain ⟨pm'', hpm''_adj, hpm''_out, hpm''_x, hxy'', _, hsy_ne, hP0'', hP0''_av, hbonus⟩ :=
      threeFan_flip_Cy F1.pm F1.hpm F1.hxy F1.P0 P_ear ia hia F1.hP0 hP_ear F1.hP0_av hP_ear_av
    obtain ⟨hP3'', hP3''_ne, hP3''_av, hP3''_A_hd⟩ := hbonus Q' iz' hle hQ' (fun u hu ↦
      ⟨(hQ'_av u hu).1, (hQ'_av u hu).2.1, (hQ'_av u hu).2.2.1, fun hp ↦ by
        rcases hP_ear_sub u hp with h | h
        · exact (hL_av u h).2.2.2.2.2 hu
        · exact (hQ'_av u hu).2.2.2.1 h⟩)
    let w := F1.P0[ia]'hia
    let P0'' := if P_ear = [] then F1.P0.drop (ia + 1) else P_ear.dropLast.reverse ++ w :: F1.P0.drop (ia + 1)
    let P3'' := Q' ++ (F1.pm.symm y :: F1.P0.take iz').reverse
    have hP0''_sub : ∀ u ∈ P0'', u ∈ F1.P0 ∨ u ∈ L ∨ u ∈ F1.P1 := fun u hu ↦ by
      simp only [P0'', hP_ear_ne, ite_false, List.mem_append, List.mem_cons, List.mem_reverse] at hu
      rcases hu with h1 | rfl | h2
      · rcases hP_ear_sub u (List.dropLast_subset P_ear h1) with hl | h1'
        · exact Or.inr (Or.inl hl)
        · exact Or.inr (Or.inr h1')
      · exact Or.inl (List.getElem_mem hia)
      · exact Or.inl (List.mem_of_mem_drop h2)
    have hP2_eq : ∀ u ∈ F1.P2, pm'' u = F1.pm u := fun u hu ↦
      hpm''_out u (F1.hP2_av u hu).2 (fun h ↦ F1.h02 u (List.mem_of_mem_take h) hu) (fun hp ↦ by
        rcases hP_ear_sub u hp with hl | h1'
        · exact (hL_av u hl).2.2.2.2.1 hu
        · exact F1.h12 u h1' hu)
    have hsy_eq : pm''.symm y = F1.P1.getLast F1.hP1_ne := (hsy_ne hP_ear_ne).trans hP_ear_last
    let F2 : ThreeFan H x y :=
      { pm := pm'', hpm := hpm''_adj, hxy := hxy'', P0 := P0'', P1 := F1.P2, P2 := P3'',
        hP0 := hP0'', hP1 := altChain_congr_pm F1.hP2 hP2_eq, hP2 := hP3'',
        hP1_ne := F1.hP2_ne, hP2_ne := hP3''_ne,
        hP0_av := hP0''_av,
        hP1_av := fun u hu ↦ ⟨(F1.hP2_av u hu).1, by rw [hsy_eq]; exact fun h ↦ F1.h12 _ (List.getLast_mem F1.hP1_ne) (h ▸ hu)⟩,
        hP2_av := fun u hu ↦ ⟨(hP3''_av u hu).1, (hP3''_av u hu).2.1⟩,
        h01 := fun u h0 h2 ↦ by
          rcases hP0''_sub u h0 with h | h | h
          · exact F1.h02 u h h2
          · exact (hL_av u h).2.2.2.2.1 h2
          · exact F1.h12 u h h2,
        h02 := fun u h0 h3 ↦ (hP3''_av u h3).2.2 h0,
        h12 := fun u h2 h3 ↦ by
          rcases List.mem_append.mp h3 with hq | ha
          · exact (hQ'_av u hq).2.2.2.2 h2
          · rcases List.mem_cons.mp (List.mem_reverse.mp ha) with rfl | ht'
            · exact (F1.hP2_av _ h2).2 rfl
            · exact F1.h02 u (List.mem_of_mem_take ht') h2 }
    have hP3''_hd : G.adj uA (pm'' (P3''.head hP3''_ne)).1.1 := by
      by_cases hQ0 : Q' = []
      · have hhd : P3''.head hP3''_ne = (F1.pm.symm y :: F1.P0.take iz').reverse.head (by simp) := by
          simp [P3'', hQ0]
        rw [hhd, hP3''_A_hd]; exact hQ'c.1 hQ0
      · have hQpos : 0 < Q'.length := List.length_pos_iff_ne_nil.mpr hQ0
        have hhd : P3''.head hP3''_ne = Q'.head hQ0 := by
          rw [List.head_eq_getElem_zero]; dsimp [P3'']; rw [List.getElem_append_left hQpos, List.head_eq_getElem_zero]
        rw [hhd, hpm''_out _ (hQ'_av _ (List.head_mem hQ0)).2.1
          (fun ht' ↦ (hQ'_av _ (List.head_mem hQ0)).2.2.1 (List.mem_of_mem_take ht'))
          (fun hp ↦ by
            rcases hP_ear_sub _ hp with hl | h1'
            · exact (hL_av _ hl).2.2.2.2.2 (List.head_mem hQ0)
            · exact (hQ'_av _ (List.head_mem hQ0)).2.2.2.1 h1')]
        exact hQ'c.2 hQ0
    have hP3''_last : P3''.getLast hP3''_ne = F1.pm.symm y := by
      dsimp [P3'']; rw [List.getLast_append_of_ne_nil _ (by simp)]; simp
    exact ⟨h35a_of_AA_BA_AB hdegW hdegU uA uB huAB wA wB hwAB F2
      (by change G.adj uA (pm'' x).1.1; rw [hpm''_x]; exact f0x)
      (by change G.adj (pm''.symm y).1.1 wA; rw [hsy_eq]; exact f1y)
      (by change G.adj uB (pm'' (F1.P2.head F1.hP2_ne)).1.1; rw [hP2_eq _ (List.head_mem F1.hP2_ne)]; exact f2x)
      f2y hP3''_hd (by rw [hP3''_last]; exact f0y)⟩
  -- Now call threeFan_add_x with w_new!
  rcases threeFan_add_x hHbr F.pm F.hpm F.hxy F.P0 F.P1 F.P2 F.hP0 F.hP1 F.hP1_ne F.hP2 F.hP2_ne
      F.hP0_av F.hP1_av F.hP2_av F.h01 F.h02 F.h12 w_new hw_H hw_ne_x hw_ne_y with
      ⟨iz, hiz, Q, hQ, hQ0, hQhd, hQ_av⟩ | ⟨iz, hiz, Q, hQ, hQ0, hQhd, hQ_av⟩ |
      ⟨iz, hiz, Q, hQ, hQ0, hQhd, hQ_av⟩ | h4f
  · -- Hits P0 -> call threeFan_ear_out_of_P0!
    have hQc : (Q = [] → G.adj uA (F.pm (F.P0[iz]'hiz)).1.1) ∧ (∀ hne : Q ≠ [], G.adj uA (F.pm (Q.head hne)).1.1) :=
      ⟨fun h ↦ by rw [← hQ0 h, F.pm.apply_symm_apply]; exact hw_G,
       fun h ↦ by rw [hQhd h, F.pm.apply_symm_apply]; exact hw_G⟩
    rcases threeFan_ear_out_of_P0 hHbr (fun w ↦ G.adj uA w.1.1) F.P1 F.P2 [] F.hP1_ne F.hP2_ne F.h12
        iz F.pm F.hpm F.hxy F.P0 Q hiz F.hP0 F.hP1 F.hP2
        (fun u hu ↦ ⟨(F.hP0_av u hu).1, (F.hP0_av u hu).2, F.h01 u hu, F.h02 u hu, by simp⟩)
        F.hP1_av F.hP2_av (fun _ h ↦ by simp at h) h0x hQ hQc
        (fun u hu ↦ ⟨(hQ_av u hu).1, (hQ_av u hu).2.1, (hQ_av u hu).2.2.1, (hQ_av u hu).2.2.2.1, (hQ_av u hu).2.2.2.2, by simp⟩) with
        h4f | ⟨pm', P0', Q', iz', hiz', hpm'_adj, hpm'_rest, hpm'_sy, hxy', hc', hP0', hP0'_av', hQ', hQ'c, hQ'_av', t, ht, hEsc⟩
    · exact Or.inr h4f
    · let F1 : ThreeFan H x y :=
        { pm := pm', hpm := hpm'_adj, hxy := hxy', P0 := P0', P1 := F.P1, P2 := F.P2,
          hP0 := hP0',
          hP1 := altChain_congr_pm F.hP1 (fun u hu ↦ hpm'_rest u (by simp [hu])),
          hP2 := altChain_congr_pm F.hP2 (fun u hu ↦ hpm'_rest u (by simp [hu])),
          hP1_ne := F.hP1_ne, hP2_ne := F.hP2_ne,
          hP0_av := fun u hu ↦ ⟨(hP0'_av' u hu).1, (hP0'_av' u hu).2.1⟩,
          hP1_av := fun u hu ↦ ⟨(F.hP1_av u hu).1, hpm'_sy.symm ▸ (F.hP1_av u hu).2⟩,
          hP2_av := fun u hu ↦ ⟨(F.hP2_av u hu).1, hpm'_sy.symm ▸ (F.hP2_av u hu).2⟩,
          h01 := fun u h0 h1 ↦ (hP0'_av' u h0).2.2.1 h1,
          h02 := fun u h0 h2 ↦ (hP0'_av' u h0).2.2.2.1 h2,
          h12 := F.h12 }
      have hf1x : G.adj uB (F1.pm (F1.P1.head F1.hP1_ne)).1.1 := by
        change G.adj uB (pm' (F.P1.head F.hP1_ne)).1.1
        rw [hpm'_rest _ (by simp [List.head_mem F.hP1_ne])]; exact h1x
      have hf2x : G.adj uB (F1.pm (F1.P2.head F1.hP2_ne)).1.1 := by
        change G.adj uB (pm' (F.P2.head F.hP2_ne)).1.1
        rw [hpm'_rest _ (by simp [List.head_mem F.hP2_ne])]; exact h2x
      rcases ht with ht1 | ht2 | htB
      · rcases hEsc with ⟨Qe, hQe, hQec, hQe_av⟩ | ⟨ia, hia, hle, L, hL, hL_av⟩
        · obtain ⟨it, hit, hteq⟩ := List.mem_iff_getElem.mp ht1
          exact Or.inl (hFromEarP1 F1 hc' (hpm'_sy.symm ▸ h0y) hf1x h1y hf2x h2y it hit Qe (hteq ▸ hQe)
            (hteq ▸ hQec) (fun u hu ↦ ⟨(hQe_av u hu).1, (hQe_av u hu).2.1, (hQe_av u hu).2.2.1, (hQe_av u hu).2.2.2.1, (hQe_av u hu).2.2.2.2.1⟩))
        · exact Or.inl (hFromBridgeP1 F1 hc' (hpm'_sy.symm ▸ h0y) h1y hf2x h2y iz' ia hiz' hia hle Q' L t ht1
            hQ' hQ'c (fun u hu ↦ ⟨(hQ'_av' u hu).1, (hQ'_av' u hu).2.1, (hQ'_av' u hu).2.2.1, (hQ'_av' u hu).2.2.2.1, (hQ'_av' u hu).2.2.2.2.1⟩)
            hL (fun u hu ↦ ⟨(hL_av u hu).1, (hL_av u hu).2.1, (hL_av u hu).2.2.1, (hL_av u hu).2.2.2.1, (hL_av u hu).2.2.2.2.1, (hL_av u hu).2.2.2.2.2.2⟩))
      · rcases hEsc with ⟨Qe, hQe, hQec, hQe_av⟩ | ⟨ia, hia, hle, L, hL, hL_av⟩
        · obtain ⟨it, hit, hteq⟩ := List.mem_iff_getElem.mp ht2
          exact Or.inl (hFromEarP1 F1.swap12 hc' (hpm'_sy.symm ▸ h0y) hf2x h2y hf1x h1y it hit Qe (hteq ▸ hQe)
            (hteq ▸ hQec) (fun u hu ↦ ⟨(hQe_av u hu).1, (hQe_av u hu).2.1, (hQe_av u hu).2.2.1, (hQe_av u hu).2.2.2.2.1, (hQe_av u hu).2.2.2.1⟩))
        · exact Or.inl (hFromBridgeP1 F1.swap12 hc' (hpm'_sy.symm ▸ h0y) h2y hf1x h1y iz' ia hiz' hia hle Q' L t ht2
            hQ' hQ'c (fun u hu ↦ ⟨(hQ'_av' u hu).1, (hQ'_av' u hu).2.1, (hQ'_av' u hu).2.2.1, (hQ'_av' u hu).2.2.2.2.1, (hQ'_av' u hu).2.2.2.1⟩)
            hL (fun u hu ↦ ⟨(hL_av u hu).1, (hL_av u hu).2.1, (hL_av u hu).2.2.1, (hL_av u hu).2.2.2.2.1, (hL_av u hu).2.2.2.1, (hL_av u hu).2.2.2.2.2.2⟩))
      · simp at htB
  · -- Hits P1 -> replace P1 -> H35a!
    exact Or.inl (hFromEarP1 F h0x h0y h1x h1y h2x h2y iz hiz Q hQ
      ⟨fun h ↦ by rw [← hQ0 h, F.pm.apply_symm_apply]; exact hw_G,
       fun h ↦ by rw [hQhd h, F.pm.apply_symm_apply]; exact hw_G⟩ hQ_av)
  · -- Hits P2 -> swap12 and replace P1 -> H35a!
    exact Or.inl (hFromEarP1 F.swap12 h0x h0y h2x h2y h1x h1y iz hiz Q hQ
      ⟨fun h ↦ by dsimp only [ThreeFan.swap12]; rw [← hQ0 h, F.pm.apply_symm_apply]; exact hw_G,
       fun h ↦ by dsimp only [ThreeFan.swap12]; rw [hQhd h, F.pm.apply_symm_apply]; exact hw_G⟩
      (fun u hu ↦ ⟨(hQ_av u hu).1, (hQ_av u hu).2.1, (hQ_av u hu).2.2.1, (hQ_av u hu).2.2.2.2, (hQ_av u hu).2.2.2.1⟩))
  · exact Or.inr h4f

/-- **Existence of `H35a` or `WellFittedFourFan`:**
In any bicBoth brace `H` with `¬ H.adj x y` and `5 ≤ |U|`, `H` contains either an `H35aConfig`
or a `WellFittedFourFan H x y`. -/
theorem exists_H35a_or_fourFan
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (h4 : 4 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
    (hnonadj : ¬(bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩) :
    Nonempty (H35aConfig G u₀ u₁ u₂ w₀ hu₀ w₁ w₂ hdegW hdegU) ∨
    Nonempty (WellFittedFourFan (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂)
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩) := by
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  obtain ⟨hu1_2, hu2_2, hw1_2, hw2_2⟩ := bicBoth_two_edges_each_color h5 hGbr hdegW hdegU hnonadj
  have hcX_cov : ∀ w : {w : {w : W // w ≠ w₀} // w ≠ w₂}, H.adj x w → G.adj u₁ w.1.1 ∨ G.adj u₂ w.1.1 := by
    intro w hw
    have hxw : w.1 ≠ w₁ := fun h ↦ hnonadj (by have hwy : w = y := Subtype.ext h; subst hwy; exact hw)
    have h1 := (bicBoth_adj_iff hdegW x w).mp hw
    simpa [x, hxw] using h1
  have hcY_cov : ∀ u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}, H.adj u y → G.adj u.1.1 w₁.1 ∨ G.adj u.1.1 w₂.1 := by
    intro u hu
    have huy : u.1.1 ≠ u₁ := fun h ↦ hnonadj (by have hux : u = x := Subtype.ext (Subtype.ext h); subst hux; exact hu)
    have h1 := (bicBoth_adj_iff hdegW u y).mp hu
    simpa [y, huy] using h1
  -- Step 1: Start from exists_wellFitted_threeFan
  obtain ⟨K0⟩ := exists_wellFitted_threeFan hHbr h4 x y
  let F0 : ThreeFan H x y := ThreeFan.ofWellFitted hnonadj K0
  -- Step 2: Ensure BOTH u₁ and u₂ appear at x!
  have hBothX : Nonempty (WellFittedFourFan H x y) ∨
      ∃ F : ThreeFan H x y,
        (G.adj u₁ (F.pm x).1.1 ∨ G.adj u₁ (F.pm (F.P1.head F.hP1_ne)).1.1 ∨ G.adj u₁ (F.pm (F.P2.head F.hP2_ne)).1.1) ∧
        (G.adj u₂ (F.pm x).1.1 ∨ G.adj u₂ (F.pm (F.P1.head F.hP1_ne)).1.1 ∨ G.adj u₂ (F.pm (F.P2.head F.hP2_ne)).1.1) := by
    have hadd : ∀ (F : ThreeFan H x y) (u_need u_have : U),
        (G.adj u_have (F.pm x).1.1 ∧ G.adj u_have (F.pm (F.P1.head F.hP1_ne)).1.1 ∧ G.adj u_have (F.pm (F.P2.head F.hP2_ne)).1.1) →
        (∃ w_new, H.adj x w_new ∧ G.adj u_need w_new.1.1 ∧ w_new ≠ F.pm x) →
        Nonempty (WellFittedFourFan H x y) ∨
        ∃ F' : ThreeFan H x y,
          (G.adj u_need (F'.pm x).1.1 ∨ G.adj u_need (F'.pm (F'.P1.head F'.hP1_ne)).1.1 ∨ G.adj u_need (F'.pm (F'.P2.head F'.hP2_ne)).1.1) ∧
          (G.adj u_have (F'.pm x).1.1 ∨ G.adj u_have (F'.pm (F'.P1.head F'.hP1_ne)).1.1 ∨ G.adj u_have (F'.pm (F'.P2.head F'.hP2_ne)).1.1) := by
      intro F u_need u_have ⟨h0, h1, h2⟩ ⟨w_new, hwH, hwG, hw_nex⟩
      have hw_ney : w_new ≠ y := fun h ↦ hnonadj (by simpa [x, y, H, h] using hwH)
      rcases threeFan_add_x hHbr F.pm F.hpm F.hxy F.P0 F.P1 F.P2 F.hP0 F.hP1 F.hP1_ne F.hP2 F.hP2_ne
          F.hP0_av F.hP1_av F.hP2_av F.h01 F.h02 F.h12 w_new hwH hw_nex hw_ney with
          ⟨iz, hiz, Q, hQ, hQ0, hQhd, hQ_av⟩ | ⟨iz, hiz, Q, hQ, hQ0, hQhd, hQ_av⟩ |
          ⟨iz, hiz, Q, hQ, hQ0, hQhd, hQ_av⟩ | h4f
      · obtain ⟨pm', hpm'_adj, hpm'_out, hpm'_sy, hxy', hpm'_x0, hpm'_xne, hP0', hP0'_av, _, _⟩ :=
          threeFan_flip_Cx F.pm F.hpm F.hxy F.P0 Q iz hiz F.hP0 hQ F.hP0_av
            (fun u hu ↦ ⟨(hQ_av u hu).1, (hQ_av u hu).2.1, (hQ_av u hu).2.2.1⟩)
        have hP1_eq : ∀ u ∈ F.P1, pm' u = F.pm u := fun u hu ↦
          hpm'_out u (F.hP1_av u hu).1 (fun h ↦ (hQ_av u h).2.2.2.1 hu) (fun h ↦ F.h01 u (List.mem_of_mem_drop h) hu)
        have hP2_eq : ∀ u ∈ F.P2, pm' u = F.pm u := fun u hu ↦
          hpm'_out u (F.hP2_av u hu).1 (fun h ↦ (hQ_av u h).2.2.2.2 hu) (fun h ↦ F.h02 u (List.mem_of_mem_drop h) hu)
        let F' : ThreeFan H x y :=
          { pm := pm', hpm := hpm'_adj, hxy := hxy', P0 := F.P0.take iz ++ Q.reverse, P1 := F.P1, P2 := F.P2,
            hP0 := hP0', hP1 := altChain_congr_pm F.hP1 hP1_eq, hP2 := altChain_congr_pm F.hP2 hP2_eq,
            hP1_ne := F.hP1_ne, hP2_ne := F.hP2_ne,
            hP0_av := hP0'_av,
            hP1_av := fun u hu ↦ ⟨(F.hP1_av u hu).1, hpm'_sy.symm ▸ (F.hP1_av u hu).2⟩,
            hP2_av := fun u hu ↦ ⟨(F.hP2_av u hu).1, hpm'_sy.symm ▸ (F.hP2_av u hu).2⟩,
            h01 := fun u h0' h1' ↦ by
              rcases List.mem_append.mp h0' with ht | hq
              · exact F.h01 u (List.mem_of_mem_take ht) h1'
              · exact (hQ_av u (List.mem_reverse.mp hq)).2.2.2.1 h1',
            h02 := fun u h0' h2' ↦ by
              rcases List.mem_append.mp h0' with ht | hq
              · exact F.h02 u (List.mem_of_mem_take ht) h2'
              · exact (hQ_av u (List.mem_reverse.mp hq)).2.2.2.2 h2',
            h12 := F.h12 }
        right; refine ⟨F', Or.inl ?_, Or.inr (Or.inl ?_)⟩
        · change G.adj u_need (pm' x).1.1
          by_cases hQnil : Q = []
          · rw [hpm'_x0 hQnil, ← hQ0 hQnil, F.pm.apply_symm_apply]; exact hwG
          · rw [hpm'_xne hQnil, hQhd hQnil, F.pm.apply_symm_apply]; exact hwG
        · change G.adj u_have (pm' (F.P1.head F.hP1_ne)).1.1
          rw [hP1_eq _ (List.head_mem F.hP1_ne)]; exact h1
      · obtain ⟨F', hpm', _, _, _, hhd0, hhdne, _⟩ := threeFan_replace_P1_x F iz hiz Q hQ hQ_av
        right; refine ⟨F', Or.inr (Or.inl ?_), Or.inl (hpm'.symm ▸ h0)⟩
        rw [hpm']
        by_cases hQnil : Q = []
        · rw [hhd0 hQnil, ← hQ0 hQnil, F.pm.apply_symm_apply]; exact hwG
        · rw [hhdne hQnil, hQhd hQnil, F.pm.apply_symm_apply]; exact hwG
      · obtain ⟨F', hpm', _, _, _, hhd0, hhdne, _⟩ := threeFan_replace_P1_x F.swap12 iz hiz Q hQ
          (fun u hu ↦ ⟨(hQ_av u hu).1, (hQ_av u hu).2.1, (hQ_av u hu).2.2.1, (hQ_av u hu).2.2.2.2, (hQ_av u hu).2.2.2.1⟩)
        right; refine ⟨F', Or.inr (Or.inl ?_), Or.inl (hpm'.symm ▸ h0)⟩
        rw [hpm']; dsimp only [ThreeFan.swap12]
        by_cases hQnil : Q = []
        · rw [hhd0 hQnil]; dsimp only [ThreeFan.swap12]; rw [← hQ0 hQnil, F.pm.apply_symm_apply]; exact hwG
        · rw [hhdne hQnil, hQhd hQnil, F.pm.apply_symm_apply]; exact hwG
      · exact Or.inl h4f
    by_cases h1 : G.adj u₁ (F0.pm x).1.1 ∨ G.adj u₁ (F0.pm (F0.P1.head F0.hP1_ne)).1.1 ∨ G.adj u₁ (F0.pm (F0.P2.head F0.hP2_ne)).1.1
    · by_cases h2 : G.adj u₂ (F0.pm x).1.1 ∨ G.adj u₂ (F0.pm (F0.P1.head F0.hP1_ne)).1.1 ∨ G.adj u₂ (F0.pm (F0.P2.head F0.hP2_ne)).1.1
      · exact Or.inr ⟨F0, h1, h2⟩
      · push Not at h2
        have h0_1 : G.adj u₁ (F0.pm x).1.1 := (hcX_cov _ (F0.hpm x)).resolve_right h2.1
        have h1_1 : G.adj u₁ (F0.pm (F0.P1.head F0.hP1_ne)).1.1 :=
          (hcX_cov _ (by rw [List.head_eq_getElem_zero]; exact F0.hP1.head_adj (List.length_pos_iff_ne_nil.mpr F0.hP1_ne))).resolve_right h2.2.1
        have h2_1 : G.adj u₁ (F0.pm (F0.P2.head F0.hP2_ne)).1.1 :=
          (hcX_cov _ (by rw [List.head_eq_getElem_zero]; exact F0.hP2.head_adj (List.length_pos_iff_ne_nil.mpr F0.hP2_ne))).resolve_right h2.2.2
        obtain ⟨wa, _, _, hwaH, hwaG, _, _⟩ := hu2_2
        rcases hadd F0 u₂ u₁ ⟨h0_1, h1_1, h2_1⟩ ⟨wa, hwaH, hwaG, fun h ↦ h2.1 (h ▸ hwaG)⟩ with h4f | ⟨F', h2', h1'⟩
        · exact Or.inl h4f
        · exact Or.inr ⟨F', h1', h2'⟩
    · push Not at h1
      have h0_2 : G.adj u₂ (F0.pm x).1.1 := (hcX_cov _ (F0.hpm x)).resolve_left h1.1
      have h1_2 : G.adj u₂ (F0.pm (F0.P1.head F0.hP1_ne)).1.1 :=
        (hcX_cov _ (by rw [List.head_eq_getElem_zero]; exact F0.hP1.head_adj (List.length_pos_iff_ne_nil.mpr F0.hP1_ne))).resolve_left h1.2.1
      have h2_2 : G.adj u₂ (F0.pm (F0.P2.head F0.hP2_ne)).1.1 :=
        (hcX_cov _ (by rw [List.head_eq_getElem_zero]; exact F0.hP2.head_adj (List.length_pos_iff_ne_nil.mpr F0.hP2_ne))).resolve_left h1.2.2
      obtain ⟨wa, _, _, hwaH, hwaG, _, _⟩ := hu1_2
      exact hadd F0 u₁ u₂ ⟨h0_2, h1_2, h2_2⟩ ⟨wa, hwaH, hwaG, fun h ↦ h1.1 (h ▸ hwaG)⟩
  rcases hBothX with h4f | ⟨F1, hF1_u1, hF1_u2⟩
  · exact Or.inr h4f
  -- Step 3: Ensure BOTH w₁ and w₂ appear at y WITHOUT changing any of the 3 x-edges!
  have hBothXY : Nonempty (WellFittedFourFan H x y) ∨
      ∃ F : ThreeFan H x y,
        (G.adj u₁ (F.pm x).1.1 ∨ G.adj u₁ (F.pm (F.P1.head F.hP1_ne)).1.1 ∨ G.adj u₁ (F.pm (F.P2.head F.hP2_ne)).1.1) ∧
        (G.adj u₂ (F.pm x).1.1 ∨ G.adj u₂ (F.pm (F.P1.head F.hP1_ne)).1.1 ∨ G.adj u₂ (F.pm (F.P2.head F.hP2_ne)).1.1) ∧
        (G.adj (F.pm.symm y).1.1 w₁.1 ∨ G.adj (F.P1.getLast F.hP1_ne).1.1 w₁.1 ∨ G.adj (F.P2.getLast F.hP2_ne).1.1 w₁.1) ∧
        (G.adj (F.pm.symm y).1.1 w₂.1 ∨ G.adj (F.P1.getLast F.hP1_ne).1.1 w₂.1 ∨ G.adj (F.P2.getLast F.hP2_ne).1.1 w₂.1) := by
    have haddY : ∀ (w_need w_have : W),
        (G.adj (F1.pm.symm y).1.1 w_have ∧ G.adj (F1.P1.getLast F1.hP1_ne).1.1 w_have ∧ G.adj (F1.P2.getLast F1.hP2_ne).1.1 w_have) →
        (∃ u_new, H.adj u_new y ∧ G.adj u_new.1.1 w_need ∧ u_new ≠ F1.pm.symm y) →
        Nonempty (WellFittedFourFan H x y) ∨
        ∃ F' : ThreeFan H x y,
          (G.adj u₁ (F'.pm x).1.1 ∨ G.adj u₁ (F'.pm (F'.P1.head F'.hP1_ne)).1.1 ∨ G.adj u₁ (F'.pm (F'.P2.head F'.hP2_ne)).1.1) ∧
          (G.adj u₂ (F'.pm x).1.1 ∨ G.adj u₂ (F'.pm (F'.P1.head F'.hP1_ne)).1.1 ∨ G.adj u₂ (F'.pm (F'.P2.head F'.hP2_ne)).1.1) ∧
          (G.adj (F'.pm.symm y).1.1 w_need ∨ G.adj (F'.P1.getLast F'.hP1_ne).1.1 w_need ∨ G.adj (F'.P2.getLast F'.hP2_ne).1.1 w_need) ∧
          (G.adj (F'.pm.symm y).1.1 w_have ∨ G.adj (F'.P1.getLast F'.hP1_ne).1.1 w_have ∨ G.adj (F'.P2.getLast F'.hP2_ne).1.1 w_have) := by
      intro w_need w_have ⟨h0, h1, h2⟩ ⟨u_new, huH, huG, hu_ney⟩
      have hu_nex : u_new ≠ x := fun h ↦ hnonadj (by simpa [x, y, H, h] using huH)
      rcases threeFan_add_y hHbr F1.pm F1.hpm F1.hxy F1.P0 F1.P1 F1.P2 F1.hP0 F1.hP1 F1.hP1_ne F1.hP2 F1.hP2_ne
          F1.hP0_av F1.hP1_av F1.hP2_av F1.h01 F1.h02 F1.h12 u_new huH hu_ney hu_nex with
          ⟨iw, hiw, P, hP, hP0, hPlast, hP_av⟩ | ⟨iw, hiw, P, hP, hP0, hPlast, hP_av⟩ |
          ⟨iw, hiw, P, hP, hP0, hPlast, hP_av⟩ | h4f
      · obtain ⟨pm', hpm'_adj, hpm'_out, hpm'_x, hxy', hsy0, hsyne, hP0', hP0'_av, _⟩ :=
          threeFan_flip_Cy F1.pm F1.hpm F1.hxy F1.P0 P iw hiw F1.hP0 hP F1.hP0_av
            (fun u hu ↦ ⟨(hP_av u hu).1, (hP_av u hu).2.1, (hP_av u hu).2.2.1⟩)
        let w := F1.P0[iw]'hiw
        let P0' := if P = [] then F1.P0.drop (iw + 1) else P.dropLast.reverse ++ w :: F1.P0.drop (iw + 1)
        have hP0'_sub : ∀ u ∈ P0', u ∈ F1.P0 ∨ u ∈ P := fun u hu ↦ by
          by_cases hPnil : P = []
          · simp [P0', hPnil] at hu; exact Or.inl (List.mem_of_mem_drop hu)
          · simp only [P0', hPnil, ite_false, List.mem_append, List.mem_cons, List.mem_reverse] at hu
            rcases hu with h1' | rfl | h2'
            · exact Or.inr (List.dropLast_subset P h1')
            · exact Or.inl (List.getElem_mem hiw)
            · exact Or.inl (List.mem_of_mem_drop h2')
        have hP1_eq : ∀ u ∈ F1.P1, pm' u = F1.pm u := fun u hu ↦
          hpm'_out u (F1.hP1_av u hu).2 (fun h ↦ F1.h01 u (List.mem_of_mem_take h) hu) (fun h ↦ (hP_av u h).2.2.2.1 hu)
        have hP2_eq : ∀ u ∈ F1.P2, pm' u = F1.pm u := fun u hu ↦
          hpm'_out u (F1.hP2_av u hu).2 (fun h ↦ F1.h02 u (List.mem_of_mem_take h) hu) (fun h ↦ (hP_av u h).2.2.2.2 hu)
        have hsy_sub : pm'.symm y ∈ F1.P0 ∨ pm'.symm y ∈ P := by
          by_cases hPnil : P = []
          · rw [hsy0 hPnil]; exact Or.inl (List.getElem_mem hiw)
          · rw [hsyne hPnil]; exact Or.inr (List.getLast_mem hPnil)
        let F' : ThreeFan H x y :=
          { pm := pm', hpm := hpm'_adj, hxy := hxy', P0 := P0', P1 := F1.P1, P2 := F1.P2,
            hP0 := hP0', hP1 := altChain_congr_pm F1.hP1 hP1_eq, hP2 := altChain_congr_pm F1.hP2 hP2_eq,
            hP1_ne := F1.hP1_ne, hP2_ne := F1.hP2_ne,
            hP0_av := hP0'_av,
            hP1_av := fun u hu ↦ ⟨(F1.hP1_av u hu).1, fun h ↦ by
              rcases hsy_sub with h0' | hp; exact F1.h01 _ h0' (h ▸ hu); exact (hP_av _ hp).2.2.2.1 (h ▸ hu)⟩,
            hP2_av := fun u hu ↦ ⟨(F1.hP2_av u hu).1, fun h ↦ by
              rcases hsy_sub with h0' | hp; exact F1.h02 _ h0' (h ▸ hu); exact (hP_av _ hp).2.2.2.2 (h ▸ hu)⟩,
            h01 := fun u h0' h1' ↦ by rcases hP0'_sub u h0' with h | h; exact F1.h01 u h h1'; exact (hP_av u h).2.2.2.1 h1',
            h02 := fun u h0' h2' ↦ by rcases hP0'_sub u h0' with h | h; exact F1.h02 u h h2'; exact (hP_av u h).2.2.2.2 h2',
            h12 := F1.h12 }
        right
        refine ⟨F', ?_, ?_, Or.inl ?_, Or.inr (Or.inl h1)⟩
        · change G.adj u₁ (pm' x).1.1 ∨ G.adj u₁ (pm' (F1.P1.head F1.hP1_ne)).1.1 ∨ G.adj u₁ (pm' (F1.P2.head F1.hP2_ne)).1.1
          rw [hpm'_x, hP1_eq _ (List.head_mem F1.hP1_ne), hP2_eq _ (List.head_mem F1.hP2_ne)]; exact hF1_u1
        · change G.adj u₂ (pm' x).1.1 ∨ G.adj u₂ (pm' (F1.P1.head F1.hP1_ne)).1.1 ∨ G.adj u₂ (pm' (F1.P2.head F1.hP2_ne)).1.1
          rw [hpm'_x, hP1_eq _ (List.head_mem F1.hP1_ne), hP2_eq _ (List.head_mem F1.hP2_ne)]; exact hF1_u2
        · change G.adj (pm'.symm y).1.1 w_need
          by_cases hPnil : P = []
          · rw [hsy0 hPnil, ← hP0 hPnil]; exact huG
          · rw [hsyne hPnil, hPlast hPnil]; exact huG
      · obtain ⟨F', hpm', _, hP2', _, hhd', hlast0, hlastne⟩ := threeFan_replace_P1_y F1 iw hiw P hP hP_av
        have hP2_hd : F'.P2.head F'.hP2_ne = F1.P2.head F1.hP2_ne := by simp [hP2']
        right
        refine ⟨F', by rw [hpm', hhd', hP2_hd]; exact hF1_u1, by rw [hpm', hhd', hP2_hd]; exact hF1_u2, Or.inr (Or.inl ?_), Or.inl (hpm'.symm ▸ h0)⟩
        by_cases hPnil : P = []
        · rw [hlast0 hPnil, ← hP0 hPnil]; exact huG
        · rw [hlastne hPnil, hPlast hPnil]; exact huG
      · obtain ⟨F', hpm', _, hP2', _, hhd', hlast0, hlastne⟩ := threeFan_replace_P1_y F1.swap12 iw hiw P hP
          (fun u hu ↦ ⟨(hP_av u hu).1, (hP_av u hu).2.1, (hP_av u hu).2.2.1, (hP_av u hu).2.2.2.2, (hP_av u hu).2.2.2.1⟩)
        have hP2_hd : F'.P2.head F'.hP2_ne = F1.P1.head F1.hP1_ne := by simp [hP2', ThreeFan.swap12]
        right
        refine ⟨F', ?_, ?_, Or.inr (Or.inl ?_), Or.inl (hpm'.symm ▸ h0)⟩
        · rw [hpm', hhd', hP2_hd]; rcases hF1_u1 with a | b | c; exact Or.inl a; exact Or.inr (Or.inr b); exact Or.inr (Or.inl c)
        · rw [hpm', hhd', hP2_hd]; rcases hF1_u2 with a | b | c; exact Or.inl a; exact Or.inr (Or.inr b); exact Or.inr (Or.inl c)
        · by_cases hPnil : P = []
          · rw [hlast0 hPnil]; dsimp only [ThreeFan.swap12]; rw [← hP0 hPnil]; exact huG
          · rw [hlastne hPnil, hPlast hPnil]; exact huG
      · exact Or.inl h4f
    by_cases hw1 : G.adj (F1.pm.symm y).1.1 w₁.1 ∨ G.adj (F1.P1.getLast F1.hP1_ne).1.1 w₁.1 ∨ G.adj (F1.P2.getLast F1.hP2_ne).1.1 w₁.1
    · by_cases hw2 : G.adj (F1.pm.symm y).1.1 w₂.1 ∨ G.adj (F1.P1.getLast F1.hP1_ne).1.1 w₂.1 ∨ G.adj (F1.P2.getLast F1.hP2_ne).1.1 w₂.1
      · exact Or.inr ⟨F1, hF1_u1, hF1_u2, hw1, hw2⟩
      · push Not at hw2
        have h0_1 : G.adj (F1.pm.symm y).1.1 w₁.1 := (hcY_cov _ (by have h := F1.hpm (F1.pm.symm y); rw [F1.pm.apply_symm_apply] at h; exact h)).resolve_right hw2.1
        have h1_1 : G.adj (F1.P1.getLast F1.hP1_ne).1.1 w₁.1 :=
          (hcY_cov _ (by rw [List.getLast_eq_getElem]; exact F1.hP1.last_adj (List.length_pos_iff_ne_nil.mpr F1.hP1_ne))).resolve_right hw2.2.1
        have h2_1 : G.adj (F1.P2.getLast F1.hP2_ne).1.1 w₁.1 :=
          (hcY_cov _ (by rw [List.getLast_eq_getElem]; exact F1.hP2.last_adj (List.length_pos_iff_ne_nil.mpr F1.hP2_ne))).resolve_right hw2.2.2
        obtain ⟨ua, _, _, huaH, huaG, _, _⟩ := hw2_2
        rcases haddY w₂.1 w₁.1 ⟨h0_1, h1_1, h2_1⟩ ⟨ua, huaH, huaG, fun h ↦ hw2.1 (h ▸ huaG)⟩ with h4f | ⟨F', a, b, c, d⟩
        · exact Or.inl h4f
        · exact Or.inr ⟨F', a, b, d, c⟩
    · push Not at hw1
      have h0_2 : G.adj (F1.pm.symm y).1.1 w₂.1 := (hcY_cov _ (by have h := F1.hpm (F1.pm.symm y); rw [F1.pm.apply_symm_apply] at h; exact h)).resolve_left hw1.1
      have h1_2 : G.adj (F1.P1.getLast F1.hP1_ne).1.1 w₂.1 :=
        (hcY_cov _ (by rw [List.getLast_eq_getElem]; exact F1.hP1.last_adj (List.length_pos_iff_ne_nil.mpr F1.hP1_ne))).resolve_left hw1.2.1
      have h2_2 : G.adj (F1.P2.getLast F1.hP2_ne).1.1 w₂.1 :=
        (hcY_cov _ (by rw [List.getLast_eq_getElem]; exact F1.hP2.last_adj (List.length_pos_iff_ne_nil.mpr F1.hP2_ne))).resolve_left hw1.2.2
      obtain ⟨ua, _, _, huaH, huaG, _, _⟩ := hw1_2
      exact haddY w₁.1 w₂.1 ⟨h0_2, h1_2, h2_2⟩ ⟨ua, huaH, huaG, fun h ↦ hw1.1 (h ▸ huaG)⟩
  rcases hBothXY with h4f | ⟨F, hFu1, hFu2, hFw1, hFw2⟩
  · exact Or.inr h4f
  -- Step 4: Pick concrete colors (c0x, c1x, c2x) ∈ {u₁, u₂}³ and (c0y, c1y, c2y) ∈ {w₁, w₂}³ so both colors appear!
  have h0x_cov := hcX_cov _ (F.hpm x)
  have h1x_cov := hcX_cov (F.pm (F.P1.head F.hP1_ne)) (by rw [List.head_eq_getElem_zero]; exact F.hP1.head_adj (List.length_pos_iff_ne_nil.mpr F.hP1_ne))
  have h2x_cov := hcX_cov (F.pm (F.P2.head F.hP2_ne)) (by rw [List.head_eq_getElem_zero]; exact F.hP2.head_adj (List.length_pos_iff_ne_nil.mpr F.hP2_ne))
  have h0y_cov := hcY_cov (F.pm.symm y) (by have h := F.hpm (F.pm.symm y); rw [F.pm.apply_symm_apply] at h; exact h)
  have h1y_cov := hcY_cov (F.P1.getLast F.hP1_ne) (by rw [List.getLast_eq_getElem]; exact F.hP1.last_adj (List.length_pos_iff_ne_nil.mpr F.hP1_ne))
  have h2y_cov := hcY_cov (F.P2.getLast F.hP2_ne) (by rw [List.getLast_eq_getElem]; exact F.hP2.last_adj (List.length_pos_iff_ne_nil.mpr F.hP2_ne))
  -- Normalize: find a unique x-color uA (appears on ONE path) and majority x-color uB (appears on the OTHER TWO paths)!
  have hNormX : ∃ (F' : ThreeFan H x y) (uA uB : U) (wA wB : W),
      ((uA = u₁ ∧ uB = u₂) ∨ (uA = u₂ ∧ uB = u₁)) ∧
      ((wA = w₁.1 ∧ wB = w₂.1) ∨ (wA = w₂.1 ∧ wB = w₁.1)) ∧
      G.adj uA (F'.pm x).1.1 ∧ G.adj uB (F'.pm (F'.P1.head F'.hP1_ne)).1.1 ∧ G.adj uB (F'.pm (F'.P2.head F'.hP2_ne)).1.1 ∧
      (G.adj (F'.pm.symm y).1.1 wA ∨ G.adj (F'.P1.getLast F'.hP1_ne).1.1 wA ∨ G.adj (F'.P2.getLast F'.hP2_ne).1.1 wA) ∧
      (G.adj (F'.pm.symm y).1.1 wB ∨ G.adj (F'.P1.getLast F'.hP1_ne).1.1 wB ∨ G.adj (F'.P2.getLast F'.hP2_ne).1.1 wB) := by
    -- Helper: swap P0 and P1 preserving the set of y-edges!
    have hswap : ∀ (F0 : ThreeFan H x y) (uA uB : U),
        ((uA = u₁ ∧ uB = u₂) ∨ (uA = u₂ ∧ uB = u₁)) →
        G.adj uB (F0.pm x).1.1 → G.adj uA (F0.pm (F0.P1.head F0.hP1_ne)).1.1 → G.adj uB (F0.pm (F0.P2.head F0.hP2_ne)).1.1 →
        (G.adj (F0.pm.symm y).1.1 w₁.1 ∨ G.adj (F0.P1.getLast F0.hP1_ne).1.1 w₁.1 ∨ G.adj (F0.P2.getLast F0.hP2_ne).1.1 w₁.1) →
        (G.adj (F0.pm.symm y).1.1 w₂.1 ∨ G.adj (F0.P1.getLast F0.hP1_ne).1.1 w₂.1 ∨ G.adj (F0.P2.getLast F0.hP2_ne).1.1 w₂.1) →
        ∃ (F' : ThreeFan H x y),
          G.adj uA (F'.pm x).1.1 ∧ G.adj uB (F'.pm (F'.P1.head F'.hP1_ne)).1.1 ∧ G.adj uB (F'.pm (F'.P2.head F'.hP2_ne)).1.1 ∧
          (G.adj (F'.pm.symm y).1.1 w₁.1 ∨ G.adj (F'.P1.getLast F'.hP1_ne).1.1 w₁.1 ∨ G.adj (F'.P2.getLast F'.hP2_ne).1.1 w₁.1) ∧
          (G.adj (F'.pm.symm y).1.1 w₂.1 ∨ G.adj (F'.P1.getLast F'.hP1_ne).1.1 w₂.1 ∨ G.adj (F'.P2.getLast F'.hP2_ne).1.1 w₂.1) := by
      intro F0 uA uB _ h0 h1 h2 hy1 hy2
      obtain ⟨pm', hpm'_adj, hpm'_out, hpm'_x, hpm'_sy, hxy', hP0', hP1', hP1'_ne, hP1'_hd, hP1'_last, hP0'_av, hP1'_av, h01', _⟩ :=
        threeFan_swap_P0_P1 F0.pm F0.hpm F0.hxy F0.P0 F0.P1 F0.hP0 F0.hP1 F0.hP1_ne F0.hP0_av F0.hP1_av F0.h01
      have hP2_eq : ∀ u ∈ F0.P2, pm' u = F0.pm u := fun u hu ↦
        hpm'_out u (F0.hP2_av u hu).1 (F0.hP2_av u hu).2 (fun h ↦ F0.h02 u h hu) (fun h ↦ F0.h12 u h hu)
      let F' : ThreeFan H x y :=
        { pm := pm', hpm := hpm'_adj, hxy := hxy',
          P0 := F0.P1.dropLast.reverse, P1 := (F0.pm.symm y :: F0.P0).reverse, P2 := F0.P2,
          hP0 := hP0', hP1 := hP1', hP2 := altChain_congr_pm F0.hP2 hP2_eq,
          hP1_ne := hP1'_ne, hP2_ne := F0.hP2_ne,
          hP0_av := hP0'_av, hP1_av := hP1'_av,
          hP2_av := fun u hu ↦ ⟨(F0.hP2_av u hu).1, by rw [hpm'_sy]; exact fun h ↦ F0.h12 _ (List.getLast_mem F0.hP1_ne) (h ▸ hu)⟩,
          h01 := h01',
          h02 := fun u h0' h2' ↦ F0.h12 u (List.dropLast_subset F0.P1 (List.mem_reverse.mp h0')) h2',
          h12 := fun u h1' h2' ↦ by
            rcases List.mem_cons.mp (List.mem_reverse.mp h1') with rfl | h0'
            · exact (F0.hP2_av _ h2').2 rfl
            · exact F0.h02 u h0' h2' }
      refine ⟨F', by change G.adj uA (pm' x).1.1; rw [hpm'_x]; exact h1,
        by change G.adj uB (pm' ((F0.pm.symm y :: F0.P0).reverse.head hP1'_ne)).1.1; rw [hP1'_hd]; exact h0,
        by change G.adj uB (pm' (F0.P2.head F0.hP2_ne)).1.1; rw [hP2_eq _ (List.head_mem F0.hP2_ne)]; exact h2, ?_, ?_⟩
      · change G.adj (pm'.symm y).1.1 w₁.1 ∨ G.adj ((F0.pm.symm y :: F0.P0).reverse.getLast hP1'_ne).1.1 w₁.1 ∨ G.adj (F0.P2.getLast F0.hP2_ne).1.1 w₁.1
        rw [hpm'_sy, hP1'_last]; rcases hy1 with a | b | c; exact Or.inr (Or.inl a); exact Or.inl b; exact Or.inr (Or.inr c)
      · change G.adj (pm'.symm y).1.1 w₂.1 ∨ G.adj ((F0.pm.symm y :: F0.P0).reverse.getLast hP1'_ne).1.1 w₂.1 ∨ G.adj (F0.P2.getLast F0.hP2_ne).1.1 w₂.1
        rw [hpm'_sy, hP1'_last]; rcases hy2 with a | b | c; exact Or.inr (Or.inl a); exact Or.inl b; exact Or.inr (Or.inr c)
    -- Case split on which of P0, P1, P2 has u₁ and u₂!
    rcases h0x_cov with h0_1 | h0_2 <;> rcases h1x_cov with h1_1 | h1_2 <;> rcases h2x_cov with h2_1 | h2_2
    · -- All 3 have u₁; pick whichever has u₂ from hFu2!
      rcases hFu2 with h0_2 | h1_2 | h2_2
      · exact ⟨F, u₂, u₁, w₁.1, w₂.1, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, h0_2, h1_1, h2_1, hFw1, hFw2⟩
      · obtain ⟨F', a, b, c, d, e⟩ := hswap F u₂ u₁ (Or.inr ⟨rfl, rfl⟩) h0_1 h1_2 h2_1 hFw1 hFw2
        exact ⟨F', u₂, u₁, w₁.1, w₂.1, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, a, b, c, d, e⟩
      · obtain ⟨F', a, b, c, d, e⟩ := hswap F.swap12 u₂ u₁ (Or.inr ⟨rfl, rfl⟩) h0_1 h2_2 h1_1
          (by rcases hFw1 with x | y | z; exact Or.inl x; exact Or.inr (Or.inr y); exact Or.inr (Or.inl z))
          (by rcases hFw2 with x | y | z; exact Or.inl x; exact Or.inr (Or.inr y); exact Or.inr (Or.inl z))
        exact ⟨F', u₂, u₁, w₁.1, w₂.1, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, a, b, c, d, e⟩
    · obtain ⟨F', a, b, c, d, e⟩ := hswap F.swap12 u₂ u₁ (Or.inr ⟨rfl, rfl⟩) h0_1 h2_2 h1_1
        (by rcases hFw1 with x | y | z; exact Or.inl x; exact Or.inr (Or.inr y); exact Or.inr (Or.inl z))
        (by rcases hFw2 with x | y | z; exact Or.inl x; exact Or.inr (Or.inr y); exact Or.inr (Or.inl z))
      exact ⟨F', u₂, u₁, w₁.1, w₂.1, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, a, b, c, d, e⟩
    · obtain ⟨F', a, b, c, d, e⟩ := hswap F u₂ u₁ (Or.inr ⟨rfl, rfl⟩) h0_1 h1_2 h2_1 hFw1 hFw2
      exact ⟨F', u₂, u₁, w₁.1, w₂.1, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, a, b, c, d, e⟩
    · exact ⟨F, u₁, u₂, w₁.1, w₂.1, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, h0_1, h1_2, h2_2, hFw1, hFw2⟩
    · exact ⟨F, u₂, u₁, w₁.1, w₂.1, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, h0_2, h1_1, h2_1, hFw1, hFw2⟩
    · obtain ⟨F', a, b, c, d, e⟩ := hswap F u₁ u₂ (Or.inl ⟨rfl, rfl⟩) h0_2 h1_1 h2_2 hFw1 hFw2
      exact ⟨F', u₁, u₂, w₁.1, w₂.1, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, a, b, c, d, e⟩
    · obtain ⟨F', a, b, c, d, e⟩ := hswap F.swap12 u₁ u₂ (Or.inl ⟨rfl, rfl⟩) h0_2 h2_1 h1_2
        (by rcases hFw1 with x | y | z; exact Or.inl x; exact Or.inr (Or.inr y); exact Or.inr (Or.inl z))
        (by rcases hFw2 with x | y | z; exact Or.inl x; exact Or.inr (Or.inr y); exact Or.inr (Or.inl z))
      exact ⟨F', u₁, u₂, w₁.1, w₂.1, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, a, b, c, d, e⟩
    · -- All 3 have u₂; pick whichever has u₁ from hFu1!
      rcases hFu1 with h0_1 | h1_1 | h2_1
      · exact ⟨F, u₁, u₂, w₁.1, w₂.1, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, h0_1, h1_2, h2_2, hFw1, hFw2⟩
      · obtain ⟨F', a, b, c, d, e⟩ := hswap F u₁ u₂ (Or.inl ⟨rfl, rfl⟩) h0_2 h1_1 h2_2 hFw1 hFw2
        exact ⟨F', u₁, u₂, w₁.1, w₂.1, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, a, b, c, d, e⟩
      · obtain ⟨F', a, b, c, d, e⟩ := hswap F.swap12 u₁ u₂ (Or.inl ⟨rfl, rfl⟩) h0_2 h2_1 h1_2
          (by rcases hFw1 with x | y | z; exact Or.inl x; exact Or.inr (Or.inr y); exact Or.inr (Or.inl z))
          (by rcases hFw2 with x | y | z; exact Or.inl x; exact Or.inr (Or.inr y); exact Or.inr (Or.inl z))
        exact ⟨F', u₁, u₂, w₁.1, w₂.1, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, a, b, c, d, e⟩
  obtain ⟨Fn, uA, uB, wA, wB, huAB, hwAB, h0x, h1x, h2x, hyA, hyB⟩ := hNormX
  have huA_2 : ∃ w1 w2, w1 ≠ w2 ∧ H.adj x w1 ∧ G.adj uA w1.1.1 ∧ H.adj x w2 ∧ G.adj uA w2.1.1 := by
    rcases huAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu1_2; exact hu2_2
  have hcY_n : ∀ u, H.adj u y → G.adj u.1.1 wA ∨ G.adj u.1.1 wB := fun u hu ↦ by
    rcases hwAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcY_cov u hu
    · exact (hcY_cov u hu).symm
  have h0y_n := hcY_n (Fn.pm.symm y) (by have h := Fn.hpm (Fn.pm.symm y); rw [Fn.pm.apply_symm_apply] at h; exact h)
  have h1y_n := hcY_n (Fn.P1.getLast Fn.hP1_ne) (by rw [List.getLast_eq_getElem]; exact Fn.hP1.last_adj (List.length_pos_iff_ne_nil.mpr Fn.hP1_ne))
  have h2y_n := hcY_n (Fn.P2.getLast Fn.hP2_ne) (by rw [List.getLast_eq_getElem]; exact Fn.hP2.last_adj (List.length_pos_iff_ne_nil.mpr Fn.hP2_ne))
  -- Now Fn has P0: uA, P1: uB, P2: uB at x. Case split on y-colors!
  -- Helper for Case 1/2/3 (unique y-color on P1 or P2 -> swap -> H35a!):
  have hCase123 : ∀ (F' : ThreeFan H x y) (w1' w2' : W),
      ((w1' = w₁.1 ∧ w2' = w₂.1) ∨ (w1' = w₂.1 ∧ w2' = w₁.1)) →
      G.adj uA (F'.pm x).1.1 → G.adj uB (F'.pm (F'.P1.head F'.hP1_ne)).1.1 → G.adj uB (F'.pm (F'.P2.head F'.hP2_ne)).1.1 →
      G.adj (F'.pm.symm y).1.1 w1' → G.adj (F'.P1.getLast F'.hP1_ne).1.1 w1' → G.adj (F'.P2.getLast F'.hP2_ne).1.1 w2' →
      Nonempty (H35aConfig G u₀ u₁ u₂ w₀ hu₀ w₁ w₂ hdegW hdegU) := by
    intro F' w1' w2' hw' hx0 hx1 hx2 hy0 hy1 hy2
    -- P0 = (uA, w1'), P1 = (uB, w1'), P2 = (uB, w2') -> swap P0 ↔ P1!
    obtain ⟨pm', hpm'_adj, hpm'_out, hpm'_x, hpm'_sy, hxy', hP0', hP1', hP1'_ne, hP1'_hd, hP1'_last, hP0'_av, hP1'_av, h01', _⟩ :=
      threeFan_swap_P0_P1 F'.pm F'.hpm F'.hxy F'.P0 F'.P1 F'.hP0 F'.hP1 F'.hP1_ne F'.hP0_av F'.hP1_av F'.h01
    have hP2_eq : ∀ u ∈ F'.P2, pm' u = F'.pm u := fun u hu ↦
      hpm'_out u (F'.hP2_av u hu).1 (F'.hP2_av u hu).2 (fun h ↦ F'.h02 u h hu) (fun h ↦ F'.h12 u h hu)
    let F2 : ThreeFan H x y :=
      { pm := pm', hpm := hpm'_adj, hxy := hxy',
        P0 := F'.P1.dropLast.reverse, P1 := (F'.pm.symm y :: F'.P0).reverse, P2 := F'.P2,
        hP0 := hP0', hP1 := hP1', hP2 := altChain_congr_pm F'.hP2 hP2_eq,
        hP1_ne := hP1'_ne, hP2_ne := F'.hP2_ne,
        hP0_av := hP0'_av, hP1_av := hP1'_av,
        hP2_av := fun u hu ↦ ⟨(F'.hP2_av u hu).1, by rw [hpm'_sy]; exact fun h ↦ F'.h12 _ (List.getLast_mem F'.hP1_ne) (h ▸ hu)⟩,
        h01 := h01',
        h02 := fun u h0' h2' ↦ F'.h12 u (List.dropLast_subset F'.P1 (List.mem_reverse.mp h0')) h2',
        h12 := fun u h1' h2' ↦ by
          rcases List.mem_cons.mp (List.mem_reverse.mp h1') with rfl | h0'
          · exact (F'.hP2_av _ h2').2 rfl
          · exact F'.h02 u h0' h2' }
    exact ⟨{
      uA := uA, uB := uB, huAB := huAB, wA := w1', wB := w2', hwAB := hw', F := F2,
      hTx := by change G.adj uB (pm' x).1.1; rw [hpm'_x]; exact hx1,
      hTy := by change G.adj (pm'.symm y).1.1 w1'; rw [hpm'_sy]; exact hy1,
      hAx := by change G.adj uA (pm' ((F'.pm.symm y :: F'.P0).reverse.head hP1'_ne)).1.1; rw [hP1'_hd]; exact hx0,
      hAy := by change G.adj ((F'.pm.symm y :: F'.P0).reverse.getLast hP1'_ne).1.1 w1'; rw [hP1'_last]; exact hy0,
      hBx := by change G.adj uB (pm' (F'.P2.head F'.hP2_ne)).1.1; rw [hP2_eq _ (List.head_mem F'.hP2_ne)]; exact hx2,
      hBy := hy2 }⟩
  have hwAB_symm : (wB = w₁.1 ∧ wA = w₂.1) ∨ (wB = w₂.1 ∧ wA = w₁.1) := by
    rcases hwAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
  rcases h0y_n with h0A | h0B <;> rcases h1y_n with h1A | h1B <;> rcases h2y_n with h2A | h2B
  · rcases hyB with h0B | h1B | h2B
    · exact exists_H35a_or_fourFan_of_case4 hdegW hdegU hHbr hnonadj uA uB huAB wA wB hwAB huA_2 Fn h0x h0B h1x h1A h2x h2A
    · exact Or.inl (hCase123 Fn.swap12 wA wB hwAB h0x h2x h1x h0A h2A h1B)
    · exact Or.inl (hCase123 Fn wA wB hwAB h0x h1x h2x h0A h1A h2B)
  · exact Or.inl (hCase123 Fn wA wB hwAB h0x h1x h2x h0A h1A h2B)
  · exact Or.inl (hCase123 Fn.swap12 wA wB hwAB h0x h2x h1x h0A h2A h1B)
  · exact exists_H35a_or_fourFan_of_case4 hdegW hdegU hHbr hnonadj uA uB huAB wB wA hwAB_symm huA_2 Fn h0x h0A h1x h1B h2x h2B
  · exact exists_H35a_or_fourFan_of_case4 hdegW hdegU hHbr hnonadj uA uB huAB wA wB hwAB huA_2 Fn h0x h0B h1x h1A h2x h2A
  · exact Or.inl (hCase123 Fn.swap12 wB wA hwAB_symm h0x h2x h1x h0B h2B h1A)
  · exact Or.inl (hCase123 Fn wB wA hwAB_symm h0x h1x h2x h0B h1B h2A)
  · rcases hyA with h0A | h1A | h2A
    · exact exists_H35a_or_fourFan_of_case4 hdegW hdegU hHbr hnonadj uA uB huAB wB wA hwAB_symm huA_2 Fn h0x h0A h1x h1B h2x h2B
    · exact Or.inl (hCase123 Fn.swap12 wB wA hwAB_symm h0x h2x h1x h0B h2B h1A)
    · exact Or.inl (hCase123 Fn wB wA hwAB_symm h0x h1x h2x h0B h1B h2A)

end Case5GeneralPart20

end MathLean.Erdos151.D5.BicBoth

-- === Merged from hbicBoth_caseB_case5_part21.lean ===
/-!
# D5 hbicBoth Case B — Case 5 Part 21: Generalized Ears, hbicBoth_H35a_kill_of_genEars
-/


namespace MathLean.Erdos151.D5.BicBoth

open MathLean.Erdos151.C4
open MathLean.Erdos151.D1
open MathLean.Erdos151.D2
open MathLean.Erdos151.D3
open MathLean.Erdos151.D4
open MathLean.Erdos151.D5
open MathLean.Erdos151.D5.SphereMap
open MathLean.Erdos151.D5.CaseB2
open MathLean.Erdos151.D5.BicW
open MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.BicWCaseB

section Case5GeneralPart21

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- Flip the alternating cycle `x :: Q` backwards when `Q ≠ []` is an `AltChain H pm x (pm x) Q`.
Appends `Q.reverse` to `P0` while preserving `pm` everywhere outside `x :: Q`. -/
lemma threeFan_flip_Qx {H : BipGraph U W} (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    {x : U} {y : W} (hxy : pm x ≠ y)
    (P0 Q : List U) (hQ_ne : Q ≠ [])
    (hP0 : AltChain H pm (pm.symm y) (pm x) P0)
    (hQ : AltChain H pm x (pm x) Q)
    (hP0_av : ∀ u ∈ P0, u ≠ x ∧ u ≠ pm.symm y)
    (hQ_av : ∀ u ∈ Q, u ≠ x ∧ u ≠ pm.symm y ∧ u ∉ P0) :
    let P0' : List U := P0 ++ Q.reverse
    ∃ (pm' : U ≃ W),
      (∀ u, H.adj u (pm' u)) ∧
      (∀ u, u ≠ x → u ∉ Q → pm' u = pm u) ∧
      pm'.symm y = pm.symm y ∧
      pm' x = pm (Q.head hQ_ne) ∧
      pm' x ≠ y ∧
      AltChain H pm' (pm'.symm y) (pm' x) P0' ∧
      (∀ u ∈ P0', u ≠ x ∧ u ≠ pm'.symm y) := by
  let P0' : List U := P0 ++ Q.reverse
  let C : List U := x :: Q
  have hQ_pos : 0 < Q.length := List.length_pos_iff_ne_nil.mpr hQ_ne
  have hC_nd : C.Nodup := List.nodup_cons.mpr ⟨fun h ↦ (hQ_av x h).1 rfl, hQ.nodup⟩
  have hC_len : 2 ≤ C.length := by simp [C]; omega
  have hC_ne : C ≠ [] := by simp [C]
  have hC_adj : ∀ i (hi : i < C.length), H.adj (C[i]'hi) (pm (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))) := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      have hmod : (0 + 1) % C.length = 1 := Nat.mod_eq_of_lt (by simp [C]; omega)
      simp only [C, List.getElem_cons_zero, hmod, List.getElem_cons_succ]
      exact hQ.head_adj hQ_pos
    · have hj : i - 1 < Q.length := by simp [C] at hi; omega
      have h1 : C[i]'hi = Q[i - 1]'hj := by cases i with | zero => exact absurd rfl hi0 | succ k => rfl
      rw [h1]
      by_cases hlast : i - 1 + 1 < Q.length
      · have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt (by simp [C]; omega)
        have h2 : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = Q[i - 1 + 1]'hlast := by
          simp only [hmod, C]; rw [List.getElem_cons_succ]; congr 1; omega
        rw [h2]; exact hQ.mid_adj (i - 1) hlast
      · have hmod : (i + 1) % C.length = 0 := by
          have : i + 1 = C.length := by simp [C] at hi ⊢; omega
          rw [this, Nat.mod_self]
        have h2 : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = x := by simp only [hmod, C]; rfl
        rw [h2]; have heq : i - 1 = Q.length - 1 := by omega
        simpa [heq] using hQ.last_adj hQ_pos
  obtain ⟨hpm'_adj, hpm'_out, hpm'_C, _⟩ := altCycle_flip_backwards pm hpm C hC_nd hC_len hC_adj
  let pm' : U ≃ W := (cycPermList C hC_nd hC_ne).trans pm
  have hpm'_out' : ∀ u, u ≠ x → u ∉ Q → pm' u = pm u := fun u h1 h2 ↦
    hpm'_out u (by simp [C, h1, h2])
  have hpm'_sy_eq : pm' (pm.symm y) = y := by
    rw [hpm'_out' (pm.symm y) (fun h ↦ hxy (by rw [← h, pm.apply_symm_apply])) (fun h ↦ (hQ_av _ h).2.1 rfl), pm.apply_symm_apply]
  have hpm'_sy : pm'.symm y = pm.symm y := by apply pm'.injective; rw [pm'.apply_symm_apply, hpm'_sy_eq]
  have hpm'_x : pm' x = pm (Q.head hQ_ne) := by
    have h1 := hpm'_C 0 (by omega)
    have hmod : (0 + 1) % C.length = 1 := Nat.mod_eq_of_lt (by simp [C]; omega)
    have hC1 : C[(0 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = Q[0]'hQ_pos := by simp only [hmod, C]; rfl
    rw [hC1] at h1; simpa [C, pm', List.head_eq_getElem_zero] using h1
  have hxy' : pm' x ≠ y := by
    rw [hpm'_x]; intro h
    have : Q.head hQ_ne = pm.symm y := pm.injective (by rw [h, pm.apply_symm_apply])
    exact (hQ_av _ (List.head_mem hQ_ne)).2.1 this
  have hpm'_Q : ∀ k (hk : k + 1 < Q.length), pm' (Q[k]'(by omega)) = pm (Q[k + 1]'hk) := by
    intro k hk
    have h1 := hpm'_C (k + 1) (by simp [C]; omega)
    have hmod : (k + 1 + 1) % C.length = k + 2 := Nat.mod_eq_of_lt (by simp [C]; omega)
    have hCk : C[(k + 1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = Q[k + 1]'hk := by simp only [hmod, C]; rfl
    rw [hCk] at h1; simpa [C, pm'] using h1
  have hpm'_Q_last : pm' (Q[Q.length - 1]'(by omega)) = pm x := by
    have h1 := hpm'_C Q.length (by simp [C])
    have hmod : (Q.length + 1) % C.length = 0 := by
      have : Q.length + 1 = C.length := by simp [C]
      rw [this, Nat.mod_self]
    have hCl : C[Q.length]'(by simp [C]) = Q[Q.length - 1]'(by omega) := by
      have hq : Q.length = (Q.length - 1) + 1 := by omega
      simp only [C]; rw [show (x :: Q)[Q.length]'(by simp) = (x :: Q)[(Q.length - 1) + 1]'(by simp; omega) by congr 1]; rfl
    have hC0 : C[(Q.length + 1) % C.length]'(Nat.mod_lt _ (by omega)) = x := by simp only [hmod, C]; rfl
    rw [hCl, hC0] at h1; exact h1
  have hP0'_nd : P0'.Nodup := by
    rw [List.nodup_append]
    exact ⟨hP0.nodup, List.nodup_reverse.mpr hQ.nodup, fun u hu0 v hvQ h ↦ (hQ_av v (List.mem_reverse.mp hvQ)).2.2 (h ▸ hu0)⟩
  have hP0'_chain : AltChain H pm' (pm'.symm y) (pm' x) P0' := by
    refine ⟨hP0'_nd, fun hnil ↦ ?_, fun hpos ↦ ?_, fun i hi ↦ ?_, fun hpos ↦ ?_⟩
    · exfalso; have : P0'.length = 0 := by simp [hnil]
      simp [P0'] at this; exact hQ_ne this.2
    · rw [hpm'_sy]
      by_cases hP0_nil : P0 = []
      · have h0 : P0'[0]'hpos = Q[Q.length - 1]'(by omega) := by simp [P0', hP0_nil, List.getElem_reverse]
        rw [h0, hpm'_Q_last]; exact hP0.empty_adj (by simp [hP0_nil])
      · have hP0_pos : 0 < P0.length := List.length_pos_iff_ne_nil.mpr hP0_nil
        have h0 : P0'[0]'hpos = P0[0]'hP0_pos := by simp [P0', List.getElem_append_left hP0_pos]
        rw [h0, hpm'_out' _ (hP0_av _ (List.getElem_mem hP0_pos)).1 (fun h ↦ (hQ_av _ h).2.2 (List.getElem_mem hP0_pos))]
        exact hP0.head_adj hP0_pos
    · by_cases hi1 : i + 1 < P0.length
      · have h1 : P0'[i]'(by omega) = P0[i]'(by omega) := by simp [P0', List.getElem_append_left (by omega : i < P0.length)]
        have h2 : P0'[i + 1]'hi = P0[i + 1]'hi1 := by simp [P0', List.getElem_append_left hi1]
        rw [h1, h2, hpm'_out' _ (hP0_av _ (List.getElem_mem hi1)).1 (fun h ↦ (hQ_av _ h).2.2 (List.getElem_mem hi1))]
        exact hP0.mid_adj i hi1
      · by_cases hi2 : i < P0.length
        · have hi_eq : i = P0.length - 1 := by omega
          have h1 : P0'[i]'(by omega) = P0[P0.length - 1]'(by omega) := by
            simp only [P0', List.getElem_append_left hi2]; congr 1
          have h2 : P0'[i + 1]'hi = Q[Q.length - 1]'(by omega) := by
            simp only [P0', List.getElem_append_right (by omega : P0.length ≤ i + 1), List.getElem_reverse]
            congr 1; omega
          rw [h1, h2, hpm'_Q_last]; exact hP0.last_adj (by omega)
        · let j := i - P0.length
          have hj : j + 1 < Q.length := by simp [P0'] at hi; omega
          have h1 : P0'[i]'(by omega) = Q[Q.length - 1 - j]'(by omega) := by
            simp only [P0', List.getElem_append_right (by omega : P0.length ≤ i), List.getElem_reverse]
            congr 1
          have h2 : P0'[i + 1]'hi = Q[Q.length - 1 - (j + 1)]'(by omega) := by
            simp only [P0', List.getElem_append_right (by omega : P0.length ≤ i + 1), List.getElem_reverse]
            congr 1; omega
          rw [h1, h2, hpm'_Q (Q.length - 1 - (j + 1)) (by omega)]
          have heq : Q.length - 1 - (j + 1) + 1 = Q.length - 1 - j := by omega
          simpa [heq] using hpm (Q[Q.length - 1 - j]'(by omega))
    · have hl : P0'[P0'.length - 1]'(by omega) = Q[0]'hQ_pos := by
        simp only [P0', List.length_append, List.length_reverse]
        rw [List.getElem_append_right (by omega), List.getElem_reverse]
        congr 1; omega
      rw [hl, hpm'_x, List.head_eq_getElem_zero]; exact hpm (Q[0]'hQ_pos)
  refine ⟨pm', hpm'_adj, hpm'_out', hpm'_sy, hpm'_x, hxy', hP0'_chain, fun u hu ↦ ?_⟩
  rw [hpm'_sy]
  rcases List.mem_append.mp hu with h | h
  · exact hP0_av u h
  · exact ⟨(hQ_av u (List.mem_reverse.mp h)).1, (hQ_av u (List.mem_reverse.mp h)).2.1⟩

/-- Flip the alternating cycle `pm.symm y :: P` backwards when `P ≠ []` is an `AltChain H pm (pm.symm y) y P`.
Prepends `P.dropLast.reverse ++ [pm.symm y]` to `P0` while preserving `pm` everywhere outside `pm.symm y :: P`. -/
lemma threeFan_flip_Py {H : BipGraph U W} (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    {x : U} {y : W} (hxy : pm x ≠ y)
    (P0 P : List U) (hP_ne : P ≠ [])
    (hP0 : AltChain H pm (pm.symm y) (pm x) P0)
    (hP : AltChain H pm (pm.symm y) y P)
    (hP0_av : ∀ u ∈ P0, u ≠ x ∧ u ≠ pm.symm y)
    (hP_av : ∀ u ∈ P, u ≠ x ∧ u ≠ pm.symm y ∧ u ∉ P0) :
    let P0' : List U := P.dropLast.reverse ++ pm.symm y :: P0
    ∃ (pm' : U ≃ W),
      (∀ u, H.adj u (pm' u)) ∧
      (∀ u, u ≠ pm.symm y → u ∉ P → pm' u = pm u) ∧
      pm' x = pm x ∧
      pm'.symm y = P.getLast hP_ne ∧
      pm' x ≠ y ∧
      AltChain H pm' (pm'.symm y) (pm' x) P0' ∧
      (∀ u ∈ P0', u ≠ x ∧ u ≠ pm'.symm y) := by
  let P0' : List U := P.dropLast.reverse ++ pm.symm y :: P0
  let C : List U := pm.symm y :: P
  have hP_pos : 0 < P.length := List.length_pos_iff_ne_nil.mpr hP_ne
  have hC_nd : C.Nodup := List.nodup_cons.mpr ⟨fun h ↦ (hP_av _ h).2.1 rfl, hP.nodup⟩
  have hC_len : 2 ≤ C.length := by simp [C]; omega
  have hC_ne : C ≠ [] := by simp [C]
  have hC_adj : ∀ i (hi : i < C.length), H.adj (C[i]'hi) (pm (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))) := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      have hmod : (0 + 1) % C.length = 1 := Nat.mod_eq_of_lt (by simp [C]; omega)
      simp only [C, List.getElem_cons_zero, hmod, List.getElem_cons_succ]
      exact hP.head_adj hP_pos
    · have hj : i - 1 < P.length := by simp [C] at hi; omega
      have h1 : C[i]'hi = P[i - 1]'hj := by cases i with | zero => exact absurd rfl hi0 | succ k => rfl
      rw [h1]
      by_cases hlast : i - 1 + 1 < P.length
      · have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt (by simp [C]; omega)
        have h2 : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = P[i - 1 + 1]'hlast := by
          simp only [hmod, C]; rw [List.getElem_cons_succ]; congr 1; omega
        rw [h2]; exact hP.mid_adj (i - 1) hlast
      · have hmod : (i + 1) % C.length = 0 := by
          have : i + 1 = C.length := by simp [C] at hi ⊢; omega
          rw [this, Nat.mod_self]
        have h2 : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = pm.symm y := by simp only [hmod, C]; rfl
        rw [h2, pm.apply_symm_apply]; have heq : i - 1 = P.length - 1 := by omega
        simpa [heq] using hP.last_adj hP_pos
  obtain ⟨hpm'_adj, hpm'_out, hpm'_C, _⟩ := altCycle_flip_backwards pm hpm C hC_nd hC_len hC_adj
  let pm' : U ≃ W := (cycPermList C hC_nd hC_ne).trans pm
  have hpm'_out' : ∀ u, u ≠ pm.symm y → u ∉ P → pm' u = pm u := fun u h1 h2 ↦
    hpm'_out u (by simp [C, h1, h2])
  have hpm'_x : pm' x = pm x :=
    hpm'_out' x (fun h ↦ hxy (by rw [h, pm.apply_symm_apply])) (fun h ↦ (hP_av x h).1 rfl)
  have hpm'_P_last : pm' (P.getLast hP_ne) = y := by
    have h1 := hpm'_C P.length (by simp [C])
    have hmod : (P.length + 1) % C.length = 0 := by
      have : P.length + 1 = C.length := by simp [C]
      rw [this, Nat.mod_self]
    have hCl : C[P.length]'(by simp [C]) = P.getLast hP_ne := by
      rw [List.getLast_eq_getElem]; simp only [C]
      rw [show (pm.symm y :: P)[P.length]'(by simp) = (pm.symm y :: P)[(P.length - 1) + 1]'(by simp; omega) by congr 1; omega]; rfl
    have hC0 : C[(P.length + 1) % C.length]'(Nat.mod_lt _ (by omega)) = pm.symm y := by simp only [hmod, C]; rfl
    rw [hCl, hC0, pm.apply_symm_apply] at h1; exact h1
  have hpm'_sy : pm'.symm y = P.getLast hP_ne := by apply pm'.injective; rw [pm'.apply_symm_apply, hpm'_P_last]
  have hxy' : pm' x ≠ y := by rw [hpm'_x]; exact hxy
  have hpm'_sy0 : pm' (pm.symm y) = pm (P[0]'hP_pos) := by
    have h1 := hpm'_C 0 (by omega)
    have hmod : (0 + 1) % C.length = 1 := Nat.mod_eq_of_lt (by simp [C]; omega)
    have hC1 : C[(0 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = P[0]'hP_pos := by simp only [hmod, C]; rfl
    rw [hC1] at h1; simpa [C, pm'] using h1
  have hpm'_P : ∀ k (hk : k + 1 < P.length), pm' (P[k]'(by omega)) = pm (P[k + 1]'hk) := by
    intro k hk
    have h1 := hpm'_C (k + 1) (by simp [C]; omega)
    have hmod : (k + 1 + 1) % C.length = k + 2 := Nat.mod_eq_of_lt (by simp [C]; omega)
    have hCk : C[(k + 1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = P[k + 1]'hk := by simp only [hmod, C]; rfl
    rw [hCk] at h1; simpa [C, pm'] using h1
  have hdl_len : P.dropLast.length = P.length - 1 := by simp
  have hP0'_nd : P0'.Nodup := by
    rw [List.nodup_append]
    refine ⟨List.nodup_reverse.mpr (hP.nodup.sublist (List.dropLast_sublist P)),
      List.nodup_cons.mpr ⟨fun h ↦ (hP0_av _ h).2 rfl, hP0.nodup⟩, fun u hu1 v hv2 h ↦ ?_⟩
    subst h
    have huP : u ∈ P := List.dropLast_subset P (List.mem_reverse.mp hu1)
    rcases List.mem_cons.mp hv2 with rfl | hu0
    · exact (hP_av _ huP).2.1 rfl
    · exact (hP_av _ huP).2.2 hu0
  have hP0'_chain : AltChain H pm' (pm'.symm y) (pm' x) P0' := by
    refine ⟨hP0'_nd, fun hnil ↦ by simp [P0'] at hnil, fun hpos ↦ ?_, fun i hi ↦ ?_, fun hpos ↦ ?_⟩
    · rw [hpm'_sy, List.getLast_eq_getElem]
      by_cases h1 : P.length = 1
      · have h0 : P0'[0]'hpos = pm.symm y := by
          have hdl0 : P.dropLast = [] := List.eq_nil_of_length_eq_zero (by simp; omega)
          simp [P0', hdl0]
        rw [h0, hpm'_sy0]; have heq : P.length - 1 = 0 := by omega
        simpa [heq] using hpm (P[0]'hP_pos)
      · have h0 : P0'[0]'hpos = P[P.length - 2]'(by omega) := by
          simp only [P0', List.getElem_append_left (by simp; omega : 0 < P.dropLast.reverse.length),
            List.getElem_reverse, List.getElem_dropLast]
          congr 1; simp; omega
        rw [h0, hpm'_P (P.length - 2) (by omega)]
        have heq : P.length - 2 + 1 = P.length - 1 := by omega
        simpa [heq] using hpm (P[P.length - 1]'(by omega))
    · by_cases hi1 : i + 1 < P.length - 1
      · have h1 : P0'[i]'(by omega) = P[P.length - 2 - i]'(by omega) := by
          simp only [P0', List.getElem_append_left (by simp; omega : i < P.dropLast.reverse.length),
            List.getElem_reverse, List.getElem_dropLast]; congr 1; simp; omega
        have h2 : P0'[i + 1]'hi = P[P.length - 2 - (i + 1)]'(by omega) := by
          simp only [P0', List.getElem_append_left (by simp; omega : i + 1 < P.dropLast.reverse.length),
            List.getElem_reverse, List.getElem_dropLast]; congr 1; simp; omega
        rw [h1, h2, hpm'_P (P.length - 2 - (i + 1)) (by omega)]
        have heq : P.length - 2 - (i + 1) + 1 = P.length - 2 - i := by omega
        simpa [heq] using hpm (P[P.length - 2 - i]'(by omega))
      · by_cases hi2 : i < P.length - 1
        · have hi_eq : i = P.length - 2 := by omega
          have h1 : P0'[i]'(by omega) = P[0]'hP_pos := by
            simp only [P0', List.getElem_append_left (by simp; omega : i < P.dropLast.reverse.length),
              List.getElem_reverse, List.getElem_dropLast]; congr 1; simp; omega
          have h2 : P0'[i + 1]'hi = pm.symm y := by
            simp only [P0', List.getElem_append_right (by simp; omega : P.dropLast.reverse.length ≤ i + 1)]
            exact Eq.trans (by congr 1; simp; omega) (List.getElem_cons_zero (a := pm.symm y) (as := P0) (by simp))
          rw [h1, h2, hpm'_sy0]; exact hpm (P[0]'hP_pos)
        · by_cases hi3 : i = P.length - 1
          · have h1 : P0'[i]'(by omega) = pm.symm y := by
              simp only [P0', List.getElem_append_right (by simp; omega : P.dropLast.reverse.length ≤ i)]
              exact Eq.trans (by congr 1; simp; omega) (List.getElem_cons_zero (a := pm.symm y) (as := P0) (by simp))
            have hP0_pos : 0 < P0.length := by simp [P0'] at hi; omega
            have h2 : P0'[i + 1]'hi = P0[0]'hP0_pos := by
              simp only [P0', List.getElem_append_right (by simp; omega : P.dropLast.reverse.length ≤ i + 1)]
              exact Eq.trans (by congr 1; simp; omega) (List.getElem_cons_succ (a := pm.symm y) (as := P0) (i := 0) (by simp; omega))
            rw [h1, h2, hpm'_out' _ (hP0_av _ (List.getElem_mem hP0_pos)).2 (fun h ↦ (hP_av _ h).2.2 (List.getElem_mem hP0_pos))]
            exact hP0.head_adj hP0_pos
          · let j := i - P.length
            have hj : j + 1 < P0.length := by simp [P0'] at hi; omega
            have h1 : P0'[i]'(by omega) = P0[j]'(by omega) := by
              simp only [P0', List.getElem_append_right (by simp; omega : P.dropLast.reverse.length ≤ i)]
              exact Eq.trans (by congr 1; simp; omega) (List.getElem_cons_succ (a := pm.symm y) (as := P0) (i := j) (by simp; omega))
            have h2 : P0'[i + 1]'hi = P0[j + 1]'hj := by
              simp only [P0', List.getElem_append_right (by simp; omega : P.dropLast.reverse.length ≤ i + 1)]
              exact Eq.trans (by congr 1; simp; omega) (List.getElem_cons_succ (a := pm.symm y) (as := P0) (i := j + 1) (by simp; omega))
            rw [h1, h2, hpm'_out' _ (hP0_av _ (List.getElem_mem hj)).2 (fun h ↦ (hP_av _ h).2.2 (List.getElem_mem hj))]
            exact hP0.mid_adj j hj
    · rw [hpm'_x]
      by_cases hP0_nil : P0 = []
      · have hl : P0'[P0'.length - 1]'(by omega) = pm.symm y := by
          simp only [P0', hP0_nil, List.getElem_append_right (by simp : P.dropLast.reverse.length ≤ (P.dropLast.reverse ++ [pm.symm y]).length - 1)]
          exact Eq.trans (by congr 1; simp) (List.getElem_cons_zero (a := pm.symm y) (as := []) (by simp))
        rw [hl]; exact hP0.empty_adj (by simp [hP0_nil])
      · have hP0_pos : 0 < P0.length := List.length_pos_iff_ne_nil.mpr hP0_nil
        have hl : P0'[P0'.length - 1]'(by omega) = P0[P0.length - 1]'(by omega) := by
          simp only [P0', List.getElem_append_right (by simp : P.dropLast.reverse.length ≤ (P.dropLast.reverse ++ pm.symm y :: P0).length - 1)]
          exact Eq.trans (by congr 1; simp; omega) (List.getElem_cons_succ (a := pm.symm y) (as := P0) (i := P0.length - 1) (by simp; omega))
        rw [hl]; exact hP0.last_adj hP0_pos
  refine ⟨pm', hpm'_adj, hpm'_out', hpm'_x, hpm'_sy, hxy', hP0'_chain, fun u hu ↦ ?_⟩
  rw [hpm'_sy]
  rcases List.mem_append.mp hu with h1 | h2
  · have huP := List.dropLast_subset P (List.mem_reverse.mp h1)
    refine ⟨(hP_av u huP).1, fun heq ↦ ?_⟩
    subst heq
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp h1)
    rw [List.getElem_dropLast] at hget
    rw [List.getLast_eq_getElem] at hget
    have : k = P.length - 1 := hP.nodup.getElem_inj_iff.mp hget
    rw [List.length_dropLast] at hk; omega
  · rcases List.mem_cons.mp h2 with rfl | hu0
    · exact ⟨fun h ↦ hxy (by rw [← h, pm.apply_symm_apply]), fun h ↦ (hP_av _ (List.getLast_mem hP_ne)).2.1 h.symm⟩
    · exact ⟨(hP0_av u hu0).1, fun h ↦ (hP_av _ (List.getLast_mem hP_ne)).2.2 (h ▸ hu0)⟩

/-- Generalized `uA`-ear on an `H35aConfig`: either a shared `uA`-edge at `pm x`,
a non-empty `AltChain` from `x` to `pm x`, or an `AltChain` from `x` to `pm (P0[iz])`. -/
inductive GenXEar {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    {hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂}
    {hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂}
    (C : H35aConfig G u₀ u₁ u₂ w₀ hu₀ w₁ w₂ hdegW hdegU) where
  | shared (h : G.adj C.uA (C.F.pm ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩).1.1)
  | atX (Q : List {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) (hQ_ne : Q ≠ [])
      (hQ : AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) C.F.pm
        ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
        (C.F.pm ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩) Q)
      (hQx : G.adj C.uA (C.F.pm (Q.head hQ_ne)).1.1)
      (hQ_av : ∀ u ∈ Q, u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧
        u ≠ C.F.pm.symm ⟨w₁, hdegU.1⟩ ∧ u ∉ C.F.P0 ∧ u ∉ C.F.P1 ∧ u ∉ C.F.P2)
  | atP0 (iz : ℕ) (hiz : iz < C.F.P0.length) (Q : List {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
      (hQ : AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) C.F.pm
        ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
        (C.F.pm (C.F.P0[iz]'hiz)) Q)
      (hQx : (Q = [] → G.adj C.uA (C.F.pm (C.F.P0[iz]'hiz)).1.1) ∧
        (∀ hne : Q ≠ [], G.adj C.uA (C.F.pm (Q.head hne)).1.1))
      (hQ_av : ∀ u ∈ Q, u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧
        u ≠ C.F.pm.symm ⟨w₁, hdegU.1⟩ ∧ u ∉ C.F.P0 ∧ u ∉ C.F.P1 ∧ u ∉ C.F.P2)

/-- Generalized `wB`-ear on an `H35aConfig`: either a shared `wB`-edge at `pm.symm y`,
a non-empty `AltChain` from `pm.symm y` to `y`, or an `AltChain` from `P0[iw]` to `y`. -/
inductive GenYEar {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    {hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂}
    {hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂}
    (C : H35aConfig G u₀ u₁ u₂ w₀ hu₀ w₁ w₂ hdegW hdegU) where
  | shared (h : G.adj (C.F.pm.symm ⟨w₁, hdegU.1⟩).1.1 C.wB)
  | atY (P : List {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) (hP_ne : P ≠ [])
      (hP : AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) C.F.pm
        (C.F.pm.symm ⟨w₁, hdegU.1⟩) ⟨w₁, hdegU.1⟩ P)
      (hPy : G.adj (P.getLast hP_ne).1.1 C.wB)
      (hP_av : ∀ u ∈ P, u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧
        u ≠ C.F.pm.symm ⟨w₁, hdegU.1⟩ ∧ u ∉ C.F.P0 ∧ u ∉ C.F.P1 ∧ u ∉ C.F.P2)
  | atP0 (iw : ℕ) (hiw : iw < C.F.P0.length) (P : List {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
      (hP : AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) C.F.pm
        (C.F.P0[iw]'hiw) ⟨w₁, hdegU.1⟩ P)
      (hPy : (P = [] → G.adj (C.F.P0[iw]'hiw).1.1 C.wB) ∧
        (∀ hne : P ≠ [], G.adj (P.getLast hne).1.1 C.wB))
      (hP_av : ∀ u ∈ P, u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧
        u ≠ C.F.pm.symm ⟨w₁, hdegU.1⟩ ∧ u ∉ C.F.P0 ∧ u ∉ C.F.P1 ∧ u ∉ C.F.P2)

/-- Helper: if `C` has BOTH `G.adj C.uA (pm x)` and `G.adj (pm.symm y) C.wB`,
`threeFan_ear_between_P1_P2` gives a direct `H29i` contradiction (`False`)! -/
lemma hbicBoth_H35a_both_shared_false
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (hpf : HasBipartitePfaffianSigning G) (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (h4 : 4 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
    (M : SphereBipMap (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hnonadj : ¬(bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩)
    (hnc : ¬∃ d1 d2, d1.tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧
      d2.tail = Sum.inr ⟨w₁, hdegU.1⟩ ∧ M.faceOf d1 = M.faceOf d2)
    (C : H35aConfig G u₀ u₁ u₂ w₀ hu₀ w₁ w₂ hdegW hdegU)
    (hX : G.adj C.uA (C.F.pm ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩).1.1)
    (hY : G.adj (C.F.pm.symm ⟨w₁, hdegU.1⟩).1.1 C.wB) : False := by
  obtain ⟨_, _, _, _, hEar⟩ :=
    threeFan_ear_between_P1_P2 hbr h4 M hnonadj hnc C.F.pm C.F.hpm C.F.hxy C.F.P0 C.F.P1 C.F.P2
      C.F.hP0 C.F.hP1 C.F.hP1_ne C.F.hP2 C.F.hP2_ne C.F.hP0_av C.F.hP1_av C.F.hP2_av C.F.h01 C.F.h02 C.F.h12
  rcases hEar with ⟨a, v_b, L, ha, hvb, hL, hL_av⟩ | ⟨v_b, a, L, hvb, ha, hL, hL_av, _⟩
  · exact not_pfaffian_bicBoth_H29i_of_H hpf hadj hdegW hdegU C.F.pm C.F.hpm C.F.hxy
      C.uA C.uB C.huAB C.wA C.wB C.hwAB C.F.P0 C.F.P1 C.F.P2 L C.F.hP0 C.F.hP1 C.F.hP2 C.F.hP1_ne C.F.hP2_ne
      a v_b ha hvb hL C.hTx C.hTy C.hAx C.hAy C.hBx C.hBy
      C.F.hP0_av C.F.hP1_av C.F.hP2_av (fun u hu ↦ ⟨(hL_av u hu).1, (hL_av u hu).2.1⟩)
      C.F.h01 C.F.h02 (fun u hu0 huL ↦ (hL_av u huL).2.2.1 hu0)
      C.F.h12 (fun u hu1 huL ↦ (hL_av u huL).2.2.2.1 hu1) (fun u hu2 huL ↦ (hL_av u huL).2.2.2.2 hu2)
  · have huBA : (C.uB = u₁ ∧ C.uA = u₂) ∨ (C.uB = u₂ ∧ C.uA = u₁) := by
      rcases C.huAB with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩
    have hwBA : (C.wB = w₁.1 ∧ C.wA = w₂.1) ∨ (C.wB = w₂.1 ∧ C.wA = w₁.1) := by
      rcases C.hwAB with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩
    exact not_pfaffian_bicBoth_H29i_of_H hpf hadj hdegW hdegU C.F.pm C.F.hpm C.F.hxy
      C.uB C.uA huBA C.wB C.wA hwBA C.F.P0 C.F.P2 C.F.P1 L C.F.hP0 C.F.hP2 C.F.hP1 C.F.hP2_ne C.F.hP1_ne
      v_b a hvb ha hL hX hY C.hBx C.hBy C.hAx C.hAy
      C.F.hP0_av C.F.hP2_av C.F.hP1_av (fun u hu ↦ ⟨(hL_av u hu).1, (hL_av u hu).2.1⟩)
      C.F.h02 C.F.h01 (fun u hu0 huL ↦ (hL_av u huL).2.2.1 hu0)
      (fun u hu2 hu1 ↦ C.F.h12 u hu1 hu2) (fun u hu2 huL ↦ (hL_av u huL).2.2.2.2 hu2) (fun u hu1 huL ↦ (hL_av u huL).2.2.2.1 hu1)

/-- **Master H35a Killer:** Given an `H35aConfig` together with ANY `GenXEar` and `GenYEar`,
`G` contains the Heawood graph as a matching minor! Handles all 3 × 3 = 9 combinations. -/
theorem hbicBoth_H35a_kill_of_genEars
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (hpf : HasBipartitePfaffianSigning G) (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (h4 : 4 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
    (M : SphereBipMap (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    [Nonempty ({u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ⊕ {w : {w : W // w ≠ w₀} // w ≠ w₂})]
    [Nonempty M.F]
    (hnonadj : ¬(bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩)
    (hnc : ¬∃ d1 d2, d1.tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧
      d2.tail = Sum.inr ⟨w₁, hdegU.1⟩ ∧ M.faceOf d1 = M.faceOf d2)
    (hu1_2 : ∃ wA wB : {w : {w : W // w ≠ w₀} // w ≠ w₂}, wA ≠ wB ∧
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ wA ∧ G.adj u₁ wA.1.1 ∧
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ wB ∧ G.adj u₁ wB.1.1)
    (hu2_2 : ∃ wA wB : {w : {w : W // w ≠ w₀} // w ≠ w₂}, wA ≠ wB ∧
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ wA ∧ G.adj u₂ wA.1.1 ∧
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ wB ∧ G.adj u₂ wB.1.1)
    (hw1_2 : ∃ uA uB : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}, uA ≠ uB ∧
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj uA ⟨w₁, hdegU.1⟩ ∧ G.adj uA.1.1 w₁.1 ∧
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj uB ⟨w₁, hdegU.1⟩ ∧ G.adj uB.1.1 w₁.1)
    (hw2_2 : ∃ uA uB : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}, uA ≠ uB ∧
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj uA ⟨w₁, hdegU.1⟩ ∧ G.adj uA.1.1 w₂.1 ∧
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj uB ⟨w₁, hdegU.1⟩ ∧ G.adj uB.1.1 w₂.1)
    (C : H35aConfig G u₀ u₁ u₂ w₀ hu₀ w₁ w₂ hdegW hdegU)
    (eX : GenXEar C) (eY : GenYEar C) :
    HasMatchingMinor HeawoodGraph.toBipGraph G := by
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  have huBA : (C.uB = u₁ ∧ C.uA = u₂) ∨ (C.uB = u₂ ∧ C.uA = u₁) := by
    rcases C.huAB with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩
  have hwBA : (C.wB = w₁.1 ∧ C.wA = w₂.1) ∨ (C.wB = w₂.1 ∧ C.wA = w₁.1) := by
    rcases C.hwAB with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩
  have hSplice : ∀ (Q P : List {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) (wQ : {w : {w : W // w ≠ w₀} // w ≠ w₂})
      (uP : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}),
      AltChain H C.F.pm x wQ Q → AltChain H C.F.pm uP y P →
      (∀ u ∈ Q, u ≠ x ∧ u ≠ C.F.pm.symm y ∧ u ∉ C.F.P0 ∧ u ∉ C.F.P1 ∧ u ∉ C.F.P2) →
      (∀ u ∈ P, u ≠ x ∧ u ≠ C.F.pm.symm y ∧ u ∉ C.F.P0 ∧ u ∉ C.F.P1 ∧ u ∉ C.F.P2) →
      (∃ v, v ∈ Q ∧ v ∈ P) → HasMatchingMinor HeawoodGraph.toBipGraph G := by
    intro Q P wQ uP hQ hP hQ_av hP_av hInter
    have hQ' : AltChain H C.F.pm x (C.F.pm (C.F.pm.symm wQ)) Q := by rw [C.F.pm.apply_symm_apply]; exact hQ
    obtain ⟨P3, hP3, hP3_ne, hP3_sub⟩ := splice_Q_P_of_inter hQ' hP hInter
    let K : WellFittedFourFan H x y :=
      { pm := C.F.pm, hpm := C.F.hpm, hxy := C.F.hxy, P0 := C.F.P0, P1 := C.F.P1, P2 := C.F.P2, P3 := P3
        hP0 := C.F.hP0, hP1 := C.F.hP1, hP2 := C.F.hP2, hP3 := hP3
        hP1_ne := C.F.hP1_ne, hP2_ne := C.F.hP2_ne, hP3_ne := hP3_ne
        hP0_av := C.F.hP0_av, hP1_av := C.F.hP1_av, hP2_av := C.F.hP2_av
        hP3_av := fun u hu ↦ by rcases hP3_sub u hu with h | h; exact ⟨(hQ_av u h).1, (hQ_av u h).2.1⟩; exact ⟨(hP_av u h).1, (hP_av u h).2.1⟩
        h01 := C.F.h01, h02 := C.F.h02
        h03 := fun u hu0 hu3 ↦ by rcases hP3_sub u hu3 with h | h; exact (hQ_av u h).2.2.1 hu0; exact (hP_av u h).2.2.1 hu0
        h12 := C.F.h12
        h13 := fun u hu1 hu3 ↦ by rcases hP3_sub u hu3 with h | h; exact (hQ_av u h).2.2.2.1 hu1; exact (hP_av u h).2.2.2.1 hu1
        h23 := fun u hu2 hu3 ↦ by rcases hP3_sub u hu3 with h | h; exact (hQ_av u h).2.2.2.2 hu2; exact (hP_av u h).2.2.2.2 hu2 }
    exact hbicBoth_case5_fourFan hpf hadj hdegW hdegU hbr h4 M hnonadj hnc hu1_2 hu2_2 hw1_2 hw2_2 K
  have hKillFull : ∀ (pm' : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ≃ {w : {w : W // w ≠ w₀} // w ≠ w₂})
      (P0' : List {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}),
      (∀ u, H.adj u (pm' u)) → pm' x ≠ y →
      AltChain H pm' (pm'.symm y) (pm' x) P0' →
      (∀ u ∈ P0', u ≠ x ∧ u ≠ pm'.symm y ∧ u ∉ C.F.P1 ∧ u ∉ C.F.P2) →
      (∀ u, u ≠ x → u ≠ pm'.symm y → u ∉ P0' → pm' u = C.F.pm u) →
      (∀ u ∈ C.F.P0, u ∈ P0') →
      (pm'.symm y = C.F.pm.symm y ∨ C.F.pm.symm y ∈ P0') →
      (∀ u ∈ C.F.P1, u ≠ pm'.symm y) → (∀ u ∈ C.F.P2, u ≠ pm'.symm y) →
      G.adj C.uA (pm' x).1.1 → G.adj (pm'.symm y).1.1 C.wB → False := by
    intro pm' P0' hpm' hxy' hP0' hP0'_av hpm'_eq hP0_sub hsy_sub hP1_nsy hP2_nsy hX' hY'
    have hP1_eq : ∀ u ∈ C.F.P1, pm' u = C.F.pm u := fun u hu ↦
      hpm'_eq u (C.F.hP1_av u hu).1 (hP1_nsy u hu) (fun h ↦ (hP0'_av u h).2.2.1 hu)
    have hP2_eq : ∀ u ∈ C.F.P2, pm' u = C.F.pm u := fun u hu ↦
      hpm'_eq u (C.F.hP2_av u hu).1 (hP2_nsy u hu) (fun h ↦ (hP0'_av u h).2.2.2 hu)
    obtain ⟨_, _, _, _, hEar⟩ :=
      threeFan_ear_between_P1_P2 hbr h4 M hnonadj hnc pm' hpm' hxy' P0' C.F.P1 C.F.P2
        hP0' (altChain_congr_pm C.F.hP1 hP1_eq) C.F.hP1_ne (altChain_congr_pm C.F.hP2 hP2_eq) C.F.hP2_ne
        (fun u hu ↦ ⟨(hP0'_av u hu).1, (hP0'_av u hu).2.1⟩)
        (fun u hu ↦ ⟨(C.F.hP1_av u hu).1, hP1_nsy u hu⟩)
        (fun u hu ↦ ⟨(C.F.hP2_av u hu).1, hP2_nsy u hu⟩)
        (fun u hu0 hu1 ↦ (hP0'_av u hu0).2.2.1 hu1) (fun u hu0 hu2 ↦ (hP0'_av u hu0).2.2.2 hu2) C.F.h12
    rcases hEar with ⟨a, v_b, L, ha, hvb, hL, hL_av⟩ | ⟨v_b, a, L, hvb, ha, hL, hL_av, _⟩
    · have hL_eq : ∀ u ∈ L, C.F.pm u = pm' u := fun u hu ↦
        (hpm'_eq u (hL_av u hu).1 (hL_av u hu).2.1 (hL_av u hu).2.2.1).symm
      have hL_orig : AltChain H C.F.pm a (C.F.pm v_b) L := by
        rw [← hP2_eq v_b hvb]; exact altChain_congr_pm hL hL_eq
      have hL_nsy0 : ∀ u ∈ L, u ≠ C.F.pm.symm y := by
        intro u hu h; rcases hsy_sub with hsy | hsy
        · exact (hL_av u hu).2.1 (h.trans hsy.symm)
        · exact (hL_av u hu).2.2.1 (h ▸ hsy)
      exact not_pfaffian_bicBoth_H29i_of_H hpf hadj hdegW hdegU C.F.pm C.F.hpm C.F.hxy
        C.uA C.uB C.huAB C.wA C.wB C.hwAB C.F.P0 C.F.P1 C.F.P2 L C.F.hP0 C.F.hP1 C.F.hP2 C.F.hP1_ne C.F.hP2_ne
        a v_b ha hvb hL_orig C.hTx C.hTy C.hAx C.hAy C.hBx C.hBy
        C.F.hP0_av C.F.hP1_av C.F.hP2_av (fun u hu ↦ ⟨(hL_av u hu).1, hL_nsy0 u hu⟩)
        C.F.h01 C.F.h02 (fun u hu0 huL ↦ (hL_av u huL).2.2.1 (hP0_sub u hu0))
        C.F.h12 (fun u hu1 huL ↦ (hL_av u huL).2.2.2.1 hu1) (fun u hu2 huL ↦ (hL_av u huL).2.2.2.2 hu2)
    · exact not_pfaffian_bicBoth_H29i_of_H hpf hadj hdegW hdegU pm' hpm' hxy'
        C.uB C.uA huBA C.wB C.wA hwBA P0' C.F.P2 C.F.P1 L
        hP0' (altChain_congr_pm C.F.hP2 hP2_eq) (altChain_congr_pm C.F.hP1 hP1_eq) C.F.hP2_ne C.F.hP1_ne
        v_b a hvb ha hL hX' hY'
        (by rw [hP2_eq _ (List.head_mem C.F.hP2_ne)]; exact C.hBx) C.hBy
        (by rw [hP1_eq _ (List.head_mem C.F.hP1_ne)]; exact C.hAx) C.hAy
        (fun u hu ↦ ⟨(hP0'_av u hu).1, (hP0'_av u hu).2.1⟩)
        (fun u hu ↦ ⟨(C.F.hP2_av u hu).1, hP2_nsy u hu⟩)
        (fun u hu ↦ ⟨(C.F.hP1_av u hu).1, hP1_nsy u hu⟩)
        (fun u hu ↦ ⟨(hL_av u hu).1, (hL_av u hu).2.1⟩)
        (fun u hu0 hu2 ↦ (hP0'_av u hu0).2.2.2 hu2) (fun u hu0 hu1 ↦ (hP0'_av u hu0).2.2.1 hu1)
        (fun u hu0 huL ↦ (hL_av u huL).2.2.1 hu0)
        (fun u hu2 hu1 ↦ C.F.h12 u hu1 hu2) (fun u hu2 huL ↦ (hL_av u huL).2.2.2.2 hu2) (fun u hu1 huL ↦ (hL_av u huL).2.2.2.1 hu1)
  cases eX with
  | shared hX =>
    cases eY with
    | shared hY =>
      exact False.elim (hbicBoth_H35a_both_shared_false hpf hadj hdegW hdegU hbr h4 M hnonadj hnc C hX hY)
    | atY P hP_ne hP hPy hP_av =>
      exfalso
      obtain ⟨pm', hpm'_adj, hpm'_out, hpm'_x, hpm'_sy, hxy', hP0', hP0'_av⟩ :=
        threeFan_flip_Py C.F.pm C.F.hpm C.F.hxy C.F.P0 P hP_ne C.F.hP0 hP C.F.hP0_av
          (fun u hu ↦ ⟨(hP_av u hu).1, (hP_av u hu).2.1, (hP_av u hu).2.2.1⟩)
      let P0' := P.dropLast.reverse ++ C.F.pm.symm y :: C.F.P0
      refine hKillFull pm' P0' hpm'_adj hxy' hP0' (fun u hu ↦ ?_) (fun u _ hnsy hn0 ↦ ?_)
        (fun u hu ↦ List.mem_append_right _ (List.mem_cons_of_mem _ hu))
        (Or.inr (List.mem_append_right _ List.mem_cons_self))
        (fun u hu h ↦ (hP_av _ (List.getLast_mem hP_ne)).2.2.2.1 (hpm'_sy ▸ h ▸ hu))
        (fun u hu h ↦ (hP_av _ (List.getLast_mem hP_ne)).2.2.2.2 (hpm'_sy ▸ h ▸ hu))
        (by rw [hpm'_x]; exact hX) (by rw [hpm'_sy]; exact hPy)
      · refine ⟨(hP0'_av u hu).1, (hP0'_av u hu).2, ?_, ?_⟩
        · rcases List.mem_append.mp hu with h1 | h2
          · exact (hP_av u (List.dropLast_subset P (List.mem_reverse.mp h1))).2.2.2.1
          · rcases List.mem_cons.mp h2 with rfl | hu0; exact fun h ↦ (C.F.hP1_av _ h).2 rfl; exact C.F.h01 u hu0
        · rcases List.mem_append.mp hu with h1 | h2
          · exact (hP_av u (List.dropLast_subset P (List.mem_reverse.mp h1))).2.2.2.2
          · rcases List.mem_cons.mp h2 with rfl | hu0; exact fun h ↦ (C.F.hP2_av _ h).2 rfl; exact C.F.h02 u hu0
      · apply hpm'_out u (fun h ↦ hn0 (List.mem_append_right _ (h ▸ List.mem_cons_self)))
        intro huP
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp huP
        by_cases hlast : k = P.length - 1
        · exact hnsy (by rw [hpm'_sy, List.getLast_eq_getElem, ← hget]; congr 1)
        · exact hn0 (List.mem_append_left _ (List.mem_reverse.mpr (List.mem_iff_getElem.mpr ⟨k, by simp; omega, by rw [List.getElem_dropLast]; exact hget⟩)))
    | atP0 iw hiw P hP hPy hP_av =>
      exfalso
      obtain ⟨D, dB, _, hD_P, hEar⟩ :=
        threeFan_ear_between_P1_P2 hbr h4 M hnonadj hnc C.F.pm C.F.hpm C.F.hxy C.F.P0 C.F.P1 C.F.P2
          C.F.hP0 C.F.hP1 C.F.hP1_ne C.F.hP2 C.F.hP2_ne C.F.hP0_av C.F.hP1_av C.F.hP2_av C.F.h01 C.F.h02 C.F.h12
      rcases hEar with ⟨a, v_b, L, ha, hvb, hL, hL_av⟩ | ⟨v_b, a, L, hvb, ha, hL, hL_av, hL_D⟩
      · exact not_pfaffian_bicBoth_H29i_of_H hpf hadj hdegW hdegU C.F.pm C.F.hpm C.F.hxy
          C.uA C.uB C.huAB C.wA C.wB C.hwAB C.F.P0 C.F.P1 C.F.P2 L C.F.hP0 C.F.hP1 C.F.hP2 C.F.hP1_ne C.F.hP2_ne
          a v_b ha hvb hL C.hTx C.hTy C.hAx C.hAy C.hBx C.hBy
          C.F.hP0_av C.F.hP1_av C.F.hP2_av (fun u hu ↦ ⟨(hL_av u hu).1, (hL_av u hu).2.1⟩)
          C.F.h01 C.F.h02 (fun u hu0 huL ↦ (hL_av u huL).2.2.1 hu0)
          C.F.h12 (fun u hu1 huL ↦ (hL_av u huL).2.2.2.1 hu1) (fun u hu2 huL ↦ (hL_av u huL).2.2.2.2 hu2)
      · have hL_notP : ∀ u ∈ L, u ∉ P := fun u huL huP ↦
          hL_D u huL ⟨((u, C.F.pm u), false), C.F.hpm u⟩ rfl (hD_P P (C.F.P0[iw]'hiw) (List.getElem_mem hiw) hP hP_av u huP ⟨((u, C.F.pm u), false), C.F.hpm u⟩ rfl)
        obtain ⟨pm', hpm'_adj, hpm'_out, hpm'_x, hxy', hsy0, hsyne, hP0', hP0'_av, _⟩ :=
          threeFan_flip_Cy C.F.pm C.F.hpm C.F.hxy C.F.P0 P iw hiw C.F.hP0 hP C.F.hP0_av
            (fun u hu ↦ ⟨(hP_av u hu).1, (hP_av u hu).2.1, (hP_av u hu).2.2.1⟩)
        let P0' := if P = [] then C.F.P0.drop (iw + 1) else P.dropLast.reverse ++ C.F.P0[iw]'hiw :: C.F.P0.drop (iw + 1)
        have hP0'_sub : ∀ u ∈ P0', u ∈ C.F.P0 ∨ u ∈ P := by
          intro u hu; by_cases hP0 : P = []
          · simp [P0', hP0] at hu; exact Or.inl (List.mem_of_mem_drop hu)
          · simp only [P0', hP0, ↓reduceIte, List.mem_append, List.mem_reverse, List.mem_cons] at hu
            rcases hu with h1 | rfl | h2
            · exact Or.inr (List.dropLast_subset P h1)
            · exact Or.inl (List.getElem_mem hiw)
            · exact Or.inl (List.mem_of_mem_drop h2)
        have hP1_eq : ∀ u ∈ C.F.P1, pm' u = C.F.pm u := fun u hu ↦
          hpm'_out u (C.F.hP1_av u hu).2 (fun h ↦ C.F.h01 u (List.mem_of_mem_take h) hu) (fun h ↦ (hP_av u h).2.2.2.1 hu)
        have hP2_eq : ∀ u ∈ C.F.P2, pm' u = C.F.pm u := fun u hu ↦
          hpm'_out u (C.F.hP2_av u hu).2 (fun h ↦ C.F.h02 u (List.mem_of_mem_take h) hu) (fun h ↦ (hP_av u h).2.2.2.2 hu)
        have hL_eq : ∀ u ∈ L, pm' u = C.F.pm u := fun u hu ↦
          hpm'_out u (hL_av u hu).2.1 (fun h ↦ (hL_av u hu).2.2.1 (List.mem_of_mem_take h)) (hL_notP u hu)
        have hnsy : ∀ u, u ∉ C.F.P0 → u ∉ P → u ≠ pm'.symm y := by
          intro u h0 hp h; by_cases hPn : P = []
          · rw [hsy0 hPn] at h; exact h0 (h ▸ List.getElem_mem hiw)
          · rw [hsyne hPn] at h; exact hp (h ▸ List.getLast_mem hPn)
        have hY' : G.adj (pm'.symm y).1.1 C.wB := by
          by_cases hPn : P = []; · rw [hsy0 hPn]; exact hPy.1 hPn
          · rw [hsyne hPn]; exact hPy.2 hPn
        exact not_pfaffian_bicBoth_H29i_of_H hpf hadj hdegW hdegU pm' hpm'_adj hxy'
          C.uB C.uA huBA C.wB C.wA hwBA P0' C.F.P2 C.F.P1 L
          hP0' (altChain_congr_pm C.F.hP2 hP2_eq) (altChain_congr_pm C.F.hP1 hP1_eq) C.F.hP2_ne C.F.hP1_ne
          v_b a hvb ha (by rw [hP1_eq a ha]; exact altChain_congr_pm hL hL_eq)
          (by rw [hpm'_x]; exact hX) hY'
          (by rw [hP2_eq _ (List.head_mem C.F.hP2_ne)]; exact C.hBx) C.hBy
          (by rw [hP1_eq _ (List.head_mem C.F.hP1_ne)]; exact C.hAx) C.hAy
          hP0'_av (fun u hu ↦ ⟨(C.F.hP2_av u hu).1, hnsy u (fun h ↦ C.F.h02 u h hu) (fun h ↦ (hP_av u h).2.2.2.2 hu)⟩)
          (fun u hu ↦ ⟨(C.F.hP1_av u hu).1, hnsy u (fun h ↦ C.F.h01 u h hu) (fun h ↦ (hP_av u h).2.2.2.1 hu)⟩)
          (fun u hu ↦ ⟨(hL_av u hu).1, hnsy u (hL_av u hu).2.2.1 (hL_notP u hu)⟩)
          (fun u hu0 hu2 ↦ by rcases hP0'_sub u hu0 with h | h; exact C.F.h02 u h hu2; exact (hP_av u h).2.2.2.2 hu2)
          (fun u hu0 hu1 ↦ by rcases hP0'_sub u hu0 with h | h; exact C.F.h01 u h hu1; exact (hP_av u h).2.2.2.1 hu1)
          (fun u hu0 huL ↦ by rcases hP0'_sub u hu0 with h | h; exact (hL_av u huL).2.2.1 h; exact hL_notP u huL h)
          (fun u hu2 hu1 ↦ C.F.h12 u hu1 hu2) (fun u hu2 huL ↦ (hL_av u huL).2.2.2.2 hu2) (fun u hu1 huL ↦ (hL_av u huL).2.2.2.1 hu1)
  | atX Q hQ_ne hQ hQx hQ_av =>
    cases eY with
    | shared hY =>
      exfalso
      obtain ⟨pm', hpm'_adj, hpm'_out, hpm'_sy, hpm'_x, hxy', hP0', hP0'_av⟩ :=
        threeFan_flip_Qx C.F.pm C.F.hpm C.F.hxy C.F.P0 Q hQ_ne C.F.hP0 hQ C.F.hP0_av
          (fun u hu ↦ ⟨(hQ_av u hu).1, (hQ_av u hu).2.1, (hQ_av u hu).2.2.1⟩)
      let P0' := C.F.P0 ++ Q.reverse
      refine hKillFull pm' P0' hpm'_adj hxy' hP0' (fun u hu ↦ ?_)
        (fun u hnx _ hn0 ↦ hpm'_out u hnx (fun h ↦ hn0 (List.mem_append_right _ (List.mem_reverse.mpr h))))
        (fun u hu ↦ List.mem_append_left _ hu) (Or.inl hpm'_sy)
        (fun u hu h ↦ (C.F.hP1_av u hu).2 (hpm'_sy ▸ h))
        (fun u hu h ↦ (C.F.hP2_av u hu).2 (hpm'_sy ▸ h))
        (by rw [hpm'_x]; exact hQx) (by rw [hpm'_sy]; exact hY)
      refine ⟨(hP0'_av u hu).1, (hP0'_av u hu).2, ?_, ?_⟩
      · rcases List.mem_append.mp hu with h | h; exact C.F.h01 u h; exact (hQ_av u (List.mem_reverse.mp h)).2.2.2.1
      · rcases List.mem_append.mp hu with h | h; exact C.F.h02 u h; exact (hQ_av u (List.mem_reverse.mp h)).2.2.2.2
    | atY P hP_ne hP hPy hP_av =>
      by_cases hQP : ∃ v, v ∈ Q ∧ v ∈ P
      · exact hSplice Q P (C.F.pm x) (C.F.pm.symm y) hQ hP hQ_av hP_av hQP
      · exfalso
        have hQP_disj : ∀ u ∈ Q, u ∉ P := fun u hu hp ↦ hQP ⟨u, hu, hp⟩
        obtain ⟨pm1, hpm1_adj, hpm1_out, hpm1_sy, hpm1_x, hxy1, hP0_1, hP0_1_av⟩ :=
          threeFan_flip_Qx C.F.pm C.F.hpm C.F.hxy C.F.P0 Q hQ_ne C.F.hP0 hQ C.F.hP0_av
            (fun u hu ↦ ⟨(hQ_av u hu).1, (hQ_av u hu).2.1, (hQ_av u hu).2.2.1⟩)
        let P0_1 := C.F.P0 ++ Q.reverse
        have hP_eq1 : ∀ u ∈ P, pm1 u = C.F.pm u := fun u hu ↦ hpm1_out u (hP_av u hu).1 (fun h ↦ hQP_disj u h hu)
        have hP1_chain : AltChain H pm1 (pm1.symm y) y P := by rw [hpm1_sy]; exact altChain_congr_pm hP hP_eq1
        obtain ⟨pm2, hpm2_adj, hpm2_out, hpm2_x, hpm2_sy, hxy2, hP0_2, hP0_2_av⟩ :=
          threeFan_flip_Py pm1 hpm1_adj hxy1 P0_1 P hP_ne hP0_1 hP1_chain hP0_1_av
            (fun u hu ↦ ⟨(hP_av u hu).1, hpm1_sy ▸ (hP_av u hu).2.1, fun h ↦ by
              rcases List.mem_append.mp h with h0 | hq; exact (hP_av u hu).2.2.1 h0; exact hQP_disj u (List.mem_reverse.mp hq) hu⟩)
        let P0_2 := P.dropLast.reverse ++ pm1.symm y :: P0_1
        refine hKillFull pm2 P0_2 hpm2_adj hxy2 hP0_2 (fun u hu ↦ ?_) (fun u hnx hnsy hn0 ↦ ?_)
          (fun u hu ↦ List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hu)))
          (Or.inr (List.mem_append_right _ (hpm1_sy ▸ List.mem_cons_self)))
          (fun u hu h ↦ (hP_av _ (List.getLast_mem hP_ne)).2.2.2.1 (hpm2_sy ▸ h ▸ hu))
          (fun u hu h ↦ (hP_av _ (List.getLast_mem hP_ne)).2.2.2.2 (hpm2_sy ▸ h ▸ hu))
          (by rw [hpm2_x, hpm1_x]; exact hQx) (by rw [hpm2_sy]; exact hPy)
        · refine ⟨(hP0_2_av u hu).1, (hP0_2_av u hu).2, ?_, ?_⟩
          · rcases List.mem_append.mp hu with h1 | h2
            · exact (hP_av u (List.dropLast_subset P (List.mem_reverse.mp h1))).2.2.2.1
            · rcases List.mem_cons.mp h2 with rfl | h3
              · rw [hpm1_sy]; exact fun h ↦ (C.F.hP1_av _ h).2 rfl
              · rcases List.mem_append.mp h3 with h0 | hq; exact C.F.h01 u h0; exact (hQ_av u (List.mem_reverse.mp hq)).2.2.2.1
          · rcases List.mem_append.mp hu with h1 | h2
            · exact (hP_av u (List.dropLast_subset P (List.mem_reverse.mp h1))).2.2.2.2
            · rcases List.mem_cons.mp h2 with rfl | h3
              · rw [hpm1_sy]; exact fun h ↦ (C.F.hP2_av _ h).2 rfl
              · rcases List.mem_append.mp h3 with h0 | hq; exact C.F.h02 u h0; exact (hQ_av u (List.mem_reverse.mp hq)).2.2.2.2
        · have hu_notP : u ∉ P := by
            intro huP; obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp huP
            by_cases hlast : k = P.length - 1
            · exact hnsy (by rw [hpm2_sy, List.getLast_eq_getElem, ← hget]; congr 1)
            · exact hn0 (List.mem_append_left _ (List.mem_reverse.mpr (List.mem_iff_getElem.mpr ⟨k, by simp; omega, by rw [List.getElem_dropLast]; exact hget⟩)))
          rw [hpm2_out u (fun h ↦ hn0 (List.mem_append_right _ (h ▸ List.mem_cons_self))) hu_notP]
          exact hpm1_out u hnx (fun h ↦ hn0 (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_reverse.mpr h)))))
    | atP0 iw hiw P hP hPy hP_av =>
      by_cases hQP : ∃ v, v ∈ Q ∧ v ∈ P
      · exact hSplice Q P (C.F.pm x) (C.F.P0[iw]'hiw) hQ hP hQ_av hP_av hQP
      · exfalso
        have hQP_disj : ∀ u ∈ Q, u ∉ P := fun u hu hp ↦ hQP ⟨u, hu, hp⟩
        obtain ⟨pm1, hpm1_adj, hpm1_out, hpm1_sy, hpm1_x, hxy1, hP0_1, hP0_1_av⟩ :=
          threeFan_flip_Qx C.F.pm C.F.hpm C.F.hxy C.F.P0 Q hQ_ne C.F.hP0 hQ C.F.hP0_av
            (fun u hu ↦ ⟨(hQ_av u hu).1, (hQ_av u hu).2.1, (hQ_av u hu).2.2.1⟩)
        let P0_1 := C.F.P0 ++ Q.reverse
        have hP1_eq1 : ∀ u ∈ C.F.P1, pm1 u = C.F.pm u := fun u hu ↦ hpm1_out u (C.F.hP1_av u hu).1 (fun h ↦ (hQ_av u h).2.2.2.1 hu)
        have hP2_eq1 : ∀ u ∈ C.F.P2, pm1 u = C.F.pm u := fun u hu ↦ hpm1_out u (C.F.hP2_av u hu).1 (fun h ↦ (hQ_av u h).2.2.2.2 hu)
        have hP_eq1 : ∀ u ∈ P, pm1 u = C.F.pm u := fun u hu ↦ hpm1_out u (hP_av u hu).1 (fun h ↦ hQP_disj u h hu)
        have hiw1 : iw < P0_1.length := by simp [P0_1]; omega
        have hget1 : P0_1[iw]'hiw1 = C.F.P0[iw]'hiw := by simp [P0_1, List.getElem_append_left hiw]
        have hP_1 : AltChain H pm1 (P0_1[iw]'hiw1) y P := by rw [hget1]; exact altChain_congr_pm hP hP_eq1
        have hP_1_av : ∀ u ∈ P, u ≠ x ∧ u ≠ pm1.symm y ∧ u ∉ P0_1 ∧ u ∉ C.F.P1 ∧ u ∉ C.F.P2 := fun u hu ↦
          ⟨(hP_av u hu).1, hpm1_sy ▸ (hP_av u hu).2.1, fun h ↦ by
            rcases List.mem_append.mp h with h0 | hq; exact (hP_av u hu).2.2.1 h0; exact hQP_disj u (List.mem_reverse.mp hq) hu,
            (hP_av u hu).2.2.2.1, (hP_av u hu).2.2.2.2⟩
        obtain ⟨D, dB, _, hD_P, hEar⟩ :=
          threeFan_ear_between_P1_P2 hbr h4 M hnonadj hnc pm1 hpm1_adj hxy1 P0_1 C.F.P1 C.F.P2
            hP0_1 (altChain_congr_pm C.F.hP1 hP1_eq1) C.F.hP1_ne (altChain_congr_pm C.F.hP2 hP2_eq1) C.F.hP2_ne
            hP0_1_av (fun u hu ↦ ⟨(C.F.hP1_av u hu).1, hpm1_sy ▸ (C.F.hP1_av u hu).2⟩)
            (fun u hu ↦ ⟨(C.F.hP2_av u hu).1, hpm1_sy ▸ (C.F.hP2_av u hu).2⟩)
            (fun u hu0 hu1 ↦ by rcases List.mem_append.mp hu0 with h | h; exact C.F.h01 u h hu1; exact (hQ_av u (List.mem_reverse.mp h)).2.2.2.1 hu1)
            (fun u hu0 hu2 ↦ by rcases List.mem_append.mp hu0 with h | h; exact C.F.h02 u h hu2; exact (hQ_av u (List.mem_reverse.mp h)).2.2.2.2 hu2)
            C.F.h12
        rcases hEar with ⟨a, v_b, L, ha, hvb, hL, hL_av⟩ | ⟨v_b, a, L, hvb, ha, hL, hL_av, hL_D⟩
        · have hL_eq : ∀ u ∈ L, C.F.pm u = pm1 u := fun u hu ↦
            (hpm1_out u (hL_av u hu).1 (fun h ↦ (hL_av u hu).2.2.1 (List.mem_append_right _ (List.mem_reverse.mpr h)))).symm
          exact not_pfaffian_bicBoth_H29i_of_H hpf hadj hdegW hdegU C.F.pm C.F.hpm C.F.hxy
            C.uA C.uB C.huAB C.wA C.wB C.hwAB C.F.P0 C.F.P1 C.F.P2 L C.F.hP0 C.F.hP1 C.F.hP2 C.F.hP1_ne C.F.hP2_ne
            a v_b ha hvb (by rw [← hP2_eq1 v_b hvb]; exact altChain_congr_pm hL hL_eq) C.hTx C.hTy C.hAx C.hAy C.hBx C.hBy
            C.F.hP0_av C.F.hP1_av C.F.hP2_av (fun u hu ↦ ⟨(hL_av u hu).1, hpm1_sy ▸ (hL_av u hu).2.1⟩)
            C.F.h01 C.F.h02 (fun u hu0 huL ↦ (hL_av u huL).2.2.1 (List.mem_append_left _ hu0))
            C.F.h12 (fun u hu1 huL ↦ (hL_av u huL).2.2.2.1 hu1) (fun u hu2 huL ↦ (hL_av u huL).2.2.2.2 hu2)
        · have hL_notP : ∀ u ∈ L, u ∉ P := fun u huL huP ↦
            hL_D u huL ⟨((u, pm1 u), false), hpm1_adj u⟩ rfl (hD_P P (P0_1[iw]'hiw1) (List.getElem_mem hiw1) hP_1 hP_1_av u huP ⟨((u, pm1 u), false), hpm1_adj u⟩ rfl)
          obtain ⟨pm2, hpm2_adj, hpm2_out, hpm2_x, hxy2, hsy0, hsyne, hP0_2, hP0_2_av, _⟩ :=
            threeFan_flip_Cy pm1 hpm1_adj hxy1 P0_1 P iw hiw1 hP0_1 hP_1 hP0_1_av
              (fun u hu ↦ ⟨(hP_1_av u hu).1, (hP_1_av u hu).2.1, (hP_1_av u hu).2.2.1⟩)
          let P0_2 := if P = [] then P0_1.drop (iw + 1) else P.dropLast.reverse ++ P0_1[iw]'hiw1 :: P0_1.drop (iw + 1)
          have hP0_2_sub : ∀ u ∈ P0_2, u ∈ P0_1 ∨ u ∈ P := by
            intro u hu; by_cases hP0 : P = []
            · simp [P0_2, hP0] at hu; exact Or.inl (List.mem_of_mem_drop hu)
            · simp only [P0_2, hP0, ↓reduceIte, List.mem_append, List.mem_reverse, List.mem_cons] at hu
              rcases hu with h1 | rfl | h2
              · exact Or.inr (List.dropLast_subset P h1)
              · exact Or.inl (List.getElem_mem hiw1)
              · exact Or.inl (List.mem_of_mem_drop h2)
          have hP1_eq2 : ∀ u ∈ C.F.P1, pm2 u = pm1 u := fun u hu ↦
            hpm2_out u (hpm1_sy ▸ (C.F.hP1_av u hu).2) (fun h ↦ by
              rcases List.mem_append.mp (List.mem_of_mem_take h) with h0 | hq
              exact C.F.h01 u h0 hu; exact (hQ_av u (List.mem_reverse.mp hq)).2.2.2.1 hu) (fun h ↦ (hP_av u h).2.2.2.1 hu)
          have hP2_eq2 : ∀ u ∈ C.F.P2, pm2 u = pm1 u := fun u hu ↦
            hpm2_out u (hpm1_sy ▸ (C.F.hP2_av u hu).2) (fun h ↦ by
              rcases List.mem_append.mp (List.mem_of_mem_take h) with h0 | hq
              exact C.F.h02 u h0 hu; exact (hQ_av u (List.mem_reverse.mp hq)).2.2.2.2 hu) (fun h ↦ (hP_av u h).2.2.2.2 hu)
          have hL_eq2 : ∀ u ∈ L, pm2 u = pm1 u := fun u hu ↦
            hpm2_out u (hL_av u hu).2.1 (fun h ↦ (hL_av u hu).2.2.1 (List.mem_of_mem_take h)) (hL_notP u hu)
          have hnsy2 : ∀ u, u ∉ P0_1 → u ∉ P → u ≠ pm2.symm y := by
            intro u h0 hp h; by_cases hPn : P = []
            · rw [hsy0 hPn] at h; exact h0 (h ▸ List.getElem_mem hiw1)
            · rw [hsyne hPn] at h; exact hp (h ▸ List.getLast_mem hPn)
          have hY2 : G.adj (pm2.symm y).1.1 C.wB := by
            by_cases hPn : P = []; · rw [hsy0 hPn, hget1]; exact hPy.1 hPn
            · rw [hsyne hPn]; exact hPy.2 hPn
          exact not_pfaffian_bicBoth_H29i_of_H hpf hadj hdegW hdegU pm2 hpm2_adj hxy2
            C.uB C.uA huBA C.wB C.wA hwBA P0_2 C.F.P2 C.F.P1 L
            hP0_2 (altChain_congr_pm (altChain_congr_pm C.F.hP2 hP2_eq1) hP2_eq2)
            (altChain_congr_pm (altChain_congr_pm C.F.hP1 hP1_eq1) hP1_eq2) C.F.hP2_ne C.F.hP1_ne
            v_b a hvb ha (by rw [hP1_eq2 a ha]; exact altChain_congr_pm hL hL_eq2)
            (by rw [hpm2_x, hpm1_x]; exact hQx) hY2
            (by rw [hP2_eq2 _ (List.head_mem C.F.hP2_ne), hP2_eq1 _ (List.head_mem C.F.hP2_ne)]; exact C.hBx) C.hBy
            (by rw [hP1_eq2 _ (List.head_mem C.F.hP1_ne), hP1_eq1 _ (List.head_mem C.F.hP1_ne)]; exact C.hAx) C.hAy
            hP0_2_av (fun u hu ↦ ⟨(C.F.hP2_av u hu).1, hnsy2 u (fun h ↦ by rcases List.mem_append.mp h with h0 | hq; exact C.F.h02 u h0 hu; exact (hQ_av u (List.mem_reverse.mp hq)).2.2.2.2 hu) (fun h ↦ (hP_av u h).2.2.2.2 hu)⟩)
            (fun u hu ↦ ⟨(C.F.hP1_av u hu).1, hnsy2 u (fun h ↦ by rcases List.mem_append.mp h with h0 | hq; exact C.F.h01 u h0 hu; exact (hQ_av u (List.mem_reverse.mp hq)).2.2.2.1 hu) (fun h ↦ (hP_av u h).2.2.2.1 hu)⟩)
            (fun u hu ↦ ⟨(hL_av u hu).1, hnsy2 u (hL_av u hu).2.2.1 (hL_notP u hu)⟩)
            (fun u hu0 hu2 ↦ by
              rcases hP0_2_sub u hu0 with h | h
              · rcases List.mem_append.mp h with h0 | hq
                · exact C.F.h02 u h0 hu2
                · exact (hQ_av u (List.mem_reverse.mp hq)).2.2.2.2 hu2
              · exact (hP_av u h).2.2.2.2 hu2)
            (fun u hu0 hu1 ↦ by
              rcases hP0_2_sub u hu0 with h | h
              · rcases List.mem_append.mp h with h0 | hq
                · exact C.F.h01 u h0 hu1
                · exact (hQ_av u (List.mem_reverse.mp hq)).2.2.2.1 hu1
              · exact (hP_av u h).2.2.2.1 hu1)
            (fun u hu0 huL ↦ by rcases hP0_2_sub u hu0 with h | h; exact (hL_av u huL).2.2.1 h; exact hL_notP u huL h)
            (fun u hu2 hu1 ↦ C.F.h12 u hu1 hu2) (fun u hu2 huL ↦ (hL_av u huL).2.2.2.2 hu2) (fun u hu1 huL ↦ (hL_av u huL).2.2.2.1 hu1)
  | atP0 iz hiz Q hQ hQx hQ_av =>
    cases eY with
    | shared hY =>
      exfalso
      obtain ⟨D, dB, hD_Q, _, hEar⟩ :=
        threeFan_ear_between_P1_P2 hbr h4 M hnonadj hnc C.F.pm C.F.hpm C.F.hxy C.F.P0 C.F.P1 C.F.P2
          C.F.hP0 C.F.hP1 C.F.hP1_ne C.F.hP2 C.F.hP2_ne C.F.hP0_av C.F.hP1_av C.F.hP2_av C.F.h01 C.F.h02 C.F.h12
      rcases hEar with ⟨a, v_b, L, ha, hvb, hL, hL_av⟩ | ⟨v_b, a, L, hvb, ha, hL, hL_av, hL_D⟩
      · exact not_pfaffian_bicBoth_H29i_of_H hpf hadj hdegW hdegU C.F.pm C.F.hpm C.F.hxy
          C.uA C.uB C.huAB C.wA C.wB C.hwAB C.F.P0 C.F.P1 C.F.P2 L C.F.hP0 C.F.hP1 C.F.hP2 C.F.hP1_ne C.F.hP2_ne
          a v_b ha hvb hL C.hTx C.hTy C.hAx C.hAy C.hBx C.hBy
          C.F.hP0_av C.F.hP1_av C.F.hP2_av (fun u hu ↦ ⟨(hL_av u hu).1, (hL_av u hu).2.1⟩)
          C.F.h01 C.F.h02 (fun u hu0 huL ↦ (hL_av u huL).2.2.1 hu0)
          C.F.h12 (fun u hu1 huL ↦ (hL_av u huL).2.2.2.1 hu1) (fun u hu2 huL ↦ (hL_av u huL).2.2.2.2 hu2)
      · have hL_notQ : ∀ u ∈ L, u ∉ Q := fun u huL huQ ↦
          hL_D u huL ⟨((u, C.F.pm u), false), C.F.hpm u⟩ rfl (hD_Q Q (C.F.P0[iz]'hiz) (List.getElem_mem hiz) hQ hQ_av u huQ ⟨((u, C.F.pm u), false), C.F.hpm u⟩ rfl)
        obtain ⟨pm', hpm'_adj, hpm'_out, hpm'_sy, hxy', hx0, hxne, hP0', hP0'_av, _, _⟩ :=
          threeFan_flip_Cx C.F.pm C.F.hpm C.F.hxy C.F.P0 Q iz hiz C.F.hP0 hQ C.F.hP0_av
            (fun u hu ↦ ⟨(hQ_av u hu).1, (hQ_av u hu).2.1, (hQ_av u hu).2.2.1⟩)
        let P0' := C.F.P0.take iz ++ Q.reverse
        have hP1_eq : ∀ u ∈ C.F.P1, pm' u = C.F.pm u := fun u hu ↦
          hpm'_out u (C.F.hP1_av u hu).1 (fun h ↦ (hQ_av u h).2.2.2.1 hu) (fun h ↦ C.F.h01 u (List.mem_of_mem_drop h) hu)
        have hP2_eq : ∀ u ∈ C.F.P2, pm' u = C.F.pm u := fun u hu ↦
          hpm'_out u (C.F.hP2_av u hu).1 (fun h ↦ (hQ_av u h).2.2.2.2 hu) (fun h ↦ C.F.h02 u (List.mem_of_mem_drop h) hu)
        have hL_eq : ∀ u ∈ L, pm' u = C.F.pm u := fun u hu ↦
          hpm'_out u (hL_av u hu).1 (hL_notQ u hu) (fun h ↦ (hL_av u hu).2.2.1 (List.mem_of_mem_drop h))
        have hX' : G.adj C.uA (pm' x).1.1 := by
          by_cases hQn : Q = []; · rw [hx0 hQn]; exact hQx.1 hQn
          · rw [hxne hQn]; exact hQx.2 hQn
        exact not_pfaffian_bicBoth_H29i_of_H hpf hadj hdegW hdegU pm' hpm'_adj hxy'
          C.uB C.uA huBA C.wB C.wA hwBA P0' C.F.P2 C.F.P1 L
          hP0' (altChain_congr_pm C.F.hP2 hP2_eq) (altChain_congr_pm C.F.hP1 hP1_eq) C.F.hP2_ne C.F.hP1_ne
          v_b a hvb ha (by rw [hP1_eq a ha]; exact altChain_congr_pm hL hL_eq)
          hX' (by rw [hpm'_sy]; exact hY)
          (by rw [hP2_eq _ (List.head_mem C.F.hP2_ne)]; exact C.hBx) C.hBy
          (by rw [hP1_eq _ (List.head_mem C.F.hP1_ne)]; exact C.hAx) C.hAy
          hP0'_av (fun u hu ↦ ⟨(C.F.hP2_av u hu).1, hpm'_sy ▸ (C.F.hP2_av u hu).2⟩)
          (fun u hu ↦ ⟨(C.F.hP1_av u hu).1, hpm'_sy ▸ (C.F.hP1_av u hu).2⟩)
          (fun u hu ↦ ⟨(hL_av u hu).1, hpm'_sy ▸ (hL_av u hu).2.1⟩)
          (fun u hu0 hu2 ↦ by rcases List.mem_append.mp hu0 with h | h; exact C.F.h02 u (List.mem_of_mem_take h) hu2; exact (hQ_av u (List.mem_reverse.mp h)).2.2.2.2 hu2)
          (fun u hu0 hu1 ↦ by rcases List.mem_append.mp hu0 with h | h; exact C.F.h01 u (List.mem_of_mem_take h) hu1; exact (hQ_av u (List.mem_reverse.mp h)).2.2.2.1 hu1)
          (fun u hu0 huL ↦ by rcases List.mem_append.mp hu0 with h | h; exact (hL_av u huL).2.2.1 (List.mem_of_mem_take h); exact hL_notQ u huL (List.mem_reverse.mp h))
          (fun u hu2 hu1 ↦ C.F.h12 u hu1 hu2) (fun u hu2 huL ↦ (hL_av u huL).2.2.2.2 hu2) (fun u hu1 huL ↦ (hL_av u huL).2.2.2.1 hu1)
    | atY P hP_ne hP hPy hP_av =>
      by_cases hQP : ∃ v, v ∈ Q ∧ v ∈ P
      · exact hSplice Q P (C.F.pm (C.F.P0[iz]'hiz)) (C.F.pm.symm y) hQ hP hQ_av hP_av hQP
      · exfalso
        have hQP_disj : ∀ u ∈ Q, u ∉ P := fun u hu hp ↦ hQP ⟨u, hu, hp⟩
        obtain ⟨pm1, hpm1_adj, hpm1_out, hpm1_x, hpm1_sy, hxy1, hP0_1, hP0_1_av⟩ :=
          threeFan_flip_Py C.F.pm C.F.hpm C.F.hxy C.F.P0 P hP_ne C.F.hP0 hP C.F.hP0_av
            (fun u hu ↦ ⟨(hP_av u hu).1, (hP_av u hu).2.1, (hP_av u hu).2.2.1⟩)
        let P0_1 := P.dropLast.reverse ++ C.F.pm.symm y :: C.F.P0
        have hP1_eq1 : ∀ u ∈ C.F.P1, pm1 u = C.F.pm u := fun u hu ↦ hpm1_out u (C.F.hP1_av u hu).2 (fun h ↦ (hP_av u h).2.2.2.1 hu)
        have hP2_eq1 : ∀ u ∈ C.F.P2, pm1 u = C.F.pm u := fun u hu ↦ hpm1_out u (C.F.hP2_av u hu).2 (fun h ↦ (hP_av u h).2.2.2.2 hu)
        have hQ_eq1 : ∀ u ∈ Q, pm1 u = C.F.pm u := fun u hu ↦ hpm1_out u (hQ_av u hu).2.1 (hQP_disj u hu)
        let iz1 := P.length + iz
        have hP_pos : 0 < P.length := List.length_pos_iff_ne_nil.mpr hP_ne
        have hiz1 : iz1 < P0_1.length := by simp [P0_1, iz1]; omega
        have hget1 : P0_1[iz1]'hiz1 = C.F.P0[iz]'hiz := by
          simp only [P0_1, iz1, List.getElem_append_right (by simp; omega : P.dropLast.reverse.length ≤ P.length + iz)]
          exact Eq.trans (by congr 1; simp; omega) (List.getElem_cons_succ (a := C.F.pm.symm y) (as := C.F.P0) (i := iz) (by simp; omega))
        have hpm1_z : pm1 (P0_1[iz1]'hiz1) = C.F.pm (C.F.P0[iz]'hiz) := by
          rw [hget1]; exact hpm1_out _ (C.F.hP0_av _ (List.getElem_mem hiz)).2 (fun h ↦ (hP_av _ h).2.2.1 (List.getElem_mem hiz))
        have hQ_1 : AltChain H pm1 x (pm1 (P0_1[iz1]'hiz1)) Q := by rw [hpm1_z]; exact altChain_congr_pm hQ hQ_eq1
        have hQ_1_av : ∀ u ∈ Q, u ≠ x ∧ u ≠ pm1.symm y ∧ u ∉ P0_1 ∧ u ∉ C.F.P1 ∧ u ∉ C.F.P2 := fun u hu ↦
          ⟨(hQ_av u hu).1, fun h ↦ hQP_disj u hu (by rw [h, hpm1_sy]; exact List.getLast_mem hP_ne), fun h ↦ by
            rcases List.mem_append.mp h with h1 | h2
            · exact hQP_disj u hu (List.dropLast_subset P (List.mem_reverse.mp h1))
            · rcases List.mem_cons.mp h2 with heq | h0; exact (hQ_av u hu).2.1 heq; exact (hQ_av u hu).2.2.1 h0,
            (hQ_av u hu).2.2.2.1, (hQ_av u hu).2.2.2.2⟩
        obtain ⟨D, dB, hD_Q, _, hEar⟩ :=
          threeFan_ear_between_P1_P2 hbr h4 M hnonadj hnc pm1 hpm1_adj hxy1 P0_1 C.F.P1 C.F.P2
            hP0_1 (altChain_congr_pm C.F.hP1 hP1_eq1) C.F.hP1_ne (altChain_congr_pm C.F.hP2 hP2_eq1) C.F.hP2_ne
            hP0_1_av (fun u hu ↦ ⟨(C.F.hP1_av u hu).1, fun h ↦ (hP_av _ (List.getLast_mem hP_ne)).2.2.2.1 (hpm1_sy ▸ h ▸ hu)⟩)
            (fun u hu ↦ ⟨(C.F.hP2_av u hu).1, fun h ↦ (hP_av _ (List.getLast_mem hP_ne)).2.2.2.2 (hpm1_sy ▸ h ▸ hu)⟩)
            (fun u hu0 hu1 ↦ by
              rcases List.mem_append.mp hu0 with h1 | h2
              · exact (hP_av u (List.dropLast_subset P (List.mem_reverse.mp h1))).2.2.2.1 hu1
              · rcases List.mem_cons.mp h2 with rfl | h0; exact (C.F.hP1_av _ hu1).2 rfl; exact C.F.h01 u h0 hu1)
            (fun u hu0 hu2 ↦ by
              rcases List.mem_append.mp hu0 with h1 | h2
              · exact (hP_av u (List.dropLast_subset P (List.mem_reverse.mp h1))).2.2.2.2 hu2
              · rcases List.mem_cons.mp h2 with rfl | h0; exact (C.F.hP2_av _ hu2).2 rfl; exact C.F.h02 u h0 hu2)
            C.F.h12
        rcases hEar with ⟨a, v_b, L, ha, hvb, hL, hL_av⟩ | ⟨v_b, a, L, hvb, ha, hL, hL_av, hL_D⟩
        · have hL_eq : ∀ u ∈ L, C.F.pm u = pm1 u := fun u hu ↦ by
            symm; apply hpm1_out u (fun h ↦ (hL_av u hu).2.2.1 (List.mem_append_right _ (h ▸ List.mem_cons_self)))
            intro huP; obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp huP
            by_cases hlast : k = P.length - 1
            · exact (hL_av u hu).2.1 (by rw [hpm1_sy, List.getLast_eq_getElem, ← hget]; congr 1)
            · exact (hL_av u hu).2.2.1 (List.mem_append_left _ (List.mem_reverse.mpr (List.mem_iff_getElem.mpr ⟨k, by simp; omega, by rw [List.getElem_dropLast]; exact hget⟩)))
          exact not_pfaffian_bicBoth_H29i_of_H hpf hadj hdegW hdegU C.F.pm C.F.hpm C.F.hxy
            C.uA C.uB C.huAB C.wA C.wB C.hwAB C.F.P0 C.F.P1 C.F.P2 L C.F.hP0 C.F.hP1 C.F.hP2 C.F.hP1_ne C.F.hP2_ne
            a v_b ha hvb (by rw [← hP2_eq1 v_b hvb]; exact altChain_congr_pm hL hL_eq) C.hTx C.hTy C.hAx C.hAy C.hBx C.hBy
            C.F.hP0_av C.F.hP1_av C.F.hP2_av (fun u hu ↦ ⟨(hL_av u hu).1, fun h ↦ (hL_av u hu).2.2.1 (List.mem_append_right _ (h ▸ List.mem_cons_self))⟩)
            C.F.h01 C.F.h02 (fun u hu0 huL ↦ (hL_av u huL).2.2.1 (List.mem_append_right _ (List.mem_cons_of_mem _ hu0)))
            C.F.h12 (fun u hu1 huL ↦ (hL_av u huL).2.2.2.1 hu1) (fun u hu2 huL ↦ (hL_av u huL).2.2.2.2 hu2)
        · have hL_notQ : ∀ u ∈ L, u ∉ Q := fun u huL huQ ↦
            hL_D u huL ⟨((u, pm1 u), false), hpm1_adj u⟩ rfl (hD_Q Q (P0_1[iz1]'hiz1) (List.getElem_mem hiz1) hQ_1 hQ_1_av u huQ ⟨((u, pm1 u), false), hpm1_adj u⟩ rfl)
          obtain ⟨pm2, hpm2_adj, hpm2_out, hpm2_sy, hxy2, hx0, hxne, hP0_2, hP0_2_av, _, _⟩ :=
            threeFan_flip_Cx pm1 hpm1_adj hxy1 P0_1 Q iz1 hiz1 hP0_1 hQ_1 hP0_1_av
              (fun u hu ↦ ⟨(hQ_1_av u hu).1, (hQ_1_av u hu).2.1, (hQ_1_av u hu).2.2.1⟩)
          let P0_2 := P0_1.take iz1 ++ Q.reverse
          have hP0_1_disj1 : ∀ u ∈ P0_1, u ∉ C.F.P1 := fun u hu0 hu1 ↦ by
            rcases List.mem_append.mp hu0 with h1 | h2
            · exact (hP_av u (List.dropLast_subset P (List.mem_reverse.mp h1))).2.2.2.1 hu1
            · rcases List.mem_cons.mp h2 with rfl | h0; exact (C.F.hP1_av _ hu1).2 rfl; exact C.F.h01 u h0 hu1
          have hP0_1_disj2 : ∀ u ∈ P0_1, u ∉ C.F.P2 := fun u hu0 hu2 ↦ by
            rcases List.mem_append.mp hu0 with h1 | h2
            · exact (hP_av u (List.dropLast_subset P (List.mem_reverse.mp h1))).2.2.2.2 hu2
            · rcases List.mem_cons.mp h2 with rfl | h0; exact (C.F.hP2_av _ hu2).2 rfl; exact C.F.h02 u h0 hu2
          have hP1_eq2 : ∀ u ∈ C.F.P1, pm2 u = pm1 u := fun u hu ↦
            hpm2_out u (C.F.hP1_av u hu).1 (fun h ↦ (hQ_av u h).2.2.2.1 hu) (fun h ↦ hP0_1_disj1 u (List.mem_of_mem_drop h) hu)
          have hP2_eq2 : ∀ u ∈ C.F.P2, pm2 u = pm1 u := fun u hu ↦
            hpm2_out u (C.F.hP2_av u hu).1 (fun h ↦ (hQ_av u h).2.2.2.2 hu) (fun h ↦ hP0_1_disj2 u (List.mem_of_mem_drop h) hu)
          have hL_eq2 : ∀ u ∈ L, pm2 u = pm1 u := fun u hu ↦
            hpm2_out u (hL_av u hu).1 (hL_notQ u hu) (fun h ↦ (hL_av u hu).2.2.1 (List.mem_of_mem_drop h))
          have hX2 : G.adj C.uA (pm2 x).1.1 := by
            by_cases hQn : Q = []; · rw [hx0 hQn, hpm1_z]; exact hQx.1 hQn
            · rw [hxne hQn, hQ_eq1 _ (List.head_mem hQn)]; exact hQx.2 hQn
          exact not_pfaffian_bicBoth_H29i_of_H hpf hadj hdegW hdegU pm2 hpm2_adj hxy2
            C.uB C.uA huBA C.wB C.wA hwBA P0_2 C.F.P2 C.F.P1 L
            hP0_2 (altChain_congr_pm (altChain_congr_pm C.F.hP2 hP2_eq1) hP2_eq2)
            (altChain_congr_pm (altChain_congr_pm C.F.hP1 hP1_eq1) hP1_eq2) C.F.hP2_ne C.F.hP1_ne
            v_b a hvb ha (by rw [hP1_eq2 a ha]; exact altChain_congr_pm hL hL_eq2)
            hX2 (by rw [hpm2_sy, hpm1_sy]; exact hPy)
            (by rw [hP2_eq2 _ (List.head_mem C.F.hP2_ne), hP2_eq1 _ (List.head_mem C.F.hP2_ne)]; exact C.hBx) C.hBy
            (by rw [hP1_eq2 _ (List.head_mem C.F.hP1_ne), hP1_eq1 _ (List.head_mem C.F.hP1_ne)]; exact C.hAx) C.hAy
            hP0_2_av (fun u hu ↦ ⟨(C.F.hP2_av u hu).1, fun h ↦ (hP_av _ (List.getLast_mem hP_ne)).2.2.2.2 (by rw [← hpm1_sy, ← hpm2_sy, ← h]; exact hu)⟩)
            (fun u hu ↦ ⟨(C.F.hP1_av u hu).1, fun h ↦ (hP_av _ (List.getLast_mem hP_ne)).2.2.2.1 (by rw [← hpm1_sy, ← hpm2_sy, ← h]; exact hu)⟩)
            (fun u hu ↦ ⟨(hL_av u hu).1, hpm2_sy ▸ (hL_av u hu).2.1⟩)
            (fun u hu0 hu2 ↦ by rcases List.mem_append.mp hu0 with h | h; exact hP0_1_disj2 u (List.mem_of_mem_take h) hu2; exact (hQ_av u (List.mem_reverse.mp h)).2.2.2.2 hu2)
            (fun u hu0 hu1 ↦ by rcases List.mem_append.mp hu0 with h | h; exact hP0_1_disj1 u (List.mem_of_mem_take h) hu1; exact (hQ_av u (List.mem_reverse.mp h)).2.2.2.1 hu1)
            (fun u hu0 huL ↦ by rcases List.mem_append.mp hu0 with h | h; exact (hL_av u huL).2.2.1 (List.mem_of_mem_take h); exact hL_notQ u huL (List.mem_reverse.mp h))
            (fun u hu2 hu1 ↦ C.F.h12 u hu1 hu2) (fun u hu2 huL ↦ (hL_av u huL).2.2.2.2 hu2) (fun u hu1 huL ↦ (hL_av u huL).2.2.2.1 hu1)
    | atP0 iw hiw P hP hPy hP_av =>
      exact hbicBoth_H35e_false hpf hadj hdegW hdegU hbr h4 M hnonadj hnc hu1_2 hu2_2 hw1_2 hw2_2
        C.F.pm C.F.hpm C.F.hxy C.uA C.uB C.huAB C.wA C.wB C.hwAB C.F.P0 C.F.P1 C.F.P2 Q P iz iw hiz hiw
        C.F.hP0 C.F.hP1 C.F.hP2 C.F.hP1_ne C.F.hP2_ne hQ hP C.hTx C.hTy C.hAx C.hAy C.hBx C.hBy hQx hPy
        C.F.hP0_av C.F.hP1_av C.F.hP2_av hQ_av hP_av C.F.h01 C.F.h02 C.F.h12

end Case5GeneralPart21

end MathLean.Erdos151.D5.BicBoth

-- === Merged from hbicBoth_caseB_case5_part22.lean ===
/-!
# D5 hbicBoth Case B — Case 5 Part 22 (FINAL): `threeFan_escape_from_P1`, `hbicBoth_case5_of_H35a`, and unconditional `hbicBoth_case5`
-/


namespace MathLean.Erdos151.D5.BicBoth

open MathLean.Erdos151.C4
open MathLean.Erdos151.D1
open MathLean.Erdos151.D2
open MathLean.Erdos151.D3
open MathLean.Erdos151.D4
open MathLean.Erdos151.D5
open MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.SphereMap
open MathLean.Erdos151.D5.CaseB2
open MathLean.Erdos151.D5.BicW
open MathLean.Erdos151.D5.BicWCaseB

section Case5GeneralPart22

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

lemma threeFan_swap_P0_P1_full {H : BipGraph U W} (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    {x : U} {y : W} (hxy : pm x ≠ y)
    (P0 P1 : List U)
    (hP0 : AltChain H pm (pm.symm y) (pm x) P0)
    (hP1 : AltChain H pm x y P1) (hP1_ne : P1 ≠ [])
    (hP0_av : ∀ u ∈ P0, u ≠ x ∧ u ≠ pm.symm y)
    (hP1_av : ∀ u ∈ P1, u ≠ x ∧ u ≠ pm.symm y)
    (h01 : ∀ u ∈ P0, u ∉ P1) :
    let P0' : List U := P1.dropLast.reverse
    let P1' : List U := (pm.symm y :: P0).reverse
    ∃ (pm' : U ≃ W),
      (∀ u, H.adj u (pm' u)) ∧
      (∀ u, u ≠ x → u ≠ pm.symm y → u ∉ P0 → u ∉ P1 → pm' u = pm u) ∧
      pm' x = pm (P1.head hP1_ne) ∧
      pm'.symm y = P1.getLast hP1_ne ∧
      pm' x ≠ y ∧
      AltChain H pm' (pm'.symm y) (pm' x) P0' ∧
      AltChain H pm' x y P1' ∧
      P1' ≠ [] ∧
      pm' (P1'.head (by simp [P1'])) = pm x ∧
      P1'.getLast (by simp [P1']) = pm.symm y ∧
      (∀ u ∈ P0', u ≠ x ∧ u ≠ pm'.symm y) ∧
      (∀ u ∈ P1', u ≠ x ∧ u ≠ pm'.symm y) ∧
      (∀ u ∈ P0', u ∉ P1') ∧
      (∀ k (hk : k + 1 < P1.length), pm' (P1[k]'(by omega)) = pm (P1[k + 1]'hk)) ∧
      (∀ k (hk : k + 1 < P1'.length), pm' (P1'[k + 1]'hk) = pm (P1'[k]'(by omega))) := by
  let P0' : List U := P1.dropLast.reverse
  let P1' : List U := (pm.symm y :: P0).reverse
  let C : List U := pm.symm y :: (P0 ++ x :: P1)
  have hsy_ne_x : pm.symm y ≠ x := fun h ↦ hxy (by rw [← h, pm.apply_symm_apply])
  have hP1_pos : 0 < P1.length := List.length_pos_iff_ne_nil.mpr hP1_ne
  have hC_nd : C.Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_append, List.mem_cons, not_or]
      exact ⟨fun h ↦ (hP0_av _ h).2 rfl, hsy_ne_x, fun h ↦ (hP1_av _ h).2 rfl⟩
    · rw [List.nodup_append]
      refine ⟨hP0.nodup, List.nodup_cons.mpr ⟨fun h ↦ (hP1_av x h).1 rfl, hP1.nodup⟩, fun u hu0 v hv1 h ↦ ?_⟩
      subst h; rcases List.mem_cons.mp hv1 with rfl | hu1
      · exact (hP0_av _ hu0).1 rfl
      · exact h01 u hu0 hu1
  have hC_len : 2 ≤ C.length := by simp [C]; omega
  have hC_ne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hC_0 : C[0]'(by omega) = pm.symm y := rfl
  have hC_P0 : ∀ j (hj : j < P0.length), C[j + 1]'(by simp [C]; omega) = P0[j]'hj := by
    intro j hj; change (P0 ++ x :: P1)[j]'(by simp; omega) = _; rw [List.getElem_append_left hj]
  have hC_x : C[P0.length + 1]'(by simp [C]) = x := by
    change (P0 ++ x :: P1)[P0.length]'(by simp) = _
    rw [List.getElem_append_right (le_refl _)]; simp
  have hC_P1 : ∀ j (hj : j < P1.length), C[P0.length + 2 + j]'(by simp [C]; omega) = P1[j]'hj := by
    intro j hj
    have hidx : P0.length + 2 + j = (P0.length + 1 + j) + 1 := by omega
    trans C[(P0.length + 1 + j) + 1]'(by simp [C]; omega)
    · congr 1
    · change (P0 ++ x :: P1)[P0.length + 1 + j]'(by simp; omega) = _
      rw [List.getElem_append_right (by omega)]
      have hsub : P0.length + 1 + j - P0.length = j + 1 := by omega
      simp only [hsub, List.getElem_cons_succ]
  have hC_adj : ∀ i (hi : i < C.length),
      H.adj (C[i]'hi) (pm (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))) := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      have hmod : (0 + 1) % C.length = 1 := Nat.mod_eq_of_lt (by omega)
      rw [hC_0]
      by_cases hP0nil : P0 = []
      · have h1 : C[(0 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = x := by
          exact Eq.trans (by congr 1; simp [hmod, hP0nil]) hC_x
        rw [h1]; exact hP0.empty_adj (by simp [hP0nil])
      · have hP0pos : 0 < P0.length := List.length_pos_iff_ne_nil.mpr hP0nil
        have h1 : C[(0 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = P0[0]'hP0pos := by
          exact Eq.trans (by simp only [hmod]) (hC_P0 0 hP0pos)
        rw [h1]; exact hP0.head_adj hP0pos
    · by_cases hiP0 : i < P0.length + 1
      · have h1 : C[i]'hi = P0[i - 1]'(by omega) := by
          exact Eq.trans (by congr 1; omega) (hC_P0 (i - 1) (by omega))
        have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt (by simp [C]; omega)
        rw [h1]
        by_cases hlast : i = P0.length
        · have h2 : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = x := by
            exact Eq.trans (by congr 1; omega) hC_x
          rw [h2]; simpa [hlast] using hP0.last_adj (by omega)
        · have h2 : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = P0[i]'(by omega) := by
            exact Eq.trans (by simp only [hmod]) (hC_P0 i (by omega))
          rw [h2]; have hmid := hP0.mid_adj (i - 1) (by omega)
          have hget : P0[i - 1 + 1]'(by omega) = P0[i]'(by omega) := by congr 1; omega
          rwa [hget] at hmid
      · by_cases hix : i = P0.length + 1
        · have h1 : C[i]'hi = x := Eq.trans (by simp only [hix]) hC_x
          have hmod : (i + 1) % C.length = P0.length + 2 + 0 := by rw [Nat.mod_eq_of_lt (by simp [C]; omega)]; omega
          have h2 : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = P1[0]'hP1_pos := by
            exact Eq.trans (by simp only [hmod]) (hC_P1 0 hP1_pos)
          rw [h1, h2]; exact hP1.head_adj hP1_pos
        · let j := i - (P0.length + 2)
          have hj : j < P1.length := by simp [C] at hi; omega
          have h1 : C[i]'hi = P1[j]'hj := by
            exact Eq.trans (by congr 1; omega) (hC_P1 j hj)
          rw [h1]
          by_cases hlast : j + 1 < P1.length
          · have hmod : (i + 1) % C.length = P0.length + 2 + (j + 1) := by rw [Nat.mod_eq_of_lt (by simp [C]; omega)]; omega
            have h2 : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = P1[j + 1]'hlast := by
              exact Eq.trans (by simp only [hmod]) (hC_P1 (j + 1) hlast)
            rw [h2]; exact hP1.mid_adj j hlast
          · have hmod : (i + 1) % C.length = 0 := by
              have : i + 1 = C.length := by simp [C] at hi ⊢; omega
              rw [this, Nat.mod_self]
            have h2 : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = pm.symm y := by simp only [hmod]; rfl
            rw [h2, pm.apply_symm_apply]
            have heq : j = P1.length - 1 := by omega
            simpa [heq] using hP1.last_adj hP1_pos
  obtain ⟨hpm'_adj, hpm'_out, hpm'_C, _⟩ := altCycle_flip_backwards pm hpm C hC_nd hC_len hC_adj
  let pm' : U ≃ W := (cycPermList C hC_nd hC_ne).trans pm
  have hpm'_out' : ∀ u, u ≠ x → u ≠ pm.symm y → u ∉ P0 → u ∉ P1 → pm' u = pm u := by
    intro u h1 h2 h3 h4; apply hpm'_out
    simp only [C, List.mem_cons, List.mem_append, not_or]; exact ⟨h2, h3, h1, h4⟩
  have hpm'_x : pm' x = pm (P1.head hP1_ne) := by
    have h1 := hpm'_C (P0.length + 1) (by simp [C])
    have hmod : (P0.length + 1 + 1) % C.length = P0.length + 2 + 0 := by rw [Nat.mod_eq_of_lt (by simp [C]; omega)]
    have h2 : C[(P0.length + 1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = P1[0]'hP1_pos := by
      exact Eq.trans (by simp only [hmod]) (hC_P1 0 hP1_pos)
    rw [hC_x, h2, ← List.head_eq_getElem_zero hP1_ne] at h1; exact h1
  have hpm'_P1_last : pm' (P1.getLast hP1_ne) = y := by
    have h1 := hpm'_C (C.length - 1) (by omega)
    have hCl : C[C.length - 1]'(by omega) = P1.getLast hP1_ne := by
      rw [List.getLast_eq_getElem]
      trans C[P0.length + 2 + (P1.length - 1)]'(by simp [C]; omega)
      · congr 1; simp [C]; omega
      · exact hC_P1 (P1.length - 1) (by omega)
    have hmod : (C.length - 1 + 1) % C.length = 0 := by
      have : C.length - 1 + 1 = C.length := by omega
      rw [this, Nat.mod_self]
    have hC0 : C[(C.length - 1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = pm.symm y := by simp only [hmod]; rfl
    rw [hCl, hC0, pm.apply_symm_apply] at h1; exact h1
  have hpm'_sy : pm'.symm y = P1.getLast hP1_ne := by
    apply pm'.injective; rw [pm'.apply_symm_apply, hpm'_P1_last]
  have hxy' : pm' x ≠ y := by
    rw [hpm'_x]; intro h
    have : P1.head hP1_ne = pm.symm y := pm.injective (by rw [h, pm.apply_symm_apply])
    exact (hP1_av _ (List.head_mem hP1_ne)).2 this
  have hpm'_P1_step : ∀ k (hk : k + 1 < P1.length), pm' (P1[k]'(by omega)) = pm (P1[k + 1]'hk) := by
    intro k hk
    have h1 := hpm'_C (P0.length + 2 + k) (by simp [C]; omega)
    have hmod : (P0.length + 2 + k + 1) % C.length = P0.length + 2 + (k + 1) := by
      rw [Nat.mod_eq_of_lt (by simp [C]; omega)]; omega
    have h2 : C[(P0.length + 2 + k + 1) % C.length]'(Nat.mod_lt _ (by omega)) = P1[k + 1]'hk := by
      exact Eq.trans (by simp only [hmod]) (hC_P1 (k + 1) hk)
    rw [hC_P1 k (by omega), h2] at h1; exact h1
  have hP0'_chain : AltChain H pm' (pm'.symm y) (pm' x) P0' := by
    rw [hpm'_sy, hpm'_x]
    refine ⟨List.nodup_reverse.mpr (hP1.nodup.sublist (List.dropLast_sublist P1)), ?_, ?_, ?_, ?_⟩
    · intro h0
      have hlen1 : P1.length = 1 := by simp [P0'] at h0; omega
      rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
      have : P1[P1.length - 1]'(by omega) = P1[0]'hP1_pos := by congr 1; omega
      rw [this]; exact hpm _
    · intro hpos
      have hlen2 : 2 ≤ P1.length := by simp [P0'] at hpos; omega
      have hhd : P0'[0]'hpos = P1[P1.length - 2]'(by omega) := by
        simp only [P0', List.getElem_reverse, List.getElem_dropLast]; congr 1; simp; omega
      rw [hhd, List.getLast_eq_getElem, hpm'_P1_step (P1.length - 2) (by omega)]
      have heq : P1.length - 2 + 1 = P1.length - 1 := by omega
      simpa [heq] using hpm _
    · intro i hi
      have hlen2 : i + 1 < P1.length - 1 := by simpa [P0'] using hi
      let j := P1.length - 2 - (i + 1)
      have h1 : P0'[i]'(by omega) = P1[j + 1]'(by omega) := by
        simp only [P0', List.getElem_reverse, List.getElem_dropLast]; congr 1; simp [j]; omega
      have h2 : P0'[i + 1]'hi = P1[j]'(by omega) := by
        simp only [P0', List.getElem_reverse, List.getElem_dropLast]; congr 1; simp [j]; omega
      rw [h1, h2, hpm'_P1_step j (by omega)]; exact hpm _
    · intro hpos
      have hlast : P0'[P0'.length - 1]'(by omega) = P1[0]'hP1_pos := by
        simp only [P0', List.getElem_reverse, List.getElem_dropLast]; congr 1; simp
      rw [hlast, List.head_eq_getElem_zero]; exact hpm _
  have hP1'_ne : P1' ≠ [] := by simp [P1']
  have hA_C : ∀ k (hk : k < P0.length + 1), C[k]'(by simp [C]; omega) = (pm.symm y :: P0)[k]'(by simp; omega) := by
    intro k hk; cases k with | zero => rfl | succ m => exact hC_P0 m (by omega)
  have hpm'_A_step : ∀ k (hk : k < P0.length), pm' ((pm.symm y :: P0)[k]'(by simp; omega)) = pm (P0[k]'hk) := by
    intro k hk
    have h1 := hpm'_C k (by simp [C]; omega)
    have hmod : (k + 1) % C.length = k + 1 := Nat.mod_eq_of_lt (by simp [C]; omega)
    have h2 : C[(k + 1) % C.length]'(Nat.mod_lt _ (by omega)) = P0[k]'hk := by
      exact Eq.trans (by simp only [hmod]) (hC_P0 k hk)
    rw [hA_C k (by omega), h2] at h1; exact h1
  have hpm'_P1'_hd : pm' (P1'.head hP1'_ne) = pm x := by
    have h1 := hpm'_C P0.length (by simp [C])
    have hmod : (P0.length + 1) % C.length = P0.length + 1 := Nat.mod_eq_of_lt (by simp [C])
    have h2 : C[(P0.length + 1) % C.length]'(Nat.mod_lt _ (by omega)) = x := by
      exact Eq.trans (by simp only [hmod]) hC_x
    have hhd : P1'.head hP1'_ne = (pm.symm y :: P0)[P0.length]'(by simp) := by
      rw [List.head_eq_getElem_zero]; simp only [P1', List.getElem_reverse]; congr 1
    rw [hA_C P0.length (by omega), h2, ← hhd] at h1; exact h1
  have hP1'_last : P1'.getLast hP1'_ne = pm.symm y := by simp [P1']
  have hP1'_chain : AltChain H pm' x y P1' := by
    have hnd : P1'.Nodup := List.nodup_reverse.mpr (List.nodup_cons.mpr ⟨fun h ↦ (hP0_av _ h).2 rfl, hP0.nodup⟩)
    refine ⟨hnd, fun h0 ↦ by simp [P1'] at h0, ?_, ?_, ?_⟩
    · intro hpos; rw [← List.head_eq_getElem_zero hP1'_ne, hpm'_P1'_hd]; exact hpm x
    · intro i hi
      have hi' : i + 1 < P0.length + 1 := by simpa [P1'] using hi
      let j := P0.length - (i + 1)
      have h1 : P1'[i]'(by omega) = P0[j]'(by omega) := by
        simp only [P1', List.getElem_reverse]
        have hidx : (pm.symm y :: P0).length - 1 - i = j + 1 := by simp [j]; omega
        simp only [hidx, List.getElem_cons_succ]
      have h2 : P1'[i + 1]'hi = (pm.symm y :: P0)[j]'(by simp; omega) := by
        simp only [P1', List.getElem_reverse]; congr 1
      rw [h1, h2, hpm'_A_step j (by omega)]; exact hpm _
    · intro hpos; rw [← List.getLast_eq_getElem hP1'_ne, hP1'_last]
      have h := hpm (pm.symm y); rw [pm.apply_symm_apply] at h; exact h
  have hP0'_av : ∀ u ∈ P0', u ≠ x ∧ u ≠ pm'.symm y := by
    intro u hu; rw [hpm'_sy]
    have hu1 : u ∈ P1 := List.dropLast_subset P1 (List.mem_reverse.mp hu)
    refine ⟨(hP1_av u hu1).1, fun heq ↦ ?_⟩
    have hnd := hP1.nodup
    rw [← List.dropLast_append_getLast hP1_ne, List.nodup_append] at hnd
    exact hnd.2.2 u (List.mem_reverse.mp hu) (P1.getLast hP1_ne) (by simp) heq
  have hP1'_av : ∀ u ∈ P1', u ≠ x ∧ u ≠ pm'.symm y := by
    intro u hu; rw [hpm'_sy]
    rcases List.mem_cons.mp (List.mem_reverse.mp hu) with rfl | hu0
    · exact ⟨hsy_ne_x, fun h ↦ (hP1_av _ (List.getLast_mem hP1_ne)).2 h.symm⟩
    · exact ⟨(hP0_av u hu0).1, fun h ↦ h01 u hu0 (h ▸ List.getLast_mem hP1_ne)⟩
  have h01' : ∀ u ∈ P0', u ∉ P1' := by
    intro u hu0 hu1
    have h1 : u ∈ P1 := List.dropLast_subset P1 (List.mem_reverse.mp hu0)
    rcases List.mem_cons.mp (List.mem_reverse.mp hu1) with rfl | h0
    · exact (hP1_av _ h1).2 rfl
    · exact h01 u h0 h1
  have hpm'_P1'_step : ∀ k (hk : k + 1 < P1'.length), pm' (P1'[k + 1]'hk) = pm (P1'[k]'(by omega)) := by
    intro k hk
    have hk_len : k < P0.length := by simp [P1'] at hk; omega
    have hk_lt : P0.length - 1 - k < P0.length := by omega
    have hL : P1'[k + 1]'hk = (pm.symm y :: P0)[P0.length - 1 - k]'(by simp; omega) := by
      simp only [P1', List.getElem_reverse, List.length_cons]; congr 1; omega
    have hR : P1'[k]'(by omega) = P0[P0.length - 1 - k]'hk_lt := by
      simp only [P1', List.getElem_reverse, List.length_cons]
      exact Eq.trans (by congr 1; omega) (List.getElem_cons_succ (a := pm.symm y) (as := P0) (i := P0.length - 1 - k) (by simp; omega))
    rw [hL, hR]; exact hpm'_A_step (P0.length - 1 - k) hk_lt
  exact ⟨pm', hpm'_adj, hpm'_out', hpm'_x, hpm'_sy, hxy', hP0'_chain, hP1'_chain,
    hP1'_ne, hpm'_P1'_hd, hP1'_last, hP0'_av, hP1'_av, h01', hpm'_P1_step, hpm'_P1'_step⟩

/-- **Pure-Graph Escape from `P1`:**
Given a 3-fan `(pm, P0, P1, P2)` in a brace `H`, a color predicate `cX : W → Prop` with `cX (pm (P1.head))`,
a forbidden list `B` (disjoint from `{x, pm.symm y} ∪ P0 ∪ P1 ∪ P2`), and a `cX`-ear `Q` from `x` to `pm (P1[iz])`
(with `iz = 0 → Q ≠ []`), returns either a 4-fan `WellFittedFourFan H x y`, OR an updated `(pm', P1')`
(fixing `pm` on `{x, pm.symm y} ∪ P0 ∪ P2 ∪ B`, preserving `P1'.getLast = P1.getLast` and `cX (pm' (P1'.head))`)
together with one of 5 escaping outcomes. -/
lemma threeFan_escape_from_P1 {H : BipGraph U W} (hbr : H.IsBrace)
    {x : U} {y : W} (cX : W → Prop)
    (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u)) (hxy : pm x ≠ y)
    (P0 P1 P2 B Q : List U) (iz : ℕ) (hiz : iz < P1.length)
    (hP0 : AltChain H pm (pm.symm y) (pm x) P0)
    (hP1 : AltChain H pm x y P1) (hP1_ne : P1 ≠ [])
    (hP2 : AltChain H pm x y P2) (hP2_ne : P2 ≠ [])
    (hP0_av : ∀ u ∈ P0, u ≠ x ∧ u ≠ pm.symm y)
    (hP1_av : ∀ u ∈ P1, u ≠ x ∧ u ≠ pm.symm y)
    (hP2_av : ∀ u ∈ P2, u ≠ x ∧ u ≠ pm.symm y)
    (hB_av : ∀ u ∈ B, u ≠ x ∧ u ≠ pm.symm y ∧ u ∉ P0 ∧ u ∉ P1 ∧ u ∉ P2)
    (h01 : ∀ u ∈ P0, u ∉ P1) (h02 : ∀ u ∈ P0, u ∉ P2) (h12 : ∀ u ∈ P1, u ∉ P2)
    (hc1 : cX (pm (P1.head hP1_ne)))
    (hQ : AltChain H pm x (pm (P1[iz]'hiz)) Q)
    (hiz0 : iz = 0 → Q ≠ [])
    (hQc : (Q = [] → cX (pm (P1[iz]'hiz))) ∧ (∀ hne : Q ≠ [], cX (pm (Q.head hne))))
    (hQ_av : ∀ u ∈ Q, u ≠ x ∧ u ≠ pm.symm y ∧ u ∉ P0 ∧ u ∉ P1 ∧ u ∉ P2 ∧ u ∉ B) :
    Nonempty (WellFittedFourFan H x y) ∨
    ∃ (pm' : U ≃ W) (P1' : List U) (hP1'_ne : P1' ≠ []),
      (∀ u, H.adj u (pm' u)) ∧
      (∀ u ∈ P0 ++ P2 ++ B, pm' u = pm u) ∧
      pm' x = pm x ∧
      pm'.symm y = pm.symm y ∧
      AltChain H pm' x y P1' ∧
      (∀ u ∈ P1', u ≠ x ∧ u ≠ pm'.symm y ∧ u ∉ P0 ∧ u ∉ P2 ∧ u ∉ B) ∧
      cX (pm' (P1'.head hP1'_ne)) ∧
      P1'.getLast hP1'_ne = P1.getLast hP1_ne ∧
      ((∃ (Qe : List U), AltChain H pm' x (pm' x) Qe ∧
          (Qe = [] → cX (pm' x)) ∧ (∀ hne : Qe ≠ [], cX (pm' (Qe.head hne))) ∧
          (∀ u ∈ Qe, u ≠ x ∧ u ≠ pm'.symm y ∧ u ∉ P0 ∧ u ∉ P1' ∧ u ∉ P2 ∧ u ∉ B)) ∨
       (∃ (iz' : ℕ) (hiz' : iz' < P0.length) (Qe : List U), AltChain H pm' x (pm' (P0[iz']'hiz')) Qe ∧
          (Qe = [] → cX (pm' (P0[iz']'hiz'))) ∧ (∀ hne : Qe ≠ [], cX (pm' (Qe.head hne))) ∧
          (∀ u ∈ Qe, u ≠ x ∧ u ≠ pm'.symm y ∧ u ∉ P0 ∧ u ∉ P1' ∧ u ∉ P2 ∧ u ∉ B)) ∨
       (∃ (t : U) (_ht : t ∈ P2) (Qe : List U), AltChain H pm' x (pm' t) Qe ∧
          (Qe = [] → cX (pm' t)) ∧ (∀ hne : Qe ≠ [], cX (pm' (Qe.head hne))) ∧
          (∀ u ∈ Qe, u ≠ x ∧ u ≠ pm'.symm y ∧ u ∉ P0 ∧ u ∉ P1' ∧ u ∉ P2 ∧ u ∉ B)) ∨
       (∃ (t : U) (_ht : t ∈ B) (Qe : List U), AltChain H pm' x (pm' t) Qe ∧
          (Qe = [] → cX (pm' t)) ∧ (∀ hne : Qe ≠ [], cX (pm' (Qe.head hne))) ∧
          (∀ u ∈ Qe, u ≠ x ∧ u ≠ pm'.symm y ∧ u ∉ P0 ∧ u ∉ P1' ∧ u ∉ P2 ∧ u ∉ B)) ∨
       (∃ (a t : U) (_ha : a ∈ P1') (_ht : t ∈ P2) (L : List U), AltChain H pm' a (pm' t) L ∧
          (∀ u ∈ L, u ≠ x ∧ u ≠ pm'.symm y ∧ u ∉ P0 ∧ u ∉ P1' ∧ u ∉ P2 ∧ u ∉ B))) := by
  obtain ⟨pm1, hpm1_adj, hpm1_out, hpm1_x, hpm1_sy, hxy1, hP0_1, hP1_1, hP1_1_ne,
      hP1_1_hd, hP1_1_last, hP0_1_av, hP1_1_av, h01_1, hpm1_P1, hpm1_P1_1⟩ :=
    threeFan_swap_P0_P1_full pm hpm hxy P0 P1 hP0 hP1 hP1_ne hP0_av hP1_av h01
  let P0_1 := P1.dropLast.reverse
  let P1_1 := (pm.symm y :: P0).reverse
  have hP0_1_sub : ∀ u ∈ P0_1, u ∈ P1 := fun u hu ↦ List.dropLast_subset P1 (List.mem_reverse.mp hu)
  have hP1_1_mem : ∀ u, u ∈ P1_1 ↔ u = pm.symm y ∨ u ∈ P0 := fun u ↦ by simp only [P1_1, List.mem_reverse, List.mem_cons]
  have hP2_eq1 : ∀ u ∈ P2, pm1 u = pm u := fun u hu ↦
    hpm1_out u (hP2_av u hu).1 (hP2_av u hu).2 (fun h ↦ h02 u h hu) (fun h ↦ h12 u h hu)
  have hB_eq1 : ∀ u ∈ B, pm1 u = pm u := fun u hu ↦
    hpm1_out u (hB_av u hu).1 (hB_av u hu).2.1 (hB_av u hu).2.2.1 (hB_av u hu).2.2.2.1
  have hQ_eq1 : ∀ u ∈ Q, pm1 u = pm u := fun u hu ↦
    hpm1_out u (hQ_av u hu).1 (hQ_av u hu).2.1 (hQ_av u hu).2.2.1 (hQ_av u hu).2.2.2.1
  have h12_1 : ∀ u ∈ P1_1, u ∉ P2 := fun u hu1 hu2 ↦ by
    rcases (hP1_1_mem u).mp hu1 with rfl | h0; exact (hP2_av _ hu2).2 rfl; exact h02 u h0 hu2
  have hP0_1_av' : ∀ u ∈ P0_1, u ≠ x ∧ u ≠ pm1.symm y ∧ u ∉ P1_1 ∧ u ∉ P2 ∧ u ∉ B := fun u hu ↦
    ⟨(hP0_1_av u hu).1, (hP0_1_av u hu).2, h01_1 u hu, h12 u (hP0_1_sub u hu), fun hb ↦ (hB_av u hb).2.2.2.1 (hP0_1_sub u hu)⟩
  have hP2_av1 : ∀ u ∈ P2, u ≠ x ∧ u ≠ pm1.symm y := fun u hu ↦
    ⟨(hP2_av u hu).1, fun h ↦ h12 _ (List.getLast_mem hP1_ne) (by rw [← hpm1_sy, ← h]; exact hu)⟩
  have hB_av1 : ∀ u ∈ B, u ≠ x ∧ u ≠ pm1.symm y ∧ u ∉ P1_1 ∧ u ∉ P2 := fun u hu ↦
    ⟨(hB_av u hu).1, fun h ↦ (hB_av u hu).2.2.2.1 (by rw [h, hpm1_sy]; exact List.getLast_mem hP1_ne),
     fun h ↦ by rcases (hP1_1_mem u).mp h with rfl | h0; exact (hB_av _ hu).2.1 rfl; exact (hB_av u hu).2.2.1 h0,
     (hB_av u hu).2.2.2.2⟩
  -- Helper A: Given (pm2, P0_2) agreeing with pm1 on P1_1 ++ P2 ++ B, swap P0_2 ↔ P1_1 back!
  have hSwapBack : ∀ (pm2 : U ≃ W) (P0_2 : List U),
      (∀ u, H.adj u (pm2 u)) → (∀ u ∈ P1_1 ++ P2 ++ B, pm2 u = pm1 u) →
      pm2.symm y = pm1.symm y → pm2 x ≠ y → cX (pm2 x) →
      AltChain H pm2 (pm2.symm y) (pm2 x) P0_2 →
      (∀ u ∈ P0_2, u ≠ x ∧ u ≠ pm2.symm y ∧ u ∉ P1_1 ∧ u ∉ P2 ∧ u ∉ B) →
      ∃ (pm3 : U ≃ W) (P1_3 : List U) (hP1_3_ne : P1_3 ≠ []),
        (∀ u, H.adj u (pm3 u)) ∧
        (∀ u, u ≠ x → u ≠ pm2.symm y → u ∉ P0_2 → u ∉ P1_1 → pm3 u = pm2 u) ∧
        (∀ u ∈ P0 ++ P2 ++ B, pm3 u = pm u) ∧
        pm3 x = pm x ∧ pm3.symm y = pm.symm y ∧
        AltChain H pm3 x y P1_3 ∧
        (∀ u ∈ P1_3, u ≠ x ∧ u ≠ pm3.symm y ∧ u ∉ P0 ∧ u ∉ P2 ∧ u ∉ B) ∧
        cX (pm3 (P1_3.head hP1_3_ne)) ∧ P1_3.getLast hP1_3_ne = P1.getLast hP1_ne ∧
        (∀ u ∈ P0_2, u ∈ P1_3) ∧
        (∀ u, u ≠ pm2.symm y → u ∉ P0_2 → u ∉ P1_3) ∧
        (∀ (t : U) (_ht : t ∈ P1_1), pm2 t = pm3 x ∨
          ∃ (iz' : ℕ) (hiz' : iz' < P0.length), pm2 t = pm3 (P0[iz']'hiz')) := by
    intro pm2 P0_2 hpm2 hpm2_eq hpm2_sy hxy2 hc2 hP0_2 hP0_2_av
    have hP1_1_eq2 : ∀ u ∈ P1_1, pm2 u = pm1 u := fun u hu ↦ hpm2_eq u (by simp [hu])
    have hP1_1_chain2 : AltChain H pm2 x y P1_1 := altChain_congr_pm hP1_1 hP1_1_eq2
    obtain ⟨pm3, hpm3_adj, hpm3_out, hpm3_x, hpm3_sy, _, _, hP1_3, hP1_3_ne,
        hP1_3_hd, hP1_3_last, _, hP1_3_av, _, hpm3_P1_1, _⟩ :=
      threeFan_swap_P0_P1_full pm2 hpm2 hxy2 P0_2 P1_1 hP0_2 hP1_1_chain2 hP1_1_ne
        (fun u hu ↦ ⟨(hP0_2_av u hu).1, (hP0_2_av u hu).2.1⟩)
        (fun u hu ↦ ⟨(hP1_1_av u hu).1, hpm2_sy ▸ (hP1_1_av u hu).2⟩)
        (fun u hu0 hu1 ↦ (hP0_2_av u hu0).2.2.1 hu1)
    let P1_3 := (pm2.symm y :: P0_2).reverse
    have hpm3_x' : pm3 x = pm x := by rw [hpm3_x, hP1_1_eq2 _ (List.head_mem hP1_1_ne), hP1_1_hd]
    have hpm3_sy' : pm3.symm y = pm.symm y := by rw [hpm3_sy, hP1_1_last]
    have hpm3_P0 : ∀ u ∈ P0, pm3 u = pm u := by
      intro u hu
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hu
      have hk1 : P0.length - 1 - k + 1 < P1_1.length := by simp [P1_1]; omega
      have hget1 : P1_1[P0.length - 1 - k]'(by omega) = u := by
        simp only [P1_1, List.getElem_reverse, List.length_cons]
        rw [← hget]; exact Eq.trans (by congr 1; omega) (List.getElem_cons_succ (a := pm.symm y) (as := P0) (i := k) (by simp; omega))
      rw [← hget1, hpm3_P1_1 (P0.length - 1 - k) hk1, hP1_1_eq2 _ (List.getElem_mem hk1), hpm1_P1_1 (P0.length - 1 - k) hk1]
    have hpm3_eq_all : ∀ u ∈ P0 ++ P2 ++ B, pm3 u = pm u := by
      intro u hu
      simp only [List.mem_append] at hu
      rcases hu with (h0 | h2) | hb
      · exact hpm3_P0 u h0
      · rw [hpm3_out u (hP2_av u h2).1 (by rw [hpm2_sy]; exact (hP2_av1 u h2).2) (fun h ↦ (hP0_2_av u h).2.2.2.1 h2) (fun h ↦ h12_1 u h h2),
          hpm2_eq u (by simp [h2]), hP2_eq1 u h2]
      · rw [hpm3_out u (hB_av u hb).1 (by rw [hpm2_sy]; exact (hB_av1 u hb).2.1) (fun h ↦ (hP0_2_av u h).2.2.2.2 hb) (hB_av1 u hb).2.2.1,
          hpm2_eq u (by simp [hb]), hB_eq1 u hb]
    have hP1_3_av' : ∀ u ∈ P1_3, u ≠ x ∧ u ≠ pm3.symm y ∧ u ∉ P0 ∧ u ∉ P2 ∧ u ∉ B := by
      intro u hu
      refine ⟨(hP1_3_av u hu).1, (hP1_3_av u hu).2, ?_, ?_, ?_⟩
      · rcases List.mem_cons.mp (List.mem_reverse.mp hu) with rfl | h02'
        · rw [hpm2_sy, hpm1_sy]; exact fun h ↦ h01 _ h (List.getLast_mem hP1_ne)
        · exact fun h ↦ (hP0_2_av u h02').2.2.1 ((hP1_1_mem u).mpr (Or.inr h))
      · rcases List.mem_cons.mp (List.mem_reverse.mp hu) with rfl | h02'
        · rw [hpm2_sy, hpm1_sy]; exact h12 _ (List.getLast_mem hP1_ne)
        · exact (hP0_2_av u h02').2.2.2.1
      · rcases List.mem_cons.mp (List.mem_reverse.mp hu) with rfl | h02'
        · rw [hpm2_sy, hpm1_sy]; exact fun hb ↦ (hB_av _ hb).2.2.2.1 (List.getLast_mem hP1_ne)
        · exact (hP0_2_av u h02').2.2.2.2
    have ht_map : ∀ (t : U) (_ht : t ∈ P1_1), pm2 t = pm3 x ∨
        ∃ (iz' : ℕ) (hiz' : iz' < P0.length), pm2 t = pm3 (P0[iz']'hiz') := by
      intro t ht
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp ht
      by_cases hj0 : j = 0
      · left; rw [← hget, hpm3_x, List.head_eq_getElem_zero]; congr 1; simp [hj0]
      · right
        have hj1 : j - 1 + 1 < P1_1.length := by omega
        have hstep := hpm3_P1_1 (j - 1) hj1
        have hP1_j : P1_1[j - 1 + 1]'hj1 = t := by rw [← hget]; congr 1; omega
        rw [hP1_j] at hstep
        have hiz' : P0.length - j < P0.length := by simp [P1_1] at hj; omega
        have hget0 : P1_1[j - 1]'(by omega) = P0[P0.length - j]'hiz' := by
          have hj_le : j ≤ P0.length := by simp [P1_1] at hj; omega
          simp only [P1_1, List.getElem_reverse, List.length_cons]
          exact Eq.trans (by congr 1; omega) (List.getElem_cons_succ (a := pm.symm y) (as := P0) (i := P0.length - j) (by simp; omega))
        exact ⟨P0.length - j, hiz', by rw [← hstep, hget0]⟩
    refine ⟨pm3, P1_3, hP1_3_ne, hpm3_adj, hpm3_out, hpm3_eq_all, hpm3_x', hpm3_sy', hP1_3, hP1_3_av',
      by rw [hP1_3_hd]; exact hc2, by rw [hP1_3_last, hpm2_sy, hpm1_sy],
      fun u hu ↦ List.mem_reverse.mpr (List.mem_cons_of_mem _ hu),
      fun u h1 h2 h ↦ by rcases List.mem_cons.mp (List.mem_reverse.mp h) with rfl | h0; exact h1 rfl; exact h2 h0,
      ht_map⟩
  -- Helper B: Given (pm2, P0_2, Qe, t) with t ∈ P1_1 ∪ P2 ∪ B, finish via hSwapBack!
  have hFinishQe : ∀ (pm2 : U ≃ W) (P0_2 Qe : List U) (t : U),
      (∀ u, H.adj u (pm2 u)) → (∀ u ∈ P1_1 ++ P2 ++ B, pm2 u = pm1 u) →
      pm2.symm y = pm1.symm y → pm2 x ≠ y → cX (pm2 x) →
      AltChain H pm2 (pm2.symm y) (pm2 x) P0_2 →
      (∀ u ∈ P0_2, u ≠ x ∧ u ≠ pm2.symm y ∧ u ∉ P1_1 ∧ u ∉ P2 ∧ u ∉ B) →
      (t ∈ P1_1 ∨ t ∈ P2 ∨ t ∈ B) →
      AltChain H pm2 x (pm2 t) Qe →
      (Qe = [] → cX (pm2 t)) → (∀ hne : Qe ≠ [], cX (pm2 (Qe.head hne))) →
      (∀ u ∈ Qe, u ≠ x ∧ u ≠ pm2.symm y ∧ u ∉ P0_2 ∧ u ∉ P1_1 ∧ u ∉ P2 ∧ u ∉ B) →
      ∃ (pm' : U ≃ W) (P1' : List U) (hP1'_ne : P1' ≠ []),
        (∀ u, H.adj u (pm' u)) ∧ (∀ u ∈ P0 ++ P2 ++ B, pm' u = pm u) ∧
        pm' x = pm x ∧ pm'.symm y = pm.symm y ∧ AltChain H pm' x y P1' ∧
        (∀ u ∈ P1', u ≠ x ∧ u ≠ pm'.symm y ∧ u ∉ P0 ∧ u ∉ P2 ∧ u ∉ B) ∧
        cX (pm' (P1'.head hP1'_ne)) ∧ P1'.getLast hP1'_ne = P1.getLast hP1_ne ∧
        ((∃ (Qe : List U), AltChain H pm' x (pm' x) Qe ∧ (Qe = [] → cX (pm' x)) ∧ (∀ hne : Qe ≠ [], cX (pm' (Qe.head hne))) ∧
            (∀ u ∈ Qe, u ≠ x ∧ u ≠ pm'.symm y ∧ u ∉ P0 ∧ u ∉ P1' ∧ u ∉ P2 ∧ u ∉ B)) ∨
         (∃ (iz' : ℕ) (hiz' : iz' < P0.length) (Qe : List U), AltChain H pm' x (pm' (P0[iz']'hiz')) Qe ∧
            (Qe = [] → cX (pm' (P0[iz']'hiz'))) ∧ (∀ hne : Qe ≠ [], cX (pm' (Qe.head hne))) ∧
            (∀ u ∈ Qe, u ≠ x ∧ u ≠ pm'.symm y ∧ u ∉ P0 ∧ u ∉ P1' ∧ u ∉ P2 ∧ u ∉ B)) ∨
         (∃ (t : U) (_ht : t ∈ P2) (Qe : List U), AltChain H pm' x (pm' t) Qe ∧ (Qe = [] → cX (pm' t)) ∧
            (∀ hne : Qe ≠ [], cX (pm' (Qe.head hne))) ∧ (∀ u ∈ Qe, u ≠ x ∧ u ≠ pm'.symm y ∧ u ∉ P0 ∧ u ∉ P1' ∧ u ∉ P2 ∧ u ∉ B)) ∨
         (∃ (t : U) (_ht : t ∈ B) (Qe : List U), AltChain H pm' x (pm' t) Qe ∧ (Qe = [] → cX (pm' t)) ∧
            (∀ hne : Qe ≠ [], cX (pm' (Qe.head hne))) ∧ (∀ u ∈ Qe, u ≠ x ∧ u ≠ pm'.symm y ∧ u ∉ P0 ∧ u ∉ P1' ∧ u ∉ P2 ∧ u ∉ B)) ∨
         (∃ (a t : U) (_ha : a ∈ P1') (_ht : t ∈ P2) (L : List U), AltChain H pm' a (pm' t) L ∧
            (∀ u ∈ L, u ≠ x ∧ u ≠ pm'.symm y ∧ u ∉ P0 ∧ u ∉ P1' ∧ u ∉ P2 ∧ u ∉ B))) := by
    intro pm2 P0_2 Qe t hpm2 hpm2_eq hpm2_sy hxy2 hc2 hP0_2 hP0_2_av ht hQe hQe0 hQehd hQe_av
    obtain ⟨pm3, P1_3, hP1_3_ne, hpm3_adj, hpm3_out, hpm3_all, hpm3_x, hpm3_sy, hP1_3, hP1_3_av,
        hc_hd, hlast, _, hnot_P1_3, ht_map⟩ := hSwapBack pm2 P0_2 hpm2 hpm2_eq hpm2_sy hxy2 hc2 hP0_2 hP0_2_av
    have hQe_eq : ∀ u ∈ Qe, pm3 u = pm2 u := fun u hu ↦
      hpm3_out u (hQe_av u hu).1 (hQe_av u hu).2.1 (hQe_av u hu).2.2.1 (hQe_av u hu).2.2.2.1
    have hQe_av3 : ∀ u ∈ Qe, u ≠ x ∧ u ≠ pm3.symm y ∧ u ∉ P0 ∧ u ∉ P1_3 ∧ u ∉ P2 ∧ u ∉ B := fun u hu ↦
      ⟨(hQe_av u hu).1, by rw [hpm3_sy]; exact fun h ↦ (hQe_av u hu).2.2.2.1 ((hP1_1_mem u).mpr (Or.inl h)),
       fun h ↦ (hQe_av u hu).2.2.2.1 ((hP1_1_mem u).mpr (Or.inr h)),
       hnot_P1_3 u (hQe_av u hu).2.1 (hQe_av u hu).2.2.1, (hQe_av u hu).2.2.2.2.1, (hQe_av u hu).2.2.2.2.2⟩
    refine ⟨pm3, P1_3, hP1_3_ne, hpm3_adj, hpm3_all, hpm3_x, hpm3_sy, hP1_3, hP1_3_av, hc_hd, hlast, ?_⟩
    rcases ht with ht1 | ht2 | htb
    · rcases ht_map t ht1 with htx | ⟨iz', hiz', htz⟩
      · left; refine ⟨Qe, by rw [← htx]; exact altChain_congr_pm hQe hQe_eq,
          fun h ↦ by rw [← htx]; exact hQe0 h, fun h ↦ by rw [hQe_eq _ (List.head_mem h)]; exact hQehd h, hQe_av3⟩
      · right; left; refine ⟨iz', hiz', Qe, by rw [← htz]; exact altChain_congr_pm hQe hQe_eq,
          fun h ↦ by rw [← htz]; exact hQe0 h, fun h ↦ by rw [hQe_eq _ (List.head_mem h)]; exact hQehd h, hQe_av3⟩
    · have hpm3_t : pm3 t = pm2 t := by rw [hpm3_all t (by simp [ht2]), hpm2_eq t (by simp [ht2]), hP2_eq1 t ht2]
      right; right; left; refine ⟨t, ht2, Qe, by rw [hpm3_t]; exact altChain_congr_pm hQe hQe_eq,
        fun h ↦ by rw [hpm3_t]; exact hQe0 h, fun h ↦ by rw [hQe_eq _ (List.head_mem h)]; exact hQehd h, hQe_av3⟩
    · have hpm3_t : pm3 t = pm2 t := by rw [hpm3_all t (by simp [htb]), hpm2_eq t (by simp [htb]), hB_eq1 t htb]
      right; right; right; left; refine ⟨t, htb, Qe, by rw [hpm3_t]; exact altChain_congr_pm hQe hQe_eq,
        fun h ↦ by rw [hpm3_t]; exact hQe0 h, fun h ↦ by rw [hQe_eq _ (List.head_mem h)]; exact hQehd h, hQe_av3⟩
  -- Helper C: Given (iz1 < P0_1.length, Q1) landing at P0_1[iz1], run threeFan_ear_out_of_P0 and finish!
  have hFromP0_1 : ∀ (iz1 : ℕ) (hiz1 : iz1 < P0_1.length) (Q1 : List U),
      AltChain H pm1 x (pm1 (P0_1[iz1]'hiz1)) Q1 →
      (Q1 = [] → cX (pm1 (P0_1[iz1]'hiz1))) → (∀ hne : Q1 ≠ [], cX (pm1 (Q1.head hne))) →
      (∀ u ∈ Q1, u ≠ x ∧ u ≠ pm1.symm y ∧ u ∉ P0_1 ∧ u ∉ P1_1 ∧ u ∉ P2 ∧ u ∉ B) →
      Nonempty (WellFittedFourFan H x y) ∨
      ∃ (pm' : U ≃ W) (P1' : List U) (hP1'_ne : P1' ≠ []),
        (∀ u, H.adj u (pm' u)) ∧ (∀ u ∈ P0 ++ P2 ++ B, pm' u = pm u) ∧
        pm' x = pm x ∧ pm'.symm y = pm.symm y ∧ AltChain H pm' x y P1' ∧
        (∀ u ∈ P1', u ≠ x ∧ u ≠ pm'.symm y ∧ u ∉ P0 ∧ u ∉ P2 ∧ u ∉ B) ∧
        cX (pm' (P1'.head hP1'_ne)) ∧ P1'.getLast hP1'_ne = P1.getLast hP1_ne ∧
        ((∃ (Qe : List U), AltChain H pm' x (pm' x) Qe ∧ (Qe = [] → cX (pm' x)) ∧ (∀ hne : Qe ≠ [], cX (pm' (Qe.head hne))) ∧
            (∀ u ∈ Qe, u ≠ x ∧ u ≠ pm'.symm y ∧ u ∉ P0 ∧ u ∉ P1' ∧ u ∉ P2 ∧ u ∉ B)) ∨
         (∃ (iz' : ℕ) (hiz' : iz' < P0.length) (Qe : List U), AltChain H pm' x (pm' (P0[iz']'hiz')) Qe ∧
            (Qe = [] → cX (pm' (P0[iz']'hiz'))) ∧ (∀ hne : Qe ≠ [], cX (pm' (Qe.head hne))) ∧
            (∀ u ∈ Qe, u ≠ x ∧ u ≠ pm'.symm y ∧ u ∉ P0 ∧ u ∉ P1' ∧ u ∉ P2 ∧ u ∉ B)) ∨
         (∃ (t : U) (_ht : t ∈ P2) (Qe : List U), AltChain H pm' x (pm' t) Qe ∧ (Qe = [] → cX (pm' t)) ∧
            (∀ hne : Qe ≠ [], cX (pm' (Qe.head hne))) ∧ (∀ u ∈ Qe, u ≠ x ∧ u ≠ pm'.symm y ∧ u ∉ P0 ∧ u ∉ P1' ∧ u ∉ P2 ∧ u ∉ B)) ∨
         (∃ (t : U) (_ht : t ∈ B) (Qe : List U), AltChain H pm' x (pm' t) Qe ∧ (Qe = [] → cX (pm' t)) ∧
            (∀ hne : Qe ≠ [], cX (pm' (Qe.head hne))) ∧ (∀ u ∈ Qe, u ≠ x ∧ u ≠ pm'.symm y ∧ u ∉ P0 ∧ u ∉ P1' ∧ u ∉ P2 ∧ u ∉ B)) ∨
         (∃ (a t : U) (_ha : a ∈ P1') (_ht : t ∈ P2) (L : List U), AltChain H pm' a (pm' t) L ∧
            (∀ u ∈ L, u ≠ x ∧ u ≠ pm'.symm y ∧ u ∉ P0 ∧ u ∉ P1' ∧ u ∉ P2 ∧ u ∉ B))) := by
    intro iz1 hiz1 Q1 hQ1 hQ1_0 hQ1_hd hQ1_av
    rcases threeFan_ear_out_of_P0 hbr cX P1_1 P2 B hP1_1_ne hP2_ne h12_1
        iz1 pm1 hpm1_adj hxy1 P0_1 Q1 hiz1 hP0_1 hP1_1 (altChain_congr_pm hP2 hP2_eq1)
        hP0_1_av' hP1_1_av hP2_av1 hB_av1 (by rw [hpm1_x]; exact hc1) hQ1 ⟨hQ1_0, hQ1_hd⟩ hQ1_av with
      h4f | ⟨pm2, P0_2, Q2, iz2, hiz2, hpm2_adj, hpm2_eq, hpm2_sy, hxy2, hc2, hP0_2, hP0_2_av, hQ2, hQ2c, hQ2_av, t, ht, hEsc⟩
    · exact Or.inl h4f
    · right
      rcases hEsc with ⟨Qe, hQe, ⟨hQe0, hQehd⟩, hQe_av⟩ | ⟨ia, hia, hle, L, hL, hL_av⟩
      · exact hFinishQe pm2 P0_2 Qe t hpm2_adj hpm2_eq hpm2_sy hxy2 hc2 hP0_2 hP0_2_av ht hQe hQe0 hQehd hQe_av
      · -- L : AltChain H pm2 (P0_2[ia]) (pm2 t) L with iz2 ≤ ia and t ∈ P1_1 ∪ P2 ∪ B
        rcases ht with ht1 | ht2 | htb
        · -- t ∈ P1_1: flip Cx along (P0_2, Q2, iz2) -> (P0_2.drop ia).reverse ++ L is a cX-ear from x to pm2' t!
          obtain ⟨pm2', hpm2'_adj, hpm2'_out, hpm2'_sy, hxy2', hx0', hxne', hP0_2', hP0_2'_av, hlast_pm, hstep_pm⟩ :=
            threeFan_flip_Cx pm2 hpm2_adj hxy2 P0_2 Q2 iz2 hiz2 hP0_2 hQ2
              (fun u hu ↦ ⟨(hP0_2_av u hu).1, (hP0_2_av u hu).2.1⟩)
              (fun u hu ↦ ⟨(hQ2_av u hu).1, (hQ2_av u hu).2.1, (hQ2_av u hu).2.2.1⟩)
          let P0_2' := P0_2.take iz2 ++ Q2.reverse
          have hpm2'_eq : ∀ u ∈ P1_1 ++ P2 ++ B, pm2' u = pm1 u := fun u hu ↦ by
            rw [hpm2'_out u _ _ _, hpm2_eq u hu]
            · simp only [List.mem_append] at hu; rcases hu with (h1 | h2) | hb
              exact (hP1_1_av u h1).1; exact (hP2_av u h2).1; exact (hB_av u hb).1
            · intro hq; simp only [List.mem_append] at hu; rcases hu with (h1 | h2) | hb
              exact (hQ2_av u hq).2.2.2.1 h1; exact (hQ2_av u hq).2.2.2.2.1 h2; exact (hQ2_av u hq).2.2.2.2.2 hb
            · intro hd; have h0 := List.mem_of_mem_drop hd
              simp only [List.mem_append] at hu; rcases hu with (h1 | h2) | hb
              exact (hP0_2_av u h0).2.2.1 h1; exact (hP0_2_av u h0).2.2.2.1 h2; exact (hP0_2_av u h0).2.2.2.2 hb
          have hc2' : cX (pm2' x) := by
            by_cases hQ2n : Q2 = []; · rw [hx0' hQ2n]; exact hQ2c.1 hQ2n
            · rw [hxne' hQ2n]; exact hQ2c.2 hQ2n
          have hP0_2'_av' : ∀ u ∈ P0_2', u ≠ x ∧ u ≠ pm2'.symm y ∧ u ∉ P1_1 ∧ u ∉ P2 ∧ u ∉ B := fun u hu ↦ by
            refine ⟨(hP0_2'_av u hu).1, (hP0_2'_av u hu).2, ?_, ?_, ?_⟩
            · rcases List.mem_append.mp hu with h | h; exact (hP0_2_av u (List.mem_of_mem_take h)).2.2.1; exact (hQ2_av u (List.mem_reverse.mp h)).2.2.2.1
            · rcases List.mem_append.mp hu with h | h; exact (hP0_2_av u (List.mem_of_mem_take h)).2.2.2.1; exact (hQ2_av u (List.mem_reverse.mp h)).2.2.2.2.1
            · rcases List.mem_append.mp hu with h | h; exact (hP0_2_av u (List.mem_of_mem_take h)).2.2.2.2; exact (hQ2_av u (List.mem_reverse.mp h)).2.2.2.2.2
          -- Build Qe := (P0_2.drop (ia + 1)).reverse ++ P0_2[ia] :: L = (P0_2.drop ia).reverse ++ L!
          let D := (P0_2.drop ia).reverse
          have hD_ne : D ≠ [] := by simp [D]; omega
          have hD_len : D.length = P0_2.length - ia := by simp [D]
          have hD_hd : D.head hD_ne = P0_2[P0_2.length - 1]'(by omega) := by
            rw [List.head_eq_getElem_zero]; simp only [D, List.getElem_reverse, List.getElem_drop, List.length_drop]
            congr 1; omega
          have hD_last : D.getLast hD_ne = P0_2[ia]'hia := by
            rw [List.getLast_eq_getElem]; simp only [D, List.getElem_reverse, List.getElem_drop, List.length_drop, List.length_reverse]
            congr 1; omega
          have hD_sub : ∀ u ∈ D, u ∈ P0_2 := fun u hu ↦ List.mem_of_mem_drop (List.mem_reverse.mp hu)
          have hD_disj_P0_2' : ∀ u ∈ D, u ∉ P0_2' := fun u huD hu' ↦ by
            rcases List.mem_append.mp hu' with ht_mem | hq_mem
            · obtain ⟨j1, hj1, hget1⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp huD)
              obtain ⟨j2, hj2, hget2⟩ := List.mem_iff_getElem.mp ht_mem
              rw [List.getElem_drop] at hget1; rw [List.getElem_take] at hget2
              have : ia + j1 = j2 := hP0_2.nodup.getElem_inj_iff.mp (hget1.trans hget2.symm)
              rw [List.length_take] at hj2; omega
            · exact (hQ2_av u (List.mem_reverse.mp hq_mem)).2.2.1 (hD_sub u huD)
          have hD_nd : D.Nodup := List.nodup_reverse.mpr (hP0_2.nodup.sublist (List.drop_sublist ia P0_2))
          have hL_eq' : ∀ u ∈ L, pm2' u = pm2 u := fun u hu ↦
            hpm2'_out u (hL_av u hu).1 (hL_av u hu).2.2.2.2.2.2 (fun h ↦ (hL_av u hu).2.2.1 (List.mem_of_mem_drop h))
          have hpm2'_t : pm2' t = pm2 t := by rw [hpm2'_eq t (by simp [ht1]), hpm2_eq t (by simp [ht1])]
          let Qe := D ++ L
          have hQe_ne : Qe ≠ [] := by simp [Qe, hD_ne]
          have hQe_nd : Qe.Nodup := List.nodup_append.mpr ⟨hD_nd, hL.nodup, fun u huD v hvL h ↦ (hL_av v hvL).2.2.1 (h ▸ hD_sub u huD)⟩
          have hQe_chain : AltChain H pm2' x (pm2' t) Qe := by
            refine ⟨hQe_nd, fun h ↦ absurd (List.eq_nil_of_length_eq_zero h) hQe_ne, fun hpos ↦ ?_, fun i hi ↦ ?_, fun hpos ↦ ?_⟩
            · have h0 : Qe[0]'hpos = P0_2[P0_2.length - 1]'(by omega) := by
                rw [show Qe[0]'hpos = D[0]'(by omega) by simp [Qe, List.getElem_append_left (by omega : 0 < D.length)], ← List.head_eq_getElem_zero hD_ne, hD_hd]
              rw [h0, hlast_pm]; exact hpm2_adj x
            · by_cases hi1 : i + 1 < D.length
              · have h1 : Qe[i]'(by omega) = P0_2[P0_2.length - 1 - i]'(by omega) := by
                  simp only [Qe, List.getElem_append_left (by omega : i < D.length), D, List.getElem_reverse, List.getElem_drop, List.length_drop]; congr 1; omega
                have h2 : Qe[i + 1]'hi = P0_2[P0_2.length - 1 - (i + 1)]'(by omega) := by
                  simp only [Qe, List.getElem_append_left hi1, D, List.getElem_reverse, List.getElem_drop, List.length_drop]; congr 1; omega
                rw [h1, h2, hstep_pm (P0_2.length - 1 - (i + 1)) (by omega) (by omega)]
                have heq : P0_2.length - 1 - (i + 1) + 1 = P0_2.length - 1 - i := by omega
                simpa [heq] using hpm2_adj (P0_2[P0_2.length - 1 - i]'(by omega))
              · by_cases hi2 : i < D.length
                · have h1 : Qe[i]'(by omega) = P0_2[ia]'hia := by
                    have hieq : i = D.length - 1 := by omega
                    rw [show Qe[i]'(by omega) = D[D.length - 1]'(by omega) by simp only [Qe, List.getElem_append_left hi2]; congr 1, ← List.getLast_eq_getElem hD_ne, hD_last]
                  have hL_pos : 0 < L.length := by simp [Qe] at hi; omega
                  have h2 : Qe[i + 1]'hi = L[0]'hL_pos := by
                    simp only [Qe, List.getElem_append_right (by omega : D.length ≤ i + 1)]; congr 1; omega
                  rw [h1, h2, hL_eq' _ (List.getElem_mem hL_pos)]; exact hL.head_adj hL_pos
                · let j := i - D.length
                  have hj : j + 1 < L.length := by simp [Qe] at hi; omega
                  have h1 : Qe[i]'(by omega) = L[j]'(by omega) := by simp [Qe, List.getElem_append_right (by omega : D.length ≤ i), j]
                  have h2 : Qe[i + 1]'hi = L[j + 1]'hj := by simp only [Qe, List.getElem_append_right (by omega : D.length ≤ i + 1)]; congr 1; omega
                  rw [h1, h2, hL_eq' _ (List.getElem_mem hj)]; exact hL.mid_adj j hj
            · rw [hpm2'_t]
              by_cases hLnil : L = []
              · have hl : Qe[Qe.length - 1]'(by omega) = P0_2[ia]'hia := by
                  simp only [Qe, hLnil, List.append_nil]; rw [← List.getLast_eq_getElem hD_ne, hD_last]
                rw [hl]; exact hL.empty_adj (by simp [hLnil])
              · have hL_pos : 0 < L.length := List.length_pos_iff_ne_nil.mpr hLnil
                have hl : Qe[Qe.length - 1]'(by omega) = L[L.length - 1]'(by omega) := by
                  simp only [Qe, List.length_append]; rw [List.getElem_append_right (by omega)]; congr 1; omega
                rw [hl]; exact hL.last_adj hL_pos
          have hQe_hd : ∀ hne : Qe ≠ [], cX (pm2' (Qe.head hne)) := fun hne ↦ by
            rw [List.head_eq_getElem_zero, show Qe[0]'(List.length_pos_iff_ne_nil.mpr hne) = D.head hD_ne by
              rw [List.head_eq_getElem_zero]; simp [Qe, List.getElem_append_left (by omega : 0 < D.length)], hD_hd, hlast_pm]
            exact hc2
          have hQe_av' : ∀ u ∈ Qe, u ≠ x ∧ u ≠ pm2'.symm y ∧ u ∉ P0_2' ∧ u ∉ P1_1 ∧ u ∉ P2 ∧ u ∉ B := fun u hu ↦ by
            rcases List.mem_append.mp hu with hD | hLu
            · exact ⟨(hP0_2_av u (hD_sub u hD)).1, hpm2'_sy ▸ (hP0_2_av u (hD_sub u hD)).2.1, hD_disj_P0_2' u hD,
                (hP0_2_av u (hD_sub u hD)).2.2.1, (hP0_2_av u (hD_sub u hD)).2.2.2.1, (hP0_2_av u (hD_sub u hD)).2.2.2.2⟩
            · exact ⟨(hL_av u hLu).1, hpm2'_sy ▸ (hL_av u hLu).2.1, fun h' ↦ by
                rcases List.mem_append.mp h' with ht_m | hq_m
                exact (hL_av u hLu).2.2.1 (List.mem_of_mem_take ht_m)
                exact (hL_av u hLu).2.2.2.2.2.2 (List.mem_reverse.mp hq_m),
                (hL_av u hLu).2.2.2.1, (hL_av u hLu).2.2.2.2.1, (hL_av u hLu).2.2.2.2.2.1⟩
          exact hFinishQe pm2' P0_2' Qe t hpm2'_adj hpm2'_eq (hpm2'_sy.trans hpm2_sy) hxy2' hc2' hP0_2' hP0_2'_av'
            (Or.inl ht1) hQe_chain (fun h ↦ absurd h hQe_ne) hQe_hd hQe_av'
        · -- t ∈ P2: swap P0_2 ↔ P1_1 back -> L is a forward ear P1_3 -> P2!
          obtain ⟨pm3, P1_3, hP1_3_ne, hpm3_adj, hpm3_out, hpm3_all, hpm3_x, hpm3_sy, hP1_3, hP1_3_av,
              hc_hd, hlast, hP0_2_in, hnot_P1_3, _⟩ := hSwapBack pm2 P0_2 hpm2_adj hpm2_eq hpm2_sy hxy2 hc2 hP0_2 hP0_2_av
          have hL_eq : ∀ u ∈ L, pm3 u = pm2 u := fun u hu ↦
            hpm3_out u (hL_av u hu).1 (hL_av u hu).2.1 (hL_av u hu).2.2.1 (hL_av u hu).2.2.2.1
          have hpm3_t : pm3 t = pm2 t := by rw [hpm3_all t (by simp [ht2]), hpm2_eq t (by simp [ht2]), hP2_eq1 t ht2]
          refine ⟨pm3, P1_3, hP1_3_ne, hpm3_adj, hpm3_all, hpm3_x, hpm3_sy, hP1_3, hP1_3_av, hc_hd, hlast,
            Or.inr (Or.inr (Or.inr (Or.inr ⟨P0_2[ia]'hia, t, hP0_2_in _ (List.getElem_mem hia), ht2, L,
              by rw [hpm3_t]; exact altChain_congr_pm hL hL_eq, fun u hu ↦
              ⟨(hL_av u hu).1, by rw [hpm3_sy]; exact fun h ↦ (hL_av u hu).2.2.2.1 ((hP1_1_mem u).mpr (Or.inl h)),
               fun h ↦ (hL_av u hu).2.2.2.1 ((hP1_1_mem u).mpr (Or.inr h)),
               hnot_P1_3 u (hL_av u hu).2.1 (hL_av u hu).2.2.1, (hL_av u hu).2.2.2.2.1, (hL_av u hu).2.2.2.2.2.1⟩⟩)))⟩
        · -- t ∈ B: flip Cx along (P0_2, Q2, iz2) -> (P0_2.drop ia).reverse ++ L is a cX-ear from x to pm2' t (t ∈ B)!
          obtain ⟨pm2', hpm2'_adj, hpm2'_out, hpm2'_sy, hxy2', hx0', hxne', hP0_2', hP0_2'_av, hlast_pm, hstep_pm⟩ :=
            threeFan_flip_Cx pm2 hpm2_adj hxy2 P0_2 Q2 iz2 hiz2 hP0_2 hQ2
              (fun u hu ↦ ⟨(hP0_2_av u hu).1, (hP0_2_av u hu).2.1⟩)
              (fun u hu ↦ ⟨(hQ2_av u hu).1, (hQ2_av u hu).2.1, (hQ2_av u hu).2.2.1⟩)
          let P0_2' := P0_2.take iz2 ++ Q2.reverse
          have hpm2'_eq : ∀ u ∈ P1_1 ++ P2 ++ B, pm2' u = pm1 u := fun u hu ↦ by
            rw [hpm2'_out u _ _ _, hpm2_eq u hu]
            · simp only [List.mem_append] at hu; rcases hu with (h1 | h2) | hb
              exact (hP1_1_av u h1).1; exact (hP2_av u h2).1; exact (hB_av u hb).1
            · intro hq; simp only [List.mem_append] at hu; rcases hu with (h1 | h2) | hb
              exact (hQ2_av u hq).2.2.2.1 h1; exact (hQ2_av u hq).2.2.2.2.1 h2; exact (hQ2_av u hq).2.2.2.2.2 hb
            · intro hd; have h0 := List.mem_of_mem_drop hd
              simp only [List.mem_append] at hu; rcases hu with (h1 | h2) | hb
              exact (hP0_2_av u h0).2.2.1 h1; exact (hP0_2_av u h0).2.2.2.1 h2; exact (hP0_2_av u h0).2.2.2.2 hb
          have hc2' : cX (pm2' x) := by
            by_cases hQ2n : Q2 = []; · rw [hx0' hQ2n]; exact hQ2c.1 hQ2n
            · rw [hxne' hQ2n]; exact hQ2c.2 hQ2n
          have hP0_2'_av' : ∀ u ∈ P0_2', u ≠ x ∧ u ≠ pm2'.symm y ∧ u ∉ P1_1 ∧ u ∉ P2 ∧ u ∉ B := fun u hu ↦ by
            refine ⟨(hP0_2'_av u hu).1, (hP0_2'_av u hu).2, ?_, ?_, ?_⟩
            · rcases List.mem_append.mp hu with h | h; exact (hP0_2_av u (List.mem_of_mem_take h)).2.2.1; exact (hQ2_av u (List.mem_reverse.mp h)).2.2.2.1
            · rcases List.mem_append.mp hu with h | h; exact (hP0_2_av u (List.mem_of_mem_take h)).2.2.2.1; exact (hQ2_av u (List.mem_reverse.mp h)).2.2.2.2.1
            · rcases List.mem_append.mp hu with h | h; exact (hP0_2_av u (List.mem_of_mem_take h)).2.2.2.2; exact (hQ2_av u (List.mem_reverse.mp h)).2.2.2.2.2
          let D := (P0_2.drop ia).reverse
          have hD_ne : D ≠ [] := by simp [D]; omega
          have hD_len : D.length = P0_2.length - ia := by simp [D]
          have hD_hd : D.head hD_ne = P0_2[P0_2.length - 1]'(by omega) := by
            rw [List.head_eq_getElem_zero]; simp only [D, List.getElem_reverse, List.getElem_drop, List.length_drop]; congr 1; omega
          have hD_last : D.getLast hD_ne = P0_2[ia]'hia := by
            rw [List.getLast_eq_getElem]; simp only [D, List.getElem_reverse, List.getElem_drop, List.length_drop, List.length_reverse]; congr 1; omega
          have hD_sub : ∀ u ∈ D, u ∈ P0_2 := fun u hu ↦ List.mem_of_mem_drop (List.mem_reverse.mp hu)
          have hD_disj_P0_2' : ∀ u ∈ D, u ∉ P0_2' := fun u huD hu' ↦ by
            rcases List.mem_append.mp hu' with ht_mem | hq_mem
            · obtain ⟨j1, hj1, hget1⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp huD)
              obtain ⟨j2, hj2, hget2⟩ := List.mem_iff_getElem.mp ht_mem
              rw [List.getElem_drop] at hget1; rw [List.getElem_take] at hget2
              have : ia + j1 = j2 := hP0_2.nodup.getElem_inj_iff.mp (hget1.trans hget2.symm)
              rw [List.length_take] at hj2; omega
            · exact (hQ2_av u (List.mem_reverse.mp hq_mem)).2.2.1 (hD_sub u huD)
          have hD_nd : D.Nodup := List.nodup_reverse.mpr (hP0_2.nodup.sublist (List.drop_sublist ia P0_2))
          have hL_eq' : ∀ u ∈ L, pm2' u = pm2 u := fun u hu ↦
            hpm2'_out u (hL_av u hu).1 (hL_av u hu).2.2.2.2.2.2 (fun h ↦ (hL_av u hu).2.2.1 (List.mem_of_mem_drop h))
          have hpm2'_t : pm2' t = pm2 t := by rw [hpm2'_eq t (by simp [htb]), hpm2_eq t (by simp [htb])]
          let Qe := D ++ L
          have hQe_ne : Qe ≠ [] := by simp [Qe, hD_ne]
          have hQe_nd : Qe.Nodup := List.nodup_append.mpr ⟨hD_nd, hL.nodup, fun u huD v hvL h ↦ (hL_av v hvL).2.2.1 (h ▸ hD_sub u huD)⟩
          have hQe_chain : AltChain H pm2' x (pm2' t) Qe := by
            refine ⟨hQe_nd, fun h ↦ absurd (List.eq_nil_of_length_eq_zero h) hQe_ne, fun hpos ↦ ?_, fun i hi ↦ ?_, fun hpos ↦ ?_⟩
            · have h0 : Qe[0]'hpos = P0_2[P0_2.length - 1]'(by omega) := by
                rw [show Qe[0]'hpos = D[0]'(by omega) by simp [Qe, List.getElem_append_left (by omega : 0 < D.length)], ← List.head_eq_getElem_zero hD_ne, hD_hd]
              rw [h0, hlast_pm]; exact hpm2_adj x
            · by_cases hi1 : i + 1 < D.length
              · have h1 : Qe[i]'(by omega) = P0_2[P0_2.length - 1 - i]'(by omega) := by
                  simp only [Qe, List.getElem_append_left (by omega : i < D.length), D, List.getElem_reverse, List.getElem_drop, List.length_drop]; congr 1; omega
                have h2 : Qe[i + 1]'hi = P0_2[P0_2.length - 1 - (i + 1)]'(by omega) := by
                  simp only [Qe, List.getElem_append_left hi1, D, List.getElem_reverse, List.getElem_drop, List.length_drop]; congr 1; omega
                rw [h1, h2, hstep_pm (P0_2.length - 1 - (i + 1)) (by omega) (by omega)]
                have heq : P0_2.length - 1 - (i + 1) + 1 = P0_2.length - 1 - i := by omega
                simpa [heq] using hpm2_adj (P0_2[P0_2.length - 1 - i]'(by omega))
              · by_cases hi2 : i < D.length
                · have h1 : Qe[i]'(by omega) = P0_2[ia]'hia := by
                    have hieq : i = D.length - 1 := by omega
                    rw [show Qe[i]'(by omega) = D[D.length - 1]'(by omega) by simp only [Qe, List.getElem_append_left hi2]; congr 1, ← List.getLast_eq_getElem hD_ne, hD_last]
                  have hL_pos : 0 < L.length := by simp [Qe] at hi; omega
                  have h2 : Qe[i + 1]'hi = L[0]'hL_pos := by
                    simp only [Qe, List.getElem_append_right (by omega : D.length ≤ i + 1)]; congr 1; omega
                  rw [h1, h2, hL_eq' _ (List.getElem_mem hL_pos)]; exact hL.head_adj hL_pos
                · let j := i - D.length
                  have hj : j + 1 < L.length := by simp [Qe] at hi; omega
                  have h1 : Qe[i]'(by omega) = L[j]'(by omega) := by simp [Qe, List.getElem_append_right (by omega : D.length ≤ i), j]
                  have h2 : Qe[i + 1]'hi = L[j + 1]'hj := by simp only [Qe, List.getElem_append_right (by omega : D.length ≤ i + 1)]; congr 1; omega
                  rw [h1, h2, hL_eq' _ (List.getElem_mem hj)]; exact hL.mid_adj j hj
            · rw [hpm2'_t]
              by_cases hLnil : L = []
              · have hl : Qe[Qe.length - 1]'(by omega) = P0_2[ia]'hia := by
                  simp only [Qe, hLnil, List.append_nil]; rw [← List.getLast_eq_getElem hD_ne, hD_last]
                rw [hl]; exact hL.empty_adj (by simp [hLnil])
              · have hL_pos : 0 < L.length := List.length_pos_iff_ne_nil.mpr hLnil
                have hl : Qe[Qe.length - 1]'(by omega) = L[L.length - 1]'(by omega) := by
                  simp only [Qe, List.length_append]; rw [List.getElem_append_right (by omega)]; congr 1; omega
                rw [hl]; exact hL.last_adj hL_pos
          have hQe_hd : ∀ hne : Qe ≠ [], cX (pm2' (Qe.head hne)) := fun hne ↦ by
            rw [List.head_eq_getElem_zero, show Qe[0]'(List.length_pos_iff_ne_nil.mpr hne) = D.head hD_ne by
              rw [List.head_eq_getElem_zero]; simp [Qe, List.getElem_append_left (by omega : 0 < D.length)], hD_hd, hlast_pm]
            exact hc2
          have hQe_av' : ∀ u ∈ Qe, u ≠ x ∧ u ≠ pm2'.symm y ∧ u ∉ P0_2' ∧ u ∉ P1_1 ∧ u ∉ P2 ∧ u ∉ B := fun u hu ↦ by
            rcases List.mem_append.mp hu with hD | hLu
            · exact ⟨(hP0_2_av u (hD_sub u hD)).1, hpm2'_sy ▸ (hP0_2_av u (hD_sub u hD)).2.1, hD_disj_P0_2' u hD,
                (hP0_2_av u (hD_sub u hD)).2.2.1, (hP0_2_av u (hD_sub u hD)).2.2.2.1, (hP0_2_av u (hD_sub u hD)).2.2.2.2⟩
            · exact ⟨(hL_av u hLu).1, hpm2'_sy ▸ (hL_av u hLu).2.1, fun h' ↦ by
                rcases List.mem_append.mp h' with ht_m | hq_m
                exact (hL_av u hLu).2.2.1 (List.mem_of_mem_take ht_m)
                exact (hL_av u hLu).2.2.2.2.2.2 (List.mem_reverse.mp hq_m),
                (hL_av u hLu).2.2.2.1, (hL_av u hLu).2.2.2.2.1, (hL_av u hLu).2.2.2.2.2.1⟩
          exact hFinishQe pm2' P0_2' Qe t hpm2'_adj hpm2'_eq (hpm2'_sy.trans hpm2_sy) hxy2' hc2' hP0_2' hP0_2'_av'
            (Or.inr (Or.inr htb)) hQe_chain (fun h ↦ absurd h hQe_ne) hQe_hd hQe_av'
  -- Step 2: Case split on iz = 0 vs iz > 0!
  by_cases hiz_zero : iz = 0
  · -- iz = 0 -> Q ≠ [], use exists_dirPath_to_target_of_isBrace from Q to {pm1.symm y} ∪ P0_1 ∪ P1_1 ∪ P2 ∪ B avoiding x
    have hQ_ne : Q ≠ [] := hiz0 hiz_zero
    let S : Finset U := Q.toFinset
    let T : Finset U := (pm1.symm y :: (P0_1 ++ P1_1 ++ P2 ++ B)).toFinset
    have hS_ne : S.Nonempty := ⟨Q.head hQ_ne, List.mem_toFinset.mpr (List.head_mem hQ_ne)⟩
    have hT_ne : T.Nonempty := ⟨pm1.symm y, by simp [T]⟩
    have hxS : x ∉ S := fun h ↦ (hQ_av x (List.mem_toFinset.mp h)).1 rfl
    have hxT : x ∉ T := by
      simp only [T, List.mem_toFinset, List.mem_cons, List.mem_append, not_or]
      exact ⟨fun h ↦ hxy1 (by rw [h, pm1.apply_symm_apply]),
        ⟨⟨⟨fun h ↦ (hP0_1_av x h).1 rfl, fun h ↦ (hP1_1_av x h).1 rfl⟩, fun h ↦ (hP2_av x h).1 rfl⟩, fun h ↦ (hB_av x h).1 rfl⟩⟩
    have hST : Disjoint S T := Finset.disjoint_left.mpr fun u huS huT ↦ by
      have huQ := List.mem_toFinset.mp huS
      simp only [T, List.mem_toFinset, List.mem_cons, List.mem_append] at huT
      rcases huT with rfl | (((h0 | h1) | h2) | hb)
      · rw [hpm1_sy] at huQ; exact (hQ_av _ huQ).2.2.2.1 (List.getLast_mem hP1_ne)
      · exact (hQ_av u huQ).2.2.2.1 (hP0_1_sub u h0)
      · rcases (hP1_1_mem u).mp h1 with rfl | h0; exact (hQ_av _ huQ).2.1 rfl; exact (hQ_av u huQ).2.2.1 h0
      · exact (hQ_av u huQ).2.2.2.2.1 h2
      · exact (hQ_av u huQ).2.2.2.2.2 hb
    obtain ⟨Tp, hqS, htT, hTlen, hTint⟩ :=
      exists_dirPath_to_target_of_isBrace hbr pm1 hpm1_adj S T x hS_ne hST hxS hxT hT_ne
    let q := Tp.head; let t := Tp.last; let R := Tp.verts.tail.dropLast
    have hR : AltChain H pm1 q (pm1 t) R := dirPath_to_altChain Tp hTlen
    have hR_av : ∀ u ∈ R, u ≠ x ∧ u ∉ S ∧ u ∉ T := fun u hu ↦ ⟨(hTint u hu).2.2, (hTint u hu).1, (hTint u hu).2.1⟩
    have hqQ : q ∈ Q := List.mem_toFinset.mp hqS
    let iq := Q.idxOf q
    have hiq : iq < Q.length := List.idxOf_lt_length_of_mem hqQ
    have hQ1 : AltChain H pm1 x (pm1 q) (Q.take iq) := by
      obtain ⟨h1, _⟩ := altChain_split (altChain_congr_pm hQ hQ_eq1) hqQ; exact h1
    have hQ_ext_nd_disj : ∀ u ∈ Q.take iq, u ∉ R := fun u hu hR_m ↦ (hR_av u hR_m).2.1 (List.mem_toFinset.mpr (List.mem_of_mem_take hu))
    have hq_not_take : q ∉ Q.take iq := fun h ↦ by
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp h
      rw [List.getElem_take] at hget
      have : j = iq := hQ.nodup.getElem_inj_iff.mp (hget.trans (List.getElem_idxOf hiq).symm)
      rw [List.length_take] at hj; omega
    let Q_ext := Q.take iq ++ q :: R
    have hQ_ext_ne : Q_ext ≠ [] := by simp [Q_ext]
    have hQ_ext : AltChain H pm1 x (pm1 t) Q_ext :=
      altChain_append_mid hQ1 hR hq_not_take (fun h ↦ (hR_av q h).2.1 hqS) hQ_ext_nd_disj
    have hQ_ext_hd : cX (pm1 (Q_ext.head hQ_ext_ne)) := by
      have hhd : Q_ext.head hQ_ext_ne = Q.head hQ_ne := by
        rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
        by_cases hiq0 : iq = 0
        · simp [Q_ext, hiq0]; exact (List.getElem_idxOf hiq).symm.trans (by congr 1)
        · simp [Q_ext, List.getElem_append_left (by simp; omega : 0 < (Q.take iq).length), List.getElem_take]
      rw [hhd, hQ_eq1 _ (List.head_mem hQ_ne)]; exact hQc.2 hQ_ne
    have hQ_ext_av : ∀ u ∈ Q_ext, u ≠ x ∧ u ≠ pm1.symm y ∧ u ∉ P0_1 ∧ u ∉ P1_1 ∧ u ∉ P2 ∧ u ∉ B := by
      intro u hu
      have hu_notT : u ∉ T := by
        rcases List.mem_append.mp hu with h1 | h2
        · exact Finset.disjoint_left.mp hST (List.mem_toFinset.mpr (List.mem_of_mem_take h1))
        · rcases List.mem_cons.mp h2 with rfl | hr
          · exact Finset.disjoint_left.mp hST hqS
          · exact (hR_av u hr).2.2
      have hux : u ≠ x := by
        rcases List.mem_append.mp hu with h1 | h2
        · exact (hQ_av u (List.mem_of_mem_take h1)).1
        · rcases List.mem_cons.mp h2 with rfl | hr; exact (hQ_av q hqQ).1; exact (hR_av u hr).1
      simp only [T, List.mem_toFinset, List.mem_cons, List.mem_append, not_or] at hu_notT
      exact ⟨hux, hu_notT.1, hu_notT.2.1.1.1, hu_notT.2.1.1.2, hu_notT.2.1.2, hu_notT.2.2⟩
    simp only [T, List.mem_toFinset, List.mem_cons, List.mem_append] at htT
    rcases htT with hty | (((ht0 | ht1) | ht2) | htb)
    · -- t = pm1.symm y -> 4-fan!
      left; have hty' : t = pm1.symm y := hty; rw [hty', pm1.apply_symm_apply] at hQ_ext
      exact ⟨{
        pm := pm1, hpm := hpm1_adj, hxy := hxy1, P0 := P0_1, P1 := P1_1, P2 := P2, P3 := Q_ext
        hP0 := hP0_1, hP1 := hP1_1, hP2 := altChain_congr_pm hP2 hP2_eq1, hP3 := hQ_ext
        hP1_ne := hP1_1_ne, hP2_ne := hP2_ne, hP3_ne := hQ_ext_ne
        hP0_av := hP0_1_av, hP1_av := hP1_1_av, hP2_av := hP2_av1,
        hP3_av := fun u hu ↦ ⟨(hQ_ext_av u hu).1, (hQ_ext_av u hu).2.1⟩
        h01 := h01_1, h02 := fun u hu0 hu2 ↦ h12 u (hP0_1_sub u hu0) hu2,
        h03 := fun u hu0 hu3 ↦ (hQ_ext_av u hu3).2.2.1 hu0,
        h12 := h12_1, h13 := fun u hu1 hu3 ↦ (hQ_ext_av u hu3).2.2.2.1 hu1,
        h23 := fun u hu2 hu3 ↦ (hQ_ext_av u hu3).2.2.2.2.1 hu2 }⟩
    · -- t ∈ P0_1 -> hFromP0_1!
      obtain ⟨iz1, hiz1, hget1⟩ := List.mem_iff_getElem.mp ht0
      exact hFromP0_1 iz1 hiz1 Q_ext (by rw [hget1]; exact hQ_ext) (fun h ↦ absurd h hQ_ext_ne) (fun _ ↦ hQ_ext_hd) hQ_ext_av
    · -- t ∈ P1_1 -> hFinishQe!
      exact Or.inr (hFinishQe pm1 P0_1 Q_ext t hpm1_adj (fun _ _ ↦ rfl) rfl hxy1 (by rw [hpm1_x]; exact hc1) hP0_1 hP0_1_av'
        (Or.inl ht1) hQ_ext (fun h ↦ absurd h hQ_ext_ne) (fun _ ↦ hQ_ext_hd) hQ_ext_av)
    · -- t ∈ P2 -> hFinishQe!
      exact Or.inr (hFinishQe pm1 P0_1 Q_ext t hpm1_adj (fun _ _ ↦ rfl) rfl hxy1 (by rw [hpm1_x]; exact hc1) hP0_1 hP0_1_av'
        (Or.inr (Or.inl ht2)) hQ_ext (fun h ↦ absurd h hQ_ext_ne) (fun _ ↦ hQ_ext_hd) hQ_ext_av)
    · -- t ∈ B -> hFinishQe!
      exact Or.inr (hFinishQe pm1 P0_1 Q_ext t hpm1_adj (fun _ _ ↦ rfl) rfl hxy1 (by rw [hpm1_x]; exact hc1) hP0_1 hP0_1_av'
        (Or.inr (Or.inr htb)) hQ_ext (fun h ↦ absurd h hQ_ext_ne) (fun _ ↦ hQ_ext_hd) hQ_ext_av)
  · -- iz > 0 -> pm1 (P0_1[P0_1.length - iz]) = pm (P1[iz]) -> hFromP0_1 directly!
    let iz1 := P0_1.length - iz
    have hiz1 : iz1 < P0_1.length := by simp [P0_1, iz1]; omega
    have hget1 : P0_1[iz1]'hiz1 = P1[iz - 1]'(by omega) := by
      simp only [P0_1, iz1, List.getElem_reverse, List.getElem_dropLast, List.length_reverse, List.length_dropLast]
      congr 1; omega
    have hpm1_z : pm1 (P0_1[iz1]'hiz1) = pm (P1[iz]'hiz) := by
      rw [hget1]; exact (hpm1_P1 (iz - 1) (by omega)).trans (by congr 2; omega)
    exact hFromP0_1 iz1 hiz1 Q (by rw [hpm1_z]; exact altChain_congr_pm hQ hQ_eq1)
      (fun h ↦ by rw [hpm1_z]; exact hQc.1 h) (fun h ↦ by rw [hQ_eq1 _ (List.head_mem h)]; exact hQc.2 h)
      (fun u hu ↦ ⟨(hQ_av u hu).1, fun h ↦ (hQ_av u hu).2.2.2.1 (by rw [h, hpm1_sy]; exact List.getLast_mem hP1_ne),
        fun h ↦ (hQ_av u hu).2.2.2.1 (hP0_1_sub u h),
        fun h ↦ by rcases (hP1_1_mem u).mp h with rfl | h0; exact (hQ_av _ hu).2.1 rfl; exact (hQ_av u hu).2.2.1 h0,
        (hQ_av u hu).2.2.2.2.1, (hQ_av u hu).2.2.2.2.2⟩)

end Case5GeneralPart22

end MathLean.Erdos151.D5.BicBoth

-- === Merged from hbicBoth_caseB_case5_part23.lean ===
/-!
# D5 hbicBoth Case B — Case 5 Part 23 (FINAL): Unconditional `hbicBoth_case5`

Closes Case 5 (non-adjacent, non-co-facial `(x, y)` in a planar brace `H`) by combining:
1. `hbicBoth_H35a_get_genXEar`: extract a `GenXEar` (or `Heawood`) via `threeFan_add_x` + `threeFan_escape_from_P1`.
2. `hbicBoth_H35a_get_genYEar_and_kill`: dual extraction via `threeFan_add_y` + `threeFan_escape_from_P1` on `H.dual`,
   preserving the `GenXEar` as the forbidden set `B`, and finishing with `hbicBoth_H35a_kill_of_genEars`.
3. `hbicBoth_case5`: unconditional theorem producing `HasMatchingMinor HeawoodGraph.toBipGraph G`.
-/


namespace MathLean.Erdos151.D5.BicBoth

open MathLean.Erdos151.C4
open MathLean.Erdos151.D1
open MathLean.Erdos151.D2
open MathLean.Erdos151.D3
open MathLean.Erdos151.D4
open MathLean.Erdos151.D5
open MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.SphereMap
open MathLean.Erdos151.D5.CaseB2
open MathLean.Erdos151.D5.BicW
open MathLean.Erdos151.D5.BicWCaseB

section Case5GeneralPart23

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- Step 1 of `hbicBoth_case5_of_H35a`: given an `H35aConfig C`, either `G` contains `Heawood`
as a matching minor, or there is an updated `H35aConfig C'` carrying a `GenXEar C'`. -/
lemma hbicBoth_H35a_get_genXEar
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (hpf : HasBipartitePfaffianSigning G) (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (h4 : 4 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
    (M : SphereBipMap (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    [Nonempty ({u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ⊕ {w : {w : W // w ≠ w₀} // w ≠ w₂})]
    [Nonempty M.F]
    (hnonadj : ¬(bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩)
    (hnc : ¬∃ d1 d2, d1.tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧
      d2.tail = Sum.inr ⟨w₁, hdegU.1⟩ ∧ M.faceOf d1 = M.faceOf d2)
    (hu1_2 : ∃ wA wB : {w : {w : W // w ≠ w₀} // w ≠ w₂}, wA ≠ wB ∧
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ wA ∧ G.adj u₁ wA.1.1 ∧
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ wB ∧ G.adj u₁ wB.1.1)
    (hu2_2 : ∃ wA wB : {w : {w : W // w ≠ w₀} // w ≠ w₂}, wA ≠ wB ∧
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ wA ∧ G.adj u₂ wA.1.1 ∧
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ wB ∧ G.adj u₂ wB.1.1)
    (hw1_2 : ∃ uA uB : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}, uA ≠ uB ∧
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj uA ⟨w₁, hdegU.1⟩ ∧ G.adj uA.1.1 w₁.1 ∧
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj uB ⟨w₁, hdegU.1⟩ ∧ G.adj uB.1.1 w₁.1)
    (hw2_2 : ∃ uA uB : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}, uA ≠ uB ∧
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj uA ⟨w₁, hdegU.1⟩ ∧ G.adj uA.1.1 w₂.1 ∧
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj uB ⟨w₁, hdegU.1⟩ ∧ G.adj uB.1.1 w₂.1)
    (C : H35aConfig G u₀ u₁ u₂ w₀ hu₀ w₁ w₂ hdegW hdegU) :
    HasMatchingMinor HeawoodGraph.toBipGraph G ∨
    ∃ (C' : H35aConfig G u₀ u₁ u₂ w₀ hu₀ w₁ w₂ hdegW hdegU), Nonempty (GenXEar C') := by
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  have huA_2 : ∃ wA wB : {w : {w : W // w ≠ w₀} // w ≠ w₂}, wA ≠ wB ∧
      H.adj x wA ∧ G.adj C.uA wA.1.1 ∧ H.adj x wB ∧ G.adj C.uA wB.1.1 := by
    rcases C.huAB with ⟨h1, _⟩ | ⟨h1, _⟩
    · simpa [h1] using hu1_2
    · simpa [h1] using hu2_2
  obtain ⟨wA0, wB0, hw0_ne, hwA0_adj, hwA0_G, hwB0_adj, hwB0_G⟩ := huA_2
  obtain ⟨w_new, hw_ne_hd, hw_adj, hw_uA⟩ :
      ∃ w_new, w_new ≠ C.F.pm (C.F.P1.head C.F.hP1_ne) ∧ H.adj x w_new ∧ G.adj C.uA w_new.1.1 := by
    by_cases h : wA0 = C.F.pm (C.F.P1.head C.F.hP1_ne)
    · exact ⟨wB0, fun heq ↦ hw0_ne (h.trans heq.symm), hwB0_adj, hwB0_G⟩
    · exact ⟨wA0, h, hwA0_adj, hwA0_G⟩
  by_cases hw_eq_x : w_new = C.F.pm x
  · exact Or.inr ⟨C, ⟨GenXEar.shared (hw_eq_x ▸ hw_uA)⟩⟩
  have hw_ne_y : w_new ≠ y := fun h ↦ by subst h; exact hnonadj hw_adj
  rcases threeFan_add_x hbr C.F.pm C.F.hpm C.F.hxy C.F.P0 C.F.P1 C.F.P2
      C.F.hP0 C.F.hP1 C.F.hP1_ne C.F.hP2 C.F.hP2_ne
      C.F.hP0_av C.F.hP1_av C.F.hP2_av C.F.h01 C.F.h02 C.F.h12
      w_new hw_adj hw_eq_x hw_ne_y with
    ⟨iz, hiz, Q, hQ, hQ0, hQhd, hQav⟩ | ⟨iz, hiz, Q, hQ, hQ0, hQhd, hQav⟩ |
    ⟨iz, hiz, Q, hQ, hQ0, hQhd, hQav⟩ | hK
  · -- Hits P0
    exact Or.inr ⟨C, ⟨GenXEar.atP0 iz hiz Q hQ
      ⟨fun h ↦ by rw [← hQ0 h, C.F.pm.apply_symm_apply]; exact hw_uA,
       fun hne ↦ by rw [hQhd hne, C.F.pm.apply_symm_apply]; exact hw_uA⟩ hQav⟩⟩
  · -- Hits P1: call threeFan_escape_from_P1 with B = []
    have hiz0 : iz = 0 → Q ≠ [] := by
      intro h0 hnil
      have h1 := hQ0 hnil
      subst h0
      have hhd : C.F.P1[0]'hiz = C.F.P1.head C.F.hP1_ne := (List.head_eq_getElem C.F.hP1_ne).symm
      rw [hhd] at h1
      exact hw_ne_hd (by rw [← h1, C.F.pm.apply_symm_apply])
    rcases threeFan_escape_from_P1 hbr (fun w ↦ G.adj C.uA w.1.1) C.F.pm C.F.hpm C.F.hxy
        C.F.P0 C.F.P1 C.F.P2 [] Q iz hiz
        C.F.hP0 C.F.hP1 C.F.hP1_ne C.F.hP2 C.F.hP2_ne
        C.F.hP0_av C.F.hP1_av C.F.hP2_av (by simp)
        C.F.h01 C.F.h02 C.F.h12 C.hAx hQ hiz0
        ⟨fun h ↦ by rw [← hQ0 h, C.F.pm.apply_symm_apply]; exact hw_uA,
         fun hne ↦ by rw [hQhd hne, C.F.pm.apply_symm_apply]; exact hw_uA⟩
        (fun u hu ↦ ⟨(hQav u hu).1, (hQav u hu).2.1, (hQav u hu).2.2.1, (hQav u hu).2.2.2.1,
          (hQav u hu).2.2.2.2, by simp⟩) with
      hK | ⟨pm', P1', hP1'_ne, hpm'_adj, hpm'_eq, hpm'_x, hpm'_sy, hP1', hP1'_av, hc1', hP1'_last, hEsc⟩
    · obtain ⟨K⟩ := hK
      exact Or.inl (hbicBoth_case5_fourFan hpf hadj hdegW hdegU hbr h4 M hnonadj hnc hu1_2 hu2_2 hw1_2 hw2_2 K)
    · have hpm'_P0 : ∀ u ∈ C.F.P0, pm' u = C.F.pm u := fun u hu ↦ hpm'_eq u (by simp [hu])
      have hpm'_P2 : ∀ u ∈ C.F.P2, pm' u = C.F.pm u := fun u hu ↦ hpm'_eq u (by simp [hu])
      have hxy' : pm' x ≠ y := by rw [hpm'_x]; exact C.F.hxy
      have hP0' : AltChain H pm' (pm'.symm y) (pm' x) C.F.P0 := by
        rw [hpm'_sy, hpm'_x]; exact altChain_congr_pm C.F.hP0 hpm'_P0
      have hP2' : AltChain H pm' x y C.F.P2 := altChain_congr_pm C.F.hP2 hpm'_P2
      let F' : ThreeFan H x y :=
        { pm := pm', hpm := hpm'_adj, hxy := hxy'
          P0 := C.F.P0, P1 := P1', P2 := C.F.P2
          hP0 := hP0', hP1 := hP1', hP2 := hP2'
          hP1_ne := hP1'_ne, hP2_ne := C.F.hP2_ne
          hP0_av := fun u hu ↦ by rw [hpm'_sy]; exact C.F.hP0_av u hu
          hP1_av := fun u hu ↦ ⟨(hP1'_av u hu).1, (hP1'_av u hu).2.1⟩
          hP2_av := fun u hu ↦ by rw [hpm'_sy]; exact C.F.hP2_av u hu
          h01 := fun u hu0 hu1 ↦ (hP1'_av u hu1).2.2.1 hu0
          h02 := C.F.h02
          h12 := fun u hu1 hu2 ↦ (hP1'_av u hu1).2.2.2.1 hu2 }
      let C' : H35aConfig G u₀ u₁ u₂ w₀ hu₀ w₁ w₂ hdegW hdegU :=
        { uA := C.uA, uB := C.uB, huAB := C.huAB, wA := C.wA, wB := C.wB, hwAB := C.hwAB
          F := F'
          hTx := by change G.adj C.uB (pm' x).1.1; rw [hpm'_x]; exact C.hTx
          hTy := by change G.adj (pm'.symm y).1.1 C.wA; rw [hpm'_sy]; exact C.hTy
          hAx := hc1'
          hAy := by change G.adj (P1'.getLast hP1'_ne).1.1 C.wA; rw [hP1'_last]; exact C.hAy
          hBx := by
            change G.adj C.uB (pm' (C.F.P2.head C.F.hP2_ne)).1.1
            rw [hpm'_P2 _ (List.head_mem C.F.hP2_ne)]; exact C.hBx
          hBy := C.hBy }
      rcases hEsc with ⟨Qe, hQe, hQe0, hQehd, hQeav⟩ |
          ⟨iz', hiz', Qe, hQe, hQe0, hQehd, hQeav⟩ |
          ⟨t, ht, Qe, hQe, hQe0, hQehd, hQeav⟩ |
          ⟨t, ht, _⟩ |
          ⟨a, t, ha, ht, L, hL, hLav⟩
      · -- Case 1: Qe from x to pm' x
        by_cases hnil : Qe = []
        · exact Or.inr ⟨C', ⟨GenXEar.shared (hQe0 hnil)⟩⟩
        · exact Or.inr ⟨C', ⟨GenXEar.atX Qe hnil hQe (hQehd hnil)
            (fun u hu ↦ ⟨(hQeav u hu).1, (hQeav u hu).2.1, (hQeav u hu).2.2.1,
              (hQeav u hu).2.2.2.1, (hQeav u hu).2.2.2.2.1⟩)⟩⟩
      · -- Case 2: Qe from x to pm' (P0[iz'])
        exact Or.inr ⟨C', ⟨GenXEar.atP0 iz' hiz' Qe hQe ⟨hQe0, hQehd⟩
          (fun u hu ↦ ⟨(hQeav u hu).1, (hQeav u hu).2.1, (hQeav u hu).2.2.1,
            (hQeav u hu).2.2.2.1, (hQeav u hu).2.2.2.2.1⟩)⟩⟩
      · -- Case 3: Qe from x to pm' t (t ∈ P2) → H35b contradiction
        exact False.elim (not_pfaffian_bicBoth_H35b_of_H hpf hadj hdegW hdegU
          pm' hpm'_adj hxy' C.uA C.uB C.huAB C.wA C.wB C.hwAB
          C.F.P0 P1' C.F.P2 Qe hP0' hP1' hP2' hP1'_ne C.F.hP2_ne t ht hQe
          C'.hTx C'.hTy C'.hAx C'.hAy C'.hBx C'.hBy ⟨hQe0, hQehd⟩
          F'.hP0_av F'.hP1_av F'.hP2_av
          (fun u hu ↦ ⟨(hQeav u hu).1, (hQeav u hu).2.1⟩)
          F'.h01 F'.h02 (fun u hu0 huQ ↦ (hQeav u huQ).2.2.1 hu0)
          F'.h12 (fun u hu1 huQ ↦ (hQeav u huQ).2.2.2.1 hu1)
          (fun u hu2 huQ ↦ (hQeav u huQ).2.2.2.2.1 hu2))
      · -- Case 4: t ∈ [] impossible
        simp at ht
      · -- Case 5: L from a ∈ P1' to pm' t (t ∈ P2) → H29i contradiction
        exact False.elim (not_pfaffian_bicBoth_H29i_of_H hpf hadj hdegW hdegU
          pm' hpm'_adj hxy' C.uA C.uB C.huAB C.wA C.wB C.hwAB
          C.F.P0 P1' C.F.P2 L hP0' hP1' hP2' hP1'_ne C.F.hP2_ne a t ha ht hL
          C'.hTx C'.hTy C'.hAx C'.hAy C'.hBx C'.hBy
          F'.hP0_av F'.hP1_av F'.hP2_av
          (fun u hu ↦ ⟨(hLav u hu).1, (hLav u hu).2.1⟩)
          F'.h01 F'.h02 (fun u hu0 huL ↦ (hLav u huL).2.2.1 hu0)
          F'.h12 (fun u hu1 huL ↦ (hLav u huL).2.2.2.1 hu1)
          (fun u hu2 huL ↦ (hLav u huL).2.2.2.2.1 hu2))
  · -- Hits P2 → direct H35b contradiction
    exact False.elim (not_pfaffian_bicBoth_H35b_of_H hpf hadj hdegW hdegU
      C.F.pm C.F.hpm C.F.hxy C.uA C.uB C.huAB C.wA C.wB C.hwAB
      C.F.P0 C.F.P1 C.F.P2 Q C.F.hP0 C.F.hP1 C.F.hP2 C.F.hP1_ne C.F.hP2_ne
      (C.F.P2[iz]'hiz) (List.getElem_mem hiz) hQ
      C.hTx C.hTy C.hAx C.hAy C.hBx C.hBy
      ⟨fun h ↦ by rw [← hQ0 h, C.F.pm.apply_symm_apply]; exact hw_uA,
       fun hne ↦ by rw [hQhd hne, C.F.pm.apply_symm_apply]; exact hw_uA⟩
      C.F.hP0_av C.F.hP1_av C.F.hP2_av
      (fun u hu ↦ ⟨(hQav u hu).1, (hQav u hu).2.1⟩)
      C.F.h01 C.F.h02 (fun u hu0 huQ ↦ (hQav u huQ).2.2.1 hu0)
      C.F.h12 (fun u hu1 huQ ↦ (hQav u huQ).2.2.2.1 hu1)
      (fun u hu2 huQ ↦ (hQav u huQ).2.2.2.2 hu2))
  · -- 4-fan
    obtain ⟨K⟩ := hK
    exact Or.inl (hbicBoth_case5_fourFan hpf hadj hdegW hdegU hbr h4 M hnonadj hnc hu1_2 hu2_2 hw1_2 hw2_2 K)

/-- Helper: extract the underlying list `Q` of a `GenXEar C` (empty if `shared`). -/
def GenXEar.list {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    {hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂}
    {hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂}
    {C : H35aConfig G u₀ u₁ u₂ w₀ hu₀ w₁ w₂ hdegW hdegU} :
    GenXEar C → List {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}
  | .shared _ => []
  | .atX Q _ _ _ _ => Q
  | .atP0 _ _ Q _ _ _ => Q

/-- Step 2 of `hbicBoth_case5_of_H35a`: given an `H35aConfig C` together with a `GenXEar C`,
extract a `GenYEar` on an updated `H35aConfig C'` (preserving `eX`) via `threeFan_add_y` +
`threeFan_escape_from_P1` on `H.dual`, and finish with `hbicBoth_H35a_kill_of_genEars`. -/
lemma hbicBoth_H35a_get_genYEar_and_kill
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (hpf : HasBipartitePfaffianSigning G) (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (h4 : 4 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
    (M : SphereBipMap (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    [Nonempty ({u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ⊕ {w : {w : W // w ≠ w₀} // w ≠ w₂})]
    [Nonempty M.F]
    (hnonadj : ¬(bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩)
    (hnc : ¬∃ d1 d2, d1.tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧
      d2.tail = Sum.inr ⟨w₁, hdegU.1⟩ ∧ M.faceOf d1 = M.faceOf d2)
    (hu1_2 : ∃ wA wB : {w : {w : W // w ≠ w₀} // w ≠ w₂}, wA ≠ wB ∧
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ wA ∧ G.adj u₁ wA.1.1 ∧
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ wB ∧ G.adj u₁ wB.1.1)
    (hu2_2 : ∃ wA wB : {w : {w : W // w ≠ w₀} // w ≠ w₂}, wA ≠ wB ∧
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ wA ∧ G.adj u₂ wA.1.1 ∧
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ wB ∧ G.adj u₂ wB.1.1)
    (hw1_2 : ∃ uA uB : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}, uA ≠ uB ∧
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj uA ⟨w₁, hdegU.1⟩ ∧ G.adj uA.1.1 w₁.1 ∧
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj uB ⟨w₁, hdegU.1⟩ ∧ G.adj uB.1.1 w₁.1)
    (hw2_2 : ∃ uA uB : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}, uA ≠ uB ∧
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj uA ⟨w₁, hdegU.1⟩ ∧ G.adj uA.1.1 w₂.1 ∧
      (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj uB ⟨w₁, hdegU.1⟩ ∧ G.adj uB.1.1 w₂.1)
    (C : H35aConfig G u₀ u₁ u₂ w₀ hu₀ w₁ w₂ hdegW hdegU) (eX : GenXEar C) :
    HasMatchingMinor HeawoodGraph.toBipGraph G := by
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  have hwB_2 : ∃ uA uB : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}, uA ≠ uB ∧
      H.adj uA y ∧ G.adj uA.1.1 C.wB ∧ H.adj uB y ∧ G.adj uB.1.1 C.wB := by
    rcases C.hwAB with ⟨_, h2⟩ | ⟨_, h2⟩
    · simpa [h2] using hw2_2
    · simpa [h2] using hw1_2
  obtain ⟨uA0, uB0, hu0_ne, huA0_adj, huA0_G, huB0_adj, huB0_G⟩ := hwB_2
  obtain ⟨u_new, hu_ne_last, hu_adj, hu_wB⟩ :
      ∃ u_new, u_new ≠ C.F.P2.getLast C.F.hP2_ne ∧ H.adj u_new y ∧ G.adj u_new.1.1 C.wB := by
    by_cases h : uA0 = C.F.P2.getLast C.F.hP2_ne
    · exact ⟨uB0, fun heq ↦ hu0_ne (h.trans heq.symm), huB0_adj, huB0_G⟩
    · exact ⟨uA0, h, huA0_adj, huA0_G⟩
  by_cases hu_eq_y : u_new = C.F.pm.symm y
  · exact hbicBoth_H35a_kill_of_genEars hpf hadj hdegW hdegU hbr h4 M hnonadj hnc
      hu1_2 hu2_2 hw1_2 hw2_2 C eX (GenYEar.shared (hu_eq_y ▸ hu_wB))
  have hu_ne_x : u_new ≠ x := fun h ↦ by subst h; exact hnonadj hu_adj
  rcases threeFan_add_y hbr C.F.pm C.F.hpm C.F.hxy C.F.P0 C.F.P1 C.F.P2
      C.F.hP0 C.F.hP1 C.F.hP1_ne C.F.hP2 C.F.hP2_ne
      C.F.hP0_av C.F.hP1_av C.F.hP2_av C.F.h01 C.F.h02 C.F.h12
      u_new hu_adj hu_eq_y hu_ne_x with
    ⟨iw, hiw, P, hP, hP0, hPlast, hPav⟩ | ⟨iw, hiw, P, hP, hP0, hPlast, hPav⟩ |
    ⟨iw, hiw, P, hP, hP0, hPlast, hPav⟩ | hK
  · -- Hits P0: GenYEar.atP0 → kill
    exact hbicBoth_H35a_kill_of_genEars hpf hadj hdegW hdegU hbr h4 M hnonadj hnc
      hu1_2 hu2_2 hw1_2 hw2_2 C eX
      (GenYEar.atP0 iw hiw P hP ⟨fun h ↦ (hP0 h) ▸ hu_wB, fun hne ↦ (hPlast hne) ▸ hu_wB⟩ hPav)
  · -- Hits P1: direct H35b_dual contradiction
    exact False.elim (not_pfaffian_bicBoth_H35b_dual_of_H hpf hadj hdegW hdegU
      C.F.pm C.F.hpm C.F.hxy C.uA C.uB C.huAB C.wA C.wB C.hwAB
      C.F.P0 C.F.P1 C.F.P2 P C.F.hP0 C.F.hP1 C.F.hP2 C.F.hP1_ne C.F.hP2_ne
      (C.F.P1[iw]'hiw) (List.getElem_mem hiw) hP
      C.hTx C.hTy C.hAx C.hAy C.hBx C.hBy
      ⟨fun h ↦ (hP0 h) ▸ hu_wB, fun hne ↦ (hPlast hne) ▸ hu_wB⟩
      C.F.hP0_av C.F.hP1_av C.F.hP2_av
      (fun u hu ↦ ⟨(hPav u hu).1, (hPav u hu).2.1⟩)
      C.F.h01 C.F.h02 (fun u hu0 huP ↦ (hPav u huP).2.2.1 hu0)
      C.F.h12 (fun u hu1 huP ↦ (hPav u huP).2.2.2.1 hu1)
      (fun u hu2 huP ↦ (hPav u huP).2.2.2.2 hu2))
  · -- Hits P2: either P intersects eX.list (splice → 4-fan), or run threeFan_escape_from_P1 on H.dual
    let Q := eX.list
    have hQ_av : ∀ u ∈ Q, u ≠ x ∧ u ≠ C.F.pm.symm y ∧ u ∉ C.F.P0 ∧ u ∉ C.F.P1 ∧ u ∉ C.F.P2 := by
      cases eX with
      | shared _ => simp [Q, GenXEar.list]
      | atX Q0 _ _ _ hav => exact hav
      | atP0 _ _ Q0 _ _ hav => exact hav
    by_cases hInter : ∃ u ∈ Q, u ∈ P
    · obtain ⟨zQ, hQ_alt⟩ : ∃ zQ, AltChain H C.F.pm x (C.F.pm zQ) Q := by
        cases eX with
        | shared _ => rcases hInter with ⟨u, hu, _⟩; simp [Q, GenXEar.list] at hu
        | atX Q0 _ hQ0 _ _ => exact ⟨x, hQ0⟩
        | atP0 iz0 hiz0 Q0 hQ0 _ _ => exact ⟨C.F.P0[iz0]'hiz0, hQ0⟩
      obtain ⟨P3, hP3, hP3_ne, hP3_sub⟩ := splice_Q_P_of_inter hQ_alt hP hInter
      let K : WellFittedFourFan H x y :=
        { pm := C.F.pm, hpm := C.F.hpm, hxy := C.F.hxy
          P0 := C.F.P0, P1 := C.F.P1, P2 := C.F.P2, P3 := P3
          hP0 := C.F.hP0, hP1 := C.F.hP1, hP2 := C.F.hP2, hP3 := hP3
          hP1_ne := C.F.hP1_ne, hP2_ne := C.F.hP2_ne, hP3_ne := hP3_ne
          hP0_av := C.F.hP0_av, hP1_av := C.F.hP1_av, hP2_av := C.F.hP2_av
          hP3_av := fun u hu ↦ by
            rcases hP3_sub u hu with h | h
            · exact ⟨(hQ_av u h).1, (hQ_av u h).2.1⟩
            · exact ⟨(hPav u h).1, (hPav u h).2.1⟩
          h01 := C.F.h01, h02 := C.F.h02
          h03 := fun u hu0 hu3 ↦ by
            rcases hP3_sub u hu3 with h | h
            · exact (hQ_av u h).2.2.1 hu0
            · exact (hPav u h).2.2.1 hu0
          h12 := C.F.h12
          h13 := fun u hu1 hu3 ↦ by
            rcases hP3_sub u hu3 with h | h
            · exact (hQ_av u h).2.2.2.1 hu1
            · exact (hPav u h).2.2.2.1 hu1
          h23 := fun u hu2 hu3 ↦ by
            rcases hP3_sub u hu3 with h | h
            · exact (hQ_av u h).2.2.2.2 hu2
            · exact (hPav u h).2.2.2.2 hu2 }
      exact hbicBoth_case5_fourFan hpf hadj hdegW hdegU hbr h4 M hnonadj hnc hu1_2 hu2_2 hw1_2 hw2_2 K
    · -- P is disjoint from Q: run threeFan_escape_from_P1 on H.dual with B = Q.map C.F.pm
      have hbr_d : H.dual.IsBrace := isBrace_dual hbr
      let pm_d := C.F.pm.symm
      have hpm_d : ∀ w, H.dual.adj w (pm_d w) := fun w ↦ by
        change H.adj (C.F.pm.symm w) w; simpa using C.F.hpm (C.F.pm.symm w)
      have hyx_d : pm_d y ≠ x := fun h ↦ C.F.hxy (by
        have h' : C.F.pm (C.F.pm.symm y) = C.F.pm x := congrArg C.F.pm h
        rw [C.F.pm.apply_symm_apply] at h'
        exact h'.symm)
      let P0d := C.F.P0.reverse.map C.F.pm
      let P1d := C.F.P2.reverse.map C.F.pm
      let P2d := C.F.P1.reverse.map C.F.pm
      let Bd := Q.map C.F.pm
      let Qd := P.reverse.map C.F.pm
      have hmem_d : ∀ (L : List _) (w : _), w ∈ L.reverse.map C.F.pm ↔ pm_d w ∈ L := by
        intro L w; simp only [List.mem_map, List.mem_reverse, pm_d]
        exact ⟨fun ⟨u, hu, heq⟩ ↦ by subst heq; simpa using hu, fun h ↦ ⟨C.F.pm.symm w, h, by simp⟩⟩
      have hmem_Bd : ∀ w, w ∈ Bd ↔ pm_d w ∈ Q := by
        intro w; simp only [Bd, List.mem_map, pm_d]
        exact ⟨fun ⟨u, hu, heq⟩ ↦ by subst heq; simpa using hu, fun h ↦ ⟨C.F.pm.symm w, h, by simp⟩⟩
      have hP0d : AltChain H.dual pm_d (pm_d.symm x) (pm_d y) P0d := altChain_to_dual C.F.hP0
      have hP1d : AltChain H.dual pm_d y x P1d := altChain_to_dual C.F.hP2
      have hP2d : AltChain H.dual pm_d y x P2d := altChain_to_dual C.F.hP1
      have hP1d_ne : P1d ≠ [] := by simp [P1d, C.F.hP2_ne]
      have hP2d_ne : P2d ≠ [] := by simp [P2d, C.F.hP1_ne]
      have hav_d : ∀ (L : List _), (∀ u ∈ L, u ≠ x ∧ u ≠ C.F.pm.symm y) →
          ∀ w ∈ L.reverse.map C.F.pm, w ≠ y ∧ w ≠ pm_d.symm x := by
        intro L hL w hw
        have hu := (hmem_d L w).mp hw
        exact ⟨fun h ↦ (hL _ hu).2 (h ▸ rfl), fun h ↦ (hL _ hu).1 (by simpa [pm_d] using congrArg pm_d h)⟩
      have hdisj_d : ∀ (L1 L2 : List _), (∀ u ∈ L1, u ∉ L2) →
          ∀ w ∈ L1.reverse.map C.F.pm, w ∉ L2.reverse.map C.F.pm := fun L1 L2 h w h1 h2 ↦
        h _ ((hmem_d L1 w).mp h1) ((hmem_d L2 w).mp h2)
      have hBd_av : ∀ w ∈ Bd, w ≠ y ∧ w ≠ pm_d.symm x ∧ w ∉ P0d ∧ w ∉ P1d ∧ w ∉ P2d := by
        intro w hw
        have hu := (hmem_Bd w).mp hw
        refine ⟨fun h ↦ (hQ_av _ hu).2.1 (by simp [pm_d, h]),
          fun h ↦ (hQ_av _ hu).1 (by simpa [pm_d] using congrArg pm_d h),
          fun h ↦ (hQ_av _ hu).2.2.1 ((hmem_d C.F.P0 w).mp h),
          fun h ↦ (hQ_av _ hu).2.2.2.2 ((hmem_d C.F.P2 w).mp h),
          fun h ↦ (hQ_av _ hu).2.2.2.1 ((hmem_d C.F.P1 w).mp h)⟩
      let iz_d := C.F.P2.length - 1 - iw
      have hiz_d : iz_d < P1d.length := by simp [P1d, iz_d]; omega
      have hP1d_get : P1d[iz_d]'hiz_d = C.F.pm (C.F.P2[iw]'hiw) := by
        simp only [P1d, List.getElem_map, List.getElem_reverse]
        congr 2; omega
      have hQd : AltChain H.dual pm_d y (pm_d (P1d[iz_d]'hiz_d)) Qd := by
        rw [hP1d_get]; exact (by simpa only [pm_d, Equiv.symm_apply_apply] using altChain_to_dual hP)
      have hiz_d0 : iz_d = 0 → Qd ≠ [] := by
        intro h0 hnil
        have hPnil : P = [] := by simpa [Qd] using hnil
        have h1 := hP0 hPnil
        have hiw_last : iw = C.F.P2.length - 1 := by omega
        have hlast_eq : C.F.P2[iw]'hiw = C.F.P2.getLast C.F.hP2_ne := by
          rw [List.getLast_eq_getElem]; congr 1
        rw [hlast_eq] at h1
        exact hu_ne_last h1
      have hc1_d : G.adj (pm_d (P1d.head hP1d_ne)).1.1 C.wB := by
        have hhd : P1d.head hP1d_ne = C.F.pm (C.F.P2.getLast C.F.hP2_ne) := by
          simp [P1d, List.head_reverse]
        rw [hhd]; simpa [pm_d] using C.hBy
      have hQc_d : (Qd = [] → G.adj (pm_d (P1d[iz_d]'hiz_d)).1.1 C.wB) ∧
          (∀ hne : Qd ≠ [], G.adj (pm_d (Qd.head hne)).1.1 C.wB) := by
        refine ⟨fun hnil ↦ ?_, fun hne ↦ ?_⟩
        · have hPnil : P = [] := by simpa [Qd] using hnil
          rw [hP1d_get]; simpa [pm_d, ← hP0 hPnil] using hu_wB
        · have hPne : P ≠ [] := fun h ↦ hne (by simp [Qd, h])
          have hhd : Qd.head hne = C.F.pm (P.getLast hPne) := by simp [Qd, List.head_reverse]
          rw [hhd]; simpa [pm_d, hPlast hPne] using hu_wB
      have hQd_av : ∀ w ∈ Qd, w ≠ y ∧ w ≠ pm_d.symm x ∧ w ∉ P0d ∧ w ∉ P1d ∧ w ∉ P2d ∧ w ∉ Bd := by
        intro w hw
        have hu := (hmem_d P w).mp hw
        refine ⟨fun h ↦ (hPav _ hu).2.1 (by rw [h]),
          fun h ↦ (hPav _ hu).1 (by simpa [pm_d] using congrArg pm_d h),
          fun h ↦ (hPav _ hu).2.2.1 ((hmem_d C.F.P0 w).mp h),
          fun h ↦ (hPav _ hu).2.2.2.2 ((hmem_d C.F.P2 w).mp h),
          fun h ↦ (hPav _ hu).2.2.2.1 ((hmem_d C.F.P1 w).mp h),
          fun h ↦ hInter ⟨pm_d w, (hmem_Bd w).mp h, hu⟩⟩
      rcases threeFan_escape_from_P1 hbr_d (fun u ↦ G.adj u.1.1 C.wB) pm_d hpm_d hyx_d
          P0d P1d P2d Bd Qd iz_d hiz_d
          hP0d hP1d hP1d_ne hP2d hP2d_ne
          (hav_d C.F.P0 C.F.hP0_av) (hav_d C.F.P2 C.F.hP2_av) (hav_d C.F.P1 C.F.hP1_av) hBd_av
          (hdisj_d C.F.P0 C.F.P2 C.F.h02) (hdisj_d C.F.P0 C.F.P1 C.F.h01)
          (hdisj_d C.F.P2 C.F.P1 (fun u hu2 hu1 ↦ C.F.h12 u hu1 hu2))
          hc1_d hQd hiz_d0 hQc_d hQd_av with
        hKd | ⟨pm_d', P1d', hP1d'_ne, hpm_d'_adj, hpm_d'_eq, hpm_d'_y, hpm_d'_sx,
          hP1d', hP1d'_av, hc1_d', hP1d'_last, hEsc⟩
      · obtain ⟨Kd⟩ := hKd
        exact hbicBoth_case5_fourFan hpf hadj hdegW hdegU hbr h4 M hnonadj hnc hu1_2 hu2_2 hw1_2 hw2_2 Kd.dual
      · -- Unpack (pm_d', P1d') back to H!
        let pm' := pm_d'.symm
        have hpm'_adj : ∀ u, H.adj u (pm' u) := fun u ↦ by
          have h1 : H.dual.adj (pm' u) (pm_d' (pm' u)) := hpm_d'_adj (pm' u)
          simpa [pm', BipGraph.dual] using h1
        have hpm'_x : pm' x = C.F.pm x := by simpa [pm', pm_d] using hpm_d'_sx
        have hpm'_sy : pm'.symm y = C.F.pm.symm y := by simpa [pm', pm_d] using hpm_d'_y
        have hxy' : pm' x ≠ y := by rw [hpm'_x]; exact C.F.hxy
        have hpm'_eq_u : ∀ u, (u ∈ C.F.P0 ∨ u ∈ C.F.P1 ∨ u ∈ Q) → pm' u = C.F.pm u := by
          intro u hu
          have hw : C.F.pm u ∈ P0d ++ P2d ++ Bd := by
            rcases hu with h0 | h1 | hq
            · exact List.mem_append_left _ (List.mem_append_left _ ((hmem_d C.F.P0 _).mpr (by simpa [pm_d] using h0)))
            · exact List.mem_append_left _ (List.mem_append_right _ ((hmem_d C.F.P1 _).mpr (by simpa [pm_d] using h1)))
            · exact List.mem_append_right _ ((hmem_Bd _).mpr (by simpa [pm_d] using hq))
          have h1 := hpm_d'_eq (C.F.pm u) hw
          have h2 : pm_d' (C.F.pm u) = u := by simpa [pm_d] using h1
          exact pm_d'.symm_apply_eq.mpr h2.symm
        have hpm'_P0 : ∀ u ∈ C.F.P0, pm' u = C.F.pm u := fun u hu ↦ hpm'_eq_u u (Or.inl hu)
        have hpm'_P1 : ∀ u ∈ C.F.P1, pm' u = C.F.pm u := fun u hu ↦ hpm'_eq_u u (Or.inr (Or.inl hu))
        have hpm'_Q : ∀ u ∈ Q, pm' u = C.F.pm u := fun u hu ↦ hpm'_eq_u u (Or.inr (Or.inr hu))
        let P2' := P1d'.reverse.map pm_d'
        have hP2'_ne : P2' ≠ [] := by simp [P2', hP1d'_ne]
        have hP2'_mem : ∀ u, u ∈ P2' ↔ pm' u ∈ P1d' := by
          intro u; simp only [P2', List.mem_map, List.mem_reverse, pm']
          exact ⟨fun ⟨w, hw, heq⟩ ↦ by subst heq; simpa using hw, fun h ↦ ⟨pm_d'.symm u, h, by simp⟩⟩
        have hP0' : AltChain H pm' (pm'.symm y) (pm' x) C.F.P0 := by
          rw [hpm'_sy, hpm'_x]; exact altChain_congr_pm C.F.hP0 hpm'_P0
        have hP1' : AltChain H pm' x y C.F.P1 := altChain_congr_pm C.F.hP1 hpm'_P1
        have hP2' : AltChain H pm' x y P2' := by
          have := altChain_of_dual (H := H) (pm := pm') (by simpa [pm'] using hP1d')
          simpa [P2', pm'] using this
        have hP2'_av : ∀ u ∈ P2', u ≠ x ∧ u ≠ pm'.symm y ∧ u ∉ C.F.P0 ∧ u ∉ C.F.P1 ∧ u ∉ Q := by
          intro u hu
          have hw := (hP2'_mem u).mp hu
          have hav := hP1d'_av (pm' u) hw
          refine ⟨fun h ↦ hav.2.1 (by rw [h]),
            fun h ↦ hav.1 (by rw [h]; simp [pm']),
            fun h0 ↦ hav.2.2.1 (by rw [hpm'_P0 u h0]; exact (hmem_d C.F.P0 _).mpr (by simpa [pm_d] using h0)),
            fun h1 ↦ hav.2.2.2.1 (by rw [hpm'_P1 u h1]; exact (hmem_d C.F.P1 _).mpr (by simpa [pm_d] using h1)),
            fun hq ↦ hav.2.2.2.2 (by rw [hpm'_Q u hq]; exact (hmem_Bd _).mpr (by simpa [pm_d] using hq))⟩
        let F' : ThreeFan H x y :=
          { pm := pm', hpm := hpm'_adj, hxy := hxy'
            P0 := C.F.P0, P1 := C.F.P1, P2 := P2'
            hP0 := hP0', hP1 := hP1', hP2 := hP2'
            hP1_ne := C.F.hP1_ne, hP2_ne := hP2'_ne
            hP0_av := fun u hu ↦ by rw [hpm'_sy]; exact C.F.hP0_av u hu
            hP1_av := fun u hu ↦ by rw [hpm'_sy]; exact C.F.hP1_av u hu
            hP2_av := fun u hu ↦ ⟨(hP2'_av u hu).1, (hP2'_av u hu).2.1⟩
            h01 := C.F.h01
            h02 := fun u hu0 hu2 ↦ (hP2'_av u hu2).2.2.1 hu0
            h12 := fun u hu1 hu2 ↦ (hP2'_av u hu2).2.2.2.1 hu1 }
        have hP2'_hd : pm' (P2'.head hP2'_ne) = C.F.pm (C.F.P2.head C.F.hP2_ne) := by
          have h1 : P2'.head hP2'_ne = pm_d' (P1d'.getLast hP1d'_ne) := by
            simp [P2', List.head_reverse]
          rw [h1]; change pm_d'.symm (pm_d' (P1d'.getLast hP1d'_ne)) = _
          rw [pm_d'.symm_apply_apply, hP1d'_last]
          simp [P1d, List.getLast_reverse]
        have hP2'_last : P2'.getLast hP2'_ne = pm_d' (P1d'.head hP1d'_ne) := by
          simp [P2', List.getLast_reverse]
        let C' : H35aConfig G u₀ u₁ u₂ w₀ hu₀ w₁ w₂ hdegW hdegU :=
          { uA := C.uA, uB := C.uB, huAB := C.huAB, wA := C.wA, wB := C.wB, hwAB := C.hwAB
            F := F'
            hTx := by change G.adj C.uB (pm' x).1.1; rw [hpm'_x]; exact C.hTx
            hTy := by change G.adj (pm'.symm y).1.1 C.wA; rw [hpm'_sy]; exact C.hTy
            hAx := by
              change G.adj C.uA (pm' (C.F.P1.head C.F.hP1_ne)).1.1
              rw [hpm'_P1 _ (List.head_mem C.F.hP1_ne)]; exact C.hAx
            hAy := C.hAy
            hBx := by change G.adj C.uB (pm' (P2'.head hP2'_ne)).1.1; rw [hP2'_hd]; exact C.hBx
            hBy := by change G.adj (P2'.getLast hP2'_ne).1.1 C.wB; rw [hP2'_last]; exact hc1_d' }
        -- Carry eX over to C'
        have eX' : GenXEar C' := by
          cases eX with
          | shared h => exact GenXEar.shared (by change G.adj C.uA (pm' x).1.1; rw [hpm'_x]; exact h)
          | atX Q0 hQ0_ne hQ0 hQ0x hQ0_av =>
            exact GenXEar.atX Q0 hQ0_ne
              (by change AltChain H pm' x (pm' x) Q0; rw [hpm'_x]; exact altChain_congr_pm hQ0 hpm'_Q)
              (by change G.adj C.uA (pm' (Q0.head hQ0_ne)).1.1; rw [hpm'_Q _ (List.head_mem hQ0_ne)]; exact hQ0x)
              (fun u hu ↦ ⟨(hQ0_av u hu).1, by rw [hpm'_sy]; exact (hQ0_av u hu).2.1,
                (hQ0_av u hu).2.2.1, (hQ0_av u hu).2.2.2.1, fun h2 ↦ (hP2'_av u h2).2.2.2.2 hu⟩)
          | atP0 iz0 hiz0 Q0 hQ0 hQ0x hQ0_av =>
            exact GenXEar.atP0 iz0 hiz0 Q0
              (by
                change AltChain H pm' x (pm' (C.F.P0[iz0]'hiz0)) Q0
                rw [hpm'_P0 _ (List.getElem_mem hiz0)]
                exact altChain_congr_pm hQ0 hpm'_Q)
              ⟨fun hnil ↦ by
                 change G.adj C.uA (pm' (C.F.P0[iz0]'hiz0)).1.1
                 rw [hpm'_P0 _ (List.getElem_mem hiz0)]; exact hQ0x.1 hnil,
               fun hne ↦ by
                 change G.adj C.uA (pm' (Q0.head hne)).1.1
                 rw [hpm'_Q _ (List.head_mem hne)]; exact hQ0x.2 hne⟩
              (fun u hu ↦ ⟨(hQ0_av u hu).1, by rw [hpm'_sy]; exact (hQ0_av u hu).2.1,
                (hQ0_av u hu).2.2.1, (hQ0_av u hu).2.2.2.1, fun h2 ↦ (hP2'_av u h2).2.2.2.2 hu⟩)
        -- Helper to unpack avoidance of a dual list Led into H
        have hunpack_av : ∀ (Led : List _),
            (∀ w ∈ Led, w ≠ y ∧ w ≠ pm_d'.symm x ∧ w ∉ P0d ∧ w ∉ P1d' ∧ w ∉ P2d ∧ w ∉ Bd) →
            ∀ u ∈ Led.reverse.map pm_d',
              u ≠ x ∧ u ≠ pm'.symm y ∧ u ∉ C.F.P0 ∧ u ∉ C.F.P1 ∧ u ∉ P2' ∧ u ∉ Q := by
          intro Led hLed u hu
          have hw : pm' u ∈ Led := by
            simp only [List.mem_map, List.mem_reverse] at hu
            rcases hu with ⟨w, hw, rfl⟩; simpa [pm'] using hw
          have hav := hLed (pm' u) hw
          refine ⟨fun h ↦ hav.2.1 (by rw [h]),
            fun h ↦ hav.1 (by rw [h]; simp [pm']),
            fun h0 ↦ hav.2.2.1 (by rw [hpm'_P0 u h0]; exact (hmem_d C.F.P0 _).mpr (by simpa [pm_d] using h0)),
            fun h1 ↦ hav.2.2.2.2.1 (by rw [hpm'_P1 u h1]; exact (hmem_d C.F.P1 _).mpr (by simpa [pm_d] using h1)),
            fun h2 ↦ hav.2.2.2.1 ((hP2'_mem u).mp h2),
            fun hq ↦ hav.2.2.2.2.2 (by rw [hpm'_Q u hq]; exact (hmem_Bd _).mpr (by simpa [pm_d] using hq))⟩
        rcases hEsc with ⟨Ped, hPed, hPed0, hPedhd, hPedav⟩ |
            ⟨iz', hiz', Ped, hPed, hPed0, hPedhd, hPedav⟩ |
            ⟨t, ht, Ped, hPed, hPed0, hPedhd, hPedav⟩ |
            ⟨t, ht, Ped, hPed, hPed0, hPedhd, hPedav⟩ |
            ⟨a_d, t_d, ha_d, ht_d, Ld, hLd, hLdav⟩
        · -- Case 1: Ped from y to pm_d' y → GenYEar.shared or GenYEar.atY on C'
          let Pe := Ped.reverse.map pm_d'
          have hPe : AltChain H pm' (pm'.symm y) y Pe := by
            simpa [Pe, pm'] using altChain_of_dual (H := H) (pm := pm') (by simpa [pm'] using hPed)
          have hPe_av := hunpack_av Ped hPedav
          by_cases hnil : Pe = []
          · have hPed_nil : Ped = [] := by simpa [Pe] using hnil
            exact hbicBoth_H35a_kill_of_genEars hpf hadj hdegW hdegU hbr h4 M hnonadj hnc
              hu1_2 hu2_2 hw1_2 hw2_2 C' eX' (GenYEar.shared (hPed0 hPed_nil))
          · have hPed_ne : Ped ≠ [] := fun h ↦ hnil (by simp [Pe, h])
            have hlast : Pe.getLast hnil = pm_d' (Ped.head hPed_ne) := by simp [Pe, List.getLast_reverse]
            exact hbicBoth_H35a_kill_of_genEars hpf hadj hdegW hdegU hbr h4 M hnonadj hnc
              hu1_2 hu2_2 hw1_2 hw2_2 C' eX'
              (GenYEar.atY Pe hnil hPe (hlast ▸ hPedhd hPed_ne)
                (fun u hu ↦ ⟨(hPe_av u hu).1, (hPe_av u hu).2.1, (hPe_av u hu).2.2.1,
                  (hPe_av u hu).2.2.2.1, (hPe_av u hu).2.2.2.2.1⟩))
        · -- Case 2: Ped from y to pm_d' (P0d[iz']) → GenYEar.atP0 on C'
          have hlen : iz' < C.F.P0.length := by simpa [P0d] using hiz'
          let iw' := C.F.P0.length - 1 - iz'
          have hiw' : iw' < C.F.P0.length := by omega
          have hget : P0d[iz']'hiz' = C.F.pm (C.F.P0[iw']'hiw') := by
            simp only [P0d, List.getElem_map, List.getElem_reverse]; rfl
          have hpm_get : pm_d' (P0d[iz']'hiz') = C.F.P0[iw']'hiw' := by
            rw [hget, ← hpm'_P0 _ (List.getElem_mem hiw')]; simp [pm']
          let Pe := Ped.reverse.map pm_d'
          have hPe : AltChain H pm' (C.F.P0[iw']'hiw') y Pe := by
            rw [hpm_get] at hPed
            simpa [Pe, pm'] using altChain_of_dual (H := H) (pm := pm') (by simpa [pm'] using hPed)
          have hPe_av := hunpack_av Ped hPedav
          exact hbicBoth_H35a_kill_of_genEars hpf hadj hdegW hdegU hbr h4 M hnonadj hnc
            hu1_2 hu2_2 hw1_2 hw2_2 C' eX'
            (GenYEar.atP0 iw' hiw' Pe hPe
              ⟨fun hnil ↦ by
                 have hPed_nil : Ped = [] := by simpa [Pe] using hnil
                 rw [← hpm_get]; exact hPed0 hPed_nil,
               fun hne ↦ by
                 have hPed_ne : Ped ≠ [] := fun h ↦ hne (by simp [Pe, h])
                 have hlast : Pe.getLast hne = pm_d' (Ped.head hPed_ne) := by simp [Pe, List.getLast_reverse]
                 rw [hlast]; exact hPedhd hPed_ne⟩
              (fun u hu ↦ ⟨(hPe_av u hu).1, (hPe_av u hu).2.1, (hPe_av u hu).2.2.1,
                (hPe_av u hu).2.2.2.1, (hPe_av u hu).2.2.2.2.1⟩))
        · -- Case 3: Ped from y to pm_d' t (t ∈ P2d = P1.reverse.map pm) → H35b_dual contradiction
          let w1 := pm_d' t
          have hw1_P1 : w1 ∈ C.F.P1 := by
            have h1 := (hmem_d C.F.P1 t).mp ht
            have h2 := hpm_d'_eq t (List.mem_append_left _ (List.mem_append_right _ ht))
            simpa [w1, h2] using h1
          let Pe := Ped.reverse.map pm_d'
          have hPe : AltChain H pm' w1 y Pe := by
            simpa [Pe, w1, pm'] using altChain_of_dual (H := H) (pm := pm') (by simpa [pm'] using hPed)
          have hPe_av := hunpack_av Ped hPedav
          exact False.elim (not_pfaffian_bicBoth_H35b_dual_of_H hpf hadj hdegW hdegU
            pm' hpm'_adj hxy' C.uA C.uB C.huAB C.wA C.wB C.hwAB
            C.F.P0 C.F.P1 P2' Pe hP0' hP1' hP2' C.F.hP1_ne hP2'_ne w1 hw1_P1 hPe
            C'.hTx C'.hTy C'.hAx C'.hAy C'.hBx C'.hBy
            ⟨fun hnil ↦ hPed0 (by simpa [Pe] using hnil),
             fun hne ↦ by
               have hPed_ne : Ped ≠ [] := fun h ↦ hne (by simp [Pe, h])
               have hlast : Pe.getLast hne = pm_d' (Ped.head hPed_ne) := by simp [Pe, List.getLast_reverse]
               rw [hlast]; exact hPedhd hPed_ne⟩
            F'.hP0_av F'.hP1_av F'.hP2_av
            (fun u hu ↦ ⟨(hPe_av u hu).1, (hPe_av u hu).2.1⟩)
            F'.h01 F'.h02 (fun u hu0 huP ↦ (hPe_av u huP).2.2.1 hu0)
            F'.h12 (fun u hu1 huP ↦ (hPe_av u huP).2.2.2.1 hu1)
            (fun u hu2 huP ↦ (hPe_av u huP).2.2.2.2.1 hu2))
        · -- Case 4: Ped from y to pm_d' t (t ∈ Bd = Q.map pm) → splice prefix of Q with v :: Pe into 4-fan!
          let v := pm_d' t
          have hv_Q : v ∈ Q := by
            have h1 := (hmem_Bd t).mp ht
            have h2 := hpm_d'_eq t (List.mem_append_right _ ht)
            simpa [v, h2] using h1
          let Pe := Ped.reverse.map pm_d'
          have hPe : AltChain H pm' v y Pe := by
            simpa [Pe, v, pm'] using altChain_of_dual (H := H) (pm := pm') (by simpa [pm'] using hPed)
          have hPe_av := hunpack_av Ped hPedav
          obtain ⟨wQ, hQ_alt'⟩ : ∃ wQ, AltChain H pm' x wQ Q := by
            cases eX with
            | shared _ => simp [Q, GenXEar.list] at hv_Q
            | atX Q0 _ hQ0 _ _ => exact ⟨C.F.pm x, altChain_congr_pm hQ0 hpm'_Q⟩
            | atP0 iz0 hiz0 Q0 hQ0 _ _ => exact ⟨C.F.pm (C.F.P0[iz0]'hiz0), altChain_congr_pm hQ0 hpm'_Q⟩
          obtain ⟨hQ1, _⟩ := altChain_split hQ_alt' hv_Q
          let Q1 := List.take (List.idxOf v Q) Q
          have hQ1' : AltChain H pm' x (pm' v) Q1 := by convert hQ1
          have hQ1_sub : ∀ u ∈ Q1, u ∈ Q := fun u hu ↦ List.mem_of_mem_take hu
          have hv_not_Q1 : v ∉ Q1 := by
            intro hv1
            have hnd := hQ_alt'.nodup
            rw [← List.take_append_drop (List.idxOf v Q) Q, List.nodup_append] at hnd
            have hv2 : v ∈ List.drop (List.idxOf v Q) Q := by
              have hi : List.idxOf v Q < Q.length := List.idxOf_lt_length_of_mem hv_Q
              exact List.mem_iff_getElem.mpr ⟨0, by simp; omega, by simp [List.getElem_drop]⟩
            exact hnd.2.2 v hv1 v hv2 rfl
          have hv_not_Pe : v ∉ Pe := fun hvP ↦ (hPe_av v hvP).2.2.2.2.2 hv_Q
          have h12_QP : ∀ u ∈ Q1, u ∉ Pe := fun u hu1 huP ↦ (hPe_av u huP).2.2.2.2.2 (hQ1_sub u hu1)
          have hP3 : AltChain H pm' x y (Q1 ++ v :: Pe) :=
            altChain_append_mid hQ1' hPe hv_not_Q1 hv_not_Pe h12_QP
          have hP3_sub : ∀ u ∈ Q1 ++ v :: Pe, u ∈ Q ∨ u ∈ Pe := by
            intro u hu
            rcases List.mem_append.mp hu with h1 | h2
            · exact Or.inl (hQ1_sub u h1)
            · rcases List.mem_cons.mp h2 with rfl | h2'
              · exact Or.inl hv_Q
              · exact Or.inr h2'
          let K : WellFittedFourFan H x y :=
            { pm := pm', hpm := hpm'_adj, hxy := hxy'
              P0 := C.F.P0, P1 := C.F.P1, P2 := P2', P3 := Q1 ++ v :: Pe
              hP0 := hP0', hP1 := hP1', hP2 := hP2', hP3 := hP3
              hP1_ne := C.F.hP1_ne, hP2_ne := hP2'_ne, hP3_ne := by simp
              hP0_av := F'.hP0_av, hP1_av := F'.hP1_av, hP2_av := F'.hP2_av
              hP3_av := fun u hu ↦ by
                rcases hP3_sub u hu with hq | hp
                · exact ⟨(hQ_av u hq).1, by rw [hpm'_sy]; exact (hQ_av u hq).2.1⟩
                · exact ⟨(hPe_av u hp).1, (hPe_av u hp).2.1⟩
              h01 := F'.h01, h02 := F'.h02
              h03 := fun u hu0 hu3 ↦ by
                rcases hP3_sub u hu3 with hq | hp
                · exact (hQ_av u hq).2.2.1 hu0
                · exact (hPe_av u hp).2.2.1 hu0
              h12 := F'.h12
              h13 := fun u hu1 hu3 ↦ by
                rcases hP3_sub u hu3 with hq | hp
                · exact (hQ_av u hq).2.2.2.1 hu1
                · exact (hPe_av u hp).2.2.2.1 hu1
              h23 := fun u hu2 hu3 ↦ by
                rcases hP3_sub u hu3 with hq | hp
                · exact (hP2'_av u hu2).2.2.2.2 hq
                · exact (hPe_av u hp).2.2.2.2.1 hu2 }
          exact hbicBoth_case5_fourFan hpf hadj hdegW hdegU hbr h4 M hnonadj hnc hu1_2 hu2_2 hw1_2 hw2_2 K
        · -- Case 5: Ld from a_d ∈ P1d' to pm_d' t_d (t_d ∈ P2d) → H29i contradiction
          let a' := pm_d' t_d
          let vb' := pm_d' a_d
          have ha'_P1 : a' ∈ C.F.P1 := by
            have h1 := (hmem_d C.F.P1 t_d).mp ht_d
            have h2 := hpm_d'_eq t_d (List.mem_append_left _ (List.mem_append_right _ ht_d))
            simpa [a', h2] using h1
          have hvb'_P2 : vb' ∈ P2' := (hP2'_mem vb').mpr (by simpa [vb', pm'] using ha_d)
          let L := Ld.reverse.map pm_d'
          have hL : AltChain H pm' a' (pm' vb') L := by
            have h1 : pm' vb' = a_d := by simp [vb', pm']
            rw [h1]
            simpa [L, a', pm'] using altChain_of_dual (H := H) (pm := pm') (by simpa [pm'] using hLd)
          have hL_av := hunpack_av Ld hLdav
          exact False.elim (not_pfaffian_bicBoth_H29i_of_H hpf hadj hdegW hdegU
            pm' hpm'_adj hxy' C.uA C.uB C.huAB C.wA C.wB C.hwAB
            C.F.P0 C.F.P1 P2' L hP0' hP1' hP2' C.F.hP1_ne hP2'_ne a' vb' ha'_P1 hvb'_P2 hL
            C'.hTx C'.hTy C'.hAx C'.hAy C'.hBx C'.hBy
            F'.hP0_av F'.hP1_av F'.hP2_av
            (fun u hu ↦ ⟨(hL_av u hu).1, (hL_av u hu).2.1⟩)
            F'.h01 F'.h02 (fun u hu0 huL ↦ (hL_av u huL).2.2.1 hu0)
            F'.h12 (fun u hu1 huL ↦ (hL_av u huL).2.2.2.1 hu1)
            (fun u hu2 huL ↦ (hL_av u huL).2.2.2.2.1 hu2))
  · -- 4-fan
    obtain ⟨K⟩ := hK
    exact hbicBoth_case5_fourFan hpf hadj hdegW hdegU hbr h4 M hnonadj hnc hu1_2 hu2_2 hw1_2 hw2_2 K

/-- **Unconditional Case 5 of `hbicBoth` (McCuaig Theorem 56, Case 5):**
When `H = bicBothGraph G ...` is a planar brace with `¬ H.adj x y` and `x, y` do not share a face
in `M : SphereBipMap H`, any Pfaffian brace `G` with `5 ≤ |U|` contains the Heawood graph as a
matching minor. -/
theorem hbicBoth_case5
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (M : SphereBipMap (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    [Nonempty ({u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ⊕ {w : {w : W // w ≠ w₀} // w ≠ w₂})]
    [Nonempty M.F]
    (hnonadj : ¬(bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩)
    (hnc : ¬∃ d1 d2, d1.tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧
      d2.tail = Sum.inr ⟨w₁, hdegU.1⟩ ∧ M.faceOf d1 = M.faceOf d2) :
    HasMatchingMinor HeawoodGraph.toBipGraph G := by
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  have hcard3 : 3 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := by
    have h1 : Fintype.card {u : U // u ≠ u₂} = Fintype.card U - 1 := by
      simp [Fintype.card_subtype_compl]
    have h2 : Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} = Fintype.card {u : U // u ≠ u₂} - 1 := by
      simp [Fintype.card_subtype_compl]
    omega
  have h4 : 4 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := by
    have hdegx : 3 ≤ (Finset.univ.filter (fun w ↦ H.adj x w)).card :=
      degU_ge_three_of_isBrace hHbr hcard3 x
    have hy_not : y ∉ Finset.univ.filter (fun w ↦ H.adj x w) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hnonadj
    have hsub : insert y (Finset.univ.filter (fun w ↦ H.adj x w)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hy_not, Finset.card_univ] at hle
    rw [hHbr.1]
    omega
  obtain ⟨hu1_2, hu2_2, hw1_2, hw2_2⟩ := bicBoth_two_edges_each_color h5 hGbr hdegW hdegU hnonadj
  rcases exists_H35a_or_fourFan h5 hGbr hdegW hdegU hHbr h4 hnonadj with hC | hK
  · obtain ⟨C⟩ := hC
    rcases hbicBoth_H35a_get_genXEar hpf hadj hdegW hdegU hHbr h4 M hnonadj hnc
        hu1_2 hu2_2 hw1_2 hw2_2 C with hHeawood | ⟨C', ⟨eX⟩⟩
    · exact hHeawood
    · exact hbicBoth_H35a_get_genYEar_and_kill hpf hadj hdegW hdegU hHbr h4 M hnonadj hnc
        hu1_2 hu2_2 hw1_2 hw2_2 C' eX
  · obtain ⟨K⟩ := hK
    exact hbicBoth_case5_fourFan hpf hadj hdegW hdegU hHbr h4 M hnonadj hnc hu1_2 hu2_2 hw1_2 hw2_2 K

end Case5GeneralPart23

end MathLean.Erdos151.D5.BicBoth
