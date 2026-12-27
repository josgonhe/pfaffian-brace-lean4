module

public import MathLean.Erdos151.D5.BicBoth_Case6_Part1

@[expose] public section
-- === Merged from hbicBoth_caseB_case6_final.lean ===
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

section Case6Final

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

/-- Boundary of a sum of dart-edge indicators along a φ-arc `a₁ ≤ k < a₂`. -/
private lemma bdryMap_faceArc {H : BipGraph U W} (M : SphereBipMap H) (d₀ : Dart H)
    (a₁ a₂ : ℕ) (h : a₁ ≤ a₂) :
    bdryMap H (∑ k ∈ Finset.Ico a₁ a₂,
      Pi.single (((M.φ^[k]) d₀).edge : SphereMap.Edge H) (1 : ZMod 2)) =
    Pi.single (((M.φ^[a₁]) d₀).tail : U ⊕ W) (1 : ZMod 2) +
    Pi.single (((M.φ^[a₂]) d₀).tail : U ⊕ W) (1 : ZMod 2) := by
  induction a₂, h using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty, map_zero]
    ext v; simp only [Pi.zero_apply, Pi.add_apply]; exact (zmod2_add_self _).symm
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, map_add, ih]
    have hbd : bdryMap H (Pi.single (((M.φ^[m]) d₀).edge : SphereMap.Edge H) (1 : ZMod 2)) =
        Pi.single (((M.φ^[m]) d₀).tail : U ⊕ W) (1 : ZMod 2) +
        Pi.single (((M.φ^[m]) d₀).head : U ⊕ W) (1 : ZMod 2) := by
      rcases hd : (M.φ^[m]) d₀ with ⟨⟨⟨u, w⟩, b⟩, hadj⟩
      cases b
      · change bdryMap H (Pi.single (⟨(u, w), hadj⟩ : SphereMap.Edge H) 1) =
          Pi.single (Sum.inl u) 1 + Pi.single (Sum.inr w) 1
        exact bdryMap_single ⟨(u, w), hadj⟩
      · change bdryMap H (Pi.single (⟨(u, w), hadj⟩ : SphereMap.Edge H) 1) =
          Pi.single (Sum.inr w) 1 + Pi.single (Sum.inl u) 1
        rw [bdryMap_single ⟨(u, w), hadj⟩, add_comm]
    rw [hbd]
    have hhead : ((M.φ^[m]) d₀).head = ((M.φ^[m + 1]) d₀).tail := by
      rw [Function.iterate_succ_apply']; exact (M.tail_φ _).symm
    rw [hhead]
    ext v; simp only [Pi.add_apply]
    have h2 : ∀ a b c : ZMod 2, a + b + (b + c) = a + c := by decide
    exact h2 _ _ _

/-- Edge indicator vector of a pm-alternating path `x — pm L[0] — L[0] — ... — L[k-1] — w_end`
(or just `(x, w_end)` if `L = []`). -/
private noncomputable def altPathVec {H : BipGraph U W} (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    (x : U) (w_end : W) (L : List U)
    (hempty : L = [] → H.adj x w_end)
    (hhead : ∀ h : 0 < L.length, H.adj x (pm (L[0]'h)))
    (hstep : ∀ (r : ℕ) (hr : r + 1 < L.length), H.adj (L[r]'(by omega)) (pm (L[r + 1]'hr)))
    (hlast : ∀ h : 0 < L.length, H.adj (L[L.length - 1]'(by omega)) w_end) :
    SphereMap.Edge H → ZMod 2 :=
  if h0 : L.length = 0 then
    Pi.single (⟨(x, w_end), hempty (List.eq_nil_of_length_eq_zero h0)⟩ : SphereMap.Edge H) 1
  else
    let hpos : 0 < L.length := Nat.pos_of_ne_zero h0
    Pi.single (⟨(x, pm (L[0]'hpos)), hhead hpos⟩ : SphereMap.Edge H) 1 +
    (∑ r : Fin L.length, Pi.single (⟨(L[r.val]'r.2, pm (L[r.val]'r.2)), hpm _⟩ : SphereMap.Edge H) 1) +
    (∑ r : Fin (L.length - 1),
      Pi.single (⟨(L[r.val]'(by omega), pm (L[r.val + 1]'(by omega))), hstep r.val (by omega)⟩ : SphereMap.Edge H) 1) +
    Pi.single (⟨(L[L.length - 1]'(by omega), w_end), hlast hpos⟩ : SphereMap.Edge H) 1

private lemma bdryMap_altPathVec {H : BipGraph U W} (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    (x : U) (w_end : W) (L : List U)
    (hempty : L = [] → H.adj x w_end)
    (hhead : ∀ h : 0 < L.length, H.adj x (pm (L[0]'h)))
    (hstep : ∀ (r : ℕ) (hr : r + 1 < L.length), H.adj (L[r]'(by omega)) (pm (L[r + 1]'hr)))
    (hlast : ∀ h : 0 < L.length, H.adj (L[L.length - 1]'(by omega)) w_end) :
    bdryMap H (altPathVec pm hpm x w_end L hempty hhead hstep hlast) =
    Pi.single (Sum.inl x : U ⊕ W) (1 : ZMod 2) + Pi.single (Sum.inr w_end : U ⊕ W) (1 : ZMod 2) := by
  unfold altPathVec
  split_ifs with h0
  · exact bdryMap_single _
  · have hpos : 0 < L.length := Nat.pos_of_ne_zero h0
    simp only [map_add, map_sum, bdryMap_single]
    have htele :
        (∑ r : Fin L.length, (Pi.single (Sum.inl (L[r.val]'r.2) : U ⊕ W) (1 : ZMod 2) +
          Pi.single (Sum.inr (pm (L[r.val]'r.2)) : U ⊕ W) (1 : ZMod 2))) +
        (∑ r : Fin (L.length - 1), (Pi.single (Sum.inl (L[r.val]'(by omega)) : U ⊕ W) (1 : ZMod 2) +
          Pi.single (Sum.inr (pm (L[r.val + 1]'(by omega))) : U ⊕ W) (1 : ZMod 2))) =
        (Pi.single (Sum.inr (pm (L[0]'hpos)) : U ⊕ W) (1 : ZMod 2) : U ⊕ W → ZMod 2) +
        (Pi.single (Sum.inl (L[L.length - 1]'(by omega)) : U ⊕ W) (1 : ZMod 2) : U ⊕ W → ZMod 2) := by
      simp_rw [Finset.sum_add_distrib]
      have hU : (∑ r : Fin L.length, (Pi.single (Sum.inl (L[r.val]'r.2) : U ⊕ W) (1 : ZMod 2) : U ⊕ W → ZMod 2)) +
          (∑ r : Fin (L.length - 1), (Pi.single (Sum.inl (L[r.val]'(by omega)) : U ⊕ W) (1 : ZMod 2) : U ⊕ W → ZMod 2)) =
          (Pi.single (Sum.inl (L[L.length - 1]'(by omega)) : U ⊕ W) (1 : ZMod 2) : U ⊕ W → ZMod 2) := by
        have hsplit : (∑ r : Fin L.length, Pi.single (M := fun _ : U ⊕ W ↦ ZMod 2) (Sum.inl (L[r.val]'r.2)) 1) =
            (∑ r : Fin (L.length - 1), Pi.single (M := fun _ : U ⊕ W ↦ ZMod 2) (Sum.inl (L[r.val]'(by omega))) 1) +
            Pi.single (M := fun _ : U ⊕ W ↦ ZMod 2) (Sum.inl (L[L.length - 1]'(by omega))) 1 := by
          let e : Fin ((L.length - 1) + 1) ≃ Fin L.length :=
            { toFun := fun i ↦ ⟨i.val, by omega⟩
              invFun := fun i ↦ ⟨i.val, by omega⟩
              left_inv := fun _ ↦ Fin.ext rfl
              right_inv := fun _ ↦ Fin.ext rfl }
          rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
          rfl
        rw [hsplit]
        ext v; simp only [Pi.add_apply]
        have h2 : ∀ a b : ZMod 2, a + b + a = b := by decide
        exact h2 _ _
      have hW : (∑ r : Fin L.length, (Pi.single (Sum.inr (pm (L[r.val]'r.2)) : U ⊕ W) (1 : ZMod 2) : U ⊕ W → ZMod 2)) +
          (∑ r : Fin (L.length - 1), (Pi.single (Sum.inr (pm (L[r.val + 1]'(by omega))) : U ⊕ W) (1 : ZMod 2) : U ⊕ W → ZMod 2)) =
          (Pi.single (Sum.inr (pm (L[0]'hpos)) : U ⊕ W) (1 : ZMod 2) : U ⊕ W → ZMod 2) := by
        have hsplit : (∑ r : Fin L.length, (Pi.single (Sum.inr (pm (L[r.val]'r.2)) : U ⊕ W) (1 : ZMod 2) : U ⊕ W → ZMod 2)) =
            (Pi.single (Sum.inr (pm (L[0]'hpos)) : U ⊕ W) (1 : ZMod 2) : U ⊕ W → ZMod 2) +
            (∑ r : Fin (L.length - 1), (Pi.single (Sum.inr (pm (L[r.val + 1]'(by omega))) : U ⊕ W) (1 : ZMod 2) : U ⊕ W → ZMod 2)) := by
          let e : Fin ((L.length - 1) + 1) ≃ Fin L.length :=
            { toFun := fun i ↦ ⟨i.val, by omega⟩
              invFun := fun i ↦ ⟨i.val, by omega⟩
              left_inv := fun _ ↦ Fin.ext rfl
              right_inv := fun _ ↦ Fin.ext rfl }
          rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
          rfl
        rw [hsplit]
        ext v; simp only [Pi.add_apply]
        have h2 : ∀ a b : ZMod 2, a + b + b = a := by decide
        exact h2 _ _
      ext v
      have hUv := congrFun hU v
      have hWv := congrFun hW v
      simp only [Pi.add_apply] at hUv hWv ⊢
      have hcomb : ∀ a b c d e f : ZMod 2, a + c = f → b + d = e → (a + b) + (c + d) = e + f := by
        intro a b c d e f h1 h2; rw [← h1, ← h2]; ring
      exact hcomb _ _ _ _ _ _ hUv hWv
    ext v
    have htv := congrFun htele v
    simp only [Pi.add_apply] at htv ⊢
    have h2 : ∀ a b c d e f : ZMod 2, c + d = b + e → a + b + c + d + (e + f) = a + f := by
      intro a b c d e f h
      have : a + b + c + d + (e + f) = a + f + (b + b) + (e + e) := by
        calc a + b + c + d + (e + f) = a + b + (c + d) + (e + f) := by ring
        _ = a + b + (b + e) + (e + f) := by rw [h]
        _ = a + f + (b + b) + (e + e) := by ring
      rw [this, zmod2_add_self, zmod2_add_self, add_zero, add_zero]
    exact h2 _ _ _ _ _ _ htv

/-- Support of `altPathVec`: any edge with nonzero value has both endpoints in `A ∪ {inl x, inr w_end}`. -/
private lemma altPathVec_supp {H : BipGraph U W} (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    (x : U) (w_end : W) (L : List U)
    (hempty : L = [] → H.adj x w_end)
    (hhead : ∀ h : 0 < L.length, H.adj x (pm (L[0]'h)))
    (hstep : ∀ (r : ℕ) (hr : r + 1 < L.length), H.adj (L[r]'(by omega)) (pm (L[r + 1]'hr)))
    (hlast : ∀ h : 0 < L.length, H.adj (L[L.length - 1]'(by omega)) w_end)
    (e : SphereMap.Edge H)
    (hne : altPathVec pm hpm x w_end L hempty hhead hstep hlast e ≠ 0) :
    (e.1.1 ∈ L ∨ e.1.1 = x) ∧ ((∃ u ∈ L, e.1.2 = pm u) ∨ e.1.2 = w_end) := by
  unfold altPathVec at hne
  split_ifs at hne with h0
  · have he : e = ⟨(x, w_end), hempty (List.eq_nil_of_length_eq_zero h0)⟩ := by
      by_contra h; exact hne (Pi.single_eq_of_ne h 1)
    subst he; exact ⟨Or.inr rfl, Or.inr rfl⟩
  · by_contra hnot
    apply hne
    simp only [Pi.add_apply, Finset.sum_apply]
    have h1 : (Pi.single (M := fun _ : SphereMap.Edge H ↦ ZMod 2) (⟨(x, pm (L[0]'(Nat.pos_of_ne_zero h0))), hhead _⟩ : SphereMap.Edge H) (1 : ZMod 2)) e = 0 := by
      apply Pi.single_eq_of_ne; intro h
      exact hnot ⟨Or.inr (by rw [h]), Or.inl ⟨L[0]'(Nat.pos_of_ne_zero h0), List.getElem_mem _, by rw [h]⟩⟩
    have h2 : ∀ r : Fin L.length,
        (Pi.single (M := fun _ : SphereMap.Edge H ↦ ZMod 2) (⟨(L[r.val]'r.2, pm (L[r.val]'r.2)), hpm _⟩ : SphereMap.Edge H) (1 : ZMod 2)) e = 0 := fun r ↦ by
      apply Pi.single_eq_of_ne; intro h
      exact hnot ⟨Or.inl (by rw [h]; exact List.getElem_mem r.2),
        Or.inl ⟨L[r.val]'r.2, List.getElem_mem r.2, by rw [h]⟩⟩
    have h3 : ∀ r : Fin (L.length - 1),
        (Pi.single (M := fun _ : SphereMap.Edge H ↦ ZMod 2) (⟨(L[r.val]'(by omega), pm (L[r.val + 1]'(by omega))), hstep r.val (by omega)⟩ : SphereMap.Edge H) (1 : ZMod 2)) e = 0 := fun r ↦ by
      apply Pi.single_eq_of_ne; intro h
      exact hnot ⟨Or.inl (by rw [h]; exact List.getElem_mem _),
        Or.inl ⟨L[r.val + 1]'(by omega), List.getElem_mem _, by rw [h]⟩⟩
    have h4 : (Pi.single (M := fun _ : SphereMap.Edge H ↦ ZMod 2) (⟨(L[L.length - 1]'(by omega), w_end), hlast (Nat.pos_of_ne_zero h0)⟩ : SphereMap.Edge H) (1 : ZMod 2)) e = 0 := by
      apply Pi.single_eq_of_ne; intro h
      exact hnot ⟨Or.inl (by rw [h]; exact List.getElem_mem _), Or.inr (by rw [h])⟩
    simp [h1, h2, h3, h4]

/-- Unified planar-crossing killer: given a facial cycle `F` with `pm` fitting `F`,
a pm-alternating path `L` (disjoint from `uF`) from `uF 0` to `wF a` (`1 ≤ a < n`),
and a pm-alternating path `Q_int` (disjoint from `uF` and `L`) from `uF b₁` (`1 ≤ b₁ < a`)
to `wF b₂` (`b₂ = 0 ∨ a < b₂ < n`), we derive `False`. -/
private lemma no_cross_of_altPath_cycle {H : BipGraph U W} (M : SphereBipMap H)
    (h2H : IsBip2Connected H) [Nonempty (U ⊕ W)] [Nonempty M.F]
    (F : M.F) (n : ℕ) (hn : 3 ≤ n) (d₀ : Dart H)
    (hd₀_face : M.faceOf d₀ = F) (hd₀_dir : d₀.dir = true)
    (hper : (M.φ^[2 * n]) d₀ = d₀)
    (hmin : ∀ r, 0 < r → r < 2 * n → (M.φ^[r]) d₀ ≠ d₀)
    (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u))
    (hpm_face : ∀ r : Fin n, pm ((M.φ^[2 * r.val]) d₀).1.1.1 = ((M.φ^[2 * r.val]) d₀).1.1.2)
    (a : ℕ) (ha1 : 1 ≤ a) (han : a < n)
    (L : List U)
    (hL_notF : ∀ u ∈ L, ∀ r : Fin n, u ≠ ((M.φ^[2 * r.val]) d₀).1.1.1)
    (hL_empty : L = [] → H.adj ((M.φ^[0]) d₀).1.1.1 ((M.φ^[2 * a]) d₀).1.1.2)
    (hL_head : ∀ h : 0 < L.length, H.adj ((M.φ^[0]) d₀).1.1.1 (pm (L[0]'h)))
    (hL_step : ∀ (r : ℕ) (hr : r + 1 < L.length), H.adj (L[r]'(by omega)) (pm (L[r + 1]'hr)))
    (hL_last : ∀ h : 0 < L.length, H.adj (L[L.length - 1]'(by omega)) ((M.φ^[2 * a]) d₀).1.1.2)
    (b₁ b₂ : ℕ) (hb1_lo : 1 ≤ b₁) (hb1_hi : b₁ < a) (hb2 : b₂ = 0 ∨ (a < b₂ ∧ b₂ < n))
    (Q_int : List U)
    (hQ_notF : ∀ u ∈ Q_int, ∀ r : Fin n, u ≠ ((M.φ^[2 * r.val]) d₀).1.1.1)
    (hQ_notL : ∀ u ∈ Q_int, u ∉ L)
    (hQ_empty : Q_int = [] → H.adj ((M.φ^[2 * b₁]) d₀).1.1.1 ((M.φ^[2 * b₂]) d₀).1.1.2)
    (hQ_head : ∀ h : 0 < Q_int.length, H.adj ((M.φ^[2 * b₁]) d₀).1.1.1 (pm (Q_int[0]'h)))
    (hQ_step : ∀ (r : ℕ) (hr : r + 1 < Q_int.length), H.adj (Q_int[r]'(by omega)) (pm (Q_int[r + 1]'hr)))
    (hQ_last : ∀ h : 0 < Q_int.length, H.adj (Q_int[Q_int.length - 1]'(by omega)) ((M.φ^[2 * b₂]) d₀).1.1.2) :
    False := by
  classical
  let uF : Fin n → U := fun r ↦ ((M.φ^[2 * r.val]) d₀).1.1.1
  let wF : Fin n → W := fun r ↦ ((M.φ^[2 * r.val]) d₀).1.1.2
  have hdir_φ : ∀ d : Dart H, (M.φ d).dir = !d.dir := fun d ↦ by
    have ht : (M.φ d).tail = d.head := M.tail_φ d
    rcases hfd : M.φ d with ⟨⟨⟨u', w'⟩, b'⟩, _⟩
    rcases hd : d with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [hfd, hd] at ht
    cases b <;> cases b' <;> simp [Dart.tail, Dart.head, Dart.dir] at ht ⊢
  have hdir_even : ∀ k, ((M.φ^[2 * k]) d₀).dir = true := fun k ↦ by
    induction k with
    | zero => exact hd₀_dir
    | succ k ih =>
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply',
        Function.iterate_succ_apply', hdir_φ, hdir_φ, ih]; rfl
  have hdir_odd : ∀ k, ((M.φ^[2 * k + 1]) d₀).dir = false := fun k ↦ by
    rw [Function.iterate_succ_apply', hdir_φ, hdir_even k]; rfl
  have htail_even : ∀ k, ((M.φ^[2 * k]) d₀).tail = Sum.inr ((M.φ^[2 * k]) d₀).1.1.2 := fun k ↦ by
    have hd := hdir_even k
    rcases h : (M.φ^[2 * k]) d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [h] at hd; subst hd; rfl
  have hhead_even : ∀ k, ((M.φ^[2 * k]) d₀).head = Sum.inl ((M.φ^[2 * k]) d₀).1.1.1 := fun k ↦ by
    have hd := hdir_even k
    rcases h : (M.φ^[2 * k]) d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [h] at hd; subst hd; rfl
  have htail_odd : ∀ k, ((M.φ^[2 * k + 1]) d₀).tail = Sum.inl ((M.φ^[2 * k]) d₀).1.1.1 := fun k ↦ by
    rw [Function.iterate_succ_apply', M.tail_φ, hhead_even]
  have hhead_odd : ∀ k, ((M.φ^[2 * k + 1]) d₀).head = Sum.inr ((M.φ^[2 * k + 2]) d₀).1.1.2 := fun k ↦ by
    have h1 : ((M.φ^[2 * k + 2]) d₀).tail = ((M.φ^[2 * k + 1]) d₀).head := by
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply', M.tail_φ]
    rw [← h1, show 2 * k + 2 = 2 * (k + 1) by omega, htail_even]
  -- Distinctness of face vertices and edges via 2-connectivity:
  have hface_iter : ∀ k, M.faceOf ((M.φ^[k]) d₀) = F := fun k ↦ by
    induction k with
    | zero => exact hd₀_face
    | succ k ih => rw [Function.iterate_succ_apply', M.faceOf_φ, ih]
  have htail_inj : ∀ k₁ k₂, k₁ < 2 * n → k₂ < 2 * n →
      ((M.φ^[k₁]) d₀).tail = ((M.φ^[k₂]) d₀).tail → k₁ = k₂ := by
    intro a b ha hb hteq
    have hdeq : (M.φ^[a]) d₀ = (M.φ^[b]) d₀ :=
      SphereBipMap.face_simple_tail M h2H _ _ ((hface_iter a).trans (hface_iter b).symm) hteq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (M.φ^[b - a]) d₀ = d₀ := by
        apply (M.φ ^ a).injective
        change (M.φ^[a]) ((M.φ^[b - a]) d₀) = (M.φ^[a]) d₀
        rw [← Function.iterate_add_apply, show a + (b - a) = b by omega, hdeq]
      exact hmin (b - a) (by omega) (by omega) h1
    · have h1 : (M.φ^[a - b]) d₀ = d₀ := by
        apply (M.φ ^ b).injective
        change (M.φ^[b]) ((M.φ^[a - b]) d₀) = (M.φ^[b]) d₀
        rw [← Function.iterate_add_apply, show b + (a - b) = a by omega, hdeq.symm]
      exact hmin (a - b) (by omega) (by omega) h1
  have huF_inj : Function.Injective uF := by
    intro r₁ r₂ h
    have h1 : ((M.φ^[2 * r₁.val + 1]) d₀).tail = ((M.φ^[2 * r₂.val + 1]) d₀).tail := by
      rw [htail_odd, htail_odd]; exact congrArg Sum.inl h
    have heq := htail_inj _ _ (by omega) (by omega) h1
    exact Fin.ext (by omega)
  have hwF_inj : Function.Injective wF := by
    intro r₁ r₂ h
    have h1 : ((M.φ^[2 * r₁.val]) d₀).tail = ((M.φ^[2 * r₂.val]) d₀).tail := by
      rw [htail_even, htail_even]; exact congrArg Sum.inr h
    have heq := htail_inj _ _ (by omega) (by omega) h1
    exact Fin.ext (by omega)
  have htail_mem_F : ∀ k < 2 * n,
      (∃ r : Fin n, ((M.φ^[k]) d₀).tail = Sum.inl (uF r)) ∨
      (∃ r : Fin n, ((M.φ^[k]) d₀).tail = Sum.inr (wF r)) := by
    intro k hk
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · right; refine ⟨⟨r, by omega⟩, ?_⟩
      rw [show r + r = 2 * r by omega, htail_even]
    · left; refine ⟨⟨r, by omega⟩, ?_⟩
      rw [htail_odd]
  -- Edge distinctness on F:
  have hedge_inj : ∀ k₁ k₂, k₁ < 2 * n → k₂ < 2 * n →
      ((M.φ^[k₁]) d₀).edge = ((M.φ^[k₂]) d₀).edge → k₁ = k₂ := by
    intro k₁ k₂ hk1 hk2 he
    have h1 : ((M.φ^[k₁]) d₀) = ((M.φ^[k₂]) d₀) ∨ ((M.φ^[k₁]) d₀) = Dart.rev ((M.φ^[k₂]) d₀) := by
      rcases h₁ : (M.φ^[k₁]) d₀ with ⟨⟨⟨u1, w1⟩, b1⟩, ha1⟩
      rcases h₂ : (M.φ^[k₂]) d₀ with ⟨⟨⟨u2, w2⟩, b2⟩, ha2⟩
      rw [h₁, h₂] at he
      have hpair : (u1, w1) = (u2, w2) := congrArg Subtype.val he
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      cases b1 <;> cases b2
      · left; rfl
      · right; rfl
      · right; rfl
      · left; rfl
    rcases h1 with h | h
    · exact htail_inj k₁ k₂ hk1 hk2 (congrArg Dart.tail h)
    · -- Dart.rev of a dart on F would have same tail as (k₂ + 1) % (2n) and head as k₂, impossible since n ≥ 3!
      have ht1 : ((M.φ^[k₁]) d₀).tail = ((M.φ^[(k₂ + 1) % (2 * n)]) d₀).tail := by
        rw [h, Dart.tail_rev]
        have hhead : ((M.φ^[k₂]) d₀).head = ((M.φ^[k₂ + 1]) d₀).tail := by
          rw [Function.iterate_succ_apply', M.tail_φ]
        rw [hhead]
        by_cases hk2' : k₂ + 1 < 2 * n
        · rw [Nat.mod_eq_of_lt hk2']
        · have : k₂ + 1 = 2 * n := by omega
          rw [this, Nat.mod_self, hper]; rfl
      have ht2 : ((M.φ^[(k₁ + 1) % (2 * n)]) d₀).tail = ((M.φ^[k₂]) d₀).tail := by
        have hhead : ((M.φ^[k₁]) d₀).head = ((M.φ^[k₁ + 1]) d₀).tail := by
          rw [Function.iterate_succ_apply', M.tail_φ]
        have hr : ((M.φ^[k₁]) d₀).head = ((M.φ^[k₂]) d₀).tail := by rw [h, Dart.head_rev]
        rw [← hr, hhead]
        by_cases hk1' : k₁ + 1 < 2 * n
        · rw [Nat.mod_eq_of_lt hk1']
        · have : k₁ + 1 = 2 * n := by omega
          rw [this, Nat.mod_self, hper]; rfl
      have e1 := htail_inj k₁ ((k₂ + 1) % (2 * n)) hk1 (Nat.mod_lt _ (by omega)) ht1
      have e2 := htail_inj ((k₁ + 1) % (2 * n)) k₂ (Nat.mod_lt _ (by omega)) hk2 ht2
      rw [e1] at e2
      by_cases h1 : k₂ + 1 < 2 * n
      · rw [Nat.mod_eq_of_lt h1] at e2
        by_cases h2 : k₂ + 2 < 2 * n
        · rw [show k₂ + 1 + 1 = k₂ + 2 by omega, Nat.mod_eq_of_lt h2] at e2; omega
        · have : k₂ + 1 + 1 = 2 * n := by omega
          rw [this, Nat.mod_self] at e2; omega
      · have : k₂ + 1 = 2 * n := by omega
        rw [this, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)] at e2; omega
  -- Define xC = faceArc(1, 2*a) + altPathVec(uF 0, wF a, L)
  let xF : SphereMap.Edge H → ZMod 2 :=
    ∑ k ∈ Finset.Ico 1 (2 * a), Pi.single (((M.φ^[k]) d₀).edge : SphereMap.Edge H) (1 : ZMod 2)
  let xP : SphereMap.Edge H → ZMod 2 :=
    altPathVec pm hpm ((M.φ^[0]) d₀).1.1.1 ((M.φ^[2 * a]) d₀).1.1.2 L hL_empty hL_head hL_step hL_last
  let xC : SphereMap.Edge H → ZMod 2 := xF + xP
  have hxC : xC ∈ CycleSpace H := by
    rw [CycleSpace, LinearMap.mem_ker]
    dsimp only [xC, xF, xP]
    rw [map_add, bdryMap_faceArc M d₀ 1 (2 * a) (by omega), bdryMap_altPathVec]
    have ht1 : ((M.φ^[1]) d₀).tail = Sum.inl ((M.φ^[0]) d₀).1.1.1 := htail_odd 0
    have ht2 : ((M.φ^[2 * a]) d₀).tail = Sum.inr ((M.φ^[2 * a]) d₀).1.1.2 := htail_even a
    rw [ht1, ht2]
    ext v; simp only [Pi.add_apply, Pi.zero_apply]; exact zmod2_add_self _
  -- Check xP vanishes on all edges of F!
  have hxP_F : ∀ k < 2 * n, xP (((M.φ^[k]) d₀).edge) = 0 := by
    intro k hk
    by_contra hne
    have hsupp := altPathVec_supp pm hpm _ _ L hL_empty hL_head hL_step hL_last _ hne
    -- Every edge of F has U-endpoint uF r and W-endpoint wF r or wF ((r+1)%n).
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have hk' : r + r = 2 * r := by omega
      rw [hk'] at hsupp
      have hu : ((M.φ^[2 * r]) d₀).edge.1.1 = uF ⟨r, by omega⟩ := rfl
      have hw : ((M.φ^[2 * r]) d₀).edge.1.2 = wF ⟨r, by omega⟩ := rfl
      rw [hu, hw] at hsupp
      rcases hsupp.1 with hL | hu0
      · exact hL_notF _ hL ⟨r, by omega⟩ rfl
      · have hr0 : r = 0 := congrArg Fin.val (huF_inj (show uF ⟨r, by omega⟩ = uF ⟨0, by omega⟩ from hu0))
        rcases hsupp.2 with ⟨u, huL, hwu⟩ | hwa
        · have : u = uF ⟨r, by omega⟩ := pm.injective (by rw [hpm_face]; exact hwu.symm)
          exact hL_notF u huL ⟨r, by omega⟩ this
        · have hra : r = a := congrArg Fin.val (hwF_inj (show wF ⟨r, by omega⟩ = wF ⟨a, han⟩ from hwa))
          omega
    · have hu : ((M.φ^[2 * r + 1]) d₀).edge.1.1 = uF ⟨r, by omega⟩ := by
        have h1 : ((M.φ^[2 * r + 1]) d₀).tail = Sum.inl (uF ⟨r, by omega⟩) := htail_odd r
        have hd := hdir_odd r
        rcases h : (M.φ^[2 * r + 1]) d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
        rw [h] at h1 hd; subst hd; exact Sum.inl.inj h1
      have hw : ((M.φ^[2 * r + 1]) d₀).edge.1.2 = wF ⟨(r + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
        have h1 : ((M.φ^[2 * r + 1]) d₀).head = Sum.inr ((M.φ^[2 * (r + 1)]) d₀).1.1.2 := hhead_odd r
        have hd := hdir_odd r
        rcases h : (M.φ^[2 * r + 1]) d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
        rw [h] at h1 hd; subst hd
        have heq := Sum.inr.inj h1
        change w = ((M.φ^[2 * ((r + 1) % n)]) d₀).1.1.2
        rw [show w = ((M.φ^[2 * (r + 1)]) d₀).1.1.2 from heq]
        by_cases hr1 : r + 1 < n
        · rw [Nat.mod_eq_of_lt hr1]
        · have hre : r + 1 = n := by omega
          rw [hre, Nat.mod_self, hper]; rfl
      rw [hu, hw] at hsupp
      rcases hsupp.1 with hL | hu0
      · exact hL_notF _ hL ⟨r, by omega⟩ rfl
      · have hr0 : r = 0 := congrArg Fin.val (huF_inj (show uF ⟨r, by omega⟩ = uF ⟨0, by omega⟩ from hu0))
        rcases hsupp.2 with ⟨u, huL, hwu⟩ | hwa
        · have : u = uF ⟨(r + 1) % n, Nat.mod_lt _ (by omega)⟩ := pm.injective (by rw [hpm_face]; exact hwu.symm)
          exact hL_notF u huL ⟨(r + 1) % n, Nat.mod_lt _ (by omega)⟩ this
        · have hra : (r + 1) % n = a := congrArg Fin.val (hwF_inj (show wF ⟨(r + 1) % n, Nat.mod_lt _ (by omega)⟩ = wF ⟨a, han⟩ from hwa))
          rw [hr0, Nat.mod_eq_of_lt (by omega)] at hra
          omega
  -- Compute xC on face edges:
  have hxC_face : ∀ k < 2 * n, xC ((M.φ^[k]) d₀).edge = if 1 ≤ k ∧ k < 2 * a then 1 else 0 := by
    intro k hk
    dsimp only [xC]
    rw [Pi.add_apply, hxP_F k hk, add_zero]
    dsimp only [xF]
    rw [Finset.sum_apply]
    split_ifs with h
    · rw [Finset.sum_eq_single k]
      · exact Pi.single_eq_same _ _
      · intro j hj hjk
        exact Pi.single_eq_of_ne (fun he ↦ hjk (hedge_inj k j hk (by simp only [Finset.mem_Ico] at hj; omega) he).symm) 1
      · intro hk_not; exact absurd (Finset.mem_Ico.mpr h) hk_not
    · apply Finset.sum_eq_zero
      intro j hj
      exact Pi.single_eq_of_ne (fun he ↦ h (by
        have heq := hedge_inj k j hk (by simp only [Finset.mem_Ico] at hj; omega) he
        rw [heq]; exact Finset.mem_Ico.mp hj)) 1
  -- Set A = L ∪ pm '' L
  let A : Set (U ⊕ W) := {v | (∃ u ∈ L, v = Sum.inl u) ∨ (∃ u ∈ L, v = Sum.inr (pm u))}
  have hA_disj : ∀ k < 2 * n, ((M.φ^[k]) d₀).tail ∉ A := by
    intro k hk hmem
    rcases htail_mem_F k hk with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [hr] at hmem
      rcases hmem with ⟨u, huL, h⟩ | ⟨u, _, h⟩
      · exact hL_notF u huL r (Sum.inl.inj h).symm
      · exact Sum.inl_ne_inr h
    · rw [hr] at hmem
      rcases hmem with ⟨u, _, h⟩ | ⟨u, huL, h⟩
      · exact Sum.inr_ne_inl h
      · have : u = uF r := pm.injective (by rw [hpm_face]; exact (Sum.inr.inj h).symm)
        exact hL_notF u huL r this
  have hxC_supp : ∀ d : Dart H, xC d.edge ≠ 0 →
      (∃ k < 2 * n, d.edge = ((M.φ^[k]) d₀).edge) ∨
      (d.tail ∈ A ∪ {((M.φ^[1]) d₀).tail, ((M.φ^[2 * a]) d₀).tail} ∧
       d.head ∈ A ∪ {((M.φ^[1]) d₀).tail, ((M.φ^[2 * a]) d₀).tail}) := by
    intro d hd
    by_cases hF : xF d.edge ≠ 0
    · left
      dsimp only [xF] at hF
      rw [Finset.sum_apply] at hF
      obtain ⟨k, hk_mem, hk_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hF
      refine ⟨k, by simp only [Finset.mem_Ico] at hk_mem; omega, ?_⟩
      by_contra hne; exact hk_ne (Pi.single_eq_of_ne hne 1)
    · right
      push Not at hF
      have hP : xP d.edge ≠ 0 := by
        intro h0; exact hd (by dsimp only [xC]; rw [Pi.add_apply, hF, h0, add_zero])
      have hsupp := altPathVec_supp pm hpm _ _ L hL_empty hL_head hL_step hL_last d.edge hP
      have hU_mem : Sum.inl d.1.1.1 ∈ A ∪ {((M.φ^[1]) d₀).tail, ((M.φ^[2 * a]) d₀).tail} := by
        rcases hsupp.1 with hL | hu0
        · exact Or.inl (Or.inl ⟨d.1.1.1, hL, rfl⟩)
        · exact Or.inr (Or.inl (by rw [htail_odd 0]; exact congrArg Sum.inl hu0))
      have hW_mem : Sum.inr d.1.1.2 ∈ A ∪ {((M.φ^[1]) d₀).tail, ((M.φ^[2 * a]) d₀).tail} := by
        rcases hsupp.2 with ⟨u, huL, hwu⟩ | hwa
        · exact Or.inl (Or.inr ⟨u, huL, congrArg Sum.inr hwu⟩)
        · exact Or.inr (Or.inr (by rw [htail_even a]; exact congrArg Sum.inr hwa))
      rcases d with ⟨⟨⟨u, w⟩, b⟩, _⟩
      cases b
      · exact ⟨hU_mem, hW_mem⟩
      · exact ⟨hW_mem, hU_mem⟩
  -- Now split on Q_int = [] (chord) vs Q_int ≠ [] (crossing path):
  by_cases hQ0 : Q_int = []
  · -- Chord (uF b₁, wF b₂)
    have hchord_adj : H.adj (uF ⟨b₁, by omega⟩) (wF ⟨b₂, by omega⟩) := hQ_empty hQ0
    let d_chord : Dart H := ⟨((uF ⟨b₁, by omega⟩, wF ⟨b₂, by omega⟩), false), hchord_adj⟩
    have hb2_idx : 2 * b₂ < 1 ∨ (2 * a < 2 * b₂ ∧ 2 * b₂ < 2 * n) := by omega
    have hnot_F_chord : ∀ k < 2 * n, d_chord.edge ≠ ((M.φ^[k]) d₀).edge := by
      intro k hk he
      rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · rw [show r + r = 2 * r by omega] at he
        have hu : uF ⟨b₁, by omega⟩ = uF ⟨r, by omega⟩ := congrArg (fun e ↦ e.1.1) he
        have hw : wF ⟨b₂, by omega⟩ = wF ⟨r, by omega⟩ := congrArg (fun e ↦ e.1.2) he
        have e1 : b₁ = r := congrArg Fin.val (huF_inj hu)
        have e2 : b₂ = r := congrArg Fin.val (hwF_inj hw)
        omega
      · have hu : ((M.φ^[2 * r + 1]) d₀).edge.1.1 = uF ⟨r, by omega⟩ := by
          have h1 : ((M.φ^[2 * r + 1]) d₀).tail = Sum.inl (uF ⟨r, by omega⟩) := htail_odd r
          have hd := hdir_odd r
          rcases h : (M.φ^[2 * r + 1]) d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
          rw [h] at h1 hd; subst hd; exact Sum.inl.inj h1
        have hw : ((M.φ^[2 * r + 1]) d₀).edge.1.2 = wF ⟨(r + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
          have h1 : ((M.φ^[2 * r + 1]) d₀).head = Sum.inr ((M.φ^[2 * (r + 1)]) d₀).1.1.2 := hhead_odd r
          have hd := hdir_odd r
          rcases h : (M.φ^[2 * r + 1]) d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
          rw [h] at h1 hd; subst hd
          have heq : w = ((M.φ^[2 * (r + 1)]) d₀).1.1.2 := Sum.inr.inj h1
          change w = ((M.φ^[2 * ((r + 1) % n)]) d₀).1.1.2
          rw [heq]
          by_cases hr1 : r + 1 < n
          · rw [Nat.mod_eq_of_lt hr1]
          · have hre : r + 1 = n := by omega
            rw [hre, Nat.mod_self, hper]; rfl
        have e1 : b₁ = r := congrArg Fin.val (huF_inj (show uF ⟨b₁, by omega⟩ = uF ⟨r, by omega⟩ from
          (congrArg (fun e ↦ e.1.1) he).trans hu))
        have e2 : b₂ = (r + 1) % n := congrArg Fin.val (hwF_inj (show wF ⟨b₂, by omega⟩ = wF ⟨(r + 1) % n, Nat.mod_lt _ (by omega)⟩ from
          (congrArg (fun e ↦ e.1.2) he).trans hw))
        have : r + 1 < n := by omega
        rw [Nat.mod_eq_of_lt this] at e2; omega
    have hd_notC : xC d_chord.edge = 0 := by
      by_contra hne
      rcases hxC_supp d_chord hne with ⟨k, hk, he⟩ | ⟨ht, _⟩
      · exact hnot_F_chord k hk he
      · rcases ht with hA | h1 | h2
        · exact hA_disj (2 * b₁ + 1) (by omega) (by rw [htail_odd]; exact hA)
        · rw [htail_odd 0] at h1
          have := congrArg Fin.val (huF_inj (show uF ⟨b₁, by omega⟩ = uF ⟨0, by omega⟩ from Sum.inl.inj h1))
          dsimp at this; omega
        · rw [htail_even a] at h2; exact Sum.inl_ne_inr h2
    refine no_chord_outside_face M h2H F n hn d₀ hd₀_face hper hmin 1 (2 * a) (by omega) (by omega)
      xC hxC hxC_face (2 * b₁ + 1) (2 * b₂) (by omega) (by omega) hb2_idx d_chord
      (by rw [htail_odd]; rfl) (by rw [htail_even]; rfl) hd_notC (fun _ _ _ _ ↦ trivial) ?_ ?_
    · intro d hd_tail hd_ne
      rcases hxC_supp d hd_ne with ⟨k, hk, he⟩ | ⟨ht, _⟩
      · have hk_range : 1 ≤ k ∧ k < 2 * a := by
          by_contra hnot
          have := hxC_face k hk
          simp only [hnot, ↓reduceIte, ← he] at this; exact hd_ne this
        have hdk : d = (M.φ^[k]) d₀ ∨ d = Dart.rev ((M.φ^[k]) d₀) := by
          rcases hd' : d with ⟨⟨⟨u1, w1⟩, b1⟩, _⟩
          rcases hk' : (M.φ^[k]) d₀ with ⟨⟨⟨u2, w2⟩, b2⟩, _⟩
          rw [hd', hk'] at he
          rcases Prod.mk.inj (congrArg Subtype.val he) with ⟨rfl, rfl⟩
          cases b1 <;> cases b2
          · left; rfl
          · right; rfl
          · right; rfl
          · left; rfl
        rcases hdk with rfl | rfl
        · left; congr 1; exact htail_inj k (2 * b₁ + 1) hk (by omega) hd_tail
        · right
          have hhead : ((M.φ^[k]) d₀).head = ((M.φ^[k + 1]) d₀).tail := by
            rw [Function.iterate_succ_apply', M.tail_φ]
          rw [Dart.tail_rev, hhead] at hd_tail
          have hkeq := htail_inj (k + 1) (2 * b₁ + 1) (by omega) (by omega) hd_tail
          have hk_eq : k = 2 * b₁ := by omega
          rw [hk_eq]; rfl
      · rw [hd_tail] at ht
        rcases ht with hA | h1 | h2
        · exact False.elim (hA_disj (2 * b₁ + 1) (by omega) hA)
        · have := htail_inj (2 * b₁ + 1) 1 (by omega) (by omega) h1; omega
        · have := htail_inj (2 * b₁ + 1) (2 * a) (by omega) (by omega) h2; omega
    · intro d hd_tail hd_ne
      rcases hxC_supp d hd_ne with ⟨k, hk, he⟩ | ⟨ht, _⟩
      · have hk_range : 1 ≤ k ∧ k < 2 * a := by
          by_contra hnot
          have := hxC_face k hk
          simp only [hnot, ↓reduceIte, ← he] at this; exact hd_ne this
        have hdk : d = (M.φ^[k]) d₀ ∨ d = Dart.rev ((M.φ^[k]) d₀) := by
          rcases hd' : d with ⟨⟨⟨u1, w1⟩, b1⟩, _⟩
          rcases hk' : (M.φ^[k]) d₀ with ⟨⟨⟨u2, w2⟩, b2⟩, _⟩
          rw [hd', hk'] at he
          rcases Prod.mk.inj (congrArg Subtype.val he) with ⟨rfl, rfl⟩
          cases b1 <;> cases b2
          · left; rfl
          · right; rfl
          · right; rfl
          · left; rfl
        rcases hdk with rfl | rfl
        · have := htail_inj k (2 * b₂) hk (by omega) hd_tail; omega
        · have hhead : ((M.φ^[k]) d₀).head = ((M.φ^[k + 1]) d₀).tail := by
            rw [Function.iterate_succ_apply', M.tail_φ]
          rw [Dart.tail_rev, hhead] at hd_tail
          have := htail_inj (k + 1) (2 * b₂) (by omega) (by omega) hd_tail; omega
      · rw [hd_tail] at ht
        rcases ht with hA | h1 | h2
        · exact False.elim (hA_disj (2 * b₂) (by omega) hA)
        · have := htail_inj (2 * b₂) 1 (by omega) (by omega) h1; omega
        · have := htail_inj (2 * b₂) (2 * a) (by omega) (by omega) h2; omega
  · -- Crossing path Q_int ≠ []
    have hQpos : 0 < Q_int.length := List.length_pos_of_ne_nil hQ0
    let d_start : Dart H := ⟨((uF ⟨b₁, by omega⟩, pm (Q_int[0]'hQpos)), false), hQ_head hQpos⟩
    have hb2_idx : 2 * b₂ < 1 ∨ (2 * a < 2 * b₂ ∧ 2 * b₂ < 2 * n) := by omega
    have hQ_notA_U : ∀ u ∈ Q_int, (Sum.inl u : U ⊕ W) ∉ A := by
      intro u hu hA
      rcases hA with ⟨v, hvL, h⟩ | ⟨_, _, h⟩
      · exact hQ_notL u hu (Sum.inl.inj h ▸ hvL)
      · exact Sum.inl_ne_inr h
    have hQ_notA_W : ∀ u ∈ Q_int, (Sum.inr (pm u) : U ⊕ W) ∉ A := by
      intro u hu hA
      rcases hA with ⟨_, _, h⟩ | ⟨v, hvL, h⟩
      · exact Sum.inr_ne_inl h
      · exact hQ_notL u hu (pm.injective (Sum.inr.inj h) ▸ hvL)
    have hQ_notF_U : ∀ u ∈ Q_int, ∀ k < 2 * n, (Sum.inl u : U ⊕ W) ≠ ((M.φ^[k]) d₀).tail := by
      intro u hu k hk h
      rcases htail_mem_F k hk with ⟨r, hr⟩ | ⟨r, hr⟩
      · rw [hr] at h; exact hQ_notF u hu r (Sum.inl.inj h)
      · rw [hr] at h; exact Sum.inl_ne_inr h
    have hQ_notF_W : ∀ u ∈ Q_int, ∀ k < 2 * n, (Sum.inr (pm u) : U ⊕ W) ≠ ((M.φ^[k]) d₀).tail := by
      intro u hu k hk h
      rcases htail_mem_F k hk with ⟨r, hr⟩ | ⟨r, hr⟩
      · rw [hr] at h; exact Sum.inr_ne_inl h
      · rw [hr] at h
        exact hQ_notF u hu r (pm.injective (by rw [hpm_face]; exact Sum.inr.inj h))
    let S_avoid : Set (U ⊕ W) := A ∪ {v | ∃ k, 1 ≤ k ∧ k ≤ 2 * a ∧ v = ((M.φ^[k]) d₀).tail}
    have hQ_av_U : ∀ u ∈ Q_int, (Sum.inl u : U ⊕ W) ∉ S_avoid := by
      intro u hu hS
      rcases hS with hA | ⟨k, _, hk2, hk⟩
      · exact hQ_notA_U u hu hA
      · exact hQ_notF_U u hu k (by omega) hk
    have hQ_av_W : ∀ u ∈ Q_int, (Sum.inr (pm u) : U ⊕ W) ∉ S_avoid := by
      intro u hu hS
      rcases hS with hA | ⟨k, _, hk2, hk⟩
      · exact hQ_notA_W u hu hA
      · exact hQ_notF_W u hu k (by omega) hk
    have hwb2_av : ((M.φ^[2 * b₂]) d₀).tail ∉ S_avoid := by
      intro hS
      rcases hS with hA | ⟨k, hk1, hk2, hk⟩
      · exact hA_disj (2 * b₂) (by omega) hA
      · have := htail_inj (2 * b₂) k (by omega) (by omega) hk; omega
    -- Build BipReachAvoiding H S_avoid (Sum.inr (pm Q_int[0])) (Sum.inr (wF b₂))
    have hreach_idx : ∀ r (hr : r < Q_int.length),
        BipReachAvoiding H S_avoid (Sum.inr (pm (Q_int[0]'hQpos))) (Sum.inr (pm (Q_int[r]'hr))) := by
      intro r
      induction r with
      | zero => intro _; exact BipReachAvoiding.refl (hQ_av_W (Q_int[0]'hQpos) (List.getElem_mem hQpos))
      | succ r ih =>
        intro hr
        have h1 := ih (by omega)
        have h2 := BipReachAvoiding.stepW h1 (hpm _) (hQ_av_U _ (List.getElem_mem _))
        exact BipReachAvoiding.stepU h2 (hQ_step r hr) (hQ_av_W _ (List.getElem_mem hr))
    have hreach : BipReachAvoiding H S_avoid d_start.head ((M.φ^[2 * b₂]) d₀).tail := by
      have h1 := hreach_idx (Q_int.length - 1) (by omega)
      have h2 := BipReachAvoiding.stepW h1 (hpm _) (hQ_av_U _ (List.getElem_mem _))
      rw [htail_even]
      exact BipReachAvoiding.stepU h2 (hQ_last hQpos) (by rw [← htail_even]; exact hwb2_av)
    exact no_cross_outside_face M h2H F n hn d₀ hd₀_face hper hmin 1 (2 * a) (by omega) (by omega)
      xC hxC A hA_disj hxC_face hxC_supp (2 * b₁ + 1) (2 * b₂) (by omega) (by omega) hb2_idx
      d_start (by rw [htail_odd]; rfl) (hQ_notA_W _ (List.getElem_mem hQpos))
      (hQ_notF_W _ (List.getElem_mem hQpos)) hreach


/-- Pure Equiv builder for H36f: extends `pm` (rotated by 1 on `F`, augmented along `u₂ — pm R[0] — ... — R[last] — w₂`, and `u₀ ↦ w₀`) to `U ≃ W`. -/
private lemma exists_pmG_H36f
    {u₀ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₂ : {w : W // w ≠ w₀}}
    (pm : ({u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) ≃ ({w : {w : W // w ≠ w₀} // w ≠ w₂}))
    (n : ℕ) (hn : 3 ≤ n)
    (uF : Fin n → {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
    (wF : Fin n → {w : {w : W // w ≠ w₀} // w ≠ w₂})
    (huF_inj : Function.Injective uF) (hwF_inj : Function.Injective wF)
    (hpm_face : ∀ r : Fin n, pm (uF r) = wF r)
    (R : List {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
    (hR_ne : R ≠ []) (hR_nd : R.Nodup)
    (hR_notF : ∀ u ∈ R, ∀ r : Fin n, u ≠ uF r) :
    ∃ pmG : U ≃ W,
      pmG u₀ = w₀ ∧
      pmG u₂ = (pm (R[0]'(List.length_pos_of_ne_nil hR_ne))).1.1 ∧
      (∀ r : Fin n, pmG (uF r).1.1 = (wF ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩).1.1) ∧
      (∀ (k : ℕ) (hk : k < R.length),
        pmG (R[k]'hk).1.1 = if hk1 : k + 1 < R.length then (pm (R[k + 1]'hk1)).1.1 else w₂.1) ∧
      (∀ uH, (∀ r : Fin n, uH ≠ uF r) → uH ∉ R → pmG uH.1.1 = (pm uH).1.1) := by
  classical
  have hR_pos : 0 < R.length := List.length_pos_of_ne_nil hR_ne
  let pmG_fun : U → W := fun u ↦
    if h0 : u = u₀ then w₀
    else if h2 : u = u₂ then (pm (R[0]'hR_pos)).1.1
    else
      let uH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u, h2⟩, fun h ↦ h0 (congrArg Subtype.val h)⟩
      if hF : ∃ r : Fin n, uH = uF r then
        let r := Classical.choose hF
        (wF ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩).1.1
      else if hR : ∃ k : Fin R.length, uH = R[k.val] then
        let k := Classical.choose hR
        if hk : k.val + 1 < R.length then (pm (R[k.val + 1]'hk)).1.1
        else w₂.1
      else (pm uH).1.1
  let pmG_inv : W → U := fun w ↦
    if h0 : w = w₀ then u₀
    else if h2 : w = w₂.1 then (R[R.length - 1]'(by omega)).1.1
    else
      let wH : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨⟨w, h0⟩, fun h ↦ h2 (congrArg Subtype.val h)⟩
      if hF : ∃ r : Fin n, wH = wF r then
        let r := Classical.choose hF
        (uF ⟨(r.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩).1.1
      else if hR : ∃ k : Fin R.length, pm.symm wH = R[k.val] then
        let k := Classical.choose hR
        if hk : 0 < k.val then (R[k.val - 1]'(by omega)).1.1
        else u₂
      else (pm.symm wH).1.1
  have hpmG_u0 : pmG_fun u₀ = w₀ := by simp [pmG_fun]
  have hpmG_u2 : pmG_fun u₂ = (pm (R[0]'hR_pos)).1.1 := by simp [pmG_fun, hu₀.symm]
  have hpmG_uF : ∀ r : Fin n, pmG_fun (uF r).1.1 = (wF ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩).1.1 := fun r ↦ by
    have hne0 : (uF r).1.1 ≠ u₀ := fun h ↦ (uF r).2 (Subtype.ext h)
    have hne2 : (uF r).1.1 ≠ u₂ := (uF r).1.2
    have hF : ∃ r' : Fin n, (⟨⟨(uF r).1.1, hne2⟩, fun h ↦ hne0 (congrArg Subtype.val h)⟩ : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) = uF r' :=
      ⟨r, rfl⟩
    have hch : Classical.choose hF = r := huF_inj (Classical.choose_spec hF).symm
    simp only [pmG_fun, hne0, hne2, hF, ↓reduceDIte, hch]
  have hpmG_R : ∀ (k : ℕ) (hk : k < R.length),
      pmG_fun (R[k]'hk).1.1 = if hk1 : k + 1 < R.length then (pm (R[k + 1]'hk1)).1.1 else w₂.1 := fun k hk ↦ by
    let uH := R[k]'hk
    have hne0 : uH.1.1 ≠ u₀ := fun h ↦ uH.2 (Subtype.ext h)
    have hne2 : uH.1.1 ≠ u₂ := uH.1.2
    have hnF : ¬ ∃ r : Fin n, (⟨⟨uH.1.1, hne2⟩, fun h ↦ hne0 (congrArg Subtype.val h)⟩ : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) = uF r := by
      rintro ⟨r, hr⟩; exact hR_notF uH (List.getElem_mem hk) r hr
    have hR : ∃ k' : Fin R.length, (⟨⟨uH.1.1, hne2⟩, fun h ↦ hne0 (congrArg Subtype.val h)⟩ : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) = R[k'.val] :=
      ⟨⟨k, hk⟩, rfl⟩
    have hch : Classical.choose hR = ⟨k, hk⟩ := Fin.ext ((List.Nodup.getElem_inj_iff hR_nd).mp (Classical.choose_spec hR).symm)
    simp only [pmG_fun]; rw [dif_neg hne0, dif_neg hne2, dif_neg hnF, dif_pos hR, hch]
  have hpmG_other : ∀ (uH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}),
      (∀ r : Fin n, uH ≠ uF r) → uH ∉ R → pmG_fun uH.1.1 = (pm uH).1.1 := fun uH hnF hnR ↦ by
    have hne0 : uH.1.1 ≠ u₀ := fun h ↦ uH.2 (Subtype.ext h)
    have hne2 : uH.1.1 ≠ u₂ := uH.1.2
    have hnF' : ¬ ∃ r : Fin n, (⟨⟨uH.1.1, hne2⟩, fun h ↦ hne0 (congrArg Subtype.val h)⟩ : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) = uF r := by
      rintro ⟨r, hr⟩; exact hnF r hr
    have hnR' : ¬ ∃ k : Fin R.length, (⟨⟨uH.1.1, hne2⟩, fun h ↦ hne0 (congrArg Subtype.val h)⟩ : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) = R[k.val] := by
      rintro ⟨k, hk⟩; change uH = R[k.val] at hk; exact hnR (hk ▸ List.getElem_mem k.2)
    simp only [pmG_fun, hne0, hne2, hnF', hnR', ↓reduceDIte]
  have hpmG_inv_w0 : pmG_inv w₀ = u₀ := by simp [pmG_inv]
  have hpmG_inv_w2 : pmG_inv w₂.1 = (R[R.length - 1]'(by omega)).1.1 := by simp [pmG_inv, w₂.2]
  have hpmG_inv_wF : ∀ r : Fin n, pmG_inv (wF r).1.1 = (uF ⟨(r.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩).1.1 := fun r ↦ by
    have hne0 : (wF r).1.1 ≠ w₀ := (wF r).1.2
    have hne2 : (wF r).1.1 ≠ w₂.1 := fun h ↦ (wF r).2 (Subtype.ext h)
    have hF : ∃ r' : Fin n, (⟨⟨(wF r).1.1, hne0⟩, fun h ↦ hne2 (congrArg Subtype.val h)⟩ : {w : {w : W // w ≠ w₀} // w ≠ w₂}) = wF r' :=
      ⟨r, rfl⟩
    have hch : Classical.choose hF = r := hwF_inj (Classical.choose_spec hF).symm
    simp only [pmG_inv, hne0, hne2, hF, ↓reduceDIte, hch]
  have hpmG_inv_R : ∀ (k : ℕ) (hk : k < R.length),
      pmG_inv (pm (R[k]'hk)).1.1 = if hk0 : 0 < k then (R[k - 1]'(by omega)).1.1 else u₂ := fun k hk ↦ by
    let wH := pm (R[k]'hk)
    have hne0 : wH.1.1 ≠ w₀ := wH.1.2
    have hne2 : wH.1.1 ≠ w₂.1 := fun h ↦ wH.2 (Subtype.ext h)
    have hnF : ¬ ∃ r : Fin n, (⟨⟨wH.1.1, hne0⟩, fun h ↦ hne2 (congrArg Subtype.val h)⟩ : {w : {w : W // w ≠ w₀} // w ≠ w₂}) = wF r := by
      rintro ⟨r, hr⟩; exact hR_notF _ (List.getElem_mem hk) r (pm.injective (hr.trans (hpm_face r).symm))
    have hR : ∃ k' : Fin R.length, pm.symm (⟨⟨wH.1.1, hne0⟩, fun h ↦ hne2 (congrArg Subtype.val h)⟩ : {w : {w : W // w ≠ w₀} // w ≠ w₂}) = R[k'.val] :=
      ⟨⟨k, hk⟩, pm.symm_apply_apply _⟩
    have hch : Classical.choose hR = ⟨k, hk⟩ := Fin.ext (by
      have hs := Classical.choose_spec hR
      have hs' : R[k]'hk = R[(Classical.choose hR).val]'(Classical.choose hR).2 := by
        simpa [wH] using hs
      exact (List.Nodup.getElem_inj_iff hR_nd).mp hs'.symm)
    simp only [pmG_inv]; rw [dif_neg hne0, dif_neg hne2, dif_neg hnF, dif_pos hR]
    have hchv : (Classical.choose hR).val = k := congrArg Fin.val hch
    split_ifs with h1 h2
    · exact congrArg (fun z : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ z.1.1) (by congr 1; omega)
    · omega
    · omega
    · rfl
  have hpmG_inv_other : ∀ (uH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}),
      (∀ r : Fin n, uH ≠ uF r) → uH ∉ R → pmG_inv (pm uH).1.1 = uH.1.1 := fun uH hnF hnR ↦ by
    let wH := pm uH
    have hne0 : wH.1.1 ≠ w₀ := wH.1.2
    have hne2 : wH.1.1 ≠ w₂.1 := fun h ↦ wH.2 (Subtype.ext h)
    have hnF' : ¬ ∃ r : Fin n, (⟨⟨wH.1.1, hne0⟩, fun h ↦ hne2 (congrArg Subtype.val h)⟩ : {w : {w : W // w ≠ w₀} // w ≠ w₂}) = wF r := by
      rintro ⟨r, hr⟩; exact hnF r (pm.injective (hr.trans (hpm_face r).symm))
    have hnR' : ¬ ∃ k : Fin R.length, pm.symm (⟨⟨wH.1.1, hne0⟩, fun h ↦ hne2 (congrArg Subtype.val h)⟩ : {w : {w : W // w ≠ w₀} // w ≠ w₂}) = R[k.val] := by
      rintro ⟨k, hk⟩
      change pm.symm (pm uH) = _ at hk
      rw [pm.symm_apply_apply] at hk; exact hnR (hk ▸ List.getElem_mem k.2)
    simp only [pmG_inv]
    rw [dif_neg hne0, dif_neg hne2, dif_neg hnF', dif_neg hnR']
    have hsub : (⟨⟨wH.1.1, hne0⟩, fun h ↦ hne2 (congrArg Subtype.val h)⟩ : {w : {w : W // w ≠ w₀} // w ≠ w₂}) = pm uH := rfl
    rw [hsub, pm.symm_apply_apply]
  have hleft : Function.LeftInverse pmG_inv pmG_fun := fun u ↦ by
    by_cases h0 : u = u₀
    · rw [h0, hpmG_u0, hpmG_inv_w0]
    · by_cases h2 : u = u₂
      · rw [h2, hpmG_u2, hpmG_inv_R 0 hR_pos, dif_neg (by omega)]
      · let uH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u, h2⟩, fun h ↦ h0 (congrArg Subtype.val h)⟩
        by_cases hF : ∃ r : Fin n, uH = uF r
        · rcases hF with ⟨r, hr⟩
          rw [show u = (uF r).1.1 from congrArg (fun z ↦ z.1.1) hr, hpmG_uF, hpmG_inv_wF]
          have hfin : (⟨((r.val + 1) % n + n - 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = r := Fin.ext (by
            dsimp
            by_cases hr1 : r.val + 1 < n
            · rw [Nat.mod_eq_of_lt hr1, show r.val + 1 + n - 1 = r.val + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
            · have : r.val + 1 = n := by omega
              rw [this, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega)
          rw [hfin]
        · by_cases hR : ∃ k : Fin R.length, uH = R[k.val]
          · rcases hR with ⟨k, hk⟩
            rw [show u = (R[k.val]'k.2).1.1 from congrArg (fun z ↦ z.1.1) hk, hpmG_R]
            split_ifs with hk1
            · rw [hpmG_inv_R (k.val + 1) hk1, dif_pos (by omega)]
              exact congrArg (fun z : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ z.1.1) (by congr 1)
            · rw [hpmG_inv_w2]
              exact congrArg (fun z : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ z.1.1) (by congr 1; omega)
          · rw [show u = uH.1.1 from rfl, hpmG_other uH (fun r h ↦ hF ⟨r, h⟩) (fun h ↦ by
                rcases List.mem_iff_getElem.mp h with ⟨k, hk, hkeq⟩; exact hR ⟨⟨k, hk⟩, hkeq.symm⟩),
              hpmG_inv_other uH (fun r h ↦ hF ⟨r, h⟩) (fun h ↦ by
                rcases List.mem_iff_getElem.mp h with ⟨k, hk, hkeq⟩; exact hR ⟨⟨k, hk⟩, hkeq.symm⟩)]
  have hright : Function.RightInverse pmG_inv pmG_fun := fun w ↦ by
    by_cases h0 : w = w₀
    · rw [h0, hpmG_inv_w0, hpmG_u0]
    · by_cases h2 : w = w₂.1
      · rw [h2, hpmG_inv_w2, hpmG_R (R.length - 1) (by omega), dif_neg (by omega)]
      · let wH : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨⟨w, h0⟩, fun h ↦ h2 (congrArg Subtype.val h)⟩
        by_cases hF : ∃ r : Fin n, wH = wF r
        · rcases hF with ⟨r, hr⟩
          rw [show w = (wF r).1.1 from congrArg (fun z ↦ z.1.1) hr, hpmG_inv_wF, hpmG_uF]
          have hfin : (⟨((r.val + n - 1) % n + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = r := Fin.ext (by
            dsimp
            by_cases hr0 : r.val = 0
            · rw [hr0, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n),
                show n - 1 + 1 = n by omega, Nat.mod_self]
            · rw [show r.val + n - 1 = (r.val - 1) + n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : r.val - 1 < n),
                show r.val - 1 + 1 = r.val by omega, Nat.mod_eq_of_lt r.isLt])
          rw [hfin]
        · by_cases hR : ∃ k : Fin R.length, pm.symm wH = R[k.val]
          · rcases hR with ⟨k, hk⟩
            have hw_eq : w = (pm (R[k.val]'k.2)).1.1 := by
              have : wH = pm (R[k.val]'k.2) := by rw [← hk, pm.apply_symm_apply]
              exact congrArg (fun z ↦ z.1.1) this
            rw [hw_eq, hpmG_inv_R]
            split_ifs with hk0
            · rw [hpmG_R (k.val - 1) (by omega), dif_pos (by omega)]
              exact congrArg (fun z : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ (pm z).1.1) (by congr 1; omega)
            · rw [hpmG_u2]
              exact congrArg (fun z : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ (pm z).1.1) (by congr 1; omega)
          · have huH_eq : w = (pm (pm.symm wH)).1.1 := by rw [pm.apply_symm_apply]
            have hnF : ∀ r : Fin n, pm.symm wH ≠ uF r := fun r h ↦ hF ⟨r, by rw [← hpm_face r, ← h, pm.apply_symm_apply]⟩
            have hnR : pm.symm wH ∉ R := fun h ↦ by
              rcases List.mem_iff_getElem.mp h with ⟨k, hk, hkeq⟩; exact hR ⟨⟨k, hk⟩, hkeq.symm⟩
            rw [huH_eq, hpmG_inv_other (pm.symm wH) hnF hnR, hpmG_other (pm.symm wH) hnF hnR]
  exact ⟨⟨pmG_fun, pmG_inv, hleft, hright⟩, hpmG_u0, hpmG_u2, hpmG_uF, hpmG_R, hpmG_other⟩

/-- Helper: from a `DirPath` `R` (disjoint from `F`, from `u₂`-neighbor to `w₂`-neighbor)
and a `DirPath` `S` (from `u₂`-neighbor to `uF (p % n)` with `t < p ≤ n`, internally disjoint from `F` and `R`),
derive `False` via `exists_dirPath_to_target_of_isBrace`, `no_cross_of_altPath_cycle`, and `not_pfaffian_bicBoth_H36f`. -/
private lemma hbicBoth_case6_H36f_of_RS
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
    (hx_w1 : G.adj u₁ ((M.φ^[2]) d₀).1.1.2.1.1)
    (hy_tm1 : G.adj ((M.φ^[2 * (t - 1)]) d₀).1.1.1.1.1 w₁.1)
    (hy_t : G.adj ((M.φ^[2 * t]) d₀).1.1.1.1.1 w₁.1)
    (pm : ({u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) ≃ ({w : {w : W // w ≠ w₀} // w ≠ w₂}))
    (hpm : ∀ u, (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj u (pm u))
    (hpm_face : ∀ r : Fin n, pm ((M.φ^[2 * r.val]) d₀).1.1.1 = ((M.φ^[2 * r.val]) d₀).1.1.2)
    (R : DirPath (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) pm)
    (hR_head : G.adj u₂ (pm R.head).1.1)
    (hR_last : G.adj R.last.1.1 w₂.1)
    (hR_notF : ∀ u ∈ R.verts, ∀ r : Fin n, u ≠ ((M.φ^[2 * r.val]) d₀).1.1.1)
    (p : ℕ) (htp : t < p) (hpn : p ≤ n)
    (S : DirPath (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) pm)
    (hS_head : G.adj u₂ (pm S.head).1.1)
    (hS_last : S.last = ((M.φ^[2 * (p % n)]) d₀).1.1.1)
    (hS_notF : ∀ u ∈ S.verts.dropLast, ∀ r : Fin n, u ≠ ((M.φ^[2 * r.val]) d₀).1.1.1)
    (hSR_disj : ∀ u ∈ S.verts.dropLast, u ∉ R.verts) :
    False := by
  classical
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  have h4H : 4 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    bicBoth_card_U_ge_four h5 hGbr hpf hadj hdegW hdegU hHbr
  have : Nonempty ({u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ⊕ {w : {w : W // w ≠ w₀} // w ≠ w₂}) := ⟨Sum.inl x⟩
  have : Nonempty M.F := ⟨F⟩
  have h2H : IsBip2Connected H := isBip2Connected_of_strictHall (strictHall_of_isBrace hHbr h4H) (by omega)
  let uF : Fin n → {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := fun r ↦ ((M.φ^[2 * r.val]) d₀).1.1.1
  let wF : Fin n → {w : {w : W // w ≠ w₀} // w ≠ w₂} := fun r ↦ ((M.φ^[2 * r.val]) d₀).1.1.2
  have hx0_eq : uF ⟨0, by omega⟩ = x := hx_eq
  have hyt_eq : wF ⟨t, htn⟩ = y := hy_eq
  have hdir_φ : ∀ d : Dart H, (M.φ d).dir = !d.dir := fun d ↦ by
    have ht := M.tail_φ d
    rcases hfd : M.φ d with ⟨⟨⟨u', w'⟩, b'⟩, _⟩
    rcases hd : d with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [hfd, hd] at ht
    cases b <;> cases b' <;> simp [Dart.tail, Dart.head, Dart.dir] at ht ⊢
  have hdir_even : ∀ k, ((M.φ^[2 * k]) d₀).dir = true := fun k ↦ by
    induction k with
    | zero => exact hd₀_dir
    | succ k ih =>
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply',
        Function.iterate_succ_apply', hdir_φ, hdir_φ, ih]; rfl
  have hdir_odd : ∀ k, ((M.φ^[2 * k + 1]) d₀).dir = false := fun k ↦ by
    rw [Function.iterate_succ_apply', hdir_φ, hdir_even k]; rfl
  have htail_even : ∀ k, ((M.φ^[2 * k]) d₀).tail = Sum.inr ((M.φ^[2 * k]) d₀).1.1.2 := fun k ↦ by
    have hd := hdir_even k; rcases h : (M.φ^[2 * k]) d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [h] at hd; subst hd; rfl
  have hhead_even : ∀ k, ((M.φ^[2 * k]) d₀).head = Sum.inl ((M.φ^[2 * k]) d₀).1.1.1 := fun k ↦ by
    have hd := hdir_even k; rcases h : (M.φ^[2 * k]) d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [h] at hd; subst hd; rfl
  have htail_odd : ∀ k, ((M.φ^[2 * k + 1]) d₀).tail = Sum.inl ((M.φ^[2 * k]) d₀).1.1.1 := fun k ↦ by
    rw [Function.iterate_succ_apply', M.tail_φ, hhead_even]
  have hhead_odd : ∀ k, ((M.φ^[2 * k + 1]) d₀).head = Sum.inr ((M.φ^[2 * k + 2]) d₀).1.1.2 := fun k ↦ by
    have h1 : ((M.φ^[2 * k + 2]) d₀).tail = ((M.φ^[2 * k + 1]) d₀).head := by
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply', M.tail_φ]
    rw [← h1, show 2 * k + 2 = 2 * (k + 1) by omega, htail_even]
  have hface_iter : ∀ k, M.faceOf ((M.φ^[k]) d₀) = F := fun k ↦ by
    induction k with
    | zero => exact hd₀_face
    | succ k ih => rw [Function.iterate_succ_apply', M.faceOf_φ, ih]
  have htail_inj : ∀ k₁ k₂, k₁ < 2 * n → k₂ < 2 * n →
      ((M.φ^[k₁]) d₀).tail = ((M.φ^[k₂]) d₀).tail → k₁ = k₂ := by
    intro a b ha hb hteq
    have hdeq : (M.φ^[a]) d₀ = (M.φ^[b]) d₀ :=
      SphereBipMap.face_simple_tail M h2H _ _ ((hface_iter a).trans (hface_iter b).symm) hteq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (M.φ^[b - a]) d₀ = d₀ := by
        apply (M.φ ^ a).injective
        change (M.φ^[a]) ((M.φ^[b - a]) d₀) = (M.φ^[a]) d₀
        rw [← Function.iterate_add_apply, show a + (b - a) = b by omega, hdeq]
      exact hmin (b - a) (by omega) (by omega) h1
    · have h1 : (M.φ^[a - b]) d₀ = d₀ := by
        apply (M.φ ^ b).injective
        change (M.φ^[b]) ((M.φ^[a - b]) d₀) = (M.φ^[b]) d₀
        rw [← Function.iterate_add_apply, show b + (a - b) = a by omega, hdeq.symm]
      exact hmin (a - b) (by omega) (by omega) h1
  have huF_inj : Function.Injective uF := fun r₁ r₂ h ↦ Fin.ext (by
    have h1 := htail_inj (2 * r₁.val + 1) (2 * r₂.val + 1) (by omega) (by omega)
      (by rw [htail_odd, htail_odd]; exact congrArg Sum.inl h)
    omega)
  have hwF_inj : Function.Injective wF := fun r₁ r₂ h ↦ Fin.ext (by
    have h1 := htail_inj (2 * r₁.val) (2 * r₂.val) (by omega) (by omega)
      (by rw [htail_even, htail_even]; exact congrArg Sum.inr h)
    omega)
  have hadj_F_next : ∀ r : Fin n, H.adj (uF r) (wF ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := fun r ↦ by
    have ht := htail_odd r.val
    have hh := hhead_odd r.val
    have hd := hdir_odd r.val
    rcases h : (M.φ^[2 * r.val + 1]) d₀ with ⟨⟨⟨u, w⟩, b⟩, hadj'⟩
    rw [h] at ht hh hd; subst hd
    have hu : u = uF r := Sum.inl.inj ht
    have hw : w = wF ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
      have heq : w = ((M.φ^[2 * (r.val + 1)]) d₀).1.1.2 := Sum.inr.inj hh
      change w = ((M.φ^[2 * ((r.val + 1) % n)]) d₀).1.1.2
      rw [heq]
      by_cases hr1 : r.val + 1 < n
      · rw [Nat.mod_eq_of_lt hr1]
      · have hre : r.val + 1 = n := by omega
        rw [hre, Nat.mod_self, hper]; rfl
    rwa [← hu, ← hw]
  have hG_adj_of_H : ∀ (u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
      (w : {w : {w : W // w ≠ w₀} // w ≠ w₂}), u ≠ x → w ≠ y → H.adj u w → G.adj u.1.1 w.1.1 := by
    intro u w hux hwy hadj'
    have h1 := (bicBoth_adj_iff hdegW u w).mp hadj'
    have hu1 : u.1.1 ≠ u₁ := fun h ↦ hux (Subtype.ext (Subtype.ext h))
    have hw1 : w.1 ≠ w₁ := fun h ↦ hwy (Subtype.ext h)
    simp only [hu1, hw1, ↓reduceIte] at h1
    exact h1
  let U_arc : Finset {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    (Finset.univ.filter (fun r : Fin n ↦ 1 ≤ r.val ∧ r.val < t)).image uF
  let U_other : Finset {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    (Finset.univ.filter (fun r : Fin n ↦ r.val = 0 ∨ t < r.val)).image uF
  let u_skip : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := uF ⟨t, htn⟩
  let target : Finset {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    R.verts.toFinset ∪ S.verts.dropLast.toFinset ∪ U_other
  have hU_ne : U_arc.Nonempty := ⟨uF ⟨1, by omega⟩, Finset.mem_image.mpr
    ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩⟩
  have htarget_ne : target.Nonempty := ⟨R.head, Finset.mem_union_left _ (Finset.mem_union_left _
    (List.mem_toFinset.mpr (List.head_mem R.hne)))⟩
  have hdisj : Disjoint U_arc target := by
    rw [Finset.disjoint_left]
    intro u huU huT
    rcases Finset.mem_image.mp huU with ⟨r, hr, rfl⟩
    have hr_rng := (Finset.mem_filter.mp hr).2
    rcases Finset.mem_union.mp huT with hRS | hO
    · rcases Finset.mem_union.mp hRS with hR | hS
      · exact hR_notF _ (List.mem_toFinset.mp hR) r rfl
      · exact hS_notF _ (List.mem_toFinset.mp hS) r rfl
    · rcases Finset.mem_image.mp hO with ⟨r', hr', heq⟩
      have := congrArg Fin.val (huF_inj heq)
      have := (Finset.mem_filter.mp hr').2; dsimp at *; omega
  have hskip_U : u_skip ∉ U_arc := by
    intro h; rcases Finset.mem_image.mp h with ⟨r, hr, heq⟩
    have := congrArg Fin.val (huF_inj heq); have := (Finset.mem_filter.mp hr).2; dsimp at *; omega
  have hskip_t : u_skip ∉ target := by
    intro h
    rcases Finset.mem_union.mp h with hRS | hO
    · rcases Finset.mem_union.mp hRS with hR | hS
      · exact hR_notF _ (List.mem_toFinset.mp hR) ⟨t, htn⟩ rfl
      · exact hS_notF _ (List.mem_toFinset.mp hS) ⟨t, htn⟩ rfl
    · rcases Finset.mem_image.mp hO with ⟨r, hr, heq⟩
      have := congrArg Fin.val (huF_inj heq); have := (Finset.mem_filter.mp hr).2; dsimp at *; omega
  obtain ⟨T, hT_head, hT_last, hT_len, hT_int⟩ :=
    exists_dirPath_to_target_of_isBrace hHbr pm hpm U_arc target u_skip hU_ne hdisj hskip_U hskip_t htarget_ne
  rcases Finset.mem_image.mp hT_head with ⟨rq, hrq, hTq_eq⟩
  have hq1 : 1 ≤ rq.val := (Finset.mem_filter.mp hrq).2.1
  have hqt : rq.val < t := (Finset.mem_filter.mp hrq).2.2
  have hT_int_notF : ∀ u ∈ T.verts.tail.dropLast, ∀ r : Fin n, u ≠ uF r := by
    intro u hu r heq; subst heq
    have h := hT_int _ hu
    by_cases h1 : 1 ≤ r.val ∧ r.val < t
    · exact h.1 (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩)
    · by_cases h2 : r.val = t
      · exact h.2.2 (congrArg uF (Fin.ext h2))
      · exact h.2.1 (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩))
  have hT_int_notR : ∀ u ∈ T.verts.tail.dropLast, u ∉ R.verts := fun u hu hR ↦
    (hT_int u hu).2.1 (Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr hR)))
  have hT_int_notS : ∀ u ∈ T.verts.tail.dropLast, u ∉ S.verts.dropLast := fun u hu hS ↦
    (hT_int u hu).2.1 (Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr hS)))
  have hR_pos : 0 < R.verts.length := List.length_pos_of_ne_nil R.hne
  have hR_head_H : H.adj ((M.φ^[0]) d₀).1.1.1 (pm (R.verts[0]'hR_pos)) := by
    rw [← List.head_eq_getElem_zero R.hne]
    change H.adj (uF ⟨0, by omega⟩) (pm R.head)
    have hx0 : uF ⟨0, by omega⟩ = x := hx_eq
    rw [hx0, bicBoth_adj_iff hdegW]
    have hwy : pm R.head ≠ y := by
      intro h; exact hR_notF R.head (List.head_mem R.hne) ⟨t, htn⟩
        (pm.injective (h.trans (hyt_eq.symm.trans (hpm_face ⟨t, htn⟩).symm)))
    have hw1 : (pm R.head).1 ≠ w₁ := fun h ↦ hwy (Subtype.ext h)
    have hx1 : x.1.1 = u₁ := rfl
    simp only [hx1, hw1, ↓reduceIte]
    exact Or.inr hR_head
  have hR_last_H : H.adj (R.verts[R.verts.length - 1]'(by omega)) ((M.φ^[2 * t]) d₀).1.1.2 := by
    rw [← List.getLast_eq_getElem R.hne]
    change H.adj R.last (wF ⟨t, htn⟩)
    rw [show wF ⟨t, htn⟩ = y from hy_eq, bicBoth_adj_iff hdegW]
    have hux : R.last ≠ x := fun h ↦ hR_notF R.last (List.getLast_mem R.hne) ⟨0, by omega⟩ (h.trans hx0_eq.symm)
    have hu1 : R.last.1.1 ≠ u₁ := fun h ↦ hux (Subtype.ext (Subtype.ext h))
    have hy1 : y.1 = w₁ := rfl
    simp only [hu1, hy1, ↓reduceIte]
    exact Or.inr hR_last
  rcases Finset.mem_union.mp hT_last with hT_RS | hT_O
  · rcases Finset.mem_union.mp hT_RS with hT_R | hT_S
    · -- MAIN CASE: T.last ∈ R.verts → not_pfaffian_bicBoth_H36f!
      have hTR_mem : T.last ∈ R.verts := List.mem_toFinset.mp hT_R
      obtain ⟨bIdx, hbIdx_lt, hbIdx_eq⟩ := List.mem_iff_getElem.mp hTR_mem
      have hu01 : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
      have hu12 : u₁ ≠ u₂ := hdegW.1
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
      have huC_ne : ∀ r : Fin n, 1 ≤ r.val → uC r ≠ u₀ ∧ uC r ≠ u₁ ∧ uC r ≠ u₂ := fun r hr ↦ by
        refine ⟨fun h ↦ (uF r).2 (Subtype.ext h), fun h ↦ ?_, (uF r).1.2⟩
        have : uF r = uF ⟨0, by omega⟩ := Subtype.ext (Subtype.ext (h.trans (congrArg (fun z ↦ z.1.1) hx_eq).symm))
        have := congrArg Fin.val (huF_inj this); dsimp at this; omega
      have hwC_ne : ∀ r : Fin n, r.val ≠ t → wC r ≠ w₀ ∧ wC r ≠ w₁.1 ∧ wC r ≠ w₂.1 := fun r hr ↦ by
        refine ⟨(wF r).1.2, fun h ↦ ?_, fun h ↦ (wF r).2 (Subtype.ext h)⟩
        have : wF r = wF ⟨t, htn⟩ := Subtype.ext (Subtype.ext (h.trans (congrArg (fun z ↦ z.1.1) hy_eq).symm))
        have := congrArg Fin.val (hwF_inj this); dsimp at this; omega
      obtain ⟨pmG, hpmG_u0, hpmG_u2, hpmG_uF, hpmG_R, hpmG_other⟩ :=
        exists_pmG_H36f pm n hn uF wF huF_inj hwF_inj hpm_face R.verts R.hne R.hnodup hR_notF
      have hpmG : ∀ u, G.adj u (pmG u) := fun u ↦ by
        by_cases h0 : u = u₀
        · rw [h0, hpmG_u0]; exact hadj
        · by_cases h2 : u = u₂
          · rw [h2, hpmG_u2, ← List.head_eq_getElem_zero R.hne]; exact hR_head
          · let uH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u, h2⟩, fun h ↦ h0 (congrArg Subtype.val h)⟩
            by_cases hF : ∃ r : Fin n, uH = uF r
            · rcases hF with ⟨r, hr⟩
              rw [show u = (uF r).1.1 from congrArg (fun z ↦ z.1.1) hr, hpmG_uF]
              by_cases hr0 : r.val = 0
              · rw [show r = ⟨0, by omega⟩ from Fin.ext hr0]
                have hu1_eq : (uF ⟨0, by omega⟩).1.1 = u₁ := congrArg (fun z ↦ z.1.1) hx_eq
                have hw1_eq : (wF ⟨(0 + 1) % n, Nat.mod_lt _ (by omega)⟩).1.1 = ((M.φ^[2]) d₀).1.1.2.1.1 := by
                  simp [wF, Nat.mod_eq_of_lt (by omega : 1 < n)]
                rw [hu1_eq, hw1_eq]; exact hx_w1
              · by_cases hrt : r.val + 1 = t
                · have hreq : r = ⟨t - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                  have hnext : (⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨t, htn⟩ :=
                    Fin.ext (by dsimp; rw [hrt, Nat.mod_eq_of_lt htn])
                  rw [hnext, hreq, show (wF ⟨t, htn⟩).1.1 = w₁.1 from congrArg (fun z ↦ z.1.1) hy_eq]
                  exact hy_tm1
                · exact hG_adj_of_H (uF r) (wF ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩)
                    (fun h ↦ hr0 (congrArg Fin.val (huF_inj (h.trans hx0_eq.symm))))
                    (fun h ↦ by
                      have he := congrArg Fin.val (hwF_inj (h.trans hyt_eq.symm))
                      dsimp at he
                      by_cases h1 : r.val + 1 < n
                      · rw [Nat.mod_eq_of_lt h1] at he; exact hrt he
                      · have : r.val + 1 = n := by omega
                        rw [this, Nat.mod_self] at he; omega)
                    (hadj_F_next r)
            · by_cases hR : ∃ k : Fin R.verts.length, uH = R.verts[k.val]
              · rcases hR with ⟨k, hk⟩
                rw [show u = (R.verts[k.val]'k.2).1.1 from congrArg (fun z ↦ z.1.1) hk, hpmG_R]
                split_ifs with hk1
                · exact hG_adj_of_H (R.verts[k.val]'k.2) (pm (R.verts[k.val + 1]'hk1))
                    (fun h ↦ hR_notF _ (List.getElem_mem k.2) ⟨0, by omega⟩ (h.trans hx0_eq.symm))
                    (fun h ↦ hR_notF _ (List.getElem_mem hk1) ⟨t, htn⟩
                      (pm.injective (h.trans (hyt_eq.symm.trans (hpm_face ⟨t, htn⟩).symm))))
                    (R.hstep k.val hk1)
                · have hlast : R.verts[k.val]'k.2 = R.last := by
                    rw [DirPath.last, List.getLast_eq_getElem]; congr 1; omega
                  rw [hlast]; exact hR_last
              · rw [show u = uH.1.1 from rfl, hpmG_other uH (fun r h ↦ hF ⟨r, h⟩) (fun h ↦ by
                  rcases List.mem_iff_getElem.mp h with ⟨k, hk, hkeq⟩; exact hR ⟨⟨k, hk⟩, hkeq.symm⟩)]
                exact hG_adj_of_H uH (pm uH)
                  (fun h ↦ hF ⟨⟨0, by omega⟩, h.trans hx0_eq.symm⟩)
                  (fun h ↦ hF ⟨⟨t, htn⟩, pm.injective (h.trans (hyt_eq.symm.trans (hpm_face ⟨t, htn⟩).symm))⟩)
                  (hpm uH)
      let w_b : W := (pm (R.verts[bIdx]'hbIdx_lt)).1.1
      let R_lo : List U := (R.verts.take bIdx).map (fun u ↦ u.1.1)
      let R_hi : List U := (R.verts.drop bIdx).reverse.map (fun u ↦ u.1.1)
      let S_L : List U := S.verts.dropLast.map (fun u ↦ u.1.1)
      let T_L : List U := T.verts.tail.dropLast.map (fun u ↦ u.1.1)
      have hwb_ne0 : w_b ≠ w₀ := (pm _).1.2
      have hwb_ne1 : w_b ≠ w₁.1 := fun h ↦ hR_notF _ (List.getElem_mem hbIdx_lt) ⟨t, htn⟩
        (pm.injective ((Subtype.ext (Subtype.ext h)).trans (hyt_eq.symm.trans (hpm_face ⟨t, htn⟩).symm)))
      have hR_lo : MatchedChain G pmG u₂ w_b R_lo := by
        have hlen : R_lo.length = bIdx := by simp [R_lo]; omega
        refine ⟨(R.hnodup.sublist (List.take_sublist _ _)).map (fun a b h ↦ Subtype.ext (Subtype.ext h)), ?_, ?_, ?_, ?_⟩
        · intro h0
          have hb0 : bIdx = 0 := by omega
          rw [hpmG_u2]; dsimp [w_b]; subst hb0; rfl
        · intro hpos
          have h0 : R_lo[0]'hpos = (R.verts[0]'hR_pos).1.1 := by simp [R_lo]
          rw [h0, hpmG_u2]
          exact hG_adj_of_H (R.verts[0]'hR_pos) (pm (R.verts[0]'hR_pos))
            (fun h ↦ hR_notF _ (List.getElem_mem hR_pos) ⟨0, by omega⟩ (h.trans hx0_eq.symm))
            (fun h ↦ hR_notF _ (List.getElem_mem hR_pos) ⟨t, htn⟩
              (pm.injective (h.trans (hyt_eq.symm.trans (hpm_face ⟨t, htn⟩).symm))))
            (hpm _)
        · intro k hk
          have hk_lt : k + 1 < bIdx := by omega
          have ha : R_lo[k]'(by omega) = (R.verts[k]'(by omega)).1.1 := by simp [R_lo]
          have hb : R_lo[k + 1]'hk = (R.verts[k + 1]'(by omega)).1.1 := by simp [R_lo]
          rw [ha, hb, hpmG_R k (by omega), dif_pos (by omega)]
          exact hG_adj_of_H (R.verts[k + 1]'(by omega)) (pm (R.verts[k + 1]'(by omega)))
            (fun h ↦ hR_notF _ (List.getElem_mem _) ⟨0, by omega⟩ (h.trans hx0_eq.symm))
            (fun h ↦ hR_notF _ (List.getElem_mem _) ⟨t, htn⟩
              (pm.injective (h.trans (hyt_eq.symm.trans (hpm_face ⟨t, htn⟩).symm))))
            (hpm _)
        · intro hpos
          have hlast : R_lo[R_lo.length - 1]'(by omega) = (R.verts[bIdx - 1]'(by omega)).1.1 := by
            simp only [R_lo, List.getElem_map, List.getElem_take]
            exact congrArg (fun z : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ z.1.1) (by congr 1; rw [hlen])
          rw [hlast, hpmG_R (bIdx - 1) (by omega), dif_pos (by omega)]
          dsimp [w_b]; exact congrArg (fun z : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ (pm z).1.1) (by congr 1; omega)
      have hR_hi : AltChain G pmG u₀ w_b R_hi := by
        have hlen : R_hi.length = R.verts.length - bIdx := by simp [R_hi]
        have hget : ∀ (k : ℕ) (hk : k < R_hi.length),
            R_hi[k]'hk = (R.verts[R.verts.length - 1 - k]'(by omega)).1.1 := fun k hk ↦ by
          simp only [R_hi, List.getElem_map, List.getElem_reverse, List.getElem_drop, List.length_drop]
          exact congrArg (fun z : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ z.1.1) (by
            congr 1; simp only [R_hi, List.length_map, List.length_reverse, List.length_drop] at hk; omega)
        refine ⟨(List.nodup_reverse.mpr (R.hnodup.sublist (List.drop_sublist _ _))).map
            (fun a b h ↦ Subtype.ext (Subtype.ext h)),
          fun h0 ↦ False.elim (by rw [hlen] at h0; omega), ?_, ?_, ?_⟩
        · intro hpos
          rw [hget 0 hpos]; simp only [Nat.sub_zero]
          rw [hpmG_R (R.verts.length - 1) (by omega), dif_neg (by omega)]; exact hadj02
        · intro k hk
          rw [hget k (by omega), hget (k + 1) hk, hpmG_R (R.verts.length - 1 - (k + 1)) (by omega), dif_pos (by omega)]
          have heq_idx : R.verts.length - 1 - (k + 1) + 1 = R.verts.length - 1 - k := by omega
          have hget_eq : R.verts[R.verts.length - 1 - (k + 1) + 1]'(by omega) = R.verts[R.verts.length - 1 - k]'(by omega) := by
            congr 1
          rw [hget_eq]
          exact hG_adj_of_H (R.verts[R.verts.length - 1 - k]'(by omega)) (pm _)
            (fun h ↦ hR_notF _ (List.getElem_mem _) ⟨0, by omega⟩ (h.trans hx0_eq.symm))
            (fun h ↦ hR_notF _ (List.getElem_mem _) ⟨t, htn⟩
              (pm.injective (h.trans (hyt_eq.symm.trans (hpm_face ⟨t, htn⟩).symm))))
            (hpm _)
        · intro hpos
          rw [hget (R_hi.length - 1) (by omega)]
          have heq_idx : R.verts.length - 1 - (R_hi.length - 1) = bIdx := by rw [hlen]; omega
          have hget_eq : R.verts[R.verts.length - 1 - (R_hi.length - 1)]'(by omega) = R.verts[bIdx]'hbIdx_lt := by
            congr 1
          rw [hget_eq]; dsimp [w_b]
          exact hG_adj_of_H (R.verts[bIdx]'hbIdx_lt) (pm _)
            (fun h ↦ hR_notF _ (List.getElem_mem _) ⟨0, by omega⟩ (h.trans hx0_eq.symm))
            (fun h ↦ hR_notF _ (List.getElem_mem _) ⟨t, htn⟩
              (pm.injective (h.trans (hyt_eq.symm.trans (hpm_face ⟨t, htn⟩).symm))))
            (hpm _)
      have hS_L : AltChain G pmG u₂ (wC ⟨p % n, Nat.mod_lt _ (by omega)⟩) S_L := by
        by_cases hS1 : S.verts.length ≤ 1
        · have hSdl : S.verts.dropLast = [] := by
            apply List.eq_nil_of_length_eq_zero; rw [List.length_dropLast]; omega
          have hS_eq : S.head = S.last := by
            rw [DirPath.head, DirPath.last, List.head_eq_getElem_zero, List.getLast_eq_getElem]
            congr 1; have := List.length_pos_of_ne_nil S.hne; omega
          have hSL0 : S_L = [] := by dsimp [S_L]; rw [hSdl]; rfl
          rw [hSL0]
          refine ⟨List.nodup_nil, fun _ ↦ ?_, fun h ↦ False.elim (by simp at h),
            fun k hk ↦ False.elim (by simp at hk), fun h ↦ False.elim (by simp at h)⟩
          rw [hS_eq, hS_last] at hS_head
          have hpm_p := hpm_face ⟨p % n, Nat.mod_lt _ (by omega)⟩
          rwa [show (pm ((M.φ^[2 * (p % n)]) d₀).1.1.1).1.1 = wC ⟨p % n, Nat.mod_lt _ (by omega)⟩ from
            congrArg (fun z ↦ z.1.1) hpm_p] at hS_head
        · exact dirPath_to_altChain_bicBoth hdegW hdegU u₂ (wC ⟨p % n, Nat.mod_lt _ (by omega)⟩) S (by omega)
            (fun u hu ↦ ⟨fun h ↦ hS_notF u hu ⟨0, by omega⟩ (h.trans hx0_eq.symm),
              fun h ↦ hS_notF u hu ⟨t, htn⟩ (pm.injective (h.trans (hyt_eq.symm.trans (hpm_face ⟨t, htn⟩).symm)))⟩)
            (fun u hu ↦ hpmG_other u (hS_notF u hu) (hSR_disj u hu))
            hS_head (by rw [hS_last]; exact congrArg (fun z ↦ z.1.1) (hpm_face ⟨p % n, Nat.mod_lt _ (by omega)⟩))
            (by
              rw [hS_last, hpm_face ⟨p % n, Nat.mod_lt _ (by omega)⟩]
              intro h; have he := congrArg Fin.val (hwF_inj (h.trans hyt_eq.symm))
              dsimp at he
              by_cases hpn' : p < n
              · rw [Nat.mod_eq_of_lt hpn'] at he; omega
              · have : p = n := by omega
                rw [this, Nat.mod_self] at he; omega)
      have hT_L : AltChain G pmG (uC rq) w_b T_L := by
        have hlen : T_L.length = T.verts.length - 2 := by simp [T_L, List.length_dropLast, List.length_tail]; omega
        have hget : ∀ (k : ℕ) (hk : k < T_L.length), T_L[k]'hk = (T.verts[k + 1]'(by omega)).1.1 := fun k hk ↦ by
          simp only [T_L, List.getElem_map, List.getElem_dropLast, List.getElem_tail]
        have hpm_T : ∀ (k : ℕ) (hk : k < T_L.length), pmG (T_L[k]'hk) = (pm (T.verts[k + 1]'(by omega))).1.1 := fun k hk ↦ by
          rw [hget k hk]
          have hmem : T.verts[k + 1]'(by omega) ∈ T.verts.tail.dropLast := by
            have := List.getElem_mem (l := T.verts.tail.dropLast) (n := k) (by simp [List.length_dropLast, List.length_tail]; omega)
            simpa [List.getElem_dropLast, List.getElem_tail] using this
          exact hpmG_other _ (hT_int_notF _ hmem) (hT_int_notR _ hmem)
        refine ⟨((T.hnodup.sublist (List.tail_sublist _)).sublist (List.dropLast_sublist _)).map
            (fun a b h ↦ Subtype.ext (Subtype.ext h)), ?_, ?_, ?_, ?_⟩
        · intro h0
          have h2 : T.verts.length = 2 := by omega
          have hstep := T.hstep 0 (by omega)
          have h0eq : T.verts[0]'(by omega) = uF rq := by
            rw [← List.head_eq_getElem_zero T.hne]; exact hTq_eq.symm
          have h1eq : T.verts[1]'(by omega) = R.verts[bIdx]'hbIdx_lt := by
            have : T.verts[1]'(by omega) = T.last := by
              rw [DirPath.last, List.getLast_eq_getElem]; congr 1; omega
            exact this.trans hbIdx_eq.symm
          rw [h0eq, h1eq] at hstep
          exact hG_adj_of_H (uF rq) (pm (R.verts[bIdx]'hbIdx_lt))
            (fun h ↦ by have := congrArg Fin.val (huF_inj (h.trans hx0_eq.symm)); dsimp at this; omega)
            (fun h ↦ hR_notF _ (List.getElem_mem hbIdx_lt) ⟨t, htn⟩
              (pm.injective (h.trans (hyt_eq.symm.trans (hpm_face ⟨t, htn⟩).symm))))
            hstep
        · intro hpos
          rw [hpm_T 0 hpos]
          have hstep := T.hstep 0 (by omega)
          have h0eq : T.verts[0]'(by omega) = uF rq := by
            rw [← List.head_eq_getElem_zero T.hne]; exact hTq_eq.symm
          rw [h0eq] at hstep
          have hmem1 : T.verts[1]'(by omega) ∈ T.verts.tail.dropLast := by
            have := List.getElem_mem (l := T.verts.tail.dropLast) (n := 0) (by simp; omega)
            simpa [List.getElem_dropLast, List.getElem_tail] using this
          exact hG_adj_of_H (uF rq) (pm (T.verts[1]'(by omega)))
            (fun h ↦ by have := congrArg Fin.val (huF_inj (h.trans hx0_eq.symm)); dsimp at this; omega)
            (fun h ↦ hT_int_notF _ hmem1 ⟨t, htn⟩ (pm.injective (h.trans (hyt_eq.symm.trans (hpm_face ⟨t, htn⟩).symm))))
            hstep
        · intro k hk
          rw [hget k (by omega), hpm_T (k + 1) hk]
          have hmemk : T.verts[k + 1]'(by omega) ∈ T.verts.tail.dropLast := by
            have := List.getElem_mem (l := T.verts.tail.dropLast) (n := k) (by simp; omega)
            simpa [List.getElem_dropLast, List.getElem_tail] using this
          have hmemk1 : T.verts[k + 2]'(by omega) ∈ T.verts.tail.dropLast := by
            have := List.getElem_mem (l := T.verts.tail.dropLast) (n := k + 1) (by simp; omega)
            simpa [List.getElem_dropLast, List.getElem_tail] using this
          exact hG_adj_of_H (T.verts[k + 1]'(by omega)) (pm (T.verts[k + 2]'(by omega)))
            (fun h ↦ hT_int_notF _ hmemk ⟨0, by omega⟩ (h.trans hx0_eq.symm))
            (fun h ↦ hT_int_notF _ hmemk1 ⟨t, htn⟩ (pm.injective (h.trans (hyt_eq.symm.trans (hpm_face ⟨t, htn⟩).symm))))
            (T.hstep (k + 1) (by omega))
        · intro hpos
          rw [hget (T_L.length - 1) (by omega)]
          have hstep := T.hstep (T.verts.length - 2) (by omega)
          have hidx1 : T_L.length - 1 + 1 = T.verts.length - 2 := by omega
          have hget_eq : T.verts[T_L.length - 1 + 1]'(by omega) = T.verts[T.verts.length - 2]'(by omega) := by congr 1
          rw [hget_eq]
          have hlast_eq : T.verts[T.verts.length - 2 + 1]'(by omega) = R.verts[bIdx]'hbIdx_lt := by
            have : T.verts[T.verts.length - 2 + 1]'(by omega) = T.last := by
              rw [DirPath.last, List.getLast_eq_getElem]; congr 1; omega
            exact this.trans hbIdx_eq.symm
          rw [hlast_eq] at hstep
          have hmem : T.verts[T.verts.length - 2]'(by omega) ∈ T.verts.tail.dropLast := by
            have := List.getElem_mem (l := T.verts.tail.dropLast) (n := T_L.length - 1) (by simp; omega)
            simpa [List.getElem_dropLast, List.getElem_tail, hidx1] using this
          exact hG_adj_of_H (T.verts[T.verts.length - 2]'(by omega)) (pm (R.verts[bIdx]'hbIdx_lt))
            (fun h ↦ hT_int_notF _ hmem ⟨0, by omega⟩ (h.trans hx0_eq.symm))
            (fun h ↦ hR_notF _ (List.getElem_mem hbIdx_lt) ⟨t, htn⟩
              (pm.injective (h.trans (hyt_eq.symm.trans (hpm_face ⟨t, htn⟩).symm))))
            hstep
      refine not_pfaffian_bicBoth_H36f hpf u₀ u₁ u₂ w₀ w₁.1 w₂.1 hu01 hu₀ hu12 hadj10 hadj20 hadj01 hadj02
        n hn t ht2 htn uC wC huC_inj hwC_inj huC_ne hwC_ne rq.val p hq1 hqt htp hpn
        w_b hwb_ne0 hwb_ne1 pmG hpmG hpmG_u0 ?_ ?_ ?_ ?_ ?_ ?_ ?_
        R_lo R_hi S_L T_L hR_lo hR_hi hS_L hT_L ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · have hu1_eq : u₁ = (uF ⟨0, by omega⟩).1.1 := (congrArg (fun z ↦ z.1.1) hx_eq).symm
        rw [hu1_eq, hpmG_uF]; dsimp [wC]; congr 3; exact Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by omega))
      · intro r hr1 hrt; rw [show uC r = (uF r).1.1 from rfl, hpmG_uF]; dsimp [wC]; congr 3
        exact Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by omega))
      · rw [show uC ⟨t - 1, by omega⟩ = (uF ⟨t - 1, by omega⟩).1.1 from rfl, hpmG_uF]
        have hmod : (⟨(t - 1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨t, htn⟩ :=
          Fin.ext (by dsimp; rw [show t - 1 + 1 = t by omega, Nat.mod_eq_of_lt htn])
        rw [hmod]; exact congrArg (fun z ↦ z.1.1) hy_eq
      · intro r hrt; rw [show uC r = (uF r).1.1 from rfl, hpmG_uF]
      · intro r hr1 hrt
        have h := hpm (uF r); rw [hpm_face r] at h
        exact hG_adj_of_H (uF r) (wF r)
          (fun h' ↦ by have := congrArg Fin.val (huF_inj (h'.trans hx0_eq.symm)); dsimp at this; omega)
          (fun h' ↦ by have := congrArg Fin.val (hwF_inj (h'.trans hyt_eq.symm)); dsimp at this; omega) h
      · intro r hrt
        have h := hpm (uF r); rw [hpm_face r] at h
        exact hG_adj_of_H (uF r) (wF r)
          (fun h' ↦ by have := congrArg Fin.val (huF_inj (h'.trans hx0_eq.symm)); dsimp at this; omega)
          (fun h' ↦ by have := congrArg Fin.val (hwF_inj (h'.trans hyt_eq.symm)); dsimp at this; omega) h
      · exact hy_t
      · intro v hv; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
        have huR := List.mem_of_mem_take hu
        exact ⟨fun h ↦ u.2 (Subtype.ext h),
          fun h ↦ hR_notF u huR ⟨0, by omega⟩ (Subtype.ext (Subtype.ext (h.trans (congrArg (fun z ↦ z.1.1) hx_eq).symm))),
          u.1.2⟩
      · intro v hv; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
        have huR := List.mem_of_mem_drop (List.mem_reverse.mp hu)
        exact ⟨fun h ↦ u.2 (Subtype.ext h),
          fun h ↦ hR_notF u huR ⟨0, by omega⟩ (Subtype.ext (Subtype.ext (h.trans (congrArg (fun z ↦ z.1.1) hx_eq).symm))),
          u.1.2⟩
      · intro v hv; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
        exact ⟨fun h ↦ u.2 (Subtype.ext h),
          fun h ↦ hS_notF u hu ⟨0, by omega⟩ (Subtype.ext (Subtype.ext (h.trans (congrArg (fun z ↦ z.1.1) hx_eq).symm))),
          u.1.2⟩
      · intro v hv; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
        exact ⟨fun h ↦ u.2 (Subtype.ext h),
          fun h ↦ hT_int_notF u hu ⟨0, by omega⟩ (Subtype.ext (Subtype.ext (h.trans (congrArg (fun z ↦ z.1.1) hx_eq).symm))),
          u.1.2⟩
      · intro v hv r _ h; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
        exact hR_notF u (List.mem_of_mem_take hu) r (Subtype.ext (Subtype.ext h))
      · intro v hv r _ h; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
        exact hR_notF u (List.mem_of_mem_drop (List.mem_reverse.mp hu)) r (Subtype.ext (Subtype.ext h))
      · intro v hv r _ h; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
        exact hS_notF u hu r (Subtype.ext (Subtype.ext h))
      · intro v hv r _ h; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
        exact hT_int_notF u hu r (Subtype.ext (Subtype.ext h))
      · intro v hv1 hv2
        rcases List.mem_map.mp hv1 with ⟨u1, hu1, rfl⟩
        rcases List.mem_map.mp hv2 with ⟨u2, hu2, heq⟩
        have hu12 : u1 = u2 := Subtype.ext (Subtype.ext heq.symm)
        subst hu12
        obtain ⟨k1, hk1, h1⟩ := List.mem_iff_getElem.mp hu1
        obtain ⟨k2, hk2, h2⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp hu2)
        rw [List.getElem_take] at h1; rw [List.getElem_drop] at h2
        have hlen1 : k1 < bIdx := by simp at hk1; omega
        have := (List.Nodup.getElem_inj_iff R.hnodup).mp (h1.trans h2.symm); omega
      · intro v hv1 hv2
        rcases List.mem_map.mp hv1 with ⟨u1, hu1, rfl⟩
        rcases List.mem_map.mp hv2 with ⟨u2, hu2, heq⟩
        have hu12 : u1 = u2 := Subtype.ext (Subtype.ext heq.symm)
        exact hSR_disj u2 hu2 (hu12 ▸ List.mem_of_mem_take hu1)
      · intro v hv1 hv2
        rcases List.mem_map.mp hv1 with ⟨u1, hu1, rfl⟩
        rcases List.mem_map.mp hv2 with ⟨u2, hu2, heq⟩
        have hu12 : u1 = u2 := Subtype.ext (Subtype.ext heq.symm)
        exact hT_int_notR u2 hu2 (hu12 ▸ List.mem_of_mem_take hu1)
      · intro v hv1 hv2
        rcases List.mem_map.mp hv1 with ⟨u1, hu1, rfl⟩
        rcases List.mem_map.mp hv2 with ⟨u2, hu2, heq⟩
        have hu12 : u1 = u2 := Subtype.ext (Subtype.ext heq.symm)
        exact hSR_disj u2 hu2 (hu12 ▸ List.mem_of_mem_drop (List.mem_reverse.mp hu1))
      · intro v hv1 hv2
        rcases List.mem_map.mp hv1 with ⟨u1, hu1, rfl⟩
        rcases List.mem_map.mp hv2 with ⟨u2, hu2, heq⟩
        have hu12 : u1 = u2 := Subtype.ext (Subtype.ext heq.symm)
        exact hT_int_notR u2 hu2 (hu12 ▸ List.mem_of_mem_drop (List.mem_reverse.mp hu1))
      · intro v hv1 hv2
        rcases List.mem_map.mp hv1 with ⟨u1, hu1, rfl⟩
        rcases List.mem_map.mp hv2 with ⟨u2, hu2, heq⟩
        have hu12 : u1 = u2 := Subtype.ext (Subtype.ext heq.symm)
        exact hT_int_notS u2 hu2 (hu12 ▸ hu1)
    · -- T.last ∈ S.verts.dropLast → crossing path from uF rq to wF (p % n) across R ∪ F[1..2*t]!
      have hTS_mem : T.last ∈ S.verts.dropLast := List.mem_toFinset.mp hT_S
      obtain ⟨sIdx, hsIdx_lt, hsIdx_eq⟩ := List.mem_iff_getElem.mp hTS_mem
      have hsIdx_lt' : sIdx < S.verts.length - 1 := by rw [List.length_dropLast] at hsIdx_lt; exact hsIdx_lt
      let Q_int := T.verts.tail.dropLast ++ (S.verts.drop sIdx).dropLast
      have hQ_len1 : T.verts.tail.dropLast.length = T.verts.length - 2 := by rw [List.length_dropLast, List.length_tail]; omega
      have hQ_len2 : (S.verts.drop sIdx).dropLast.length = S.verts.length - 1 - sIdx := by
        rw [List.length_dropLast, List.length_drop]; omega
      have hQ_pos : 0 < Q_int.length := by dsimp [Q_int]; rw [List.length_append, hQ_len1, hQ_len2]; omega
      refine no_cross_of_altPath_cycle M h2H F n hn d₀ hd₀_face hd₀_dir hper hmin pm hpm hpm_face
        t (by omega) htn R.verts hR_notF (fun h ↦ absurd h R.hne)
        (fun _ ↦ hR_head_H) (fun r hr ↦ R.hstep r hr) (fun _ ↦ hR_last_H)
        rq.val (p % n) hq1 hqt (by
          by_cases hpn' : p < n
          · right; rw [Nat.mod_eq_of_lt hpn']; exact ⟨htp, hpn'⟩
          · left; rw [show p = n from by omega, Nat.mod_self])
        Q_int ?_ ?_ (fun h ↦ False.elim (by rw [h] at hQ_pos; exact Nat.lt_irrefl 0 hQ_pos)) ?_ ?_ ?_
      · intro u hu r
        rcases List.mem_append.mp hu with h1 | h2
        · exact hT_int_notF u h1 r
        · have h2' : u ∈ S.verts.dropLast := by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h2
            rw [List.getElem_dropLast, List.getElem_drop]
            have : sIdx + j < S.verts.dropLast.length := by rw [List.length_dropLast]; simp at hj; omega
            have := List.getElem_mem this
            rwa [List.getElem_dropLast] at this
          exact hS_notF u h2' r
      · intro u hu
        rcases List.mem_append.mp hu with h1 | h2
        · exact hT_int_notR u h1
        · have h2' : u ∈ S.verts.dropLast := by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h2
            rw [List.getElem_dropLast, List.getElem_drop]
            have : sIdx + j < S.verts.dropLast.length := by rw [List.length_dropLast]; simp at hj; omega
            have := List.getElem_mem this
            rwa [List.getElem_dropLast] at this
          exact hSR_disj u h2'
      · intro _
        by_cases hT2 : T.verts.length = 2
        · have h0 : Q_int[0]'hQ_pos = T.last := by
            have hnil : T.verts.tail.dropLast = [] := List.eq_nil_of_length_eq_zero (by omega)
            simp [Q_int, hnil, List.getElem_dropLast, List.getElem_drop]
            rw [← hsIdx_eq, List.getElem_dropLast]
          rw [h0]
          have hstep := T.hstep 0 (by omega)
          have h0eq : T.verts[0]'(by omega) = uF rq := by rw [← List.head_eq_getElem_zero T.hne]; exact hTq_eq.symm
          have h1eq : T.verts[1]'(by omega) = T.last := by rw [DirPath.last, List.getLast_eq_getElem]; congr 1; omega
          rw [h0eq, h1eq] at hstep; exact hstep
        · have h0 : Q_int[0]'hQ_pos = T.verts[1]'(by omega) := by
            dsimp only [Q_int]; rw [List.getElem_append_left (by omega)]
            simp [List.getElem_dropLast, List.getElem_tail]
          rw [h0]
          have hstep := T.hstep 0 (by omega)
          have h0eq : T.verts[0]'(by omega) = uF rq := by rw [← List.head_eq_getElem_zero T.hne]; exact hTq_eq.symm
          rwa [h0eq] at hstep
      · intro k hk
        by_cases hk1 : k + 1 < T.verts.tail.dropLast.length
        · have ha : Q_int[k]'(by omega) = T.verts[k + 1]'(by omega) := by
            dsimp only [Q_int]; rw [List.getElem_append_left (by omega)]; simp [List.getElem_dropLast, List.getElem_tail]
          have hb : Q_int[k + 1]'hk = T.verts[k + 2]'(by omega) := by
            dsimp only [Q_int]; rw [List.getElem_append_left hk1]; simp [List.getElem_dropLast, List.getElem_tail]
          rw [ha, hb]; exact T.hstep (k + 1) (by omega)
        · by_cases hk2 : k < T.verts.tail.dropLast.length
          · have ha : Q_int[k]'(by omega) = T.verts[T.verts.length - 2]'(by omega) := by
              dsimp only [Q_int]; rw [List.getElem_append_left hk2]; simp [List.getElem_dropLast, List.getElem_tail]
              congr 1; omega
            have hb : Q_int[k + 1]'hk = T.last := by
              dsimp only [Q_int]; rw [List.getElem_append_right (by omega)]
              have h0 : k + 1 - T.verts.tail.dropLast.length = 0 := by omega
              simp only [h0, List.getElem_dropLast, List.getElem_drop, add_zero]
              rw [← hsIdx_eq, List.getElem_dropLast]
            rw [ha, hb]
            have hstep := T.hstep (T.verts.length - 2) (by omega)
            have hlast_eq : T.verts[T.verts.length - 2 + 1]'(by omega) = T.last := by
              rw [DirPath.last, List.getLast_eq_getElem]; congr 1; omega
            rwa [hlast_eq] at hstep
          · have ha : Q_int[k]'(by omega) = S.verts[sIdx + (k - T.verts.tail.dropLast.length)]'(by simp [Q_int] at hk; omega) := by
              dsimp only [Q_int]; rw [List.getElem_append_right (by omega)]; simp [List.getElem_dropLast, List.getElem_drop]
            have hb : Q_int[k + 1]'hk = S.verts[sIdx + (k - T.verts.tail.dropLast.length) + 1]'(by simp [Q_int] at hk; omega) := by
              dsimp only [Q_int]; rw [List.getElem_append_right (by omega)]; simp [List.getElem_dropLast, List.getElem_drop]
              congr 1; omega
            rw [ha, hb]; exact S.hstep _ (by simp [Q_int] at hk; omega)
      · intro _
        have hlast : Q_int[Q_int.length - 1]'(by omega) = S.verts[S.verts.length - 2]'(by omega) := by
          dsimp only [Q_int]
          rw [List.getElem_append_right (by simp; omega)]
          simp [List.getElem_dropLast, List.getElem_drop]; congr 1; omega
        rw [hlast]
        have hstep := S.hstep (S.verts.length - 2) (by omega)
        have hSlast_eq : S.verts[S.verts.length - 2 + 1]'(by omega) = uF ⟨p % n, Nat.mod_lt _ (by omega)⟩ := by
          have : S.verts[S.verts.length - 2 + 1]'(by omega) = S.last := by
            rw [DirPath.last, List.getLast_eq_getElem]; congr 1; omega
          exact this.trans hS_last
        rw [hSlast_eq, hpm_face] at hstep; exact hstep
  · -- T.last ∈ U_other → crossing path / chord from uF rq to wF r across R ∪ F[1..2*t]!
    rcases Finset.mem_image.mp hT_O with ⟨rr, hrr, hTr_eq⟩
    have hrr_cond := (Finset.mem_filter.mp hrr).2
    refine no_cross_of_altPath_cycle M h2H F n hn d₀ hd₀_face hd₀_dir hper hmin pm hpm hpm_face
      t (by omega) htn R.verts hR_notF (fun h ↦ absurd h R.hne)
      (fun _ ↦ hR_head_H) (fun r hr ↦ R.hstep r hr) (fun _ ↦ hR_last_H)
      rq.val rr.val hq1 hqt (by rcases hrr_cond with h | h; exact Or.inl h; exact Or.inr ⟨h, rr.2⟩)
      T.verts.tail.dropLast hT_int_notF hT_int_notR ?_ ?_ ?_ ?_
    · intro hnil
      have h2 : T.verts.length = 2 := by
        have := congrArg List.length hnil; simp at this; omega
      have hstep := T.hstep 0 (by omega)
      have h0eq : T.verts[0]'(by omega) = uF rq := by rw [← List.head_eq_getElem_zero T.hne]; exact hTq_eq.symm
      have h1eq : T.verts[1]'(by omega) = uF rr := by
        have : T.verts[1]'(by omega) = T.last := by rw [DirPath.last, List.getLast_eq_getElem]; congr 1; omega
        exact this.trans hTr_eq.symm
      rw [h0eq, h1eq, hpm_face rr] at hstep; exact hstep
    · intro hpos
      have h0 : T.verts.tail.dropLast[0]'hpos = T.verts[1]'(by simp at hpos; omega) := by
        simp [List.getElem_dropLast, List.getElem_tail]
      rw [h0]
      have hstep := T.hstep 0 (by simp at hpos; omega)
      have h0eq : T.verts[0]'(by simp at hpos; omega) = uF rq := by rw [← List.head_eq_getElem_zero T.hne]; exact hTq_eq.symm
      rwa [h0eq] at hstep
    · intro k hk
      have ha : T.verts.tail.dropLast[k]'(by omega) = T.verts[k + 1]'(by simp at hk; omega) := by
        simp [List.getElem_dropLast, List.getElem_tail]
      have hb : T.verts.tail.dropLast[k + 1]'hk = T.verts[k + 2]'(by simp at hk; omega) := by
        simp [List.getElem_dropLast, List.getElem_tail]
      rw [ha, hb]; exact T.hstep (k + 1) (by simp at hk; omega)
    · intro hpos
      have hlast : T.verts.tail.dropLast[T.verts.tail.dropLast.length - 1]'(by omega) =
          T.verts[T.verts.length - 2]'(by simp at hpos; omega) := by
        simp [List.getElem_dropLast, List.getElem_tail]; congr 1; simp at hpos; omega
      rw [hlast]
      have hstep := T.hstep (T.verts.length - 2) (by simp at hpos; omega)
      have h1eq : T.verts[T.verts.length - 2 + 1]'(by simp at hpos; omega) = uF rr := by
        have : T.verts[T.verts.length - 2 + 1]'(by simp at hpos; omega) = T.last := by
          rw [DirPath.last, List.getLast_eq_getElem]; congr 1; omega
        exact this.trans hTr_eq.symm
      rw [h1eq, hpm_face rr] at hstep; exact hstep


/-- Pure Equiv builder for `R1_disj`: extends `pm` by augmenting along a single nonempty nodup list `A : List U_H`
(`u₀ ↦ w₀`, `u₂ ↦ pm A[0]`, `A[k] ↦ pm A[k+1]`, `A[last] ↦ w₂`, and `pm` elsewhere). -/
private lemma exists_pmG_augment_list
    {u₀ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₂ : {w : W // w ≠ w₀}}
    (pm : ({u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) ≃ ({w : {w : W // w ≠ w₀} // w ≠ w₂}))
    (A : List {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
    (hA_ne : A ≠ []) (hA_nd : A.Nodup) :
    ∃ pmG : U ≃ W,
      pmG u₀ = w₀ ∧
      pmG u₂ = (pm (A[0]'(List.length_pos_of_ne_nil hA_ne))).1.1 ∧
      (∀ (k : ℕ) (hk : k < A.length),
        pmG (A[k]'hk).1.1 = if hk1 : k + 1 < A.length then (pm (A[k + 1]'hk1)).1.1 else w₂.1) ∧
      (∀ uH, uH ∉ A → pmG uH.1.1 = (pm uH).1.1) := by
  classical
  have hA_pos : 0 < A.length := List.length_pos_of_ne_nil hA_ne
  let pmG_fun : U → W := fun u ↦
    if h0 : u = u₀ then w₀
    else if h2 : u = u₂ then (pm (A[0]'hA_pos)).1.1
    else
      let uH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u, h2⟩, fun h ↦ h0 (congrArg Subtype.val h)⟩
      if hA : ∃ k : Fin A.length, uH = A[k.val] then
        let k := Classical.choose hA
        if hk : k.val + 1 < A.length then (pm (A[k.val + 1]'hk)).1.1
        else w₂.1
      else (pm uH).1.1
  let pmG_inv : W → U := fun w ↦
    if h0 : w = w₀ then u₀
    else if h2 : w = w₂.1 then (A[A.length - 1]'(by omega)).1.1
    else
      let wH : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨⟨w, h0⟩, fun h ↦ h2 (congrArg Subtype.val h)⟩
      if hA : ∃ k : Fin A.length, pm.symm wH = A[k.val] then
        let k := Classical.choose hA
        if hk : 0 < k.val then (A[k.val - 1]'(by omega)).1.1
        else u₂
      else (pm.symm wH).1.1
  have hpmG_u0 : pmG_fun u₀ = w₀ := by simp [pmG_fun]
  have hpmG_u2 : pmG_fun u₂ = (pm (A[0]'hA_pos)).1.1 := by simp [pmG_fun, hu₀.symm]
  have hpmG_A : ∀ (k : ℕ) (hk : k < A.length),
      pmG_fun (A[k]'hk).1.1 = if hk1 : k + 1 < A.length then (pm (A[k + 1]'hk1)).1.1 else w₂.1 := fun k hk ↦ by
    let uH := A[k]'hk
    have hne0 : uH.1.1 ≠ u₀ := fun h ↦ uH.2 (Subtype.ext h)
    have hne2 : uH.1.1 ≠ u₂ := uH.1.2
    have hA : ∃ k' : Fin A.length, (⟨⟨uH.1.1, hne2⟩, fun h ↦ hne0 (congrArg Subtype.val h)⟩ : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) = A[k'.val] :=
      ⟨⟨k, hk⟩, rfl⟩
    have hch : Classical.choose hA = ⟨k, hk⟩ := Fin.ext ((List.Nodup.getElem_inj_iff hA_nd).mp (Classical.choose_spec hA).symm)
    simp only [pmG_fun]; rw [dif_neg hne0, dif_neg hne2, dif_pos hA]
    have hchv : (Classical.choose hA).val = k := congrArg Fin.val hch
    split_ifs with h1 h2
    · exact congrArg (fun z : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ (pm z).1.1) (by congr 1; omega)
    · omega
    · omega
    · rfl
  have hpmG_other : ∀ (uH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}), uH ∉ A → pmG_fun uH.1.1 = (pm uH).1.1 := fun uH hnA ↦ by
    have hne0 : uH.1.1 ≠ u₀ := fun h ↦ uH.2 (Subtype.ext h)
    have hne2 : uH.1.1 ≠ u₂ := uH.1.2
    have hnA' : ¬ ∃ k : Fin A.length, (⟨⟨uH.1.1, hne2⟩, fun h ↦ hne0 (congrArg Subtype.val h)⟩ : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) = A[k.val] := by
      rintro ⟨k, hk⟩; change uH = A[k.val] at hk; exact hnA (hk ▸ List.getElem_mem k.2)
    simp only [pmG_fun]; rw [dif_neg hne0, dif_neg hne2, dif_neg hnA']
  have hpmG_inv_w0 : pmG_inv w₀ = u₀ := by simp [pmG_inv]
  have hpmG_inv_w2 : pmG_inv w₂.1 = (A[A.length - 1]'(by omega)).1.1 := by simp [pmG_inv, w₂.2]
  have hpmG_inv_A : ∀ (k : ℕ) (hk : k < A.length),
      pmG_inv (pm (A[k]'hk)).1.1 = if hk0 : 0 < k then (A[k - 1]'(by omega)).1.1 else u₂ := fun k hk ↦ by
    let wH := pm (A[k]'hk)
    have hne0 : wH.1.1 ≠ w₀ := wH.1.2
    have hne2 : wH.1.1 ≠ w₂.1 := fun h ↦ wH.2 (Subtype.ext h)
    have hA : ∃ k' : Fin A.length, pm.symm (⟨⟨wH.1.1, hne0⟩, fun h ↦ hne2 (congrArg Subtype.val h)⟩ : {w : {w : W // w ≠ w₀} // w ≠ w₂}) = A[k'.val] :=
      ⟨⟨k, hk⟩, pm.symm_apply_apply _⟩
    have hch : Classical.choose hA = ⟨k, hk⟩ := Fin.ext (by
      have hs := Classical.choose_spec hA
      have hs' : A[k]'hk = A[(Classical.choose hA).val]'(Classical.choose hA).2 := by simpa [wH] using hs
      exact (List.Nodup.getElem_inj_iff hA_nd).mp hs'.symm)
    simp only [pmG_inv]; rw [dif_neg hne0, dif_neg hne2, dif_pos hA]
    have hchv : (Classical.choose hA).val = k := congrArg Fin.val hch
    split_ifs with h1 h2
    · exact congrArg (fun z : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ z.1.1) (by congr 1; omega)
    · omega
    · omega
    · rfl
  have hpmG_inv_other : ∀ (uH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}), uH ∉ A → pmG_inv (pm uH).1.1 = uH.1.1 := fun uH hnA ↦ by
    let wH := pm uH
    have hne0 : wH.1.1 ≠ w₀ := wH.1.2
    have hne2 : wH.1.1 ≠ w₂.1 := fun h ↦ wH.2 (Subtype.ext h)
    have hnA' : ¬ ∃ k : Fin A.length, pm.symm (⟨⟨wH.1.1, hne0⟩, fun h ↦ hne2 (congrArg Subtype.val h)⟩ : {w : {w : W // w ≠ w₀} // w ≠ w₂}) = A[k.val] := by
      rintro ⟨k, hk⟩; change pm.symm (pm uH) = _ at hk; rw [pm.symm_apply_apply] at hk
      exact hnA (hk ▸ List.getElem_mem k.2)
    simp only [pmG_inv]; rw [dif_neg hne0, dif_neg hne2, dif_neg hnA']
    have hsub : (⟨⟨wH.1.1, hne0⟩, fun h ↦ hne2 (congrArg Subtype.val h)⟩ : {w : {w : W // w ≠ w₀} // w ≠ w₂}) = pm uH := rfl
    rw [hsub, pm.symm_apply_apply]
  have hleft : Function.LeftInverse pmG_inv pmG_fun := fun u ↦ by
    by_cases h0 : u = u₀
    · rw [h0, hpmG_u0, hpmG_inv_w0]
    · by_cases h2 : u = u₂
      · rw [h2, hpmG_u2, hpmG_inv_A 0 hA_pos, dif_neg (by omega)]
      · let uH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u, h2⟩, fun h ↦ h0 (congrArg Subtype.val h)⟩
        by_cases hA : ∃ k : Fin A.length, uH = A[k.val]
        · rcases hA with ⟨k, hk⟩
          rw [show u = (A[k.val]'k.2).1.1 from congrArg (fun z ↦ z.1.1) hk, hpmG_A]
          split_ifs with hk1
          · rw [hpmG_inv_A (k.val + 1) hk1, dif_pos (by omega)]
            exact congrArg (fun z : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ z.1.1) (by congr 1)
          · rw [hpmG_inv_w2]
            exact congrArg (fun z : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ z.1.1) (by congr 1; omega)
        · have hnA : uH ∉ A := fun h ↦ by
            rcases List.mem_iff_getElem.mp h with ⟨k, hk, hkeq⟩; exact hA ⟨⟨k, hk⟩, hkeq.symm⟩
          rw [show u = uH.1.1 from rfl, hpmG_other uH hnA, hpmG_inv_other uH hnA]
  have hright : Function.RightInverse pmG_inv pmG_fun := fun w ↦ by
    by_cases h0 : w = w₀
    · rw [h0, hpmG_inv_w0, hpmG_u0]
    · by_cases h2 : w = w₂.1
      · rw [h2, hpmG_inv_w2, hpmG_A (A.length - 1) (by omega), dif_neg (by omega)]
      · let wH : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨⟨w, h0⟩, fun h ↦ h2 (congrArg Subtype.val h)⟩
        by_cases hA : ∃ k : Fin A.length, pm.symm wH = A[k.val]
        · rcases hA with ⟨k, hk⟩
          have hw_eq : w = (pm (A[k.val]'k.2)).1.1 := by
            have : wH = pm (A[k.val]'k.2) := by rw [← hk, pm.apply_symm_apply]
            exact congrArg (fun z ↦ z.1.1) this
          rw [hw_eq, hpmG_inv_A]
          split_ifs with hk0
          · rw [hpmG_A (k.val - 1) (by omega), dif_pos (by omega)]
            exact congrArg (fun z : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ (pm z).1.1) (by congr 1; omega)
          · rw [hpmG_u2]
            exact congrArg (fun z : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ (pm z).1.1) (by congr 1; omega)
        · have huH_eq : w = (pm (pm.symm wH)).1.1 := by rw [pm.apply_symm_apply]
          have hnA : pm.symm wH ∉ A := fun h ↦ by
            rcases List.mem_iff_getElem.mp h with ⟨k, hk, hkeq⟩; exact hA ⟨⟨k, hk⟩, hkeq.symm⟩
          rw [huH_eq, hpmG_inv_other (pm.symm wH) hnA, hpmG_other (pm.symm wH) hnA]
  exact ⟨⟨pmG_fun, pmG_inv, hleft, hright⟩, hpmG_u0, hpmG_u2, hpmG_A, hpmG_other⟩

/-- Pure Equiv builder for rotating `pm` by 1 along a facial cycle `F` (used in Subcase 2b with `M'`). -/
private lemma exists_pm_rotate_face
    {U' W' : Type} [Fintype U'] [Fintype W'] [DecidableEq U'] [DecidableEq W']
    (pm : U' ≃ W') (n : ℕ) (hn : 3 ≤ n)
    (uF : Fin n → U') (wF : Fin n → W')
    (huF_inj : Function.Injective uF) (hwF_inj : Function.Injective wF)
    (hpm_face : ∀ r : Fin n, pm (uF r) = wF r) :
    ∃ pm' : U' ≃ W',
      (∀ r : Fin n, pm' (uF r) = wF ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) ∧
      (∀ u, (∀ r : Fin n, u ≠ uF r) → pm' u = pm u) := by
  classical
  let f : U' → W' := fun u ↦
    if hF : ∃ r : Fin n, u = uF r then wF ⟨((Classical.choose hF).val + 1) % n, Nat.mod_lt _ (by omega)⟩
    else pm u
  let g : W' → U' := fun w ↦
    if hF : ∃ r : Fin n, w = wF r then uF ⟨((Classical.choose hF).val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
    else pm.symm w
  have hfF : ∀ r : Fin n, f (uF r) = wF ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := fun r ↦ by
    have h : ∃ r' : Fin n, uF r = uF r' := ⟨r, rfl⟩
    have hc : Classical.choose h = r := huF_inj (Classical.choose_spec h).symm
    simp only [f, h, ↓reduceDIte, hc]
  have hfO : ∀ u, (∀ r : Fin n, u ≠ uF r) → f u = pm u := fun u hu ↦ by
    have h : ¬ ∃ r : Fin n, u = uF r := by rintro ⟨r, hr⟩; exact hu r hr
    simp only [f, h, ↓reduceDIte]
  have hgF : ∀ r : Fin n, g (wF r) = uF ⟨(r.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩ := fun r ↦ by
    have h : ∃ r' : Fin n, wF r = wF r' := ⟨r, rfl⟩
    have hc : Classical.choose h = r := hwF_inj (Classical.choose_spec h).symm
    simp only [g, h, ↓reduceDIte, hc]
  have hgO : ∀ u, (∀ r : Fin n, u ≠ uF r) → g (pm u) = u := fun u hu ↦ by
    have h : ¬ ∃ r : Fin n, pm u = wF r := by rintro ⟨r, hr⟩; exact hu r (pm.injective (hr.trans (hpm_face r).symm))
    simp only [g, h, ↓reduceDIte, pm.symm_apply_apply]
  have hleft : Function.LeftInverse g f := fun u ↦ by
    by_cases hF : ∃ r : Fin n, u = uF r
    · rcases hF with ⟨r, rfl⟩
      rw [hfF, hgF]
      congr 1; apply Fin.ext; dsimp
      by_cases hr1 : r.val + 1 < n
      · rw [Nat.mod_eq_of_lt hr1, show r.val + 1 + n - 1 = r.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
      · have : r.val + 1 = n := by omega
        rw [this, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · have hu : ∀ r : Fin n, u ≠ uF r := fun r h ↦ hF ⟨r, h⟩
      rw [hfO u hu, hgO u hu]
  have hright : Function.RightInverse g f := fun w ↦ by
    by_cases hF : ∃ r : Fin n, w = wF r
    · rcases hF with ⟨r, rfl⟩
      rw [hgF, hfF]
      congr 1; apply Fin.ext; dsimp
      by_cases hr0 : r.val = 0
      · rw [hr0, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n), show n - 1 + 1 = n by omega, Nat.mod_self]
      · rw [show r.val + n - 1 = (r.val - 1) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : r.val - 1 < n), show r.val - 1 + 1 = r.val by omega, Nat.mod_eq_of_lt r.isLt]
    · have hu : ∀ r : Fin n, pm.symm w ≠ uF r := fun r h ↦ hF ⟨r, by rw [← hpm_face r, ← h, pm.apply_symm_apply]⟩
      have hw : w = pm (pm.symm w) := (pm.apply_symm_apply w).symm
      rw [hw, hgO (pm.symm w) hu, hfO (pm.symm w) hu]
  exact ⟨⟨f, g, hleft, hright⟩, hfF, hfO⟩

/-- **Case 6 pure same-color subcase**:
When both `x` (with `u₁` at both face neighbors `wF 0, wF 1` and `u₂` at two interior neighbors `i_x < j_x`)
and `y` (with `w₁` at both face neighbors `uF (t-1), uF t` and `w₂` at two interior neighbors `k_y < l_y`)
are pure same-color, `G` cannot be Pfaffian. -/
theorem hbicBoth_case6_pure_same_color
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
    (m_x : ℕ) (hm_x : 3 ≤ m_x)
    (hσx_per : (M.σ^[m_x]) (M.φ d₀) = M.φ d₀)
    (hσx_min : ∀ r, 0 < r → r < m_x → (M.σ^[r]) (M.φ d₀) ≠ M.φ d₀)
    (m_y : ℕ) (hm_y : 3 ≤ m_y)
    (hσy_per : (M.σ^[m_y]) ((M.φ^[2 * t]) d₀) = (M.φ^[2 * t]) d₀)
    (hσy_min : ∀ r, 0 < r → r < m_y → (M.σ^[r]) ((M.φ^[2 * t]) d₀) ≠ (M.φ^[2 * t]) d₀)
    (hx_w0 : G.adj u₁ d₀.1.1.2.1.1)
    (hx_w1 : G.adj u₁ ((M.φ^[2]) d₀).1.1.2.1.1)
    (i_x j_x : ℕ) (hi_x : 1 ≤ i_x) (hij_x : i_x < j_x) (hj_x : j_x + 1 < m_x)
    (hx_i : G.adj u₂ ((M.σ^[i_x]) (M.φ d₀)).1.1.2.1.1)
    (hx_j : G.adj u₂ ((M.σ^[j_x]) (M.φ d₀)).1.1.2.1.1)
    (hy_tm1 : G.adj ((M.φ^[2 * (t - 1)]) d₀).1.1.1.1.1 w₁.1)
    (hy_t : G.adj ((M.φ^[2 * t]) d₀).1.1.1.1.1 w₁.1)
    (k_y l_y : ℕ) (hk_y : 1 ≤ k_y) (hkl_y : k_y < l_y) (hl_y : l_y + 1 < m_y)
    (hy_k : G.adj ((M.σ^[k_y]) ((M.φ^[2 * t]) d₀)).1.1.1.1.1 w₂.1)
    (hy_l : G.adj ((M.σ^[l_y]) ((M.φ^[2 * t]) d₀)).1.1.1.1.1 w₂.1) :
    False := by
  classical
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  have h4H : 4 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    bicBoth_card_U_ge_four h5 hGbr hpf hadj hdegW hdegU hHbr
  have : Nonempty ({u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ⊕ {w : {w : W // w ≠ w₀} // w ≠ w₂}) := ⟨Sum.inl x⟩
  have : Nonempty M.F := ⟨F⟩
  have hshH : StrictHall H := strictHall_of_isBrace hHbr h4H
  have h2H : IsBip2Connected H := isBip2Connected_of_strictHall hshH (by omega)
  let uF : Fin n → {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := fun r ↦ ((M.φ^[2 * r.val]) d₀).1.1.1
  let wF : Fin n → {w : {w : W // w ≠ w₀} // w ≠ w₂} := fun r ↦ ((M.φ^[2 * r.val]) d₀).1.1.2
  have hx0_eq : uF ⟨0, by omega⟩ = x := hx_eq
  have hyt_eq : wF ⟨t, htn⟩ = y := hy_eq
  have hdir_φ : ∀ d : Dart H, (M.φ d).dir = !d.dir := fun d ↦ by
    have ht := M.tail_φ d
    rcases hfd : M.φ d with ⟨⟨⟨u', w'⟩, b'⟩, _⟩
    rcases hd : d with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [hfd, hd] at ht
    cases b <;> cases b' <;> simp [Dart.tail, Dart.head, Dart.dir] at ht ⊢
  have hdir_even : ∀ k, ((M.φ^[2 * k]) d₀).dir = true := fun k ↦ by
    induction k with
    | zero => exact hd₀_dir
    | succ k ih =>
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply',
        Function.iterate_succ_apply', hdir_φ, hdir_φ, ih]; rfl
  have hdir_odd : ∀ k, ((M.φ^[2 * k + 1]) d₀).dir = false := fun k ↦ by
    rw [Function.iterate_succ_apply', hdir_φ, hdir_even k]; rfl
  have htail_even : ∀ k, ((M.φ^[2 * k]) d₀).tail = Sum.inr ((M.φ^[2 * k]) d₀).1.1.2 := fun k ↦ by
    have hd := hdir_even k; rcases h : (M.φ^[2 * k]) d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [h] at hd; subst hd; rfl
  have hhead_even : ∀ k, ((M.φ^[2 * k]) d₀).head = Sum.inl ((M.φ^[2 * k]) d₀).1.1.1 := fun k ↦ by
    have hd := hdir_even k; rcases h : (M.φ^[2 * k]) d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [h] at hd; subst hd; rfl
  have htail_odd : ∀ k, ((M.φ^[2 * k + 1]) d₀).tail = Sum.inl ((M.φ^[2 * k]) d₀).1.1.1 := fun k ↦ by
    rw [Function.iterate_succ_apply', M.tail_φ, hhead_even]
  have hhead_odd : ∀ k, ((M.φ^[2 * k + 1]) d₀).head = Sum.inr ((M.φ^[2 * k + 2]) d₀).1.1.2 := fun k ↦ by
    have h1 : ((M.φ^[2 * k + 2]) d₀).tail = ((M.φ^[2 * k + 1]) d₀).head := by
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply', M.tail_φ]
    rw [← h1, show 2 * k + 2 = 2 * (k + 1) by omega, htail_even]
  have hface_iter : ∀ k, M.faceOf ((M.φ^[k]) d₀) = F := fun k ↦ by
    induction k with
    | zero => exact hd₀_face
    | succ k ih => rw [Function.iterate_succ_apply', M.faceOf_φ, ih]
  have htail_inj : ∀ k₁ k₂, k₁ < 2 * n → k₂ < 2 * n →
      ((M.φ^[k₁]) d₀).tail = ((M.φ^[k₂]) d₀).tail → k₁ = k₂ := by
    intro a b ha hb hteq
    have hdeq : (M.φ^[a]) d₀ = (M.φ^[b]) d₀ :=
      SphereBipMap.face_simple_tail M h2H _ _ ((hface_iter a).trans (hface_iter b).symm) hteq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (M.φ^[b - a]) d₀ = d₀ := by
        apply (M.φ ^ a).injective
        change (M.φ^[a]) ((M.φ^[b - a]) d₀) = (M.φ^[a]) d₀
        rw [← Function.iterate_add_apply, show a + (b - a) = b by omega, hdeq]
      exact hmin (b - a) (by omega) (by omega) h1
    · have h1 : (M.φ^[a - b]) d₀ = d₀ := by
        apply (M.φ ^ b).injective
        change (M.φ^[b]) ((M.φ^[a - b]) d₀) = (M.φ^[b]) d₀
        rw [← Function.iterate_add_apply, show b + (a - b) = a by omega, hdeq.symm]
      exact hmin (a - b) (by omega) (by omega) h1
  have huF_inj : Function.Injective uF := fun r₁ r₂ h ↦ Fin.ext (by
    have h1 := htail_inj (2 * r₁.val + 1) (2 * r₂.val + 1) (by omega) (by omega)
      (by rw [htail_odd, htail_odd]; exact congrArg Sum.inl h)
    omega)
  have hwF_inj : Function.Injective wF := fun r₁ r₂ h ↦ Fin.ext (by
    have h1 := htail_inj (2 * r₁.val) (2 * r₂.val) (by omega) (by omega)
      (by rw [htail_even, htail_even]; exact congrArg Sum.inr h)
    omega)
  have hadj_F_next : ∀ r : Fin n, H.adj (uF r) (wF ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := fun r ↦ by
    have ht := htail_odd r.val; have hh := hhead_odd r.val; have hd := hdir_odd r.val
    rcases h : (M.φ^[2 * r.val + 1]) d₀ with ⟨⟨⟨u, w⟩, b⟩, hadj'⟩
    rw [h] at ht hh hd; subst hd
    have hu : u = uF r := Sum.inl.inj ht
    have hw : w = wF ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
      have heq : w = ((M.φ^[2 * (r.val + 1)]) d₀).1.1.2 := Sum.inr.inj hh
      change w = ((M.φ^[2 * ((r.val + 1) % n)]) d₀).1.1.2
      rw [heq]
      by_cases hr1 : r.val + 1 < n
      · rw [Nat.mod_eq_of_lt hr1]
      · have hre : r.val + 1 = n := by omega
        rw [hre, Nat.mod_self, hper]; rfl
    rwa [← hu, ← hw]
  have hG_adj_of_H : ∀ (u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
      (w : {w : {w : W // w ≠ w₀} // w ≠ w₂}), u ≠ x → w ≠ y → H.adj u w → G.adj u.1.1 w.1.1 := by
    intro u w hux hwy hadj'
    have h1 := (bicBoth_adj_iff hdegW u w).mp hadj'
    have hu1 : u.1.1 ≠ u₁ := fun h ↦ hux (Subtype.ext (Subtype.ext h))
    have hw1 : w.1 ≠ w₁ := fun h ↦ hwy (Subtype.ext h)
    simp only [hu1, hw1, ↓reduceIte] at h1; exact h1
  -- Step 1: PM fitting face F
  obtain ⟨pm, hpm, hpm_face⟩ := exists_pm_fitting_face M hshH (by omega) F n (by omega) d₀ hd₀_face hd₀_dir hper hmin
  have hd₀_head : d₀.head = Sum.inl x := by simpa [hx_eq] using hhead_even 0
  -- Step 2: Lemma 4.5 at x → P₁, P₂
  obtain ⟨q, p, hq1, hqt, htp, hpn, P₁, P₂, hP1h, hP1l, hP2h, hP2l, hP1_dl, hP2_dl, hP12_disj⟩ :=
    mccuaig_lemma45_strict_xy hHbr h4H M h2H x F n hn d₀ hd₀_face hd₀_dir hd₀_head hper hmin hsurj
      m_x hm_x hσx_per hσx_min pm hpm hpm_face t ht2 htn i_x j_x hi_x hij_x hj_x
  -- Step 3: Dual Lemma 4.5 at y → R₁
  obtain ⟨s₁, hs1, hs1_lt, R₁, hR1h, hR1l, hR1_tail⟩ :=
    exists_R1_from_y hHbr h4H M h2H x y F n hn d₀ hd₀_face hd₀_dir hd₀_head hper hmin hsurj
      pm hpm hpm_face t ht2 htn hy_eq m_y hm_y hσy_per hσy_min k_y l_y hk_y hkl_y hl_y
  -- Helper: H.adj x w_i, H.adj x w_j, H.adj u_l y
  have hσx_tail : ∀ r, ((M.σ^[r]) (M.φ d₀)).tail = Sum.inl x := fun r ↦ by
    induction r with
    | zero => simpa [hx_eq] using htail_odd 0
    | succ r ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
  have hσy_tail : ∀ r, ((M.σ^[r]) ((M.φ^[2 * t]) d₀)).tail = Sum.inr y := fun r ↦ by
    induction r with
    | zero => simpa [hy_eq] using htail_even t
    | succ r ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
  have hP1h_H : H.adj x (pm P₁.head) := by
    rw [hP1h, pm.apply_symm_apply]
    have ht := hσx_tail i_x
    rcases hd : (M.σ^[i_x]) (M.φ d₀) with ⟨⟨⟨u, w⟩, b⟩, ha⟩
    rw [hd] at ht; cases b
    · exact (Sum.inl.inj ht) ▸ ha
    · exact absurd ht Sum.inr_ne_inl
  have hR1l_H : H.adj R₁.last y := by
    rw [hR1l]
    have ht := hσy_tail l_y
    rcases hd : (M.σ^[l_y]) ((M.φ^[2 * t]) d₀) with ⟨⟨⟨u, w⟩, b⟩, ha⟩
    rw [hd] at ht; cases b
    · exact absurd ht Sum.inl_ne_inr
    · exact (Sum.inr.inj ht) ▸ ha
  -- Split on whether R₁.verts.tail intersects P₁.verts.dropLast ∪ P₂.verts.dropLast:
  by_cases hinter : ∃ u ∈ R₁.verts.tail, u ∈ P₁.verts.dropLast ∨ u ∈ P₂.verts.dropLast
  · -- CASE 2: R₁.verts.tail intersects P₁.dropLast ∪ P₂.dropLast → splice R and apply H36f_of_RS!
    let hitIdxs : Finset ℕ := (Finset.range R₁.verts.length).filter (fun idx ↦
      1 ≤ idx ∧ ∃ (h : idx < R₁.verts.length), R₁.verts[idx]'h ∈ P₁.verts.dropLast ∨ R₁.verts[idx]'h ∈ P₂.verts.dropLast)
    have hhit_ne : hitIdxs.Nonempty := by
      rcases hinter with ⟨u, hu_tail, hu_hit⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu_tail
      rw [List.getElem_tail] at hu_hit
      refine ⟨j + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [List.length_tail] at hj; omega),
        by omega, ⟨by rw [List.length_tail] at hj; omega, hu_hit⟩⟩⟩
    let rIdx : ℕ := hitIdxs.max' hhit_ne
    have hrIdx_mem := Finset.max'_mem hitIdxs hhit_ne
    have hrIdx_lt : rIdx < R₁.verts.length := Finset.mem_range.mp (Finset.mem_filter.mp hrIdx_mem).1
    have hrIdx_ge1 : 1 ≤ rIdx := (Finset.mem_filter.mp hrIdx_mem).2.1
    have hrIdx_hit : R₁.verts[rIdx]'hrIdx_lt ∈ P₁.verts.dropLast ∨ R₁.verts[rIdx]'hrIdx_lt ∈ P₂.verts.dropLast :=
      (Finset.mem_filter.mp hrIdx_mem).2.2.2
    have hrIdx_max : ∀ k (hk : k < R₁.verts.length), rIdx < k →
        R₁.verts[k]'hk ∉ P₁.verts.dropLast ∧ R₁.verts[k]'hk ∉ P₂.verts.dropLast := by
      intro k hk hgt
      have hnot : k ∉ hitIdxs := fun hm ↦ by have := Finset.le_max' hitIdxs k hm; omega
      exact ⟨fun h1 ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, by omega, ⟨hk, Or.inl h1⟩⟩),
        fun h2 ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, by omega, ⟨hk, Or.inr h2⟩⟩)⟩
    have hR1_suf_notF : ∀ u ∈ R₁.verts.drop (rIdx + 1), ∀ r : Fin n, u ≠ uF r := fun u hu r ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
      rw [List.getElem_drop]
      have hmem_tail : R₁.verts[rIdx + 1 + j]'(by rw [List.length_drop] at hj; omega) ∈ R₁.verts.tail := by
        have := List.getElem_mem (l := R₁.verts.tail) (n := rIdx + j) (by rw [List.length_tail]; rw [List.length_drop] at hj; omega)
        rw [List.getElem_tail] at this
        have hidx : rIdx + 1 + j = rIdx + j + 1 := by omega
        simpa [hidx] using this
      exact hR1_tail _ hmem_tail r
    have hR1_suf_notP12 : ∀ u ∈ R₁.verts.drop (rIdx + 1), u ∉ P₁.verts.dropLast ∧ u ∉ P₂.verts.dropLast := fun u hu ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
      rw [List.getElem_drop]
      exact hrIdx_max (rIdx + 1 + j) (by rw [List.length_drop] at hj; omega) (by omega)
    -- Helper to splice a DirPath P (whose dropLast contains R₁.verts[rIdx]) with R₁.drop (rIdx + 1):
    have hsplice : ∀ (P : DirPath H pm) (hP_dl : ∀ u ∈ P.verts.dropLast, ∀ r : Fin n, u ≠ uF r)
        (hR1_disj : ∀ u ∈ R₁.verts.drop (rIdx + 1), u ∉ P.verts.dropLast)
        (hmem : R₁.verts[rIdx]'hrIdx_lt ∈ P.verts.dropLast),
        ∃ R : DirPath H pm,
          R.head = P.head ∧ R.last = R₁.last ∧
          (∀ u ∈ R.verts, u ∈ P.verts.dropLast ∨ u ∈ R₁.verts.drop (rIdx + 1)) ∧
          (∀ u ∈ R.verts, ∀ r : Fin n, u ≠ uF r) := by
      intro P hP_dl hR1_disj hmem
      obtain ⟨pIdx, hpIdx_lt, hpIdx_eq⟩ := List.mem_iff_getElem.mp hmem
      rw [List.getElem_dropLast] at hpIdx_eq
      have hpIdx_lt' : pIdx < P.verts.length - 1 := by rw [List.length_dropLast] at hpIdx_lt; exact hpIdx_lt
      let L_pre := P.verts.take (pIdx + 1)
      let L_suf := R₁.verts.drop (rIdx + 1)
      let L := L_pre ++ L_suf
      have hpre_sub : ∀ u ∈ L_pre, u ∈ P.verts.dropLast := fun u hu ↦ by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
        rw [List.getElem_take]
        have hj' : j < P.verts.dropLast.length := by rw [List.length_dropLast]; simp [L_pre] at hj; omega
        have := List.getElem_mem hj'; rwa [List.getElem_dropLast] at this
      have hL_ne : L ≠ [] := by
        intro h0; have := congrArg List.length h0
        have hp_pos := List.length_pos_of_ne_nil P.hne
        simp only [L, L_pre, List.length_append, List.length_take, List.length_nil] at this; omega
      have hL_nd : L.Nodup := List.nodup_append.mpr
        ⟨P.hnodup.sublist (List.take_sublist _ _), R₁.hnodup.sublist (List.drop_sublist _ _),
         fun a ha b hb heq ↦ hR1_disj b hb (heq ▸ hpre_sub a ha)⟩
      have hpre_len : L_pre.length = pIdx + 1 := by simp [L_pre]; omega
      have hL_step : ∀ (k : ℕ) (hk : k + 1 < L.length), H.adj (L[k]'(by omega)) (pm (L[k + 1]'hk)) := by
        intro k hk
        by_cases hk1 : k + 1 < L_pre.length
        · have ha : L[k]'(by omega) = P.verts[k]'(by omega) := by
            dsimp only [L]; rw [List.getElem_append_left (by omega)]; simp [L_pre]
          have hb : L[k + 1]'hk = P.verts[k + 1]'(by omega) := by
            dsimp only [L]; rw [List.getElem_append_left hk1]; simp [L_pre]
          rw [ha, hb]; exact P.hstep k (by omega)
        · by_cases hk2 : k < L_pre.length
          · have hk_eq : k = pIdx := by omega
            have ha : L[k]'(by omega) = R₁.verts[rIdx]'hrIdx_lt := by
              dsimp only [L]; rw [List.getElem_append_left hk2]; simp [L_pre, hk_eq, hpIdx_eq]
            have hb : L[k + 1]'hk = R₁.verts[rIdx + 1]'(by simp [L, L_suf, hpre_len] at hk; omega) := by
              dsimp only [L]; rw [List.getElem_append_right (by omega)]
              have : k + 1 - L_pre.length = 0 := by omega
              simp [L_suf, this]
            rw [ha, hb]; exact R₁.hstep rIdx (by simp [L, L_suf, hpre_len] at hk; omega)
          · have ha : L[k]'(by omega) = R₁.verts[rIdx + 1 + (k - L_pre.length)]'(by simp [L, L_suf, hpre_len] at hk; omega) := by
              dsimp only [L]; rw [List.getElem_append_right (by omega)]; simp [L_suf]
            have hb : L[k + 1]'hk = R₁.verts[rIdx + 1 + (k - L_pre.length) + 1]'(by simp [L, L_suf, hpre_len] at hk; omega) := by
              dsimp only [L]; rw [List.getElem_append_right (by omega)]; simp [L_suf]; congr 1; omega
            rw [ha, hb]; exact R₁.hstep _ (by simp [L, L_suf, hpre_len] at hk; omega)
      refine ⟨⟨L, hL_ne, hL_nd, hL_step⟩, ?_, ?_, ?_, ?_⟩
      · rw [DirPath.head, DirPath.head, List.head_eq_getElem_zero, List.head_eq_getElem_zero]
        dsimp only [L]; rw [List.getElem_append_left (by omega)]; simp [L_pre]
      · rw [DirPath.last, DirPath.last, List.getLast_eq_getElem, List.getLast_eq_getElem]
        by_cases hsuf0 : L_suf.length = 0
        · have hr_last : rIdx = R₁.verts.length - 1 := by simp [L_suf] at hsuf0; omega
          dsimp only [L]; rw [List.getElem_append_left (by simp [hsuf0]; omega)]
          simp only [List.length_append, hsuf0, add_zero, hpre_len, Nat.add_sub_cancel, L_pre, List.getElem_take]
          rw [hpIdx_eq]; congr 1
        · dsimp only [L]; rw [List.getElem_append_right (by simp; omega)]
          simp only [L_suf, List.getElem_drop, List.length_append, List.length_drop]
          have hpos : 0 < R₁.verts.length - (rIdx + 1) := by simp [L_suf] at hsuf0; omega
          congr 1; rw [hpre_len]; omega
      · intro u hu; rcases List.mem_append.mp hu with h1 | h2
        · exact Or.inl (hpre_sub u h1)
        · exact Or.inr h2
      · intro u hu r; rcases List.mem_append.mp hu with h1 | h2
        · exact hP_dl u (hpre_sub u h1) r
        · exact hR1_suf_notF u h2 r
    rcases hrIdx_hit with hhit1 | hhit2
    · -- Subcase 2a: v_hit ∈ P₁.verts.dropLast → splice R from P₁ & R₁, S = P₂!
      obtain ⟨R, hRh, hRl, hR_sub, hR_notF⟩ :=
        hsplice P₁ hP1_dl (fun u hu ↦ (hR1_suf_notP12 u hu).1) hhit1
      exact hbicBoth_case6_H36f_of_RS h5 hGbr hpf hadj hdegW hdegU hHbr M F n hn d₀ hd₀_face hd₀_dir
        hper hmin hx_eq t ht2 htn hy_eq hx_w1 hy_tm1 hy_t pm hpm hpm_face
        R (by rw [hRh, hP1h, pm.apply_symm_apply]; exact hx_i) (by rw [hRl, hR1l]; exact hy_l) hR_notF
        p htp hpn P₂ (by rw [hP2h, pm.apply_symm_apply]; exact hx_j) hP2l hP2_dl
        (fun u hu huR ↦ by
          rcases hR_sub u huR with h1 | h2
          · exact hP12_disj u h1 hu
          · exact (hR1_suf_notP12 u h2).2 hu)
    · -- Subcase 2b: v_hit ∈ P₂.verts.dropLast → splice R from P₂ & R₁, S = P₁, apply H36f_of_RS on M'!
      obtain ⟨R, hRh, hRl, hR_sub, hR_notF⟩ :=
        hsplice P₂ hP2_dl (fun u hu ↦ (hR1_suf_notP12 u hu).2) hhit2
      -- Build rotated PM pm' and mirrored face d₀' = Dart.rev (M.φ d₀)
      obtain ⟨pm', hpm'_F, hpm'_O⟩ := exists_pm_rotate_face pm n hn uF wF huF_inj hwF_inj hpm_face
      have hpm' : ∀ u, H.adj u (pm' u) := fun u ↦ by
        by_cases hF : ∃ r : Fin n, u = uF r
        · rcases hF with ⟨r, rfl⟩; rw [hpm'_F r]; exact hadj_F_next r
        · rw [hpm'_O u (fun r h ↦ hF ⟨r, h⟩)]; exact hpm u
      let M' : SphereBipMap H := BicWCaseB.SphereBipMap.mirror M
      let d₀' : Dart H := Dart.rev (M.φ d₀)
      let F' : M'.F := M'.faceOf d₀'
      have hd₀'_dir : d₀'.dir = true := by
        have h1 : (M.φ d₀).dir = false := hdir_odd 0
        dsimp only [d₀']
        rcases h : M.φ d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
        rw [h] at h1; subst h1; rfl
      have hrev_inj : Function.Injective (Dart.rev (G := H)) := fun a b h ↦ by
        have := congrArg Dart.rev h; simpa [Dart.rev_rev] using this
      have hφ_mir : ∀ d : Dart H, M'.φ d = Dart.rev (M.φ.symm (Dart.rev d)) := fun d ↦ by
        apply hrev_inj; rw [Dart.rev_rev]
        apply M.φ.injective; rw [Equiv.apply_symm_apply]
        change M.σ (Dart.rev (Dart.rev (M.σ.symm (Dart.rev d)))) = Dart.rev d
        rw [Dart.rev_rev, Equiv.apply_symm_apply]
      have hφ_mir_iter : ∀ k, (M'.φ^[k]) d₀' = Dart.rev ((M.φ.symm^[k]) (M.φ d₀)) := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hφ_mir, Dart.rev_rev]
      have hφ_symm_iter : ∀ k ≤ 2 * n, (M.φ.symm^[k]) d₀ = (M.φ^[2 * n - k]) d₀ := fun k hk ↦ by
        apply (M.φ ^ k).injective
        change (M.φ^[k]) ((M.φ.symm^[k]) d₀) = (M.φ^[k]) ((M.φ^[2 * n - k]) d₀)
        rw [← Function.iterate_add_apply, show k + (2 * n - k) = 2 * n by omega, hper]
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply (f := M.φ), Function.iterate_succ_apply' (f := M.φ.symm), Equiv.apply_symm_apply]
          exact ih (by omega)
      have hφ_mir_eq : ∀ k ≤ 2 * n, (M'.φ^[k]) d₀' = Dart.rev ((M.φ^[(2 * n + 1 - k) % (2 * n)]) d₀) := fun k hk ↦ by
        rw [hφ_mir_iter k]
        congr 1
        by_cases hk0 : k = 0
        · subst hk0
          have hmod1 : (2 * n + 1 - 0) % (2 * n) = 1 := by
            rw [Nat.sub_zero, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hmod1]; rfl
        · have h1 : (M.φ.symm^[k]) (M.φ d₀) = (M.φ.symm^[k - 1]) d₀ := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega]
            rw [Function.iterate_succ_apply, Equiv.symm_apply_apply]
          rw [h1, hφ_symm_iter (k - 1) (by omega)]
          by_cases hk1 : k = 1
          · subst hk1; simp [hper]
          · rw [Nat.mod_eq_of_lt (by omega : 2 * n + 1 - k < 2 * n)]; congr 1; omega
      have hper' : (M'.φ^[2 * n]) d₀' = d₀' := by
        rw [hφ_mir_eq (2 * n) le_rfl]
        simp [d₀', Nat.mod_eq_of_lt (by omega : 1 < 2 * n)]
      have hmin' : ∀ r, 0 < r → r < 2 * n → (M'.φ^[r]) d₀' ≠ d₀' := fun r hr0 hrn h ↦ by
        rw [hφ_mir_eq r (by omega)] at h
        have h1 := hrev_inj h
        have h2 : (M.φ^[2 * n - r]) d₀ = d₀ := by
          apply M.φ.injective
          rw [← Function.iterate_succ_apply' M.φ (2 * n - r) d₀]
          by_cases hr1 : r = 1
          · subst hr1; simp only [show 2 * n + 1 - 1 = 2 * n by omega, Nat.mod_self, Function.iterate_zero, id_eq] at h1
            rw [show (2 * n - 1).succ = 2 * n by omega, hper]; exact h1
          · rw [Nat.mod_eq_of_lt (by omega : 2 * n + 1 - r < 2 * n)] at h1
            rw [show (2 * n - r).succ = 2 * n + 1 - r by omega]; exact h1
        exact hmin (2 * n - r) (by omega) (by omega) h2
      -- Compute uF' r and wF' r for r : Fin n:
      have huwF' : ∀ r : Fin n,
          ((M'.φ^[2 * r.val]) d₀').1.1.1 = uF ⟨(n - r.val) % n, Nat.mod_lt _ (by omega)⟩ ∧
          ((M'.φ^[2 * r.val]) d₀').1.1.2 = wF ⟨((n - r.val) % n + 1) % n, Nat.mod_lt _ (by omega)⟩ := fun r ↦ by
        rw [hφ_mir_eq (2 * r.val) (by omega)]
        have hidx : (2 * n + 1 - 2 * r.val) % (2 * n) = 2 * ((n - r.val) % n) + 1 := by
          by_cases hr0 : r.val = 0
          · rw [hr0]; simp only [mul_zero, Nat.sub_zero, Nat.mod_self, zero_add]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          · rw [Nat.mod_eq_of_lt (by omega : 2 * n + 1 - 2 * r.val < 2 * n),
              Nat.mod_eq_of_lt (by omega : n - r.val < n)]; omega
        rw [hidx]
        set k := (n - r.val) % n
        have hkt := htail_odd k
        have hkh := hhead_odd k
        have hkd := hdir_odd k
        rcases h : (M.φ^[2 * k + 1]) d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
        rw [h] at hkt hkh hkd; subst hkd
        have hu : u = uF ⟨k, Nat.mod_lt _ (by omega)⟩ := Sum.inl.inj hkt
        have hw : w = wF ⟨(k + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
          have heq : w = ((M.φ^[2 * (k + 1)]) d₀).1.1.2 := Sum.inr.inj hkh
          change w = ((M.φ^[2 * ((k + 1) % n)]) d₀).1.1.2
          rw [heq]
          by_cases hk1 : k + 1 < n
          · rw [Nat.mod_eq_of_lt hk1]
          · have hke : k + 1 = n := by have := Nat.mod_lt (n - r.val) (by omega : 0 < n); omega
            rw [hke, Nat.mod_self, hper]; rfl
        exact ⟨hu, hw⟩
      have hpm'_face : ∀ r : Fin n, pm' ((M'.φ^[2 * r.val]) d₀').1.1.1 = ((M'.φ^[2 * r.val]) d₀').1.1.2 := fun r ↦ by
        rw [(huwF' r).1, (huwF' r).2, hpm'_F]
      have hx_eq' : d₀'.1.1.1 = x := by
        have h0 := (huwF' ⟨0, by omega⟩).1
        simp only [mul_zero, Function.iterate_zero, id_eq, Nat.sub_zero, Nat.mod_self] at h0
        exact h0.trans hx_eq
      let t' : ℕ := n + 1 - t
      have ht'2 : 2 ≤ t' := by omega
      have ht'n : t' < n := by omega
      have hy_eq' : ((M'.φ^[2 * t']) d₀').1.1.2 = y := by
        have h := (huwF' ⟨t', ht'n⟩).2
        have hmod : ((n - t') % n + 1) % n = t := by
          rw [show n - t' = t - 1 by omega, Nat.mod_eq_of_lt (by omega : t - 1 < n),
            show t - 1 + 1 = t by omega, Nat.mod_eq_of_lt htn]
        rw [h]; exact (congrArg wF (Fin.ext (by dsimp; exact hmod))).trans hyt_eq
      have hx_w1' : G.adj u₁ ((M'.φ^[2]) d₀').1.1.2.1.1 := by
        have h := (huwF' ⟨1, by omega⟩).2
        have hmod : ((n - 1) % n + 1) % n = 0 := by
          rw [Nat.mod_eq_of_lt (by omega : n - 1 < n), show n - 1 + 1 = n by omega, Nat.mod_self]
        rw [show 2 = 2 * (⟨1, by omega⟩ : Fin n).val from rfl, h]
        have hw0 : wF ⟨((n - 1) % n + 1) % n, Nat.mod_lt _ (by omega)⟩ = wF ⟨0, by omega⟩ := congrArg wF (Fin.ext hmod)
        rw [hw0]; exact hx_w0
      have hy_tm1' : G.adj ((M'.φ^[2 * (t' - 1)]) d₀').1.1.1.1.1 w₁.1 := by
        have h := (huwF' ⟨t' - 1, by omega⟩).1
        have hmod : (n - (t' - 1)) % n = t := by rw [show n - (t' - 1) = t by omega, Nat.mod_eq_of_lt htn]
        rw [h, show uF ⟨(n - (t' - 1)) % n, Nat.mod_lt _ (by omega)⟩ = uF ⟨t, htn⟩ from congrArg uF (Fin.ext hmod)]
        exact hy_t
      have hy_t' : G.adj ((M'.φ^[2 * t']) d₀').1.1.1.1.1 w₁.1 := by
        have h := (huwF' ⟨t', ht'n⟩).1
        have hmod : (n - t') % n = t - 1 := by rw [show n - t' = t - 1 by omega, Nat.mod_eq_of_lt (by omega)]
        rw [h, show uF ⟨(n - t') % n, Nat.mod_lt _ (by omega)⟩ = uF ⟨t - 1, by omega⟩ from congrArg uF (Fin.ext hmod)]
        exact hy_tm1
      -- Lift R to DirPath H pm' (same verts, since pm' = pm off F!)
      let R' : DirPath H pm' :=
        ⟨R.verts, R.hne, R.hnodup, fun k hk ↦ by
          rw [hpm'_O _ (hR_notF _ (List.getElem_mem hk))]; exact R.hstep k hk⟩
      -- Lift P₁ to DirPath H pm' ending at uF (q - 1) = uF' (p' % n) where p' = if q = 1 then n else n + 1 - q!
      let p' : ℕ := if q = 1 then n else n + 1 - q
      have htp' : t' < p' := by dsimp [p', t']; split_ifs <;> omega
      have hpn' : p' ≤ n := by dsimp [p']; split_ifs <;> omega
      have hu_qm1 : ((M'.φ^[2 * (p' % n)]) d₀').1.1.1 = uF ⟨q - 1, by omega⟩ := by
        have h := (huwF' ⟨p' % n, Nat.mod_lt _ (by omega)⟩).1
        rw [h]; congr 1; apply Fin.ext; dsimp [p']
        split_ifs with hq
        · rw [hq, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
        · rw [Nat.mod_eq_of_lt (by omega : n + 1 - q < n),
            show n - (n + 1 - q) = q - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      let S'_verts := P₁.verts.dropLast ++ [uF ⟨q - 1, by omega⟩]
      have hS'_ne : S'_verts ≠ [] := by simp [S'_verts]
      have hS'_nd : S'_verts.Nodup := List.nodup_append.mpr
        ⟨P₁.hnodup.sublist (List.dropLast_sublist _), List.nodup_singleton _,
         fun a ha b hb heq ↦ hP1_dl a ha ⟨q - 1, by omega⟩ (heq.trans (List.mem_singleton.mp hb))⟩
      have hS'_step : ∀ (k : ℕ) (hk : k + 1 < S'_verts.length), H.adj (S'_verts[k]'(by omega)) (pm' (S'_verts[k + 1]'hk)) := by
        intro k hk
        by_cases hk1 : k + 1 < P₁.verts.dropLast.length
        · have ha : S'_verts[k]'(by omega) = P₁.verts[k]'(by rw [List.length_dropLast] at hk1; omega) := by
            dsimp only [S'_verts]; rw [List.getElem_append_left (by omega), List.getElem_dropLast]
          have hb : S'_verts[k + 1]'hk = P₁.verts[k + 1]'(by rw [List.length_dropLast] at hk1; omega) := by
            dsimp only [S'_verts]; rw [List.getElem_append_left hk1, List.getElem_dropLast]
          have hmem : P₁.verts[k + 1]'(by rw [List.length_dropLast] at hk1; omega) ∈ P₁.verts.dropLast := by
            have := List.getElem_mem hk1; rwa [List.getElem_dropLast] at this
          rw [ha, hb, hpm'_O _ (hP1_dl _ hmem)]
          exact P₁.hstep k (by rw [List.length_dropLast] at hk1; omega)
        · have hk_eq : k = P₁.verts.length - 2 := by simp [S'_verts] at hk hk1; omega
          have hP1_ge2 : 2 ≤ P₁.verts.length := by simp [S'_verts] at hk; omega
          have ha : S'_verts[k]'(by omega) = P₁.verts[P₁.verts.length - 2]'(by omega) := by
            dsimp only [S'_verts]; rw [List.getElem_append_left (by simp; omega), List.getElem_dropLast]; congr 1
          have hb : S'_verts[k + 1]'hk = uF ⟨q - 1, by omega⟩ := by
            dsimp only [S'_verts]; rw [List.getElem_append_right (by simp; omega)]
            have : k + 1 - P₁.verts.dropLast.length = 0 := by simp; omega
            simp [this]
          rw [ha, hb, hpm'_F ⟨q - 1, by omega⟩]
          have hmod : (⟨(q - 1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨q, by omega⟩ :=
            Fin.ext (by dsimp; rw [show q - 1 + 1 = q by omega, Nat.mod_eq_of_lt (by omega)])
          rw [hmod]; dsimp only [wF]; rw [← hpm_face ⟨q, by omega⟩, show ((M.φ^[2 * q]) d₀).1.1.1 = P₁.last from hP1l.symm]
          have hstep := P₁.hstep (P₁.verts.length - 2) (by omega)
          have hlast_eq : P₁.verts[P₁.verts.length - 2 + 1]'(by omega) = P₁.last := by
            rw [DirPath.last, List.getLast_eq_getElem]; congr 1; omega
          rwa [hlast_eq] at hstep
      let S' : DirPath H pm' := ⟨S'_verts, hS'_ne, hS'_nd, hS'_step⟩
      have hS'_dl : S'.verts.dropLast = P₁.verts.dropLast := by
        dsimp [S', S'_verts]; exact List.dropLast_concat
      have hS'_head : G.adj u₂ (pm' S'.head).1.1 := by
        by_cases hP1_1 : P₁.verts.length ≤ 1
        · have hdl0 : P₁.verts.dropLast = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_dropLast]; omega)
          have hS'h : S'.head = uF ⟨q - 1, by omega⟩ := by
            rw [DirPath.head, List.head_eq_getElem_zero]; simp [S', S'_verts, hdl0]
          rw [hS'h, hpm'_F ⟨q - 1, by omega⟩]
          have hmod : (⟨(q - 1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨q, by omega⟩ :=
            Fin.ext (by dsimp; rw [show q - 1 + 1 = q by omega, Nat.mod_eq_of_lt (by omega)])
          rw [hmod]; dsimp only [wF]; rw [← hpm_face ⟨q, by omega⟩, show ((M.φ^[2 * q]) d₀).1.1.1 = P₁.last from hP1l.symm]
          have hhl : P₁.last = P₁.head := by
            rw [DirPath.head, DirPath.last, List.head_eq_getElem_zero, List.getLast_eq_getElem]
            congr 1; have := List.length_pos_of_ne_nil P₁.hne; omega
          rw [hhl, hP1h, pm.apply_symm_apply]; exact hx_i
        · have hS'h : S'.head = P₁.head := by
            rw [DirPath.head, DirPath.head, List.head_eq_getElem_zero, List.head_eq_getElem_zero]
            dsimp [S', S'_verts]; rw [List.getElem_append_left (by simp; omega), List.getElem_dropLast]
          have hmem0 : P₁.head ∈ P₁.verts.dropLast := by
            have h0 : 0 < P₁.verts.dropLast.length := by rw [List.length_dropLast]; omega
            have := List.getElem_mem h0; rwa [List.getElem_dropLast, ← List.head_eq_getElem_zero P₁.hne] at this
          rw [hS'h, hpm'_O _ (hP1_dl _ hmem0)]
          rw [hP1h, pm.apply_symm_apply]; exact hx_i
      have hS'_last : S'.last = ((M'.φ^[2 * (p' % n)]) d₀').1.1.1 := by
        rw [hu_qm1, DirPath.last]; dsimp [S', S'_verts]; simp
      exact hbicBoth_case6_H36f_of_RS h5 hGbr hpf hadj hdegW hdegU hHbr M' F' n hn d₀' rfl hd₀'_dir
        hper' hmin' hx_eq' t' ht'2 ht'n hy_eq' hx_w1' hy_tm1' hy_t' pm' hpm' hpm'_face
        R' (by
          change G.adj u₂ (pm' R.head).1.1
          rw [hpm'_O _ (hR_notF R.head (List.head_mem R.hne)), hRh, hP2h, pm.apply_symm_apply]; exact hx_j)
        (by change G.adj R.last.1.1 w₂.1; rw [hRl, hR1l]; exact hy_l)
        (fun u hu r ↦ by rw [(huwF' r).1]; exact hR_notF u hu _)
        p' htp' hpn' S' hS'_head hS'_last
        (fun u hu r ↦ by rw [hS'_dl] at hu; rw [(huwF' r).1]; exact hP1_dl u hu _)
        (fun u hu huR ↦ by
          rw [hS'_dl] at hu
          rcases hR_sub u huR with h2 | h1
          · exact hP12_disj u hu h2
          · exact (hR1_suf_notP12 u h1).1 hu)
  · -- CASE 1: R₁.verts.tail is disjoint from P₁.verts.dropLast ∪ P₂.verts.dropLast!
    push Not at hinter
    by_cases hqs : q ≤ s₁
    · -- Subcase 1a: q ≤ s₁ → not_pfaffian_bicBoth_case6_R1_disj!
      have hu01 : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
      have hu12 : u₁ ≠ u₂ := hdegW.1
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
      have huC_ne : ∀ r : Fin n, 1 ≤ r.val → uC r ≠ u₀ ∧ uC r ≠ u₁ ∧ uC r ≠ u₂ := fun r hr ↦ by
        refine ⟨fun h ↦ (uF r).2 (Subtype.ext h), fun h ↦ ?_, (uF r).1.2⟩
        have : uF r = uF ⟨0, by omega⟩ := Subtype.ext (Subtype.ext (h.trans (congrArg (fun z ↦ z.1.1) hx_eq).symm))
        have := congrArg Fin.val (huF_inj this); dsimp at this; omega
      have hwC_ne : ∀ r : Fin n, r.val ≠ t → wC r ≠ w₀ ∧ wC r ≠ w₁.1 ∧ wC r ≠ w₂.1 := fun r hr ↦ by
        refine ⟨(wF r).1.2, fun h ↦ ?_, fun h ↦ (wF r).2 (Subtype.ext h)⟩
        have : wF r = wF ⟨t, htn⟩ := Subtype.ext (Subtype.ext (h.trans (congrArg (fun z ↦ z.1.1) hy_eq).symm))
        have := congrArg Fin.val (hwF_inj this); dsimp at this; omega
      let midF : List {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
        (List.finRange (s₁ - q + 1)).map (fun k ↦ uF ⟨q + k.val, by omega⟩)
      let A := P₁.verts.dropLast ++ midF ++ R₁.verts.tail
      have hmid_nd : midF.Nodup :=
        (List.nodup_finRange _).map (fun a b h ↦ Fin.ext (by have := congrArg Fin.val (huF_inj h); dsimp at this; omega))
      have hA_ne : A ≠ [] := by intro h0; have := congrArg List.length h0; simp [A, midF] at this
      have hA_nd : A.Nodup := by
        refine List.nodup_append.mpr ⟨List.nodup_append.mpr
          ⟨P₁.hnodup.sublist (List.dropLast_sublist _), hmid_nd, fun a ha b hb heq ↦ ?_⟩,
          R₁.hnodup.sublist (List.tail_sublist _), fun a ha b hb heq ↦ ?_⟩
        · rcases List.mem_map.mp hb with ⟨k, _, rfl⟩; exact hP1_dl a ha ⟨q + k.val, by omega⟩ heq
        · rcases List.mem_append.mp ha with h1 | h2
          · exact (hinter b hb).1 (heq ▸ h1)
          · rcases List.mem_map.mp h2 with ⟨k, _, rfl⟩; exact hR1_tail b hb ⟨q + k.val, by omega⟩ heq.symm
      obtain ⟨pmG, hpmG_u0, hpmG_u2, hpmG_A, hpmG_other⟩ := exists_pmG_augment_list pm A hA_ne hA_nd
      -- Verify A-membership and indices:
      have hmid_len : midF.length = s₁ - q + 1 := by simp [midF]
      have hP1dl_len : P₁.verts.dropLast.length = P₁.verts.length - 1 := List.length_dropLast
      have hR1t_len : R₁.verts.tail.length = R₁.verts.length - 1 := List.length_tail
      have hA_len : A.length = P₁.verts.dropLast.length + midF.length + R₁.verts.tail.length := by
        dsimp only [A]; rw [List.length_append, List.length_append]
      have hA_notF : ∀ r : Fin n, (r.val < q ∨ s₁ < r.val) → uF r ∉ A := fun r hr hmem ↦ by
        rcases List.mem_append.mp hmem with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · exact hP1_dl _ h1 r rfl
          · rcases List.mem_map.mp h2 with ⟨k, _, hk⟩
            have := congrArg Fin.val (huF_inj hk); dsimp at this; omega
        · exact hR1_tail _ h3 r rfl
      have hA_mid_idx : ∀ (r : Fin n) (_ : q ≤ r.val) (_ : r.val ≤ s₁),
          A[P₁.verts.dropLast.length + (r.val - q)]'(by simp [A, hmid_len]; omega) = uF r := fun r h1 h2 ↦ by
        dsimp only [A]
        rw [List.getElem_append_left (by simp [hmid_len]; omega), List.getElem_append_right (by omega)]
        simp only [Nat.add_sub_cancel_left, midF, List.getElem_map, List.getElem_finRange]
        congr 1; exact Fin.ext (by dsimp; omega)
      -- Verify hpmG : ∀ u, G.adj u (pmG u):
      have hpmG : ∀ u, G.adj u (pmG u) := fun u ↦ by
        by_cases h0 : u = u₀
        · rw [h0, hpmG_u0]; exact hadj
        · by_cases h2 : u = u₂
          · rw [h2, hpmG_u2]
            by_cases hP1_1 : P₁.verts.length ≤ 1
            · have hdl0 : P₁.verts.dropLast = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_dropLast]; omega)
              have hA0 : A[0]'(List.length_pos_of_ne_nil hA_ne) = uF ⟨q, by omega⟩ := by
                have := hA_mid_idx ⟨q, by omega⟩ le_rfl hqs
                simpa [hdl0] using this
              rw [hA0, show uF ⟨q, by omega⟩ = P₁.last from hP1l.symm]
              have hhl : P₁.last = P₁.head := by
                rw [DirPath.head, DirPath.last, List.head_eq_getElem_zero, List.getLast_eq_getElem]
                congr 1; have := List.length_pos_of_ne_nil P₁.hne; omega
              rw [hhl, hP1h, pm.apply_symm_apply]; exact hx_i
            · have hA0 : A[0]'(List.length_pos_of_ne_nil hA_ne) = P₁.head := by
                dsimp only [A]; rw [List.getElem_append_left (by rw [List.length_append]; omega),
                  List.getElem_append_left (by omega), List.getElem_dropLast, DirPath.head, List.head_eq_getElem_zero]
              rw [hA0, hP1h, pm.apply_symm_apply]; exact hx_i
          · let uH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u, h2⟩, fun h ↦ h0 (congrArg Subtype.val h)⟩
            by_cases hmem : uH ∈ A
            · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
              rw [show u = (A[k]'hk).1.1 from congrArg (fun z ↦ z.1.1) hkeq.symm, hpmG_A k hk]
              split_ifs with hk1
              · -- Step from A[k] to pm (A[k+1]): neither is x or y!
                have hne_x : A[k]'hk ≠ x := fun hx ↦
                  hA_notF ⟨0, by omega⟩ (Or.inl (by dsimp; omega)) (hx0_eq.symm ▸ hx ▸ List.getElem_mem hk)
                have hne_y : pm (A[k + 1]'hk1) ≠ y := fun hy ↦ by
                  have heq_t : uF ⟨t, htn⟩ = A[k + 1]'hk1 :=
                    pm.injective ((hpm_face ⟨t, htn⟩).trans (hyt_eq.trans hy.symm))
                  exact hA_notF ⟨t, htn⟩ (Or.inr (by dsimp; omega)) (heq_t.symm ▸ List.getElem_mem hk1)
                refine hG_adj_of_H (A[k]'hk) (pm (A[k + 1]'hk1)) hne_x hne_y ?_
                -- Check H.adj (A[k]) (pm (A[k+1])) across the 3 segments of A!
                by_cases hs1' : k + 1 < P₁.verts.dropLast.length
                · have ha : A[k]'hk = P₁.verts[k]'(by omega) := by
                    dsimp only [A]; rw [List.getElem_append_left (by rw [List.length_append]; omega), List.getElem_append_left (by omega), List.getElem_dropLast]
                  have hb : A[k + 1]'hk1 = P₁.verts[k + 1]'(by omega) := by
                    dsimp only [A]; rw [List.getElem_append_left (by rw [List.length_append]; omega), List.getElem_append_left hs1', List.getElem_dropLast]
                  rw [ha, hb]; exact P₁.hstep k (by omega)
                · by_cases hs2' : k < P₁.verts.dropLast.length
                  · have ha : A[k]'hk = P₁.verts[P₁.verts.length - 2]'(by omega) := by
                      dsimp only [A]; rw [List.getElem_append_left (by rw [List.length_append]; omega), List.getElem_append_left hs2', List.getElem_dropLast]
                      congr 1; omega
                    have hb : A[k + 1]'hk1 = P₁.last := by
                      rw [hP1l]; have := hA_mid_idx ⟨q, by omega⟩ le_rfl hqs
                      have hk_eq : k + 1 = P₁.verts.dropLast.length + (q - q) := by omega
                      simpa [hk_eq] using this
                    rw [ha, hb]
                    have hstep := P₁.hstep (P₁.verts.length - 2) (by rw [List.length_dropLast] at hs2'; omega)
                    have hlast_eq : P₁.verts[P₁.verts.length - 2 + 1]'(by rw [List.length_dropLast] at hs2'; omega) = P₁.last := by
                      rw [DirPath.last, List.getLast_eq_getElem]; congr 1; rw [List.length_dropLast] at hs2'; omega
                    rwa [hlast_eq] at hstep
                  · by_cases hs3' : k + 1 < P₁.verts.dropLast.length + midF.length
                    · let r : Fin n := ⟨q + (k - P₁.verts.dropLast.length), by omega⟩
                      have ha : A[k]'hk = uF r := by
                        have := hA_mid_idx r (by dsimp [r]; omega) (by dsimp [r]; omega)
                        rw [← this]; congr 1; dsimp [r]; omega
                      have hb : A[k + 1]'hk1 = uF ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
                        have hmod : (r.val + 1) % n = r.val + 1 := Nat.mod_eq_of_lt (by dsimp [r]; omega)
                        have := hA_mid_idx ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ (by dsimp; rw [hmod]; dsimp [r]; omega) (by dsimp; rw [hmod]; dsimp [r]; omega)
                        rw [← this]; congr 1; dsimp; rw [hmod]; dsimp [r]; omega
                      rw [ha, hb, hpm_face]; exact hadj_F_next r
                    · by_cases hs4' : k < P₁.verts.dropLast.length + midF.length
                      · have ha : A[k]'hk = R₁.verts[0]'(List.length_pos_of_ne_nil R₁.hne) := by
                          have h0 : R₁.verts[0]'(List.length_pos_of_ne_nil R₁.hne) = R₁.head := (List.head_eq_getElem_zero R₁.hne).symm
                          rw [h0, hR1h]
                          have := hA_mid_idx ⟨s₁, by omega⟩ hqs le_rfl
                          have hk_eq : k = P₁.verts.dropLast.length + (s₁ - q) := by omega
                          simpa [hk_eq] using this
                        have hb : A[k + 1]'hk1 = R₁.verts[1]'(by omega) := by
                          dsimp only [A]; rw [List.getElem_append_right (by rw [List.length_append]; omega)]
                          have h0 : k + 1 - (P₁.verts.dropLast ++ midF).length = 0 := by rw [List.length_append]; omega
                          simp only [h0, List.getElem_tail]
                        rw [ha, hb]; exact R₁.hstep 0 (by omega)
                      · have ha : A[k]'hk = R₁.verts[k - (P₁.verts.dropLast.length + midF.length) + 1]'(by omega) := by
                          dsimp only [A]; rw [List.getElem_append_right (by rw [List.length_append]; omega)]
                          rw [List.getElem_tail]; congr 1; rw [List.length_append]
                        have hb : A[k + 1]'hk1 = R₁.verts[k - (P₁.verts.dropLast.length + midF.length) + 2]'(by omega) := by
                          dsimp only [A]; rw [List.getElem_append_right (by rw [List.length_append]; omega)]
                          rw [List.getElem_tail]; congr 1; rw [List.length_append]; omega
                        rw [ha, hb]; exact R₁.hstep _ (by omega)
              · -- Last element of A is R₁.last → G.adj R₁.last w₂!
                have hAlast : A[k]'hk = R₁.last := by
                  have hk_last : k = A.length - 1 := by omega
                  by_cases hR1_1 : R₁.verts.length ≤ 1
                  · have htail0 : R₁.verts.tail = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_tail]; omega)
                    have hhl : R₁.last = R₁.head := by
                      rw [DirPath.head, DirPath.last, List.head_eq_getElem_zero, List.getLast_eq_getElem]
                      congr 1; have := List.length_pos_of_ne_nil R₁.hne; omega
                    rw [hhl, hR1h]
                    have := hA_mid_idx ⟨s₁, by omega⟩ hqs le_rfl
                    have hk_eq : k = P₁.verts.dropLast.length + (s₁ - q) := by
                      have htl0 : R₁.verts.tail.length = 0 := by rw [htail0]; rfl
                      omega
                    simpa [hk_eq] using this
                  · dsimp only [A]; rw [List.getElem_append_right (by rw [List.length_append]; omega)]
                    rw [List.getElem_tail, DirPath.last, List.getLast_eq_getElem]; congr 1; rw [List.length_append]; omega
                rw [hAlast, hR1l]; exact hy_l
            · rw [show u = uH.1.1 from rfl, hpmG_other uH hmem]
              by_cases hux : uH = x
              · rw [hux, ← hx0_eq, hpm_face ⟨0, by omega⟩, hx0_eq]
                exact hx_w0
              · by_cases huy : pm uH = y
                · have hu_t : uH = uF ⟨t, htn⟩ := pm.injective (huy.trans (hyt_eq.symm.trans (hpm_face ⟨t, htn⟩).symm))
                  rw [hu_t, hpm_face ⟨t, htn⟩, hy_eq]; exact hy_t
                · exact hG_adj_of_H uH (pm uH) hux huy (hpm uH)
      -- Now construct M2_L1, L₂, R1_rev and invoke not_pfaffian_bicBoth_case6_R1_disj!
      let M2_L1 : List U := P₁.verts.dropLast.map (fun u ↦ u.1.1)
      let L₂ : List U := P₂.verts.dropLast.map (fun u ↦ u.1.1)
      let R1_rev : List U := (uF ⟨s₁, by omega⟩ :: R₁.verts.tail).reverse.map (fun u ↦ u.1.1)
      have hM2 : MatchedChain G pmG u₂ (wC ⟨q, by omega⟩) M2_L1 := by
        have hlen : M2_L1.length = P₁.verts.dropLast.length := by simp [M2_L1]
        refine ⟨(P₁.hnodup.sublist (List.dropLast_sublist _)).map (fun a b h ↦ Subtype.ext (Subtype.ext h)), ?_, ?_, ?_, ?_⟩
        · intro h0
          have hdl0 : P₁.verts.dropLast = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hA0 : A[0]'(List.length_pos_of_ne_nil hA_ne) = uF ⟨q, by omega⟩ := by
            have := hA_mid_idx ⟨q, by omega⟩ le_rfl hqs; simpa [hdl0] using this
          rw [hpmG_u2, hA0, hpm_face ⟨q, by omega⟩]
        · intro hpos
          have h0 : M2_L1[0]'hpos = (A[0]'(List.length_pos_of_ne_nil hA_ne)).1.1 := by
            simp only [M2_L1, List.getElem_map]
            dsimp only [A]; rw [List.getElem_append_left (by rw [List.length_append]; omega), List.getElem_append_left (by omega)]
          rw [h0, hpmG_u2]
          have hA0 : A[0]'(List.length_pos_of_ne_nil hA_ne) = P₁.verts[0]'(List.length_pos_of_ne_nil P₁.hne) := by
            dsimp only [A]; rw [List.getElem_append_left (by rw [List.length_append]; omega), List.getElem_append_left (by omega), List.getElem_dropLast]
          have hne_x : A[0]'(List.length_pos_of_ne_nil hA_ne) ≠ x := fun h ↦
            hA_notF ⟨0, by omega⟩ (Or.inl (by dsimp; omega)) (hx0_eq.symm ▸ h ▸ List.getElem_mem _)
          have hne_y : pm (A[0]'(List.length_pos_of_ne_nil hA_ne)) ≠ y := fun h ↦ by
            have heq_t : uF ⟨t, htn⟩ = A[0]'(List.length_pos_of_ne_nil hA_ne) :=
              pm.injective ((hpm_face ⟨t, htn⟩).trans (hyt_eq.trans h.symm))
            exact hA_notF ⟨t, htn⟩ (Or.inr (by dsimp; omega)) (heq_t.symm ▸ List.getElem_mem _)
          exact hG_adj_of_H _ _ hne_x hne_y (hpm _)
        · intro k hk
          have hk' : k + 1 < P₁.verts.dropLast.length := by omega
          have ha : M2_L1[k]'(by omega) = (A[k]'(by omega)).1.1 := by
            simp only [M2_L1, List.getElem_map]; dsimp only [A]
            rw [List.getElem_append_left (by rw [List.length_append]; omega), List.getElem_append_left (by omega)]
          have hb : M2_L1[k + 1]'hk = (A[k + 1]'(by omega)).1.1 := by
            simp only [M2_L1, List.getElem_map]; dsimp only [A]
            rw [List.getElem_append_left (by rw [List.length_append]; omega), List.getElem_append_left hk']
          rw [ha, hb, hpmG_A k (by omega), dif_pos (by omega)]
          have hne_x : A[k + 1]'(by omega) ≠ x := fun h ↦
            hA_notF ⟨0, by omega⟩ (Or.inl (by dsimp; omega)) (hx0_eq.symm ▸ h ▸ List.getElem_mem _)
          have hne_y : pm (A[k + 1]'(by omega)) ≠ y := fun h ↦ by
            have heq_t : uF ⟨t, htn⟩ = A[k + 1]'(by omega) :=
              pm.injective ((hpm_face ⟨t, htn⟩).trans (hyt_eq.trans h.symm))
            exact hA_notF ⟨t, htn⟩ (Or.inr (by dsimp; omega)) (heq_t.symm ▸ List.getElem_mem _)
          exact hG_adj_of_H _ _ hne_x hne_y (hpm _)
        · intro hpos
          have hlast : M2_L1[M2_L1.length - 1]'(by omega) = (A[P₁.verts.dropLast.length - 1]'(by omega)).1.1 := by
            simp only [M2_L1, List.getElem_map]; dsimp only [A]
            rw [List.getElem_append_left (by rw [List.length_append]; omega), List.getElem_append_left (by omega)]
            exact congrArg (fun z : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ z.1.1) (by congr 1; simp [M2_L1])
          rw [hlast, hpmG_A (P₁.verts.dropLast.length - 1) (by omega), dif_pos (by omega)]
          have hnext : A[P₁.verts.dropLast.length - 1 + 1]'(by omega) = uF ⟨q, by omega⟩ := by
            have := hA_mid_idx ⟨q, by omega⟩ le_rfl hqs
            convert this using 2; dsimp; omega
          rw [hnext, hpm_face ⟨q, by omega⟩]
      have hP2_notA : ∀ u ∈ P₂.verts.dropLast, u ∉ A := fun u hu hmem ↦ by
        rcases List.mem_append.mp hmem with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · exact hP12_disj u h1 hu
          · rcases List.mem_map.mp h2 with ⟨k, _, heq⟩; exact hP2_dl u hu ⟨q + k.val, by omega⟩ heq.symm
        · exact (hinter u h3).2 hu
      have hL₂ : AltChain G pmG u₂ (wC ⟨p % n, Nat.mod_lt _ (by omega)⟩) L₂ := by
        by_cases hP2_1 : P₂.verts.length ≤ 1
        · have hdl0 : P₂.verts.dropLast = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_dropLast]; omega)
          have hL20 : L₂ = [] := by dsimp [L₂]; rw [hdl0]; rfl
          rw [hL20]
          refine ⟨List.nodup_nil, fun _ ↦ ?_, fun h ↦ False.elim (by simp at h),
            fun _ hk ↦ False.elim (by simp at hk), fun h ↦ False.elim (by simp at h)⟩
          have hhl : P₂.head = P₂.last := by
            rw [DirPath.head, DirPath.last, List.head_eq_getElem_zero, List.getLast_eq_getElem]
            congr 1; have := List.length_pos_of_ne_nil P₂.hne; omega
          have hwj : (pm P₂.head).1.1 = wC ⟨p % n, Nat.mod_lt _ (by omega)⟩ := by
            rw [hhl, hP2l, hpm_face]
          rw [hP2h, pm.apply_symm_apply] at hwj
          rw [← hwj]; exact hx_j
        · exact dirPath_to_altChain_bicBoth hdegW hdegU u₂ (wC ⟨p % n, Nat.mod_lt _ (by omega)⟩) P₂ (by omega)
            (fun u hu ↦ ⟨fun h ↦ hP2_dl u hu ⟨0, by omega⟩ (h.trans hx0_eq.symm),
              fun h ↦ hP2_dl u hu ⟨t, htn⟩ (pm.injective (h.trans (hyt_eq.symm.trans (hpm_face ⟨t, htn⟩).symm)))⟩)
            (fun u hu ↦ hpmG_other u (hP2_notA u hu))
            (by rw [hP2h, pm.apply_symm_apply]; exact hx_j)
            (by rw [hP2l, hpm_face])
            (by
              rw [hP2l, hpm_face]
              intro h; have he := congrArg Fin.val (hwF_inj (h.trans hyt_eq.symm)); dsimp at he
              by_cases hpn' : p < n
              · rw [Nat.mod_eq_of_lt hpn'] at he; omega
              · rw [show p = n from by omega, Nat.mod_self] at he; omega)
      have hR1_rev : AltChain G pmG u₀ (wC ⟨s₁, by omega⟩) R1_rev := by
        have hlen : R1_rev.length = R₁.verts.tail.length + 1 := by simp [R1_rev]
        have hA_off : P₁.verts.dropLast.length + midF.length - 1 + R1_rev.length = A.length := by
          simp [A, hmid_len, hlen]; omega
        have hget : ∀ (k : ℕ) (hk : k < R1_rev.length),
            R1_rev[k]'hk = (A[A.length - 1 - k]'(by omega)).1.1 := fun k hk ↦ by
          simp only [R1_rev, List.getElem_map, List.getElem_reverse, List.length_cons]
          by_cases hlast : R₁.verts.tail.length - k = 0
          · have hk_eq : k = R₁.verts.tail.length := by omega
            have hidx_eq : R₁.verts.tail.length + 1 - 1 - k = 0 := by omega
            simp only [hidx_eq, List.getElem_cons_zero]
            have hmid := hA_mid_idx ⟨s₁, by omega⟩ hqs le_rfl
            have ha_eq : A.length - 1 - k = P₁.verts.dropLast.length + (s₁ - q) := by omega
            exact congrArg (fun z : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ z.1.1) (by simpa [ha_eq] using hmid.symm)
          · have hpos : 0 < R₁.verts.tail.length - k := by omega
            have hidx_eq : R₁.verts.tail.length + 1 - 1 - k = (R₁.verts.tail.length - k - 1) + 1 := by omega
            simp only [hidx_eq, List.getElem_cons_succ]
            dsimp only [A]
            rw [List.getElem_append_right (by rw [List.length_append]; rw [List.length_append, List.length_append]; omega)]
            exact congrArg (fun z : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ z.1.1) (by congr 1; rw [List.length_append, List.length_append]; omega)
        have hnd : (uF ⟨s₁, by omega⟩ :: R₁.verts.tail).Nodup :=
          List.nodup_cons.mpr ⟨fun h ↦ hR1_tail _ h ⟨s₁, by omega⟩ rfl, R₁.hnodup.sublist (List.tail_sublist _)⟩
        refine ⟨(List.nodup_reverse.mpr hnd).map (fun a b h ↦ Subtype.ext (Subtype.ext h)),
          fun h0 ↦ False.elim (by omega), ?_, ?_, ?_⟩
        · intro hpos
          rw [hget 0 hpos]; simp only [Nat.sub_zero]
          rw [hpmG_A (A.length - 1) (by omega), dif_neg (by omega)]; exact hadj02
        · intro k hk
          rw [hget k (by omega), hget (k + 1) hk, hpmG_A (A.length - 1 - (k + 1)) (by omega), dif_pos (by omega)]
          have hidx_eq : A.length - 1 - (k + 1) + 1 = A.length - 1 - k := by omega
          have hget_eq : A[A.length - 1 - (k + 1) + 1]'(by omega) = A[A.length - 1 - k]'(by omega) := by congr 1
          rw [hget_eq]
          have hne_x : A[A.length - 1 - k]'(by omega) ≠ x := fun h ↦
            hA_notF ⟨0, by omega⟩ (Or.inl (by dsimp; omega)) (hx0_eq.symm ▸ h ▸ List.getElem_mem _)
          have hne_y : pm (A[A.length - 1 - k]'(by omega)) ≠ y := fun h ↦ by
            have heq_t : uF ⟨t, htn⟩ = A[A.length - 1 - k]'(by omega) :=
              pm.injective ((hpm_face ⟨t, htn⟩).trans (hyt_eq.trans h.symm))
            exact hA_notF ⟨t, htn⟩ (Or.inr (by dsimp; omega)) (heq_t.symm ▸ List.getElem_mem _)
          exact hG_adj_of_H _ _ hne_x hne_y (hpm _)
        · intro hpos
          have hlast : R1_rev[R1_rev.length - 1]'(by omega) = (uF ⟨s₁, by omega⟩).1.1 := by
            simp only [R1_rev, List.getElem_map, List.getElem_reverse, List.length_cons, List.length_map, List.length_reverse]
            have : R₁.verts.tail.length + 1 - 1 - (R₁.verts.tail.length + 1 - 1) = 0 := Nat.sub_self _
            simp [this]
          rw [hlast]
          have h := hpm (uF ⟨s₁, by omega⟩); rw [hpm_face] at h
          exact hG_adj_of_H (uF ⟨s₁, by omega⟩) (wF ⟨s₁, by omega⟩)
            (fun h' ↦ by have := congrArg Fin.val (huF_inj (h'.trans hx0_eq.symm)); dsimp at this; omega)
            (fun h' ↦ by have := congrArg Fin.val (hwF_inj (h'.trans hyt_eq.symm)); dsimp at this; omega) h
      -- Invoke not_pfaffian_bicBoth_case6_R1_disj!
      refine not_pfaffian_bicBoth_case6_R1_disj hpf u₀ u₁ u₂ w₀ w₁.1 w₂.1 hu01 hu₀ hu12 hadj10 hadj20 hadj01 hadj02
        n hn t ht2 htn uC wC hx_w1 huC_inj hwC_inj huC_ne hwC_ne q s₁ p hq1 hqs hs1_lt htp hpn
        pmG hpmG hpmG_u0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ M2_L1 L₂ R1_rev hM2 hL₂ hR1_rev ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · -- hpm1: pmG u₁ = wC 0
        have hu1 : u₁ = (uF ⟨0, by omega⟩).1.1 := (congrArg (fun z ↦ z.1.1) hx_eq).symm
        rw [hu1, hpmG_other (uF ⟨0, by omega⟩) (hA_notF ⟨0, by omega⟩ (Or.inl (by dsimp; omega))), hpm_face]
      · -- hpmQ_lo
        intro r hr1 hrq
        rw [show uC r = (uF r).1.1 from rfl, hpmG_other (uF r) (hA_notF r (Or.inl hrq)), hpm_face]
      · -- hpmQ_mid
        intro r hrq hrs
        have hidx := hA_mid_idx r hrq (by omega)
        rw [show uC r = (uF r).1.1 from rfl, ← hidx, hpmG_A _ (by simp [A, hmid_len]; omega),
          dif_pos (by simp [A, hmid_len]; omega)]
        have hnext : A[P₁.verts.dropLast.length + (r.val - q) + 1]'(by simp [A, hmid_len]; omega) = uF ⟨r.val + 1, by omega⟩ := by
          have := hA_mid_idx ⟨r.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          rw [← this]; congr 1; dsimp; omega
        rw [hnext, hpm_face]
      · -- hpmT
        rw [show uC ⟨t, htn⟩ = (uF ⟨t, htn⟩).1.1 from rfl,
          hpmG_other (uF ⟨t, htn⟩) (hA_notF ⟨t, htn⟩ (Or.inr (by dsimp; omega))), hpm_face]
        exact congrArg (fun z ↦ z.1.1) hy_eq
      · -- hpmP
        intro r hrt
        rw [show uC r = (uF r).1.1 from rfl, hpmG_other (uF r) (hA_notF r (Or.inr (by omega))), hpm_face]
      · -- hadjQ_lo
        intro r hr1 hrq
        have h := hadj_F_next r
        have hmod : (⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨r.val + 1, by omega⟩ :=
          Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by omega))
        rw [hmod] at h
        exact hG_adj_of_H (uF r) (wF ⟨r.val + 1, by omega⟩)
          (fun h' ↦ by have := congrArg Fin.val (huF_inj (h'.trans hx0_eq.symm)); dsimp at this; omega)
          (fun h' ↦ by have := congrArg Fin.val (hwF_inj (h'.trans hyt_eq.symm)); dsimp at this; omega) h
      · -- hadjQ_mid
        intro r hrq hrs
        have h := hpm (uF r); rw [hpm_face r] at h
        exact hG_adj_of_H (uF r) (wF r)
          (fun h' ↦ by have := congrArg Fin.val (huF_inj (h'.trans hx0_eq.symm)); dsimp at this; omega)
          (fun h' ↦ by have := congrArg Fin.val (hwF_inj (h'.trans hyt_eq.symm)); dsimp at this; omega) h
      · -- hadjP
        intro r hrt
        have h := hadj_F_next r
        exact hG_adj_of_H (uF r) (wF ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩)
          (fun h' ↦ by have := congrArg Fin.val (huF_inj (h'.trans hx0_eq.symm)); dsimp at this; omega)
          (fun h' ↦ by
            have he := congrArg Fin.val (hwF_inj (h'.trans hyt_eq.symm)); dsimp at he
            by_cases hr1 : r.val + 1 < n
            · rw [Nat.mod_eq_of_lt hr1] at he; omega
            · rw [show r.val + 1 = n from by omega, Nat.mod_self] at he; omega) h
      · -- hM2_ne
        intro v hv; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
        exact ⟨fun h ↦ u.2 (Subtype.ext h),
          fun h ↦ hP1_dl u hu ⟨0, by omega⟩ (Subtype.ext (Subtype.ext (h.trans (congrArg (fun z ↦ z.1.1) hx_eq).symm))), u.1.2⟩
      · -- hL₂_ne
        intro v hv; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
        exact ⟨fun h ↦ u.2 (Subtype.ext h),
          fun h ↦ hP2_dl u hu ⟨0, by omega⟩ (Subtype.ext (Subtype.ext (h.trans (congrArg (fun z ↦ z.1.1) hx_eq).symm))), u.1.2⟩
      · -- hR1_ne
        intro v hv; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
        have hu' := List.mem_reverse.mp hu
        refine ⟨fun h ↦ u.2 (Subtype.ext h), fun h ↦ ?_, u.1.2⟩
        rcases List.mem_cons.mp hu' with rfl | ht
        · have he : uF ⟨s₁, by omega⟩ = uF ⟨0, by omega⟩ := Subtype.ext (Subtype.ext (h.trans (congrArg (fun z ↦ z.1.1) hx_eq).symm))
          have := congrArg Fin.val (huF_inj he); dsimp at this; omega
        · exact hR1_tail u ht ⟨0, by omega⟩ (Subtype.ext (Subtype.ext (h.trans (congrArg (fun z ↦ z.1.1) hx_eq).symm)))
      · -- hM2_notC
        intro v hv r _ h; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
        exact hP1_dl u hu r (Subtype.ext (Subtype.ext h))
      · -- hL₂_notC
        intro v hv r _ h; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
        exact hP2_dl u hu r (Subtype.ext (Subtype.ext h))
      · -- hR1_notC
        intro v hv r _ hne h; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
        rcases List.mem_cons.mp (List.mem_reverse.mp hu) with rfl | ht
        · exact hne (congrArg Fin.val (huF_inj (Subtype.ext (Subtype.ext h)))).symm
        · exact hR1_tail u ht r (Subtype.ext (Subtype.ext h))
      · -- hM2L2_disj
        intro v hv1 hv2
        rcases List.mem_map.mp hv1 with ⟨u1, hu1, rfl⟩
        rcases List.mem_map.mp hv2 with ⟨u2, hu2, heq⟩
        exact hP12_disj u2 (Subtype.ext (Subtype.ext heq) ▸ hu1) hu2
      · -- hM2R1_disj
        intro v hv1 hv2
        rcases List.mem_map.mp hv1 with ⟨u1, hu1, rfl⟩
        rcases List.mem_map.mp hv2 with ⟨u2, hu2, heq⟩
        have hu12 : u1 = u2 := Subtype.ext (Subtype.ext heq.symm)
        rcases List.mem_cons.mp (List.mem_reverse.mp hu2) with rfl | ht
        · exact hP1_dl u1 hu1 ⟨s₁, by omega⟩ hu12
        · exact (hinter u2 ht).1 (hu12 ▸ hu1)
      · -- hL2R1_disj
        intro v hv1 hv2
        rcases List.mem_map.mp hv1 with ⟨u1, hu1, rfl⟩
        rcases List.mem_map.mp hv2 with ⟨u2, hu2, heq⟩
        have hu12 : u1 = u2 := Subtype.ext (Subtype.ext heq.symm)
        rcases List.mem_cons.mp (List.mem_reverse.mp hu2) with rfl | ht
        · exact hP2_dl u1 hu1 ⟨s₁, by omega⟩ hu12
        · exact (hinter u2 ht).2 (hu12 ▸ hu1)
    · -- Subcase 1b: s₁ < q → crossing path / chord R₁ across P₁ ∪ F[1..2*q]!
      have hs1_q : s₁ < q := by omega
      refine no_cross_of_altPath_cycle M h2H F n hn d₀ hd₀_face hd₀_dir hper hmin pm hpm hpm_face
        q hq1 (by omega) P₁.verts.dropLast hP1_dl ?_ ?_ ?_ ?_
        s₁ t hs1 hs1_q (Or.inr ⟨hqt, htn⟩) R₁.verts.tail hR1_tail (fun u hu ↦ (hinter u hu).1) ?_ ?_ ?_ ?_
      · intro hnil
        have hP1_1 : P₁.verts.length = 1 := by
          have := congrArg List.length hnil; rw [List.length_dropLast, List.length_nil] at this
          have := List.length_pos_of_ne_nil P₁.hne; omega
        have hhl : P₁.head = P₁.last := by
          rw [DirPath.head, DirPath.last, List.head_eq_getElem_zero, List.getLast_eq_getElem]; congr 1; omega
        have h := hP1h_H; rw [hhl, hP1l, hpm_face] at h; rwa [show ((M.φ^[0]) d₀).1.1.1 = x from hx_eq]
      · intro hpos
        rw [List.getElem_dropLast, ← List.head_eq_getElem_zero P₁.hne]
        rwa [show ((M.φ^[0]) d₀).1.1.1 = x from hx_eq]
      · intro k hk
        rw [List.getElem_dropLast, List.getElem_dropLast]
        exact P₁.hstep k (by rw [List.length_dropLast] at hk; omega)
      · intro hpos
        rw [List.getElem_dropLast]
        have hlen : P₁.verts.dropLast.length - 1 = P₁.verts.length - 2 := by rw [List.length_dropLast]; omega
        have hstep := P₁.hstep (P₁.verts.length - 2) (by rw [List.length_dropLast] at hpos; omega)
        have hlast_eq : P₁.verts[P₁.verts.length - 2 + 1]'(by rw [List.length_dropLast] at hpos; omega) = P₁.last := by
          rw [DirPath.last, List.getLast_eq_getElem]; congr 1; rw [List.length_dropLast] at hpos; omega
        rw [hlast_eq, hP1l, hpm_face] at hstep
        convert hstep using 2
      · intro hnil
        have hR1_1 : R₁.verts.length = 1 := by
          have := congrArg List.length hnil; rw [List.length_tail, List.length_nil] at this
          have := List.length_pos_of_ne_nil R₁.hne; omega
        have hhl : R₁.last = R₁.head := by
          rw [DirPath.head, DirPath.last, List.head_eq_getElem_zero, List.getLast_eq_getElem]; congr 1; omega
        have h := hR1l_H; rw [hhl, hR1h] at h; rwa [hy_eq]
      · intro hpos
        rw [List.getElem_tail]
        have hstep := R₁.hstep 0 (by rw [List.length_tail] at hpos; omega)
        have h0 : R₁.verts[0]'(List.length_pos_of_ne_nil R₁.hne) = R₁.head := (List.head_eq_getElem_zero R₁.hne).symm
        rw [h0, hR1h] at hstep; exact hstep
      · intro k hk
        rw [List.getElem_tail, List.getElem_tail]
        exact R₁.hstep (k + 1) (by rw [List.length_tail] at hk; omega)
      · intro hpos
        rw [List.getElem_tail]
        have hR1_pos := List.length_pos_of_ne_nil R₁.hne
        have hlast_eq : R₁.verts[R₁.verts.tail.length - 1 + 1]'(by rw [List.length_tail] at hpos ⊢; omega) = R₁.last := by
          rw [DirPath.last, List.getLast_eq_getElem]; congr 1
          rw [List.length_tail] at hpos ⊢; omega
        rw [hlast_eq, hy_eq]; exact hR1l_H

end Case6Final

end MathLean.Erdos151.D5.BicBoth

-- === Merged from hbicBoth_caseB_case6_assemble.lean ===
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

section Case6Assemble

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-! ### Part 1: Minimal orbit period & inCyclicArc helpers -/

private lemma exists_min_period {α : Type*} [Fintype α] [DecidableEq α]
    (f : Equiv.Perm α) (x : α) :
    ∃ p : ℕ, 0 < p ∧ (f^[p]) x = x ∧ ∀ r, 0 < r → r < p → (f^[r]) x ≠ x := by
  have hex : ∃ n : ℕ, 0 < n ∧ (f^[n]) x = x := by
    obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ (f^[n]) x)
    wlog hlt : a < b generalizing a b
    · exact this b a hne.symm hab.symm (by omega)
    refine ⟨b - a, by omega, ?_⟩
    apply (f ^ a).injective
    change (f^[a]) ((f^[b - a]) x) = (f^[a]) x
    rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]
    exact hab.symm
  classical
  let p := Nat.find hex
  have hp := Nat.find_spec hex
  refine ⟨p, hp.1, hp.2, fun r hr0 hrp hr ↦ Nat.find_min hex hrp ⟨hr0, hr⟩⟩

private lemma orbit_inj_of_min_period {α : Type*} (f : Equiv.Perm α) (x : α)
    {p : ℕ} (hmin : ∀ r, 0 < r → r < p → (f^[r]) x ≠ x)
    {a b : ℕ} (ha : a < p) (hb : b < p) (heq : (f^[a]) x = (f^[b]) x) : a = b := by
  by_contra hne
  wlog hlt : a < b generalizing a b
  · exact this hb ha heq.symm (Ne.symm hne) (by omega)
  apply hmin (b - a) (by omega) (by omega)
  apply (f ^ a).injective
  change (f^[a]) ((f^[b - a]) x) = (f^[a]) x
  rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]
  exact heq.symm

private lemma orbit_mod_eq {α : Type*} (f : Equiv.Perm α) (x : α)
    {p : ℕ} (hper : (f^[p]) x = x) (k : ℕ) :
    (f^[k]) x = (f^[k % p]) x := by
  have hmul : ∀ q : ℕ, (f^[p * q]) x = x := by
    intro q; induction q with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hper, ih]
  conv_lhs => rw [← Nat.div_add_mod k p, Nat.add_comm]
  rw [Function.iterate_add_apply, hmul]

private lemma inCyclicArc_of_orbit {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (d : α) {m : ℕ}
    (hper : (σ^[m]) d = d)
    (hmin : ∀ r, 0 < r → r < m → (σ^[r]) d ≠ d)
    {a b r : ℕ} (ha : a < m) (hb : b < m) (hr : r < m)
    (hab : a ≠ b)
    (hmem : (a < b ∧ a ≤ r ∧ r < b) ∨ (b < a ∧ (a ≤ r ∨ r < b))) :
    inCyclicArc σ ((σ^[a]) d) ((σ^[b]) d) ((σ^[r]) d) := by
  rcases hmem with ⟨hlt, har, hrb⟩ | ⟨hlt, hcase⟩
  · refine ⟨r - a, ?_, fun j hj heq ↦ ?_⟩
    · rw [← Function.iterate_add_apply, show r - a + a = r by omega]
    · rw [← Function.iterate_add_apply] at heq
      have := orbit_inj_of_min_period σ d hmin (by omega) hb heq
      omega
  · rcases hcase with har | hrb
    · refine ⟨r - a, ?_, fun j hj heq ↦ ?_⟩
      · rw [← Function.iterate_add_apply, show r - a + a = r by omega]
      · rw [← Function.iterate_add_apply] at heq
        have := orbit_inj_of_min_period σ d hmin (by omega) hb heq
        omega
    · refine ⟨m - a + r, ?_, fun j hj heq ↦ ?_⟩
      · rw [← Function.iterate_add_apply, show m - a + r + a = r + m by omega,
          Function.iterate_add_apply, hper]
      · rw [← Function.iterate_add_apply] at heq
        by_cases hja : j + a < m
        · have := orbit_inj_of_min_period σ d hmin hja hb heq
          omega
        · have hsub : (σ^[j + a]) d = (σ^[j + a - m]) d := by
            conv_lhs => rw [show j + a = (j + a - m) + m by omega]
            rw [Function.iterate_add_apply, hper]
          rw [hsub] at heq
          have hlt' : j + a - m < m := by omega
          have := orbit_inj_of_min_period σ d hmin hlt' hb heq
          omega

private lemma orbit_symm_eq {α : Type*} (σ : Equiv.Perm α) (d : α) {m : ℕ} (hm : 0 < m)
    (hper : (σ^[m]) d = d) {k : ℕ} (hk : k < m) :
    σ.symm ((σ^[k]) d) = (σ^[(if k = 0 then m - 1 else k - 1)]) d := by
  apply σ.injective
  rw [Equiv.apply_symm_apply]
  split_ifs with h0
  · subst h0
    rw [← Function.iterate_succ_apply' σ (m - 1) d, Nat.succ_eq_add_one,
      show m - 1 + 1 = m by omega, hper]
    rfl
  · rw [← Function.iterate_succ_apply' σ (k - 1) d, Nat.succ_eq_add_one,
      show k - 1 + 1 = k by omega]

/-! ### Part 2: Facial cycle & degree-≥-3 orbit extraction -/

private lemma card_neighbors_ge_three_of_isBrace {H : BipGraph U W}
    (hHbr : H.IsBrace) (h4 : 4 ≤ Fintype.card U) :
    (∀ u : U, 3 ≤ (Finset.univ.filter (fun w : W ↦ H.adj u w)).card) ∧
    (∀ w : W, 3 ≤ (Finset.univ.filter (fun u : U ↦ H.adj u w)).card) := by
  have hU : ∀ u : U, 3 ≤ (Finset.univ.filter (fun w : W ↦ H.adj u w)).card := fun u ↦ by
    have h := hHbr.2 {u} (Finset.singleton_nonempty u) (by rw [Finset.card_singleton]; omega)
    rw [Finset.card_singleton] at h
    have hsub : nbrU H {u} ⊆ Finset.univ.filter (fun w : W ↦ H.adj u w) := by
      intro w hw
      simp only [nbrU, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hw ⊢
      rcases hw with ⟨u', rfl, hadj⟩; exact hadj
    have hle : (nbrU H {u}).card ≤ (Finset.univ.filter (fun w : W ↦ H.adj u w)).card := Finset.card_le_card hsub
    dsimp only [nbrU] at hle; omega
  have hHbrD : H.dual.IsBrace := isBrace_dual hHbr
  have hW : ∀ w : W, 3 ≤ (Finset.univ.filter (fun u : U ↦ H.adj u w)).card := fun w ↦ by
    have h := hHbrD.2 {w} (Finset.singleton_nonempty w) (by rw [Finset.card_singleton, ← hHbr.1]; omega)
    rw [Finset.card_singleton] at h
    have hsub : nbrU H.dual {w} ⊆ Finset.univ.filter (fun u : U ↦ H.adj u w) := by
      intro u hu
      simp only [nbrU, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hu ⊢
      rcases hu with ⟨w', rfl, hadj⟩; exact hadj
    have hle : (nbrU H.dual {w}).card ≤ (Finset.univ.filter (fun u : U ↦ H.adj u w)).card := Finset.card_le_card hsub
    dsimp only [nbrU] at hle; omega
  exact ⟨hU, hW⟩

private lemma sigma_orbit_extract_U {H : BipGraph U W} (M : SphereBipMap H)
    (hHbr : H.IsBrace) (h4 : 4 ≤ Fintype.card U)
    (d : Dart H) (x : U) (htail : d.tail = Sum.inl x) :
    ∃ m : ℕ, 3 ≤ m ∧ (M.σ^[m]) d = d ∧
      (∀ r, 0 < r → r < m → (M.σ^[r]) d ≠ d) ∧
      (∀ d', d'.tail = Sum.inl x → ∃ r < m, (M.σ^[r]) d = d') := by
  obtain ⟨m, hm_pos, hper, hmin⟩ := exists_min_period M.σ d
  have hsurj : ∀ d' : Dart H, d'.tail = Sum.inl x → ∃ r < m, (M.σ^[r]) d = d' := by
    intro d' hd'
    obtain ⟨k, hk⟩ := M.σ_trans d d' (htail.trans hd'.symm)
    refine ⟨k % m, Nat.mod_lt k hm_pos, ?_⟩
    rw [← orbit_mod_eq M.σ d hper k, hk]
  have hm3 : 3 ≤ m := by
    have hdeg := (card_neighbors_ge_three_of_isBrace hHbr h4).1 x
    let f : {w : W // H.adj x w} → Fin m := fun ⟨w, hw⟩ ↦
      let d' : Dart H := ⟨((x, w), false), hw⟩
      ⟨Classical.choose (hsurj d' rfl), (Classical.choose_spec (hsurj d' rfl)).1⟩
    have hfinj : Function.Injective f := by
      intro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq
      have h1 := (Classical.choose_spec (hsurj ⟨((x, w₁), false), hw₁⟩ rfl)).2
      have h2 := (Classical.choose_spec (hsurj ⟨((x, w₂), false), hw₂⟩ rfl)).2
      have hval : Classical.choose (hsurj ⟨((x, w₁), false), hw₁⟩ rfl) =
          Classical.choose (hsurj ⟨((x, w₂), false), hw₂⟩ rfl) := congrArg Fin.val heq
      rw [hval] at h1
      have hd_eq : (⟨((x, w₁), false), hw₁⟩ : Dart H) = ⟨((x, w₂), false), hw₂⟩ := h1.symm.trans h2
      exact Subtype.ext (congrArg (fun z : Dart H ↦ z.1.1.2) hd_eq)
    have hcard : Fintype.card {w : W // H.adj x w} ≤ m := by
      simpa using Fintype.card_le_of_injective f hfinj
    have hcard_eq : Fintype.card {w : W // H.adj x w} = (Finset.univ.filter (fun w : W ↦ H.adj x w)).card := by
      rw [Fintype.card_subtype]
    omega
  exact ⟨m, hm3, hper, hmin, hsurj⟩

private lemma sigma_orbit_extract_W {H : BipGraph U W} (M : SphereBipMap H)
    (hHbr : H.IsBrace) (h4 : 4 ≤ Fintype.card U)
    (d : Dart H) (y : W) (htail : d.tail = Sum.inr y) :
    ∃ m : ℕ, 3 ≤ m ∧ (M.σ^[m]) d = d ∧
      (∀ r, 0 < r → r < m → (M.σ^[r]) d ≠ d) ∧
      (∀ d', d'.tail = Sum.inr y → ∃ r < m, (M.σ^[r]) d = d') := by
  obtain ⟨m, hm_pos, hper, hmin⟩ := exists_min_period M.σ d
  have hsurj : ∀ d' : Dart H, d'.tail = Sum.inr y → ∃ r < m, (M.σ^[r]) d = d' := by
    intro d' hd'
    obtain ⟨k, hk⟩ := M.σ_trans d d' (htail.trans hd'.symm)
    refine ⟨k % m, Nat.mod_lt k hm_pos, ?_⟩
    rw [← orbit_mod_eq M.σ d hper k, hk]
  have hm3 : 3 ≤ m := by
    have hdeg := (card_neighbors_ge_three_of_isBrace hHbr h4).2 y
    let f : {u : U // H.adj u y} → Fin m := fun ⟨u, hu⟩ ↦
      let d' : Dart H := ⟨((u, y), true), hu⟩
      ⟨Classical.choose (hsurj d' rfl), (Classical.choose_spec (hsurj d' rfl)).1⟩
    have hfinj : Function.Injective f := by
      intro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ heq
      have h1 := (Classical.choose_spec (hsurj ⟨((u₁, y), true), hu₁⟩ rfl)).2
      have h2 := (Classical.choose_spec (hsurj ⟨((u₂, y), true), hu₂⟩ rfl)).2
      have hval : Classical.choose (hsurj ⟨((u₁, y), true), hu₁⟩ rfl) =
          Classical.choose (hsurj ⟨((u₂, y), true), hu₂⟩ rfl) := congrArg Fin.val heq
      rw [hval] at h1
      have hd_eq : (⟨((u₁, y), true), hu₁⟩ : Dart H) = ⟨((u₂, y), true), hu₂⟩ := h1.symm.trans h2
      exact Subtype.ext (congrArg (fun z : Dart H ↦ z.1.1.1) hd_eq)
    have hcard : Fintype.card {u : U // H.adj u y} ≤ m := by
      simpa using Fintype.card_le_of_injective f hfinj
    have hcard_eq : Fintype.card {u : U // H.adj u y} = (Finset.univ.filter (fun u : U ↦ H.adj u y)).card := by
      rw [Fintype.card_subtype]
    omega
  exact ⟨m, hm3, hper, hmin, hsurj⟩

/-! ### Part 3: Symmetry transport (swapU, swapW, dual) for Case 6 killers -/

private def mapDartOfIso {H₁ : BipGraph U W} {U' W' : Type} [Fintype U'] [Fintype W']
    [DecidableEq U'] [DecidableEq W'] {H₂ : BipGraph U' W'} (e : BipGraph.Iso H₁ H₂) :
    Dart H₁ ≃ Dart H₂ where
  toFun d := ⟨((e.eU d.1.1.1, e.eW d.1.1.2), d.1.2), (e.map_adj _ _).mpr d.2⟩
  invFun d := ⟨((e.eU.symm d.1.1.1, e.eW.symm d.1.1.2), d.1.2), (e.map_adj _ _).mp (by simpa using d.2)⟩
  left_inv d := Subtype.ext (Prod.ext (Prod.ext (e.eU.symm_apply_apply _) (e.eW.symm_apply_apply _)) rfl)
  right_inv d := Subtype.ext (Prod.ext (Prod.ext (e.eU.apply_symm_apply _) (e.eW.apply_symm_apply _)) rfl)

private lemma mapDartOfIso_φ {H₁ : BipGraph U W} {U' W' : Type} [Fintype U'] [Fintype W']
    [DecidableEq U'] [DecidableEq W'] {H₂ : BipGraph U' W'}
    (e : BipGraph.Iso H₁ H₂) (M : SphereBipMap H₁) (d : Dart H₁) :
    (SphereBipMap.ofIso e M).φ (mapDartOfIso e d) = mapDartOfIso e (M.φ d) := by
  change (SphereBipMap.ofIso e M).σ (Dart.rev (mapDartOfIso e d)) = mapDartOfIso e (M.σ (Dart.rev d))
  apply Subtype.ext; apply Prod.ext <;> [apply Prod.ext; skip] <;> simp [SphereBipMap.ofIso, mapDartOfIso, Dart.rev]

private lemma mapDartOfIso_σ {H₁ : BipGraph U W} {U' W' : Type} [Fintype U'] [Fintype W']
    [DecidableEq U'] [DecidableEq W'] {H₂ : BipGraph U' W'}
    (e : BipGraph.Iso H₁ H₂) (M : SphereBipMap H₁) (d : Dart H₁) :
    (SphereBipMap.ofIso e M).σ (mapDartOfIso e d) = mapDartOfIso e (M.σ d) := by
  apply Subtype.ext; apply Prod.ext <;> [apply Prod.ext; skip] <;> simp [SphereBipMap.ofIso, mapDartOfIso]

private lemma mapDartOfIso_φ_iter {H₁ : BipGraph U W} {U' W' : Type} [Fintype U'] [Fintype W']
    [DecidableEq U'] [DecidableEq W'] {H₂ : BipGraph U' W'}
    (e : BipGraph.Iso H₁ H₂) (M : SphereBipMap H₁) (k : ℕ) (d : Dart H₁) :
    ((SphereBipMap.ofIso e M).φ^[k]) (mapDartOfIso e d) = mapDartOfIso e ((M.φ^[k]) d) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; exact mapDartOfIso_φ e M _

private lemma mapDartOfIso_σ_iter {H₁ : BipGraph U W} {U' W' : Type} [Fintype U'] [Fintype W']
    [DecidableEq U'] [DecidableEq W'] {H₂ : BipGraph U' W'}
    (e : BipGraph.Iso H₁ H₂) (M : SphereBipMap H₁) (k : ℕ) (d : Dart H₁) :
    ((SphereBipMap.ofIso e M).σ^[k]) (mapDartOfIso e d) = mapDartOfIso e ((M.σ^[k]) d) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; exact mapDartOfIso_σ e M _

private lemma case6_kill_x_of_opp_y
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (M : SphereBipMap (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hnotadj : ¬ (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩)
    (F : M.F) (n : ℕ) (hn : 3 ≤ n) (d₀ : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hd₀_face : M.faceOf d₀ = F) (hd₀_dir : d₀.dir = true)
    (hper : (M.φ^[2 * n]) d₀ = d₀)
    (hmin : ∀ r, 0 < r → r < 2 * n → (M.φ^[r]) d₀ ≠ d₀)
    (hsurj : ∀ d, M.faceOf d = F → ∃ r < 2 * n, (M.φ^[r]) d₀ = d)
    (hx_eq : d₀.1.1.1 = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩)
    (t : ℕ) (ht2 : 2 ≤ t) (htn : t < n)
    (hy_eq : ((M.φ^[2 * t]) d₀).1.1.2 = ⟨w₁, hdegU.1⟩)
    (m_x : ℕ) (hm_x : 3 ≤ m_x)
    (hσx_per : (M.σ^[m_x]) (M.φ d₀) = M.φ d₀)
    (hσx_min : ∀ r, 0 < r → r < m_x → (M.σ^[r]) (M.φ d₀) ≠ M.φ d₀)
    (hσx_surj : ∀ d, d.tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ →
      ∃ r < m_x, (M.σ^[r]) (M.φ d₀) = d)
    (hy_opp : (G.adj ((M.φ^[2 * (t - 1)]) d₀).1.1.1.1.1 w₁.1 ∧ G.adj ((M.φ^[2 * t]) d₀).1.1.1.1.1 w₂.1) ∨
              (G.adj ((M.φ^[2 * (t - 1)]) d₀).1.1.1.1.1 w₂.1 ∧ G.adj ((M.φ^[2 * t]) d₀).1.1.1.1.1 w₁.1))
    (hobs_x :
      (G.adj u₁ d₀.1.1.2.1.1 ∧ G.adj u₂ d₀.1.1.2.1.1 ∧
       G.adj u₁ ((M.φ^[2]) d₀).1.1.2.1.1 ∧ G.adj u₂ ((M.φ^[2]) d₀).1.1.2.1.1) ∨
      (G.adj u₁ d₀.1.1.2.1.1 ∧ G.adj u₁ ((M.φ^[2]) d₀).1.1.2.1.1 ∧
       ∃ i j, 1 ≤ i ∧ i < j ∧ j + 1 < m_x ∧
         G.adj u₂ ((M.σ^[i]) (M.φ d₀)).1.1.2.1.1 ∧ G.adj u₂ ((M.σ^[j]) (M.φ d₀)).1.1.2.1.1) ∨
      (G.adj u₂ d₀.1.1.2.1.1 ∧ G.adj u₂ ((M.φ^[2]) d₀).1.1.2.1.1 ∧
       ∃ i j, 1 ≤ i ∧ i < j ∧ j + 1 < m_x ∧
         G.adj u₁ ((M.σ^[i]) (M.φ d₀)).1.1.2.1.1 ∧ G.adj u₁ ((M.σ^[j]) (M.φ d₀)).1.1.2.1.1) ∨
      (G.adj u₁ d₀.1.1.2.1.1 ∧ G.adj u₂ ((M.φ^[2]) d₀).1.1.2.1.1 ∧
       ∃ i j, 1 ≤ i ∧ i < j ∧ j + 1 < m_x ∧
         G.adj u₁ ((M.σ^[i]) (M.φ d₀)).1.1.2.1.1 ∧ G.adj u₂ ((M.σ^[j]) (M.φ d₀)).1.1.2.1.1) ∨
      (G.adj u₂ d₀.1.1.2.1.1 ∧ G.adj u₁ ((M.φ^[2]) d₀).1.1.2.1.1 ∧
       ∃ i j, 1 ≤ i ∧ i < j ∧ j + 1 < m_x ∧
         G.adj u₂ ((M.σ^[i]) (M.φ d₀)).1.1.2.1.1 ∧ G.adj u₁ ((M.σ^[j]) (M.φ d₀)).1.1.2.1.1)) :
    False := by
  -- Step 1: reduce hy_opp to the first disjunct via bicBoth_swapW_iso
  wlog hy12 : G.adj ((M.φ^[2 * (t - 1)]) d₀).1.1.1.1.1 w₁.1 ∧ G.adj ((M.φ^[2 * t]) d₀).1.1.1.1.1 w₂.1
    generalizing w₁ w₂ hdegU hHbr M F d₀
  · rcases hy_opp with h | h
    · exact hy12 h
    · let isoW := bicBoth_swapW_iso hdegW hdegU
      have hdegU' : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₂ w₁ :=
        ⟨hdegU.1.symm, fun w ↦ (hdegU.2 w).trans or_comm⟩
      have hHbr' : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₂ w₁).IsBrace := isBrace_of_iso isoW hHbr
      let M' := SphereBipMap.ofIso isoW M
      let md := mapDartOfIso isoW
      have hmd_φ : ∀ k d, (M'.φ^[k]) (md d) = md ((M.φ^[k]) d) := mapDartOfIso_φ_iter isoW M
      have hmd_σ : ∀ k d, (M'.σ^[k]) (md d) = md ((M.σ^[k]) d) := mapDartOfIso_σ_iter isoW M
      have hmd_w_ne : ∀ d : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂),
          d.1.1.1 = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ →
          (md d).1.1.2.1.1 = d.1.1.2.1.1 := fun d hdu ↦ by
        have hne : d.1.1.2.1 ≠ w₁ := fun heq ↦
          hnotadj (by rw [← hdu, show (⟨w₁, hdegU.1⟩ : _) = d.1.1.2 from Subtype.ext heq.symm]; exact d.2)
        simp [md, mapDartOfIso, isoW, bicBoth_swapW_iso, hne]
      have hd0_w : (md d₀).1.1.2.1.1 = d₀.1.1.2.1.1 := hmd_w_ne d₀ hx_eq
      have hd2_w : ((M'.φ^[2]) (md d₀)).1.1.2.1.1 = ((M.φ^[2]) d₀).1.1.2.1.1 := by
        rw [hmd_φ 2 d₀]
        have hdir1 : (M.φ d₀).dir = false := by simp [Dart.dir, M.φ_dir, show d₀.1.2 = true from hd₀_dir]
        have hdir2 : ((M.φ^[2]) d₀).dir = true := by
          rw [Function.iterate_succ_apply', Function.iterate_one]; simp [Dart.dir, M.φ_dir, show d₀.1.2 = true from hd₀_dir]
        have h2w : ((M.φ^[2]) d₀).1.1.2 = (M.φ d₀).1.1.2 := by
          have htail : ((M.φ^[2]) d₀).tail = (M.φ d₀).head := by
            rw [Function.iterate_succ_apply', Function.iterate_one, M.tail_φ]
          rcases hfd2 : (M.φ^[2]) d₀ with ⟨⟨⟨u', w'⟩, b'⟩, _⟩
          rcases hfd1 : M.φ d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
          rw [hfd1] at hdir1; rw [hfd2] at hdir2; dsimp [Dart.dir] at hdir1 hdir2; subst hdir1; subst hdir2
          rw [hfd2, hfd1] at htail; simp [Dart.tail, Dart.head] at htail; exact htail
        have h1u : (M.φ d₀).1.1.1 = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ := by
          have ht := M.tail_φ d₀
          rcases hfd : M.φ d₀ with ⟨⟨⟨u', w'⟩, b'⟩, _⟩
          rcases hd : d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
          rw [hd] at hd₀_dir hx_eq; rw [hfd] at hdir1; dsimp [Dart.dir] at hd₀_dir hdir1; subst hd₀_dir; subst hdir1
          rw [hfd, hd] at ht; simp [Dart.tail, Dart.head] at ht; exact ht.trans hx_eq
        have hne : ((M.φ^[2]) d₀).1.1.2.1 ≠ w₁ := fun heq ↦ by
          rw [h2w] at heq
          exact hnotadj (by rw [← h1u, show (⟨w₁, hdegU.1⟩ : _) = (M.φ d₀).1.1.2 from Subtype.ext heq.symm]; exact (M.φ d₀).2)
        have hne' : (M.φ (M.φ d₀)).1.1.2.1 ≠ w₁ := hne
        simp [md, mapDartOfIso, isoW, bicBoth_swapW_iso, hne']
      have hσ_w : ∀ r, ((M'.σ^[r]) (M'.φ (md d₀))).1.1.2.1.1 = ((M.σ^[r]) (M.φ d₀)).1.1.2.1.1 := fun r ↦ by
        rw [show M'.φ (md d₀) = md (M.φ d₀) from mapDartOfIso_φ isoW M d₀, hmd_σ r (M.φ d₀)]
        apply hmd_w_ne
        have htail : ((M.σ^[r]) (M.φ d₀)).tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ := by
          have h0 : (M.φ d₀).tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ := by
            rw [M.tail_φ]; rcases hd : d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
            rw [hd] at hd₀_dir hx_eq; dsimp [Dart.dir] at hd₀_dir; subst hd₀_dir; simpa [Dart.head] using hx_eq
          induction r with
          | zero => exact h0
          | succ k ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
        rcases hd : (M.σ^[r]) (M.φ d₀) with ⟨⟨⟨u, w⟩, b⟩, _⟩
        rw [hd] at htail; cases b <;> simp [Dart.tail] at htail; exact htail
      refine this (w₁ := w₂) (w₂ := w₁) hdegU' hHbr' M' ?_ F (md d₀) ?_ hd₀_dir ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro hadj'
        have := (isoW.map_adj ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩).mp
        exact hnotadj (this (by simpa [isoW, bicBoth_swapW_iso] using hadj'))
      · simpa [M', SphereBipMap.ofIso, md, mapDartOfIso] using hd₀_face
      · rw [hmd_φ (2 * n) d₀, hper]
      · intro r hr0 hrn heq; rw [hmd_φ r d₀] at heq; exact hmin r hr0 hrn (md.injective heq)
      · intro d' hd'
        obtain ⟨d, rfl⟩ := md.surjective d'
        have hd_face : M.faceOf d = F := by simpa [M', SphereBipMap.ofIso, md, mapDartOfIso] using hd'
        obtain ⟨r, hr, hreq⟩ := hsurj d hd_face
        exact ⟨r, hr, by rw [hmd_φ r d₀, hreq]⟩
      · exact hx_eq
      · rw [hmd_φ (2 * t) d₀]; simp [md, mapDartOfIso, isoW, bicBoth_swapW_iso, hy_eq]
      · rw [show M'.φ (md d₀) = md (M.φ d₀) from mapDartOfIso_φ isoW M d₀, hmd_σ m_x (M.φ d₀), hσx_per]
      · intro r hr0 hrm heq
        rw [show M'.φ (md d₀) = md (M.φ d₀) from mapDartOfIso_φ isoW M d₀, hmd_σ r (M.φ d₀)] at heq
        exact hσx_min r hr0 hrm (md.injective heq)
      · intro d' hd'
        obtain ⟨d, rfl⟩ := md.surjective d'
        have hd_tail : d.tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ := by
          rcases d with ⟨⟨⟨u, w⟩, b⟩, _⟩
          cases b <;> simp [md, mapDartOfIso, Dart.tail, isoW, bicBoth_swapW_iso] at hd' ⊢; exact hd'
        obtain ⟨r, hr, hreq⟩ := hσx_surj d hd_tail
        exact ⟨r, hr, by rw [show M'.φ (md d₀) = md (M.φ d₀) from mapDartOfIso_φ isoW M d₀, hmd_σ r (M.φ d₀), hreq]⟩
      · left; rw [hmd_φ (2 * (t - 1)) d₀, hmd_φ (2 * t) d₀]; exact h
      · rw [hd0_w, hd2_w]; simp only [hσ_w]; exact hobs_x
      · rw [hmd_φ (2 * (t - 1)) d₀, hmd_φ (2 * t) d₀]; exact h
  -- Step 2: now hy12 holds! Helper for swapU transport of the facial cycle & σ-orbit
  have hswapU_core :
      (G.adj u₂ d₀.1.1.2.1.1 ∧ G.adj u₂ ((M.φ^[2]) d₀).1.1.2.1.1 ∧
       ∃ i j, 1 ≤ i ∧ i < j ∧ j + 1 < m_x ∧
         G.adj u₁ ((M.σ^[i]) (M.φ d₀)).1.1.2.1.1 ∧ G.adj u₁ ((M.σ^[j]) (M.φ d₀)).1.1.2.1.1) ∨
      (G.adj u₂ d₀.1.1.2.1.1 ∧ G.adj u₁ ((M.φ^[2]) d₀).1.1.2.1.1 ∧
       ∃ i j, 1 ≤ i ∧ i < j ∧ j + 1 < m_x ∧
         G.adj u₂ ((M.σ^[i]) (M.φ d₀)).1.1.2.1.1 ∧ G.adj u₁ ((M.σ^[j]) (M.φ d₀)).1.1.2.1.1) → False := by
    intro hsw
    have hu₀' : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
    have hdegW' : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₂ u₁ :=
      ⟨hdegW.1.symm, fun u ↦ (hdegW.2 u).trans or_comm⟩
    have hdegU' := hasDegTwoU_swapU hdegW hdegU
    let isoU := bicBoth_swapU_iso (hu₀ := hu₀) (w₁ := w₁) (w₂ := w₂) hdegW
    have hHbr' : (bicBothGraph G u₀ u₂ u₁ w₀ hu₀' w₁ w₂).IsBrace := isBrace_of_iso isoU hHbr
    let M' := SphereBipMap.ofIso isoU M
    let md := mapDartOfIso isoU
    have hmd_φ : ∀ k d, (M'.φ^[k]) (md d) = md ((M.φ^[k]) d) := mapDartOfIso_φ_iter isoU M
    have hmd_σ : ∀ k d, (M'.σ^[k]) (md d) = md ((M.σ^[k]) d) := mapDartOfIso_σ_iter isoU M
    have hyt_u : ((M'.φ^[2 * t]) (md d₀)).1.1.1.1.1 = ((M.φ^[2 * t]) d₀).1.1.1.1.1 := by
      rw [hmd_φ (2 * t) d₀]
      have hne : ((M.φ^[2 * t]) d₀).1.1.1.1.1 ≠ u₁ := fun heq ↦ by
        have hx : ((M.φ^[2 * t]) d₀).1.1.1 = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ :=
          Subtype.ext (Subtype.ext heq)
        exact hnotadj (by rw [← hx, ← hy_eq]; exact ((M.φ^[2 * t]) d₀).2)
      simp [md, mapDartOfIso, isoU, bicBoth_swapU_iso, hne]
    have hytm1_u : ((M'.φ^[2 * (t - 1)]) (md d₀)).1.1.1.1.1 = ((M.φ^[2 * (t - 1)]) d₀).1.1.1.1.1 := by
      rw [hmd_φ (2 * (t - 1)) d₀]
      have hne : ((M.φ^[2 * (t - 1)]) d₀).1.1.1.1.1 ≠ u₁ := fun heq ↦ by
        have hx : ((M.φ^[2 * (t - 1)]) d₀).1.1.1 = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ :=
          Subtype.ext (Subtype.ext heq)
        have hdir_even : ∀ k, ((M.φ^[2 * k]) d₀).dir = true := fun k ↦ by
          induction k with
          | zero => exact hd₀_dir
          | succ k ih =>
            rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply',
              Dart.dir, M.φ_dir, Function.iterate_succ_apply', M.φ_dir, show ((M.φ^[2 * k]) d₀).1.2 = true from ih]; rfl
        have hdir_odd : ((M.φ^[2 * (t - 1) + 1]) d₀).dir = false := by
          rw [Function.iterate_succ_apply']; simp [Dart.dir, M.φ_dir, show ((M.φ^[2 * (t - 1)]) d₀).1.2 = true from hdir_even (t - 1)]
        have htail_odd : ((M.φ^[2 * (t - 1) + 1]) d₀).tail = Sum.inl ((M.φ^[2 * (t - 1)]) d₀).1.1.1 := by
          rw [Function.iterate_succ_apply', M.tail_φ]
          have hde := hdir_even (t - 1)
          rcases hd : (M.φ^[2 * (t - 1)]) d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
          rw [hd] at hde; dsimp [Dart.dir] at hde; subst hde; rfl
        have htail_next : ((M.φ^[2 * t]) d₀).tail = ((M.φ^[2 * (t - 1) + 1]) d₀).head := by
          rw [show 2 * t = (2 * (t - 1) + 1) + 1 by omega, Function.iterate_succ_apply', M.tail_φ]
        have hde_t := hdir_even t
        rcases hd_t : (M.φ^[2 * t]) d₀ with ⟨⟨⟨ut, wt⟩, bt⟩, _⟩
        rw [hd_t] at hde_t hy_eq; dsimp [Dart.dir] at hde_t; subst hde_t
        rcases hd_o : (M.φ^[2 * (t - 1) + 1]) d₀ with ⟨⟨⟨uo, wo⟩, bo⟩, hadjo⟩
        rw [hd_o] at hdir_odd htail_odd htail_next
        dsimp [Dart.dir] at hdir_odd; subst hdir_odd
        rw [hd_t] at htail_next; simp [Dart.tail, Dart.head] at htail_odd htail_next
        have hwo_eq : wo = ⟨w₁, hdegU.1⟩ := htail_next.symm.trans hy_eq
        have hadj_xy : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj ((M.φ^[2 * (t - 1)]) d₀).1.1.1 ⟨w₁, hdegU.1⟩ := by
          rw [← htail_odd, ← hwo_eq]; exact hadjo
        exact hnotadj (hx ▸ hadj_xy)
      simp [md, mapDartOfIso, isoU, bicBoth_swapU_iso, hne]
    have hface' : M'.faceOf (md d₀) = F := by simpa [M', SphereBipMap.ofIso, md, mapDartOfIso] using hd₀_face
    have hper' : (M'.φ^[2 * n]) (md d₀) = md d₀ := by rw [hmd_φ (2 * n) d₀, hper]
    have hmin' : ∀ r, 0 < r → r < 2 * n → (M'.φ^[r]) (md d₀) ≠ md d₀ := fun r hr0 hrn heq ↦ by
      rw [hmd_φ r d₀] at heq; exact hmin r hr0 hrn (md.injective heq)
    have hsurj' : ∀ d', M'.faceOf d' = F → ∃ r < 2 * n, (M'.φ^[r]) (md d₀) = d' := fun d' hd' ↦ by
      obtain ⟨d, rfl⟩ := md.surjective d'
      obtain ⟨r, hr, hreq⟩ := hsurj d (by simpa [M', SphereBipMap.ofIso, md, mapDartOfIso] using hd')
      exact ⟨r, hr, by rw [hmd_φ r d₀, hreq]⟩
    have hx' : (md d₀).1.1.1 = ⟨⟨u₂, hdegW'.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW' (congrArg Subtype.val h).symm⟩ := by
      apply Subtype.ext; apply Subtype.ext; simp [md, mapDartOfIso, isoU, bicBoth_swapU_iso, hx_eq]
    have hy' : ((M'.φ^[2 * t]) (md d₀)).1.1.2 = ⟨w₁, hdegU'.1⟩ := by rw [hmd_φ (2 * t) d₀]; exact hy_eq
    have hσper' : (M'.σ^[m_x]) (M'.φ (md d₀)) = M'.φ (md d₀) := by
      rw [show M'.φ (md d₀) = md (M.φ d₀) from mapDartOfIso_φ isoU M d₀, hmd_σ m_x (M.φ d₀), hσx_per]
    have hσmin' : ∀ r, 0 < r → r < m_x → (M'.σ^[r]) (M'.φ (md d₀)) ≠ M'.φ (md d₀) := fun r hr0 hrm heq ↦ by
      rw [show M'.φ (md d₀) = md (M.φ d₀) from mapDartOfIso_φ isoU M d₀, hmd_σ r (M.φ d₀)] at heq
      exact hσx_min r hr0 hrm (md.injective heq)
    have hσsurj' : ∀ d', d'.tail = Sum.inl ⟨⟨u₂, hdegW'.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW' (congrArg Subtype.val h).symm⟩ →
        ∃ r < m_x, (M'.σ^[r]) (M'.φ (md d₀)) = d' := fun d' hd' ↦ by
      obtain ⟨d, rfl⟩ := md.surjective d'
      have hd_tail : d.tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ := by
        rcases d with ⟨⟨⟨u, w⟩, b⟩, _⟩
        cases b <;> simp [md, mapDartOfIso, Dart.tail] at hd' ⊢
        exact isoU.eU.injective (hd'.trans (Subtype.ext (Subtype.ext (by simp [isoU, bicBoth_swapU_iso]))))
      obtain ⟨r, hr, hreq⟩ := hσx_surj d hd_tail
      exact ⟨r, hr, by rw [show M'.φ (md d₀) = md (M.φ d₀) from mapDartOfIso_φ isoU M d₀, hmd_σ r (M.φ d₀), hreq]⟩
    rcases hsw with ⟨hw0_2, hw1_2, i, j, hi, hij, hj, hxi, hxj⟩ | ⟨hw0_2, hw1_1, i, j, hi, hij, hj, hxi, hxj⟩
    · exact hbicBoth_case6_obs4A1 h5 hGbr hpf hadj hdegW' hdegU' hHbr' M' F n hn (md d₀)
        hface' hd₀_dir hper' hmin' hsurj' hx' t ht2 htn hy' m_x hm_x hσper' hσmin' hσsurj'
        (by rw [hytm1_u]; exact hy12.1) (by rw [hyt_u]; exact hy12.2)
        hw0_2 (by rw [hmd_φ 2 d₀]; exact hw1_2) i j hi hij hj
        (by rw [show M'.φ (md d₀) = md (M.φ d₀) from mapDartOfIso_φ isoU M d₀, hmd_σ i (M.φ d₀)]; exact hxi)
        (by rw [show M'.φ (md d₀) = md (M.φ d₀) from mapDartOfIso_φ isoU M d₀, hmd_σ j (M.φ d₀)]; exact hxj)
    · exact hbicBoth_case6_obs4D1 h5 hGbr hpf hadj hdegW' hdegU' hHbr' M' F n hn (md d₀)
        hface' hd₀_dir hper' hmin' hsurj' hx' t ht2 htn hy' m_x hm_x hσper' hσmin' hσsurj'
        (by rw [hytm1_u]; exact hy12.1) (by rw [hyt_u]; exact hy12.2)
        hw0_2 (by rw [hmd_φ 2 d₀]; exact hw1_1) i j hi hij hj
        (by rw [show M'.φ (md d₀) = md (M.φ d₀) from mapDartOfIso_φ isoU M d₀, hmd_σ i (M.φ d₀)]; exact hxi)
        (by rw [show M'.φ (md d₀) = md (M.φ d₀) from mapDartOfIso_φ isoU M d₀, hmd_σ j (M.φ d₀)]; exact hxj)
  rcases hobs_x with ⟨hw0_1, hw0_2, hw1_1, hw1_2⟩ | ⟨hw0_1, hw1_1, i, j, hi, hij, hj, hxi, hxj⟩ |
      h4A2 | ⟨hw0_1, hw1_2, i, j, hi, hij, hj, hxi, hxj⟩ | h4D2
  · exact hbicBoth_case6_bothShared h5 hGbr hpf hadj hdegW hdegU hHbr M F n hn d₀ hd₀_face hd₀_dir
      hper hmin hx_eq t ht2 htn hy_eq hy12.1 hy12.2 hw0_1 hw0_2 hw1_1 hw1_2
  · exact hbicBoth_case6_obs4A1 h5 hGbr hpf hadj hdegW hdegU hHbr M F n hn d₀ hd₀_face hd₀_dir
      hper hmin hsurj hx_eq t ht2 htn hy_eq m_x hm_x hσx_per hσx_min hσx_surj hy12.1 hy12.2
      hw0_1 hw1_1 i j hi hij hj hxi hxj
  · exact hswapU_core (Or.inl h4A2)
  · exact hbicBoth_case6_obs4D1 h5 hGbr hpf hadj hdegW hdegU hHbr M F n hn d₀ hd₀_face hd₀_dir
      hper hmin hsurj hx_eq t ht2 htn hy_eq m_x hm_x hσx_per hσx_min hσx_surj hy12.1 hy12.2
      hw0_1 hw1_2 i j hi hij hj hxi hxj
  · exact hswapU_core (Or.inr h4D2)


/-- Pure same-color killer for all 4 combinations of obs4A1/obs4A2 at x and obs4A1/obs4A2 at y. -/
private lemma case6_kill_pure_same_color
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (M : SphereBipMap (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hnotadj : ¬ (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩)
    (F : M.F) (n : ℕ) (hn : 3 ≤ n) (d₀ : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hd₀_face : M.faceOf d₀ = F) (hd₀_dir : d₀.dir = true)
    (hper : (M.φ^[2 * n]) d₀ = d₀)
    (hmin : ∀ r, 0 < r → r < 2 * n → (M.φ^[r]) d₀ ≠ d₀)
    (hsurj : ∀ d, M.faceOf d = F → ∃ r < 2 * n, (M.φ^[r]) d₀ = d)
    (hx_eq : d₀.1.1.1 = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩)
    (t : ℕ) (ht2 : 2 ≤ t) (htn : t < n)
    (hy_eq : ((M.φ^[2 * t]) d₀).1.1.2 = ⟨w₁, hdegU.1⟩)
    (m_x : ℕ) (hm_x : 3 ≤ m_x)
    (hσx_per : (M.σ^[m_x]) (M.φ d₀) = M.φ d₀)
    (hσx_min : ∀ r, 0 < r → r < m_x → (M.σ^[r]) (M.φ d₀) ≠ M.φ d₀)
    (m_y : ℕ) (hm_y : 3 ≤ m_y)
    (hσy_per : (M.σ^[m_y]) ((M.φ^[2 * t]) d₀) = (M.φ^[2 * t]) d₀)
    (hσy_min : ∀ r, 0 < r → r < m_y → (M.σ^[r]) ((M.φ^[2 * t]) d₀) ≠ (M.φ^[2 * t]) d₀)
    (hobs_x :
      (G.adj u₁ d₀.1.1.2.1.1 ∧ G.adj u₁ ((M.φ^[2]) d₀).1.1.2.1.1 ∧
       ∃ i j, 1 ≤ i ∧ i < j ∧ j + 1 < m_x ∧
         G.adj u₂ ((M.σ^[i]) (M.φ d₀)).1.1.2.1.1 ∧ G.adj u₂ ((M.σ^[j]) (M.φ d₀)).1.1.2.1.1) ∨
      (G.adj u₂ d₀.1.1.2.1.1 ∧ G.adj u₂ ((M.φ^[2]) d₀).1.1.2.1.1 ∧
       ∃ i j, 1 ≤ i ∧ i < j ∧ j + 1 < m_x ∧
         G.adj u₁ ((M.σ^[i]) (M.φ d₀)).1.1.2.1.1 ∧ G.adj u₁ ((M.σ^[j]) (M.φ d₀)).1.1.2.1.1))
    (hobs_y :
      (G.adj ((M.φ^[2 * (t - 1)]) d₀).1.1.1.1.1 w₁.1 ∧ G.adj ((M.φ^[2 * t]) d₀).1.1.1.1.1 w₁.1 ∧
       ∃ k l, 1 ≤ k ∧ k < l ∧ l + 1 < m_y ∧
         G.adj ((M.σ^[k]) ((M.φ^[2 * t]) d₀)).1.1.1.1.1 w₂.1 ∧ G.adj ((M.σ^[l]) ((M.φ^[2 * t]) d₀)).1.1.1.1.1 w₂.1) ∨
      (G.adj ((M.φ^[2 * (t - 1)]) d₀).1.1.1.1.1 w₂.1 ∧ G.adj ((M.φ^[2 * t]) d₀).1.1.1.1.1 w₂.1 ∧
       ∃ k l, 1 ≤ k ∧ k < l ∧ l + 1 < m_y ∧
         G.adj ((M.σ^[k]) ((M.φ^[2 * t]) d₀)).1.1.1.1.1 w₁.1 ∧ G.adj ((M.σ^[l]) ((M.φ^[2 * t]) d₀)).1.1.1.1.1 w₁.1)) :
    False := by
  -- Step 1: reduce hobs_y to first disjunct via bicBoth_swapW_iso
  wlog hy1 : G.adj ((M.φ^[2 * (t - 1)]) d₀).1.1.1.1.1 w₁.1 ∧ G.adj ((M.φ^[2 * t]) d₀).1.1.1.1.1 w₁.1 ∧
      ∃ k l, 1 ≤ k ∧ k < l ∧ l + 1 < m_y ∧
        G.adj ((M.σ^[k]) ((M.φ^[2 * t]) d₀)).1.1.1.1.1 w₂.1 ∧ G.adj ((M.σ^[l]) ((M.φ^[2 * t]) d₀)).1.1.1.1.1 w₂.1
    generalizing w₁ w₂ hdegU hHbr M F d₀
  · rcases hobs_y with h | h
    · exact hy1 h
    · let isoW := bicBoth_swapW_iso hdegW hdegU
      have hdegU' : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₂ w₁ :=
        ⟨hdegU.1.symm, fun w ↦ (hdegU.2 w).trans or_comm⟩
      have hHbr' : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₂ w₁).IsBrace := isBrace_of_iso isoW hHbr
      let M' := SphereBipMap.ofIso isoW M
      let md := mapDartOfIso isoW
      have hmd_φ : ∀ k d, (M'.φ^[k]) (md d) = md ((M.φ^[k]) d) := mapDartOfIso_φ_iter isoW M
      have hmd_σ : ∀ k d, (M'.σ^[k]) (md d) = md ((M.σ^[k]) d) := mapDartOfIso_σ_iter isoW M
      have hmd_w_ne : ∀ d : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂),
          d.1.1.1 = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ →
          (md d).1.1.2.1.1 = d.1.1.2.1.1 := fun d hdu ↦ by
        have hne : d.1.1.2.1 ≠ w₁ := fun heq ↦
          hnotadj (by rw [← hdu, show (⟨w₁, hdegU.1⟩ : _) = d.1.1.2 from Subtype.ext heq.symm]; exact d.2)
        simp [md, mapDartOfIso, isoW, bicBoth_swapW_iso, hne]
      have hd0_w : (md d₀).1.1.2.1.1 = d₀.1.1.2.1.1 := hmd_w_ne d₀ hx_eq
      have hd2_w : ((M'.φ^[2]) (md d₀)).1.1.2.1.1 = ((M.φ^[2]) d₀).1.1.2.1.1 := by
        rw [hmd_φ 2 d₀]
        have hdir1 : (M.φ d₀).dir = false := by simp [Dart.dir, M.φ_dir, show d₀.1.2 = true from hd₀_dir]
        have hdir2 : ((M.φ^[2]) d₀).dir = true := by
          rw [Function.iterate_succ_apply', Function.iterate_one]; simp [Dart.dir, M.φ_dir, show d₀.1.2 = true from hd₀_dir]
        have h2w : ((M.φ^[2]) d₀).1.1.2 = (M.φ d₀).1.1.2 := by
          have htail : ((M.φ^[2]) d₀).tail = (M.φ d₀).head := by
            rw [Function.iterate_succ_apply', Function.iterate_one, M.tail_φ]
          rcases hfd2 : (M.φ^[2]) d₀ with ⟨⟨⟨u', w'⟩, b'⟩, _⟩
          rcases hfd1 : M.φ d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
          rw [hfd1] at hdir1; rw [hfd2] at hdir2; dsimp [Dart.dir] at hdir1 hdir2; subst hdir1; subst hdir2
          rw [hfd2, hfd1] at htail; simp [Dart.tail, Dart.head] at htail; exact htail
        have h1u : (M.φ d₀).1.1.1 = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ := by
          have ht := M.tail_φ d₀
          rcases hfd : M.φ d₀ with ⟨⟨⟨u', w'⟩, b'⟩, _⟩
          rcases hd : d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
          rw [hd] at hd₀_dir hx_eq; rw [hfd] at hdir1; dsimp [Dart.dir] at hd₀_dir hdir1; subst hd₀_dir; subst hdir1
          rw [hfd, hd] at ht; simp [Dart.tail, Dart.head] at ht; exact ht.trans hx_eq
        have hne : ((M.φ^[2]) d₀).1.1.2.1 ≠ w₁ := fun heq ↦ by
          rw [h2w] at heq
          exact hnotadj (by rw [← h1u, show (⟨w₁, hdegU.1⟩ : _) = (M.φ d₀).1.1.2 from Subtype.ext heq.symm]; exact (M.φ d₀).2)
        have hne' : (M.φ (M.φ d₀)).1.1.2.1 ≠ w₁ := hne
        simp [md, mapDartOfIso, isoW, bicBoth_swapW_iso, hne']
      have hσ_w : ∀ r, ((M'.σ^[r]) (M'.φ (md d₀))).1.1.2.1.1 = ((M.σ^[r]) (M.φ d₀)).1.1.2.1.1 := fun r ↦ by
        rw [show M'.φ (md d₀) = md (M.φ d₀) from mapDartOfIso_φ isoW M d₀, hmd_σ r (M.φ d₀)]
        apply hmd_w_ne
        have htail : ((M.σ^[r]) (M.φ d₀)).tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ := by
          have h0 : (M.φ d₀).tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ := by
            rw [M.tail_φ]; rcases hd : d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
            rw [hd] at hd₀_dir hx_eq; dsimp [Dart.dir] at hd₀_dir; subst hd₀_dir; simpa [Dart.head] using hx_eq
          induction r with
          | zero => exact h0
          | succ k ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
        rcases hd : (M.σ^[r]) (M.φ d₀) with ⟨⟨⟨u, w⟩, b⟩, _⟩
        rw [hd] at htail; cases b <;> simp [Dart.tail] at htail; exact htail
      have hy_u : ∀ r, ((M'.σ^[r]) ((M'.φ^[2 * t]) (md d₀))).1.1.1.1.1 = ((M.σ^[r]) ((M.φ^[2 * t]) d₀)).1.1.1.1.1 := fun r ↦ by
        rw [hmd_φ (2 * t) d₀, hmd_σ r _]; rfl
      refine this (w₁ := w₂) (w₂ := w₁) hdegU' hHbr' M' ?_ F (md d₀) ?_ hd₀_dir ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro hadj'
        have := (isoW.map_adj ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩).mp
        exact hnotadj (this (by simpa [isoW, bicBoth_swapW_iso] using hadj'))
      · simpa [M', SphereBipMap.ofIso, md, mapDartOfIso] using hd₀_face
      · rw [hmd_φ (2 * n) d₀, hper]
      · intro r hr0 hrn heq; rw [hmd_φ r d₀] at heq; exact hmin r hr0 hrn (md.injective heq)
      · intro d' hd'
        obtain ⟨d, rfl⟩ := md.surjective d'
        obtain ⟨r, hr, hreq⟩ := hsurj d (by simpa [M', SphereBipMap.ofIso, md, mapDartOfIso] using hd')
        exact ⟨r, hr, by rw [hmd_φ r d₀, hreq]⟩
      · exact hx_eq
      · rw [hmd_φ (2 * t) d₀]; simp [md, mapDartOfIso, isoW, bicBoth_swapW_iso, hy_eq]
      · rw [show M'.φ (md d₀) = md (M.φ d₀) from mapDartOfIso_φ isoW M d₀, hmd_σ m_x (M.φ d₀), hσx_per]
      · intro r hr0 hrm heq
        rw [show M'.φ (md d₀) = md (M.φ d₀) from mapDartOfIso_φ isoW M d₀, hmd_σ r (M.φ d₀)] at heq
        exact hσx_min r hr0 hrm (md.injective heq)
      · rw [hmd_φ (2 * t) d₀, hmd_σ m_y _, hσy_per]
      · intro r hr0 hrm heq
        rw [hmd_φ (2 * t) d₀, hmd_σ r _] at heq
        exact hσy_min r hr0 hrm (md.injective heq)
      · rw [hd0_w, hd2_w]; simp only [hσ_w]; exact hobs_x
      · left; rw [hmd_φ (2 * (t - 1)) d₀, hmd_φ (2 * t) d₀]; simp only [hmd_σ]; exact h
      · rw [hmd_φ (2 * (t - 1)) d₀, hmd_φ (2 * t) d₀]; simp only [hmd_σ]; exact h
  -- Step 2: reduce hobs_x to first disjunct via bicBoth_swapU_iso
  rcases hy1 with ⟨hytm1, hyt, k, l, hk, hkl, hl, hyk, hyl⟩
  rcases hobs_x with ⟨hw0, hw1, i, j, hi, hij, hj, hxi, hxj⟩ | ⟨hw0, hw1, i, j, hi, hij, hj, hxi, hxj⟩
  · exact hbicBoth_case6_pure_same_color h5 hGbr hpf hadj hdegW hdegU hHbr M F n hn d₀ hd₀_face hd₀_dir
      hper hmin hsurj hx_eq t ht2 htn hy_eq m_x hm_x hσx_per hσx_min m_y hm_y hσy_per hσy_min
      hw0 hw1 i j hi hij hj hxi hxj hytm1 hyt k l hk hkl hl hyk hyl
  · have hu₀' : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
    have hdegW' : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₂ u₁ :=
      ⟨hdegW.1.symm, fun u ↦ (hdegW.2 u).trans or_comm⟩
    have hdegU' := hasDegTwoU_swapU hdegW hdegU
    let isoU := bicBoth_swapU_iso (hu₀ := hu₀) (w₁ := w₁) (w₂ := w₂) hdegW
    have hHbr' : (bicBothGraph G u₀ u₂ u₁ w₀ hu₀' w₁ w₂).IsBrace := isBrace_of_iso isoU hHbr
    let M' := SphereBipMap.ofIso isoU M
    let md := mapDartOfIso isoU
    have hmd_φ : ∀ r d, (M'.φ^[r]) (md d) = md ((M.φ^[r]) d) := mapDartOfIso_φ_iter isoU M
    have hmd_σ : ∀ r d, (M'.σ^[r]) (md d) = md ((M.σ^[r]) d) := mapDartOfIso_σ_iter isoU M
    have hmd_u_ne : ∀ d : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂),
        d.1.1.2 = ⟨w₁, hdegU.1⟩ → (md d).1.1.1.1.1 = d.1.1.1.1.1 := fun d hdw ↦ by
      have hne : d.1.1.1.1.1 ≠ u₁ := fun heq ↦ by
        have hx : d.1.1.1 = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ :=
          Subtype.ext (Subtype.ext heq)
        exact hnotadj (by rw [← hx, ← hdw]; exact d.2)
      simp [md, mapDartOfIso, isoU, bicBoth_swapU_iso, hne]
    have hyt_u : ((M'.φ^[2 * t]) (md d₀)).1.1.1.1.1 = ((M.φ^[2 * t]) d₀).1.1.1.1.1 := by
      rw [hmd_φ (2 * t) d₀]; exact hmd_u_ne _ hy_eq
    have hσy_u : ∀ r, ((M'.σ^[r]) ((M'.φ^[2 * t]) (md d₀))).1.1.1.1.1 = ((M.σ^[r]) ((M.φ^[2 * t]) d₀)).1.1.1.1.1 := fun r ↦ by
      rw [hmd_φ (2 * t) d₀, hmd_σ r _]
      apply hmd_u_ne
      have hdir_even : ∀ s, ((M.φ^[2 * s]) d₀).dir = true := fun s ↦ by
        induction s with
        | zero => exact hd₀_dir
        | succ s ih =>
          rw [show 2 * (s + 1) = (2 * s + 1) + 1 by omega, Function.iterate_succ_apply',
            Dart.dir, M.φ_dir, Function.iterate_succ_apply', M.φ_dir, show ((M.φ^[2 * s]) d₀).1.2 = true from ih]; rfl
      have htail : ((M.σ^[r]) ((M.φ^[2 * t]) d₀)).tail = Sum.inr ⟨w₁, hdegU.1⟩ := by
        have h0 : ((M.φ^[2 * t]) d₀).tail = Sum.inr ⟨w₁, hdegU.1⟩ := by
          have hde := hdir_even t
          rcases hd : (M.φ^[2 * t]) d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
          rw [hd] at hde hy_eq; dsimp [Dart.dir] at hde; subst hde; simpa [Dart.tail] using hy_eq
        induction r with
        | zero => exact h0
        | succ s ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
      rcases hd : (M.σ^[r]) ((M.φ^[2 * t]) d₀) with ⟨⟨⟨u, w⟩, b⟩, _⟩
      rw [hd] at htail; cases b <;> simp [Dart.tail] at htail; exact htail
    have hytm1_u : ((M'.φ^[2 * (t - 1)]) (md d₀)).1.1.1.1.1 = ((M.φ^[2 * (t - 1)]) d₀).1.1.1.1.1 := by
      rw [hmd_φ (2 * (t - 1)) d₀]
      have hne : ((M.φ^[2 * (t - 1)]) d₀).1.1.1.1.1 ≠ u₁ := fun heq ↦ by
        have hx : ((M.φ^[2 * (t - 1)]) d₀).1.1.1 = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ :=
          Subtype.ext (Subtype.ext heq)
        have hdir_even : ∀ s, ((M.φ^[2 * s]) d₀).dir = true := fun s ↦ by
          induction s with
          | zero => exact hd₀_dir
          | succ s ih =>
            rw [show 2 * (s + 1) = (2 * s + 1) + 1 by omega, Function.iterate_succ_apply',
              Dart.dir, M.φ_dir, Function.iterate_succ_apply', M.φ_dir, show ((M.φ^[2 * s]) d₀).1.2 = true from ih]; rfl
        have hdir_odd : ((M.φ^[2 * (t - 1) + 1]) d₀).dir = false := by
          rw [Function.iterate_succ_apply']; simp [Dart.dir, M.φ_dir, show ((M.φ^[2 * (t - 1)]) d₀).1.2 = true from hdir_even (t - 1)]
        have htail_odd : ((M.φ^[2 * (t - 1) + 1]) d₀).tail = Sum.inl ((M.φ^[2 * (t - 1)]) d₀).1.1.1 := by
          rw [Function.iterate_succ_apply', M.tail_φ]
          have hde := hdir_even (t - 1)
          rcases hd : (M.φ^[2 * (t - 1)]) d₀ with ⟨⟨⟨u, w⟩, b⟩, _⟩
          rw [hd] at hde; dsimp [Dart.dir] at hde; subst hde; rfl
        have htail_next : ((M.φ^[2 * t]) d₀).tail = ((M.φ^[2 * (t - 1) + 1]) d₀).head := by
          rw [show 2 * t = (2 * (t - 1) + 1) + 1 by omega, Function.iterate_succ_apply', M.tail_φ]
        have hde_t := hdir_even t
        rcases hd_t : (M.φ^[2 * t]) d₀ with ⟨⟨⟨ut, wt⟩, bt⟩, _⟩
        rw [hd_t] at hde_t hy_eq; dsimp [Dart.dir] at hde_t; subst hde_t
        rcases hd_o : (M.φ^[2 * (t - 1) + 1]) d₀ with ⟨⟨⟨uo, wo⟩, bo⟩, hadjo⟩
        rw [hd_o] at hdir_odd htail_odd htail_next
        dsimp [Dart.dir] at hdir_odd; subst hdir_odd
        rw [hd_t] at htail_next; simp [Dart.tail, Dart.head] at htail_odd htail_next
        have hwo_eq : wo = ⟨w₁, hdegU.1⟩ := htail_next.symm.trans hy_eq
        have hadj_xy : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj ((M.φ^[2 * (t - 1)]) d₀).1.1.1 ⟨w₁, hdegU.1⟩ := by
          rw [← htail_odd, ← hwo_eq]; exact hadjo
        exact hnotadj (hx ▸ hadj_xy)
      simp [md, mapDartOfIso, isoU, bicBoth_swapU_iso, hne]
    exact hbicBoth_case6_pure_same_color h5 hGbr hpf hadj hdegW' hdegU' hHbr' M' F n hn (md d₀)
      (by simpa [M', SphereBipMap.ofIso, md, mapDartOfIso] using hd₀_face) hd₀_dir
      (by rw [hmd_φ (2 * n) d₀, hper])
      (fun r hr0 hrn heq ↦ by rw [hmd_φ r d₀] at heq; exact hmin r hr0 hrn (md.injective heq))
      (fun d' hd' ↦ by
        obtain ⟨d, rfl⟩ := md.surjective d'
        obtain ⟨r, hr, hreq⟩ := hsurj d (by simpa [M', SphereBipMap.ofIso, md, mapDartOfIso] using hd')
        exact ⟨r, hr, by rw [hmd_φ r d₀, hreq]⟩)
      (by apply Subtype.ext; apply Subtype.ext; simp [md, mapDartOfIso, isoU, bicBoth_swapU_iso, hx_eq])
      t ht2 htn (by rw [hmd_φ (2 * t) d₀]; exact hy_eq)
      m_x hm_x
      (by rw [show M'.φ (md d₀) = md (M.φ d₀) from mapDartOfIso_φ isoU M d₀, hmd_σ m_x (M.φ d₀), hσx_per])
      (fun r hr0 hrm heq ↦ by
        rw [show M'.φ (md d₀) = md (M.φ d₀) from mapDartOfIso_φ isoU M d₀, hmd_σ r (M.φ d₀)] at heq
        exact hσx_min r hr0 hrm (md.injective heq))
      m_y hm_y
      (by rw [hmd_φ (2 * t) d₀, hmd_σ m_y _, hσy_per])
      (fun r hr0 hrm heq ↦ by rw [hmd_φ (2 * t) d₀, hmd_σ r _] at heq; exact hσy_min r hr0 hrm (md.injective heq))
      hw0 (by rw [hmd_φ 2 d₀]; exact hw1) i j hi hij hj
      (by rw [show M'.φ (md d₀) = md (M.φ d₀) from mapDartOfIso_φ isoU M d₀, hmd_σ i (M.φ d₀)]; exact hxi)
      (by rw [show M'.φ (md d₀) = md (M.φ d₀) from mapDartOfIso_φ isoU M d₀, hmd_σ j (M.φ d₀)]; exact hxj)
      (by rw [hytm1_u]; exact hytm1) (by rw [hyt_u]; exact hyt) k l hk hkl hl
      (by rw [hσy_u k]; exact hyk) (by rw [hσy_u l]; exact hyl)

/-- Dual killer: kill any Case 6 obstruction at y whenever x has opposite colors on its two facial neighbors. -/
private lemma case6_kill_y_of_opp_x
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (M : SphereBipMap (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hnotadj : ¬ (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩)
    (F : M.F) (n : ℕ) (hn : 3 ≤ n) (d₀ : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hd₀_face : M.faceOf d₀ = F) (hd₀_dir : d₀.dir = true)
    (hper : (M.φ^[2 * n]) d₀ = d₀)
    (hmin : ∀ r, 0 < r → r < 2 * n → (M.φ^[r]) d₀ ≠ d₀)
    (hsurj : ∀ d, M.faceOf d = F → ∃ r < 2 * n, (M.φ^[r]) d₀ = d)
    (hx_eq : d₀.1.1.1 = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩)
    (t : ℕ) (ht2 : 2 ≤ t) (htn : t < n)
    (hy_eq : ((M.φ^[2 * t]) d₀).1.1.2 = ⟨w₁, hdegU.1⟩)
    (m_y : ℕ) (hm_y : 3 ≤ m_y)
    (hσy_per : (M.σ^[m_y]) ((M.φ^[2 * t]) d₀) = (M.φ^[2 * t]) d₀)
    (hσy_min : ∀ r, 0 < r → r < m_y → (M.σ^[r]) ((M.φ^[2 * t]) d₀) ≠ (M.φ^[2 * t]) d₀)
    (hσy_surj : ∀ d, d.tail = Sum.inr ⟨w₁, hdegU.1⟩ → ∃ r < m_y, (M.σ^[r]) ((M.φ^[2 * t]) d₀) = d)
    (hx_opp : (G.adj u₁ d₀.1.1.2.1.1 ∧ G.adj u₂ ((M.φ^[2]) d₀).1.1.2.1.1) ∨
              (G.adj u₂ d₀.1.1.2.1.1 ∧ G.adj u₁ ((M.φ^[2]) d₀).1.1.2.1.1))
    (hobs_y :
      (G.adj ((M.φ^[2 * (t - 1)]) d₀).1.1.1.1.1 w₁.1 ∧ G.adj ((M.φ^[2 * (t - 1)]) d₀).1.1.1.1.1 w₂.1 ∧
       G.adj ((M.φ^[2 * t]) d₀).1.1.1.1.1 w₁.1 ∧ G.adj ((M.φ^[2 * t]) d₀).1.1.1.1.1 w₂.1) ∨
      (G.adj ((M.φ^[2 * (t - 1)]) d₀).1.1.1.1.1 w₁.1 ∧ G.adj ((M.φ^[2 * t]) d₀).1.1.1.1.1 w₁.1 ∧
       ∃ k l, 1 ≤ k ∧ k < l ∧ l + 1 < m_y ∧
         G.adj ((M.σ^[k]) ((M.φ^[2 * t]) d₀)).1.1.1.1.1 w₂.1 ∧ G.adj ((M.σ^[l]) ((M.φ^[2 * t]) d₀)).1.1.1.1.1 w₂.1) ∨
      (G.adj ((M.φ^[2 * (t - 1)]) d₀).1.1.1.1.1 w₂.1 ∧ G.adj ((M.φ^[2 * t]) d₀).1.1.1.1.1 w₂.1 ∧
       ∃ k l, 1 ≤ k ∧ k < l ∧ l + 1 < m_y ∧
         G.adj ((M.σ^[k]) ((M.φ^[2 * t]) d₀)).1.1.1.1.1 w₁.1 ∧ G.adj ((M.σ^[l]) ((M.φ^[2 * t]) d₀)).1.1.1.1.1 w₁.1) ∨
      (G.adj ((M.φ^[2 * (t - 1)]) d₀).1.1.1.1.1 w₁.1 ∧ G.adj ((M.φ^[2 * t]) d₀).1.1.1.1.1 w₂.1 ∧
       ∃ k l, 1 ≤ k ∧ k < l ∧ l + 1 < m_y ∧
         G.adj ((M.σ^[k]) ((M.φ^[2 * t]) d₀)).1.1.1.1.1 w₁.1 ∧ G.adj ((M.σ^[l]) ((M.φ^[2 * t]) d₀)).1.1.1.1.1 w₂.1) ∨
      (G.adj ((M.φ^[2 * (t - 1)]) d₀).1.1.1.1.1 w₂.1 ∧ G.adj ((M.φ^[2 * t]) d₀).1.1.1.1.1 w₁.1 ∧
       ∃ k l, 1 ≤ k ∧ k < l ∧ l + 1 < m_y ∧
         G.adj ((M.σ^[k]) ((M.φ^[2 * t]) d₀)).1.1.1.1.1 w₂.1 ∧ G.adj ((M.σ^[l]) ((M.φ^[2 * t]) d₀)).1.1.1.1.1 w₁.1)) :
    False := by
  have h5d : 5 ≤ Fintype.card W := by rw [← hGbr.1]; exact h5
  have hGbrd : G.dual.IsBrace := isBrace_dual hGbr
  have hpfd : HasBipartitePfaffianSigning G.dual := hasBipartitePfaffianSigning_dual.mp hpf
  have hdegWd := hasDegTwoW_dual hadj hdegW hdegU
  have hdegUd := hasDegTwoU_dual (hu₀ := hu₀) (w₁ := w₁) (w₂ := w₂) hadj hdegW
  let isoD := bicBoth_dual_iso hadj hdegW hdegU
  have hHbrd := isBrace_of_iso isoD (isBrace_dual hHbr)
  let M_d := SphereBipMap.ofIso isoD M.dual
  -- Combined dart equivalence Dart H ≃ Dart H_d
  let dDual : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) ≃ Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).dual :=
    { toFun := fun d ↦ ⟨((d.1.1.2, d.1.1.1), !d.1.2), d.2⟩
      invFun := fun d ↦ ⟨((d.1.1.2, d.1.1.1), !d.1.2), d.2⟩
      left_inv := fun d ↦ Subtype.ext (Prod.ext (Prod.ext rfl rfl) (Bool.not_not _))
      right_inv := fun d ↦ Subtype.ext (Prod.ext (Prod.ext rfl rfl) (Bool.not_not _)) }
  let md := dDual.trans (mapDartOfIso isoD)
  have hdDual_φ : ∀ d, M.dual.φ (dDual d) = dDual (M.φ d) := fun d ↦ by
    change M.dual.σ (Dart.rev (dDual d)) = dDual (M.σ (Dart.rev d))
    apply Subtype.ext; apply Prod.ext <;> [apply Prod.ext; skip] <;> simp [SphereBipMap.dual, dDual, Dart.rev]
  have hdDual_σ : ∀ d, M.dual.σ (dDual d) = dDual (M.σ d) := fun d ↦ by
    apply Subtype.ext; apply Prod.ext <;> [apply Prod.ext; skip] <;> simp [SphereBipMap.dual, dDual]
  have hmd_φ : ∀ k d, (M_d.φ^[k]) (md d) = md ((M.φ^[k]) d) := by
    intro k; induction k with
    | zero => intro d; rfl
    | succ k ih =>
      intro d
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      change (SphereBipMap.ofIso isoD M.dual).φ (mapDartOfIso isoD (dDual _)) = mapDartOfIso isoD (dDual _)
      rw [mapDartOfIso_φ, hdDual_φ]
  have hmd_σ : ∀ k d, (M_d.σ^[k]) (md d) = md ((M.σ^[k]) d) := by
    intro k; induction k with
    | zero => intro d; rfl
    | succ k ih =>
      intro d
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      change (SphereBipMap.ofIso isoD M.dual).σ (mapDartOfIso isoD (dDual _)) = mapDartOfIso isoD (dDual _)
      rw [mapDartOfIso_σ, hdDual_σ]
  have hmd_u : ∀ d, (md d).1.1.1.1.1 = d.1.1.2.1.1 := fun d ↦ rfl
  have hmd_w : ∀ d, (md d).1.1.2.1.1 = d.1.1.1.1.1 := fun d ↦ rfl
  have hdir_even : ∀ k, ((M.φ^[2 * k]) d₀).dir = true := fun k ↦ by
    induction k with
    | zero => exact hd₀_dir
    | succ k ih =>
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply',
        Dart.dir, M.φ_dir, Function.iterate_succ_apply', M.φ_dir, show ((M.φ^[2 * k]) d₀).1.2 = true from ih]; rfl
  have hdir_odd : ∀ k, ((M.φ^[2 * k + 1]) d₀).dir = false := fun k ↦ by
    rw [Function.iterate_succ_apply']; simp [Dart.dir, M.φ_dir, show ((M.φ^[2 * k]) d₀).1.2 = true from hdir_even k]
  let d₀' := md ((M.φ^[2 * t - 1]) d₀)
  let t' := n - t + 1
  have h2tm1 : 2 * t - 1 = 2 * (t - 1) + 1 := by omega
  have hd₀'_dir : d₀'.dir = true := by
    change !((M.φ^[2 * t - 1]) d₀).1.2 = true
    rw [h2tm1, show ((M.φ^[2 * (t - 1) + 1]) d₀).1.2 = false from hdir_odd (t - 1)]; rfl
  have hd₀'_φ : M_d.φ d₀' = md ((M.φ^[2 * t]) d₀) := by
    have := hmd_φ 1 ((M.φ^[2 * t - 1]) d₀)
    rw [Function.iterate_one, Function.iterate_one, ← Function.iterate_succ_apply' M.φ,
      Nat.succ_eq_add_one, show 2 * t - 1 + 1 = 2 * t by omega] at this
    exact this
  have hd₀'_φ_k : ∀ k, (M_d.φ^[k]) d₀' = md ((M.φ^[k + (2 * t - 1)]) d₀) := fun k ↦ by
    rw [hmd_φ k _, Function.iterate_add_apply]
  have hd₀'_face : M_d.faceOf d₀' = F := by
    have hface_iter : ∀ k, M.faceOf ((M.φ^[k]) d₀) = F := fun k ↦ by
      induction k with | zero => exact hd₀_face | succ k ih => rw [Function.iterate_succ_apply', M.faceOf_φ, ih]
    simpa [M_d, SphereBipMap.ofIso, SphereBipMap.dual, d₀', md, dDual, mapDartOfIso] using hface_iter (2 * t - 1)
  have hper' : (M_d.φ^[2 * n]) d₀' = d₀' := by
    rw [hd₀'_φ_k, show 2 * n + (2 * t - 1) = (2 * t - 1) + 2 * n by omega, Function.iterate_add_apply, hper]
  have hmin' : ∀ r, 0 < r → r < 2 * n → (M_d.φ^[r]) d₀' ≠ d₀' := fun r hr0 hrn heq ↦ by
    rw [hd₀'_φ_k] at heq
    have hinj := md.injective heq
    apply hmin r hr0 hrn
    apply (M.φ ^ (2 * t - 1)).injective
    change (M.φ^[2 * t - 1]) ((M.φ^[r]) d₀) = (M.φ^[2 * t - 1]) d₀
    rw [← Function.iterate_add_apply, show 2 * t - 1 + r = r + (2 * t - 1) by omega]
    exact hinj
  have hsurj' : ∀ d', M_d.faceOf d' = F → ∃ r < 2 * n, (M_d.φ^[r]) d₀' = d' := fun d' hd' ↦ by
    obtain ⟨d, rfl⟩ := md.surjective d'
    have hd_face : M.faceOf d = F := by
      simpa [M_d, SphereBipMap.ofIso, SphereBipMap.dual, md, dDual, mapDartOfIso] using hd'
    obtain ⟨r, hr, hreq⟩ := hsurj d hd_face
    by_cases hle : 2 * t - 1 ≤ r
    · refine ⟨r - (2 * t - 1), by omega, ?_⟩
      rw [hd₀'_φ_k, show r - (2 * t - 1) + (2 * t - 1) = r by omega, hreq]
    · refine ⟨2 * n + r - (2 * t - 1), by omega, ?_⟩
      rw [hd₀'_φ_k, show 2 * n + r - (2 * t - 1) + (2 * t - 1) = r + 2 * n by omega]
      rw [Function.iterate_add_apply, hper, hreq]
  -- Check x' = y and y' = x
  have htm1_w : ((M.φ^[2 * t - 1]) d₀).1.1.2 = ⟨w₁, hdegU.1⟩ := by
    have htail_next : ((M.φ^[2 * t]) d₀).tail = ((M.φ^[2 * t - 1]) d₀).head := by
      conv_lhs => rw [show 2 * t = (2 * t - 1) + 1 by omega]
      rw [Function.iterate_succ_apply', M.tail_φ]
    have hde_t := hdir_even t
    have hdo := hdir_odd (t - 1); rw [← h2tm1] at hdo
    rcases hd_t : (M.φ^[2 * t]) d₀ with ⟨⟨⟨ut, wt⟩, bt⟩, _⟩
    rcases hd_o : (M.φ^[2 * t - 1]) d₀ with ⟨⟨⟨uo, wo⟩, bo⟩, _⟩
    rw [hd_t] at hde_t hy_eq htail_next; rw [hd_o] at hdo htail_next
    dsimp [Dart.dir] at hde_t hdo; subst hde_t; subst hdo
    simp [Dart.tail, Dart.head] at htail_next; exact htail_next.symm.trans hy_eq
  have htm1_u : ((M.φ^[2 * t - 1]) d₀).1.1.1 = ((M.φ^[2 * (t - 1)]) d₀).1.1.1 := by
    have htail_odd : ((M.φ^[2 * t - 1]) d₀).tail = ((M.φ^[2 * (t - 1)]) d₀).head := by
      rw [h2tm1, Function.iterate_succ_apply', M.tail_φ]
    have hde := hdir_even (t - 1)
    have hdo := hdir_odd (t - 1); rw [← h2tm1] at hdo
    rcases hd_e : (M.φ^[2 * (t - 1)]) d₀ with ⟨⟨⟨ue, we⟩, be⟩, _⟩
    rcases hd_o : (M.φ^[2 * t - 1]) d₀ with ⟨⟨⟨uo, wo⟩, bo⟩, _⟩
    rw [hd_e] at hde htail_odd; rw [hd_o] at hdo htail_odd
    dsimp [Dart.dir] at hde hdo; subst hde; subst hdo
    simp [Dart.tail, Dart.head] at htail_odd; exact htail_odd
  have h2tp1_u : ((M.φ^[2 * t + 1]) d₀).1.1.1 = ((M.φ^[2 * t]) d₀).1.1.1 := by
    have htail_odd : ((M.φ^[2 * t + 1]) d₀).tail = ((M.φ^[2 * t]) d₀).head := by
      rw [Function.iterate_succ_apply', M.tail_φ]
    have hde := hdir_even t
    have hdo := hdir_odd t
    rcases hd_e : (M.φ^[2 * t]) d₀ with ⟨⟨⟨ue, we⟩, be⟩, _⟩
    rcases hd_o : (M.φ^[2 * t + 1]) d₀ with ⟨⟨⟨uo, wo⟩, bo⟩, _⟩
    rw [hd_e] at hde htail_odd; rw [hd_o] at hdo htail_odd
    dsimp [Dart.dir] at hde hdo; subst hde; subst hdo
    simp [Dart.tail, Dart.head] at htail_odd; exact htail_odd
  have h2tp2_eq : (M_d.φ^[2]) d₀' = md ((M.φ^[2 * t + 1]) d₀) := by
    rw [hd₀'_φ_k 2, show 2 + (2 * t - 1) = 2 * t + 1 by omega]
  have h2t'_eq : (M_d.φ^[2 * t']) d₀' = md (M.φ d₀) := by
    rw [hd₀'_φ_k (2 * t'), show 2 * t' + (2 * t - 1) = 1 + 2 * n by omega,
      Function.iterate_add_apply, hper, Function.iterate_one]
  have h2t'm1_eq : (M_d.φ^[2 * (t' - 1)]) d₀' = md ((M.φ^[2 * n - 1]) d₀) := by
    rw [hd₀'_φ_k (2 * (t' - 1)), show 2 * (t' - 1) + (2 * t - 1) = 2 * n - 1 by omega]
  have h2nm1_w : ((M.φ^[2 * n - 1]) d₀).1.1.2 = d₀.1.1.2 := by
    have htail : d₀.tail = ((M.φ^[2 * n - 1]) d₀).head := by
      conv_lhs => rw [← hper, show 2 * n = (2 * n - 1) + 1 by omega, Function.iterate_succ_apply', M.tail_φ]
    have hdo : ((M.φ^[2 * n - 1]) d₀).dir = false := by
      rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega]; exact hdir_odd (n - 1)
    rcases hd_o : (M.φ^[2 * n - 1]) d₀ with ⟨⟨⟨uo, wo⟩, bo⟩, _⟩
    rcases hd_0 : d₀ with ⟨⟨⟨u0, w0⟩, b0⟩, _⟩
    rw [hd_o] at hdo htail; rw [hd_0] at hd₀_dir htail
    dsimp [Dart.dir] at hd₀_dir hdo; subst hd₀_dir; subst hdo
    simp [Dart.tail, Dart.head] at htail; exact htail.symm
  have hφd0_w : (M.φ d₀).1.1.2 = ((M.φ^[2]) d₀).1.1.2 := by
    have htail : ((M.φ^[2]) d₀).tail = (M.φ d₀).head := by
      rw [Function.iterate_succ_apply', Function.iterate_one, M.tail_φ]
    have hde := hdir_even 1; rw [show 2 * 1 = 2 by omega] at hde
    have hdo := hdir_odd 0; simp only [Nat.mul_zero, Nat.zero_add, Function.iterate_one] at hdo
    rcases hd2 : (M.φ^[2]) d₀ with ⟨⟨⟨u2, w2⟩, b2⟩, _⟩
    rcases hd1 : M.φ d₀ with ⟨⟨⟨u1, w1⟩, b1⟩, _⟩
    rw [hd2] at hde htail; rw [hd1] at hdo htail
    dsimp [Dart.dir] at hde hdo; subst hde; subst hdo
    simp [Dart.tail, Dart.head] at htail; exact htail.symm
  have hφd0_u : (M.φ d₀).1.1.1 = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ := by
    have htail := M.tail_φ d₀
    have hdo := hdir_odd 0; simp only [Nat.mul_zero, Nat.zero_add, Function.iterate_one] at hdo
    rcases hd1 : M.φ d₀ with ⟨⟨⟨u1, w1⟩, b1⟩, _⟩
    rcases hd0 : d₀ with ⟨⟨⟨u0, w0⟩, b0⟩, _⟩
    rw [hd1] at hdo htail; rw [hd0] at hd₀_dir hx_eq htail
    dsimp [Dart.dir] at hd₀_dir hdo; subst hd₀_dir; subst hdo
    simp [Dart.tail, Dart.head] at htail; exact htail.trans hx_eq
  refine case6_kill_x_of_opp_y (G := G.dual) (u₀ := w₀) (u₁ := w₁.1) (u₂ := w₂.1) (w₀ := u₀)
    (hu₀ := w₂.2.symm) (w₁ := ⟨u₁, (u0_ne_u1_of_degW hdegW).symm⟩) (w₂ := ⟨u₂, hu₀.symm⟩)
    h5d hGbrd hpfd hadj hdegWd hdegUd hHbrd M_d ?_ F n hn d₀' hd₀'_face hd₀'_dir hper' hmin' hsurj'
    ?_ t' (by omega) (by omega) ?_ m_y hm_y ?_ ?_ ?_ ?_ ?_
  · intro hadj'
    have := (isoD.map_adj ⟨w₁, hdegU.1⟩ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩).mp
    exact hnotadj (this (by simpa [isoD, bicBoth_dual_iso] using hadj'))
  · apply Subtype.ext; apply Subtype.ext; change ((M.φ^[2 * t - 1]) d₀).1.1.2.1.1 = w₁.1
    rw [htm1_w]
  · apply Subtype.ext; apply Subtype.ext; rw [h2t'_eq]; change (M.φ d₀).1.1.1.1.1 = u₁
    rw [hφd0_u]
  · rw [hd₀'_φ, hmd_σ m_y _, hσy_per]
  · intro r hr0 hrm heq; rw [hd₀'_φ, hmd_σ r _] at heq; exact hσy_min r hr0 hrm (md.injective heq)
  · intro d' hd'
    obtain ⟨d, rfl⟩ := md.surjective d'
    have hd_tail : d.tail = Sum.inr ⟨w₁, hdegU.1⟩ := by
      rcases d with ⟨⟨⟨u, w⟩, b⟩, _⟩
      cases b <;> simp [md, dDual, mapDartOfIso, Dart.tail, isoD, bicBoth_dual_iso] at hd' ⊢
      exact Subtype.ext (Subtype.ext hd')
    obtain ⟨r, hr, hreq⟩ := hσy_surj d hd_tail
    exact ⟨r, hr, by rw [hd₀'_φ, hmd_σ r _, hreq]⟩
  · rw [h2t'm1_eq, h2t'_eq]
    change (G.adj u₁ ((M.φ^[2 * n - 1]) d₀).1.1.2.1.1 ∧ G.adj u₂ (M.φ d₀).1.1.2.1.1) ∨
           (G.adj u₂ ((M.φ^[2 * n - 1]) d₀).1.1.2.1.1 ∧ G.adj u₁ (M.φ d₀).1.1.2.1.1)
    rw [h2nm1_w, hφd0_w]; exact hx_opp
  · rw [h2tp2_eq, hd₀'_φ]
    dsimp only [d₀']
    simp only [hmd_σ, hmd_w]
    dsimp only [BipGraph.dual]
    rw [htm1_u, h2tp1_u]; exact hobs_y


/-! ### Part 4: Planar / obs4B reduction to expandBoth_nonadj_planar -/

private def HasSplitX
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (M : SphereBipMap (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂)) : Prop :=
  ∃ d₁x d₂x : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂),
    d₁x.tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧
    d₂x.tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧
    d₁x ≠ d₂x ∧
    G.adj u₂ (M.σ.symm d₂x).1.1.2.1.1 ∧
    (∀ w (hw0 : w ≠ w₀) (hw2 : (⟨w, hw0⟩ : {w : W // w ≠ w₀}) ≠ w₂), G.adj u₂ w →
      ∃ ha, inCyclicArc M.σ d₁x d₂x
        ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨⟨w, hw0⟩, hw2⟩), false), ha⟩) ∧
    (∀ w (hw0 : w ≠ w₀) (hw2 : (⟨w, hw0⟩ : {w : W // w ≠ w₀}) ≠ w₂), G.adj u₁ w →
      w ≠ (M.σ.symm d₂x).1.1.2.1.1 →
      ∃ ha, inCyclicArc M.σ d₂x d₁x
        ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨⟨w, hw0⟩, hw2⟩), false), ha⟩)

private def HasSplitY
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (M : SphereBipMap (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂)) : Prop :=
  ∃ d₁y d₂y : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂),
    d₁y.tail = Sum.inr ⟨w₁, hdegU.1⟩ ∧
    d₂y.tail = Sum.inr ⟨w₁, hdegU.1⟩ ∧
    d₁y ≠ d₂y ∧
    G.adj (M.σ.symm d₂y).1.1.1.1.1 w₂.1 ∧
    (∀ u (hu2 : u ≠ u₂) (hu0 : u ≠ u₀), G.adj u w₂.1 →
      ∃ ha, inCyclicArc M.σ d₁y d₂y
        ⟨((⟨⟨u, hu2⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩, ⟨w₁, hdegU.1⟩), true), ha⟩) ∧
    (∀ u (hu2 : u ≠ u₂) (hu0 : u ≠ u₀), G.adj u w₁.1 →
      u ≠ (M.σ.symm d₂y).1.1.1.1.1 →
      ∃ ha, inCyclicArc M.σ d₂y d₁y
        ⟨((⟨⟨u, hu2⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩, ⟨w₁, hdegU.1⟩), true), ha⟩)

private lemma hasSplitX_of_orbit
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (M : SphereBipMap (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (d₀ : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hd₀_tail : d₀.tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩)
    (m : ℕ) (hm : 3 ≤ m)
    (hper : (M.σ^[m]) d₀ = d₀)
    (hmin : ∀ r, 0 < r → r < m → (M.σ^[r]) d₀ ≠ d₀)
    (hsurj : ∀ d, d.tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ →
      ∃ r < m, (M.σ^[r]) d₀ = d)
    (a b : ℕ) (ha : a < m) (hb : b < m) (hab : a ≠ b)
    (hprev : G.adj u₂ ((M.σ^[(if b = 0 then m - 1 else b - 1)]) d₀).1.1.2.1.1)
    (h2 : ∀ r : Fin m, G.adj u₂ ((M.σ^[r.val]) d₀).1.1.2.1.1 →
      (a < b ∧ a ≤ r.val ∧ r.val < b) ∨ (b < a ∧ (a ≤ r.val ∨ r.val < b)))
    (h1 : ∀ r : Fin m, G.adj u₁ ((M.σ^[r.val]) d₀).1.1.2.1.1 →
      r.val ≠ (if b = 0 then m - 1 else b - 1) →
      (b < a ∧ b ≤ r.val ∧ r.val < a) ∨ (a < b ∧ (b ≤ r.val ∨ r.val < a))) :
    HasSplitX hdegW hdegU M := by
  have htail_iter : ∀ k, ((M.σ^[k]) d₀).tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ := fun k ↦ by
    induction k with | zero => exact hd₀_tail | succ k ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
  refine ⟨(M.σ^[a]) d₀, (M.σ^[b]) d₀, htail_iter a, htail_iter b,
    fun heq ↦ hab (orbit_inj_of_min_period M.σ d₀ hmin ha hb heq), ?_, ?_, ?_⟩
  · rw [orbit_symm_eq M.σ d₀ (by omega) hper hb]; exact hprev
  · intro w hw0 hw2 hadj2
    have hHad : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj
        ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨⟨w, hw0⟩, hw2⟩ := by
      simp only [bicBothGraph, bicontractU, bicontractW, deleteEdge, BipGraph.dual, ite_true]
      split_ifs with hw1
      · left; right; rw [← hw1]; exact ⟨hadj2, fun h ↦ hw0 h.2⟩
      · right; exact ⟨hadj2, fun h ↦ hw0 h.2⟩
    let d : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) :=
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨⟨w, hw0⟩, hw2⟩), false), hHad⟩
    obtain ⟨r, hr, hreq⟩ := hsurj d rfl
    refine ⟨hHad, ?_⟩
    change inCyclicArc M.σ _ _ d; rw [← hreq]
    exact inCyclicArc_of_orbit M.σ d₀ hper hmin ha hb hr hab (h2 ⟨r, hr⟩ (by rw [hreq]; exact hadj2))
  · intro w hw0 hw2 hadj1 hne_prev
    have hHad : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj
        ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨⟨w, hw0⟩, hw2⟩ := by
      simp only [bicBothGraph, bicontractU, bicontractW, deleteEdge, BipGraph.dual, ite_true]
      split_ifs with hw1
      · left; left; rw [← hw1]; exact ⟨hadj1, fun h ↦ hw0 h.2⟩
      · left; exact ⟨hadj1, fun h ↦ hw0 h.2⟩
    let d : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) :=
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, ⟨⟨w, hw0⟩, hw2⟩), false), hHad⟩
    obtain ⟨r, hr, hreq⟩ := hsurj d rfl
    refine ⟨hHad, ?_⟩
    change inCyclicArc M.σ _ _ d; rw [← hreq]
    have hr_ne : r ≠ (if b = 0 then m - 1 else b - 1) := fun h ↦ by
      apply hne_prev
      rw [orbit_symm_eq M.σ d₀ (by omega) hper hb, ← h, hreq]
    exact inCyclicArc_of_orbit M.σ d₀ hper hmin hb ha hr hab.symm (h1 ⟨r, hr⟩ (by rw [hreq]; exact hadj1) hr_ne)

private lemma hasSplitY_of_orbit
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (M : SphereBipMap (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (d₀ : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hd₀_tail : d₀.tail = Sum.inr ⟨w₁, hdegU.1⟩)
    (m : ℕ) (hm : 3 ≤ m)
    (hper : (M.σ^[m]) d₀ = d₀)
    (hmin : ∀ r, 0 < r → r < m → (M.σ^[r]) d₀ ≠ d₀)
    (hsurj : ∀ d, d.tail = Sum.inr ⟨w₁, hdegU.1⟩ → ∃ r < m, (M.σ^[r]) d₀ = d)
    (a b : ℕ) (ha : a < m) (hb : b < m) (hab : a ≠ b)
    (hprev : G.adj ((M.σ^[(if b = 0 then m - 1 else b - 1)]) d₀).1.1.1.1.1 w₂.1)
    (h2 : ∀ r : Fin m, G.adj ((M.σ^[r.val]) d₀).1.1.1.1.1 w₂.1 →
      (a < b ∧ a ≤ r.val ∧ r.val < b) ∨ (b < a ∧ (a ≤ r.val ∨ r.val < b)))
    (h1 : ∀ r : Fin m, G.adj ((M.σ^[r.val]) d₀).1.1.1.1.1 w₁.1 →
      r.val ≠ (if b = 0 then m - 1 else b - 1) →
      (b < a ∧ b ≤ r.val ∧ r.val < a) ∨ (a < b ∧ (b ≤ r.val ∨ r.val < a))) :
    HasSplitY hdegW hdegU M := by
  have htail_iter : ∀ k, ((M.σ^[k]) d₀).tail = Sum.inr ⟨w₁, hdegU.1⟩ := fun k ↦ by
    induction k with | zero => exact hd₀_tail | succ k ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
  refine ⟨(M.σ^[a]) d₀, (M.σ^[b]) d₀, htail_iter a, htail_iter b,
    fun heq ↦ hab (orbit_inj_of_min_period M.σ d₀ hmin ha hb heq), ?_, ?_, ?_⟩
  · rw [orbit_symm_eq M.σ d₀ (by omega) hper hb]; exact hprev
  · intro u hu2 hu0 hadj2
    have hHad : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj
        ⟨⟨u, hu2⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩ ⟨w₁, hdegU.1⟩ := by
      simp only [bicBothGraph, bicontractU, bicontractW, deleteEdge, BipGraph.dual, ite_true]
      split_ifs with hu1
      · right; left; rw [← hu1]; exact ⟨hadj2, fun h ↦ w₂.2 h.2⟩
      · right; exact ⟨hadj2, fun h ↦ w₂.2 h.2⟩
    let d : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) :=
      ⟨((⟨⟨u, hu2⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩, ⟨w₁, hdegU.1⟩), true), hHad⟩
    obtain ⟨r, hr, hreq⟩ := hsurj d rfl
    refine ⟨hHad, ?_⟩
    change inCyclicArc M.σ _ _ d; rw [← hreq]
    exact inCyclicArc_of_orbit M.σ d₀ hper hmin ha hb hr hab (h2 ⟨r, hr⟩ (by rw [hreq]; exact hadj2))
  · intro u hu2 hu0 hadj1 hne_prev
    have hHad : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj
        ⟨⟨u, hu2⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩ ⟨w₁, hdegU.1⟩ := by
      simp only [bicBothGraph, bicontractU, bicontractW, deleteEdge, BipGraph.dual, ite_true]
      split_ifs with hu1
      · left; left; rw [← hu1]; exact ⟨hadj1, fun h ↦ w₁.2 h.2⟩
      · left; exact ⟨hadj1, fun h ↦ w₁.2 h.2⟩
    let d : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) :=
      ⟨((⟨⟨u, hu2⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩, ⟨w₁, hdegU.1⟩), true), hHad⟩
    obtain ⟨r, hr, hreq⟩ := hsurj d rfl
    refine ⟨hHad, ?_⟩
    change inCyclicArc M.σ _ _ d; rw [← hreq]
    have hr_ne : r ≠ (if b = 0 then m - 1 else b - 1) := fun h ↦ by
      apply hne_prev
      rw [orbit_symm_eq M.σ d₀ (by omega) hper hb, ← h, hreq]
    exact inCyclicArc_of_orbit M.σ d₀ hper hmin hb ha hr hab.symm (h1 ⟨r, hr⟩ (by rw [hreq]; exact hadj1) hr_ne)

/-- Predicate capturing the 6 planar/obs4B outcomes of Case4Outcome. -/
private def IsPlanarOrObs4B (m : ℕ) (hm : 3 ≤ m) (A₁ A₂ : Fin m → Prop) : Prop :=
  (∃ (k : ℕ) (hk : k + 1 < m), A₂ ⟨k, by omega⟩ ∧ (∀ r : Fin m, A₂ r → r.val ≤ k) ∧ (∀ r : Fin m, A₁ r → k ≤ r.val)) ∨
  (∃ (k : ℕ) (hk : k + 1 < m), A₁ ⟨k, by omega⟩ ∧ (∀ r : Fin m, A₁ r → r.val ≤ k) ∧ (∀ r : Fin m, A₂ r → k ≤ r.val)) ∨
  (A₁ ⟨0, by omega⟩ ∧ A₂ ⟨0, by omega⟩ ∧ A₁ ⟨m - 1, by omega⟩ ∧ ¬ A₂ ⟨m - 1, by omega⟩ ∧
   A₂ ⟨1, by omega⟩ ∧ ∀ r : Fin m, 2 ≤ r.val → ¬ A₂ r) ∨
  (A₁ ⟨0, by omega⟩ ∧ A₂ ⟨0, by omega⟩ ∧ A₂ ⟨m - 1, by omega⟩ ∧ ¬ A₁ ⟨m - 1, by omega⟩ ∧
   A₁ ⟨1, by omega⟩ ∧ ∀ r : Fin m, 2 ≤ r.val → ¬ A₁ r) ∨
  (A₁ ⟨m - 1, by omega⟩ ∧ A₂ ⟨m - 1, by omega⟩ ∧ A₁ ⟨0, by omega⟩ ∧ ¬ A₂ ⟨0, by omega⟩ ∧
   A₂ ⟨m - 2, by omega⟩ ∧ ∀ r : Fin m, r.val + 2 < m → ¬ A₂ r) ∨
  (A₁ ⟨m - 1, by omega⟩ ∧ A₂ ⟨m - 1, by omega⟩ ∧ A₂ ⟨0, by omega⟩ ∧ ¬ A₁ ⟨0, by omega⟩ ∧
   A₁ ⟨m - 2, by omega⟩ ∧ ∀ r : Fin m, r.val + 2 < m → ¬ A₁ r)

/-- Transport HasSplitX along bicBoth_swapW_iso (when ¬ H.adj x y). -/
private lemma hasSplitX_swapW
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (M : SphereBipMap (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hnotadj : ¬ (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩)
    (hsx : HasSplitX hdegW hdegU M) :
    HasSplitX hdegW
      (⟨hdegU.1.symm, fun w ↦ (hdegU.2 w).trans or_comm⟩ : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₂ w₁)
      (SphereBipMap.ofIso (bicBoth_swapW_iso hdegW hdegU) M) := by
  let isoW := bicBoth_swapW_iso hdegW hdegU
  let M' := SphereBipMap.ofIso isoW M
  let md := mapDartOfIso isoW
  have hmd_σ : ∀ d, M'.σ (md d) = md (M.σ d) := mapDartOfIso_σ isoW M
  have hmd_σ_symm : ∀ d, M'.σ.symm (md d) = md (M.σ.symm d) := fun d ↦ by
    apply M'.σ.injective; rw [Equiv.apply_symm_apply, hmd_σ, Equiv.apply_symm_apply]
  have hmd_w_ne : ∀ d : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂),
      d.1.1.1 = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ →
      (md d).1.1.2.1.1 = d.1.1.2.1.1 := fun d hdu ↦ by
    have hne : d.1.1.2.1 ≠ w₁ := fun heq ↦
      hnotadj (by rw [← hdu, show (⟨w₁, hdegU.1⟩ : _) = d.1.1.2 from Subtype.ext heq.symm]; exact d.2)
    simp [md, mapDartOfIso, isoW, bicBoth_swapW_iso, hne]
  rcases hsx with ⟨d₁x, d₂x, ht1, ht2, hne, hprev, hsp2, hsp1⟩
  have htail_prev : (M.σ.symm d₂x).tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ := by
    have := M.tail_σ (M.σ.symm d₂x); rw [Equiv.apply_symm_apply] at this; exact this.symm.trans ht2
  have hprev_u : (M.σ.symm d₂x).1.1.1 = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ := by
    rcases hd : M.σ.symm d₂x with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [hd] at htail_prev; cases b <;> simp [Dart.tail] at htail_prev; exact htail_prev
  have hprev_w : (M'.σ.symm (md d₂x)).1.1.2.1.1 = (M.σ.symm d₂x).1.1.2.1.1 := by
    rw [hmd_σ_symm]; exact hmd_w_ne _ hprev_u
  have htail_md : ∀ d : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂),
      d.tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ →
      (md d).tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ := fun d hd ↦ by
    rcases d with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simp [md, mapDartOfIso, Dart.tail] at hd ⊢; exact hd
  refine ⟨md d₁x, md d₂x, htail_md d₁x ht1, htail_md d₂x ht2, fun h ↦ hne (md.injective h),
    by rw [hprev_w]; exact hprev, ?_, ?_⟩
  · intro w hw0 hw1 hadj2
    have hw2 : (⟨w, hw0⟩ : {w : W // w ≠ w₀}) ≠ w₂ := fun heq ↦ by
      have : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj
          ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩ := by
        simp only [bicBothGraph, bicontractU, bicontractW, deleteEdge, BipGraph.dual, ite_true]
        right; right; rw [← heq]; exact ⟨hadj2, fun h ↦ hw0 h.2⟩
      exact hnotadj this
    obtain ⟨ha, harc⟩ := hsp2 w hw0 hw2 hadj2
    have hmap := inCyclicArc_map md md.injective (fun d ↦ (hmd_σ d).symm) harc
    have ha' : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₂ w₁).adj ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨⟨w, hw0⟩, hw1⟩ := by
      have h := (isoW.map_adj _ _).mpr ha; simpa [isoW, bicBoth_swapW_iso, hw1] using h
    refine ⟨ha', ?_⟩
    convert hmap using 1
    apply Subtype.ext; apply Prod.ext <;> [apply Prod.ext; rfl]
    · rfl
    · apply Subtype.ext; simp [md, mapDartOfIso, isoW, bicBoth_swapW_iso, hw1]
  · intro w hw0 hw1 hadj1 hne_prev
    have hw2 : (⟨w, hw0⟩ : {w : W // w ≠ w₀}) ≠ w₂ := fun heq ↦ by
      have : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj
          ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩ := by
        simp only [bicBothGraph, bicontractU, bicontractW, deleteEdge, BipGraph.dual, ite_true]
        right; left; rw [← heq]; exact ⟨hadj1, fun h ↦ hw0 h.2⟩
      exact hnotadj this
    rw [hprev_w] at hne_prev
    obtain ⟨ha, harc⟩ := hsp1 w hw0 hw2 hadj1 hne_prev
    have hmap := inCyclicArc_map md md.injective (fun d ↦ (hmd_σ d).symm) harc
    have ha' : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₂ w₁).adj ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨⟨w, hw0⟩, hw1⟩ := by
      have h := (isoW.map_adj _ _).mpr ha; simpa [isoW, bicBoth_swapW_iso, hw1] using h
    refine ⟨ha', ?_⟩
    convert hmap using 1
    apply Subtype.ext; apply Prod.ext <;> [apply Prod.ext; rfl]
    · rfl
    · apply Subtype.ext; simp [md, mapDartOfIso, isoW, bicBoth_swapW_iso, hw1]

/-- Finish when HasSplitX already holds at x and y satisfies IsPlanarOrObs4B! -/
private lemma case6_finish_of_splitX_and_y6
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (M : SphereBipMap (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hnotadj : ¬ (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩)
    (hsx : HasSplitX hdegW hdegU M)
    (d_y0 : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hdy0_tail : d_y0.tail = Sum.inr ⟨w₁, hdegU.1⟩)
    (m_y : ℕ) (hm_y : 3 ≤ m_y)
    (hσy_per : (M.σ^[m_y]) d_y0 = d_y0)
    (hσy_min : ∀ r, 0 < r → r < m_y → (M.σ^[r]) d_y0 ≠ d_y0)
    (hσy_surj : ∀ d, d.tail = Sum.inr ⟨w₁, hdegU.1⟩ → ∃ r < m_y, (M.σ^[r]) d_y0 = d)
    (hy6 : IsPlanarOrObs4B m_y hm_y
      (fun r ↦ G.adj ((M.σ^[r.val]) d_y0).1.1.1.1.1 w₁.1)
      (fun r ↦ G.adj ((M.σ^[r.val]) d_y0).1.1.1.1.1 w₂.1)) :
    Nonempty (SphereBipMap G) := by
  -- Helper: finish directly from HasSplitX + HasSplitY
  have hdone : ∀ {G' : BipGraph U W} {w₁' w₂' : {w : W // w ≠ w₀}}
      (hGbr' : G'.IsBrace) (hpf' : HasBipartitePfaffianSigning G') (hadj' : G'.adj u₀ w₀)
      (hdegW' : HasDegTwoW (deleteEdge G' u₀ w₀) w₀ u₁ u₂)
      (hdegU' : HasDegTwoU (bicontractW (deleteEdge G' u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁' w₂')
      (hHbr' : (bicBothGraph G' u₀ u₁ u₂ w₀ hu₀ w₁' w₂').IsBrace)
      (M' : SphereBipMap (bicBothGraph G' u₀ u₁ u₂ w₀ hu₀ w₁' w₂'))
      (hnotadj' : ¬ (bicBothGraph G' u₀ u₁ u₂ w₀ hu₀ w₁' w₂').adj
        ⟨⟨u₁, hdegW'.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW' (congrArg Subtype.val h).symm⟩ ⟨w₁', hdegU'.1⟩),
      HasSplitX hdegW' hdegU' M' → HasSplitY hdegW' hdegU' M' → Nonempty (SphereBipMap G') := by
    intro G' w₁' w₂' hGbr' hpf' hadj' hdegW' hdegU' hHbr' M' hnotadj' hx hy
    rcases hx with ⟨d₁x, d₂x, ht1x, ht2x, hnex, hpx, h2x, h1x⟩
    rcases hy with ⟨d₁y, d₂y, ht1y, ht2y, hney, hpy, h2y, h1y⟩
    exact expandBoth_nonadj_planar h5 hGbr' hpf' hadj' hdegW' hdegU' hHbr' M' hnotadj'
      d₁y d₂y ht1y ht2y hney hpy h2y h1y d₁x d₂x ht1x ht2x hnex hpx h2x h1x
  -- Prove the 3 asymmetric cases (planar1, obs4B1L, obs4B1R) for ANY (w₁', w₂', M', d_y0')!
  have h3cases : ∀ (w₁' w₂' : {w : W // w ≠ w₀})
      (hdegU' : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁' w₂')
      (hHbr' : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁' w₂').IsBrace)
      (M' : SphereBipMap (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁' w₂'))
      (hnotadj' : ¬ (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁' w₂').adj
        ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁', hdegU'.1⟩)
      (hsx' : HasSplitX hdegW hdegU' M')
      (d_y0' : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁' w₂'))
      (hdy0'_tail : d_y0'.tail = Sum.inr ⟨w₁', hdegU'.1⟩)
      (hσy'_per : (M'.σ^[m_y]) d_y0' = d_y0')
      (hσy'_min : ∀ r, 0 < r → r < m_y → (M'.σ^[r]) d_y0' ≠ d_y0')
      (hσy'_surj : ∀ d, d.tail = Sum.inr ⟨w₁', hdegU'.1⟩ → ∃ r < m_y, (M'.σ^[r]) d_y0' = d),
      ((∃ (k : ℕ) (hk : k + 1 < m_y), G.adj ((M'.σ^[k]) d_y0').1.1.1.1.1 w₂'.1 ∧
        (∀ r : Fin m_y, G.adj ((M'.σ^[r.val]) d_y0').1.1.1.1.1 w₂'.1 → r.val ≤ k) ∧
        (∀ r : Fin m_y, G.adj ((M'.σ^[r.val]) d_y0').1.1.1.1.1 w₁'.1 → k ≤ r.val)) ∨
      (G.adj ((M'.σ^[0]) d_y0').1.1.1.1.1 w₁'.1 ∧ G.adj ((M'.σ^[0]) d_y0').1.1.1.1.1 w₂'.1 ∧
       G.adj ((M'.σ^[m_y - 1]) d_y0').1.1.1.1.1 w₁'.1 ∧ ¬ G.adj ((M'.σ^[m_y - 1]) d_y0').1.1.1.1.1 w₂'.1 ∧
       G.adj ((M'.σ^[1]) d_y0').1.1.1.1.1 w₂'.1 ∧ ∀ r : Fin m_y, 2 ≤ r.val → ¬ G.adj ((M'.σ^[r.val]) d_y0').1.1.1.1.1 w₂'.1) ∨
      (G.adj ((M'.σ^[m_y - 1]) d_y0').1.1.1.1.1 w₁'.1 ∧ G.adj ((M'.σ^[m_y - 1]) d_y0').1.1.1.1.1 w₂'.1 ∧
       G.adj ((M'.σ^[0]) d_y0').1.1.1.1.1 w₁'.1 ∧ ¬ G.adj ((M'.σ^[0]) d_y0').1.1.1.1.1 w₂'.1 ∧
       G.adj ((M'.σ^[m_y - 2]) d_y0').1.1.1.1.1 w₂'.1 ∧ ∀ r : Fin m_y, r.val + 2 < m_y → ¬ G.adj ((M'.σ^[r.val]) d_y0').1.1.1.1.1 w₂'.1)) →
      Nonempty (SphereBipMap G) := by
    intro w₁' w₂' hdegU' hHbr' M' hnotadj' hsx' d_y0' hdy0'_tail hσy'_per hσy'_min hσy'_surj hcase
    have htail_y : ∀ k, ((M'.σ^[k]) d_y0').tail = Sum.inr ⟨w₁', hdegU'.1⟩ := fun k ↦ by
      induction k with | zero => exact hdy0'_tail | succ k ih => rw [Function.iterate_succ_apply', M'.tail_σ, ih]
    have hu_inj : ∀ a b, a < m_y → b < m_y →
        ((M'.σ^[a]) d_y0').1.1.1.1.1 = ((M'.σ^[b]) d_y0').1.1.1.1.1 → a = b := fun a b ha hb heq ↦ by
      apply orbit_inj_of_min_period M'.σ d_y0' hσy'_min ha hb
      have hta := htail_y a; have htb := htail_y b
      rcases hda : (M'.σ^[a]) d_y0' with ⟨⟨⟨ua, wa⟩, ba⟩, _⟩
      rcases hdb : (M'.σ^[b]) d_y0' with ⟨⟨⟨ub, wb⟩, bb⟩, _⟩
      rw [hda] at hta heq; rw [hdb] at htb heq
      cases ba <;> cases bb <;> simp [Dart.tail] at hta htb
      exact Subtype.ext (Prod.ext (Prod.ext (Subtype.ext (Subtype.ext heq)) (hta.trans htb.symm)) rfl)
    have hu_ne : ∀ r, ((M'.σ^[r]) d_y0').1.1.1.1.1 ≠ u₀ ∧ ((M'.σ^[r]) d_y0').1.1.1.1.1 ≠ u₁ ∧ ((M'.σ^[r]) d_y0').1.1.1.1.1 ≠ u₂ := fun r ↦ by
      have htr := htail_y r
      rcases hdr : (M'.σ^[r]) d_y0' with ⟨⟨⟨ur, wr⟩, br⟩, hadjr⟩
      rw [hdr] at htr; cases br <;> simp [Dart.tail] at htr
      refine ⟨fun h ↦ ur.2 (Subtype.ext h), fun h ↦ ?_, ur.1.2⟩
      have hxu : ur = ⟨⟨u₁, hdegW.1⟩, fun h' ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h').symm⟩ :=
        Subtype.ext (Subtype.ext h)
      exact hnotadj' (hxu ▸ htr ▸ hadjr)
    rcases hcase with ⟨k, hk, h2k, h2, h1⟩ | ⟨h10, h20, h1m, hn2m, h21, hno2⟩ | ⟨h1m, h2m, h10, hn20, h2p, hno2⟩
    · -- planar1: a = 0, b = k + 1
      refine hdone hGbr hpf hadj hdegW hdegU' hHbr' M' hnotadj' hsx' ?_
      refine hasSplitY_of_orbit hdegW hdegU' M' d_y0' hdy0'_tail m_y hm_y hσy'_per hσy'_min hσy'_surj
        0 (k + 1) (by omega) (by omega) (by omega) ?_ ?_ ?_
      · simp [h2k]
      · intro r hr; left; have := h2 r hr; omega
      · intro r hr hne; right; simp at hne; have := h1 r hr; omega
    · -- obs4B1L
      by_cases h11 : G.adj ((M'.σ^[1]) d_y0').1.1.1.1.1 w₁'.1
      · -- Peel (u_s, w₁'.1) where u_s = u(d_y0')!
        let u_s := ((M'.σ^[0]) d_y0').1.1.1.1.1
        let u_a := ((M'.σ^[1]) d_y0').1.1.1.1.1
        let u_b := ((M'.σ^[m_y - 1]) d_y0').1.1.1.1.1
        let G' := deleteEdge G u_s w₁'.1
        have hGbr' : G'.IsBrace := isBrace_deleteEdge_sharedW_bicBoth hGbr hadj hdegW hdegU' hHbr'
          u_s u_a u_b (hu_ne 0) (hu_ne 1) (hu_ne (m_y - 1))
          (fun h ↦ by have := hu_inj 1 (m_y - 1) (by omega) (by omega) h; omega)
          (fun h ↦ by have := hu_inj 1 0 (by omega) (by omega) h; omega)
          (fun h ↦ by have := hu_inj (m_y - 1) 0 (by omega) (by omega) h; omega)
          h10 h20 h11 h1m
        have hpf' : HasBipartitePfaffianSigning G' :=
          hasBipartitePfaffianSigning_of_matchingMinor (hasMatchingMinor_of_deleteEdge G u_s w₁'.1) hpf
        have hadj' : G'.adj u₀ w₀ := ⟨hadj, fun h ↦ (hu_ne 0).1 h.1.symm⟩
        have hdegW' : HasDegTwoW (deleteEdge G' u₀ w₀) w₀ u₁ u₂ :=
          ⟨hdegW.1, fun u ↦ by
            have h0 := hdegW.2 u
            simp only [G', deleteEdge] at h0 ⊢
            simpa [w₁'.2.symm] using h0⟩
        have hdegU'G : HasDegTwoU (bicontractW (deleteEdge G' u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁' w₂' :=
          ⟨hdegU'.1, fun w ↦ by
            have h0ne : u₀ ≠ u_s := (hu_ne 0).1.symm
            have h1ne : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
            simp only [bicontractW, G', deleteEdge]
            have hiff : ((G.adj u₀ w.1 ∧ ¬(u₀ = u_s ∧ w.1 = w₁'.1)) ∧ ¬(u₀ = u₀ ∧ w.1 = w₀)) ↔
                (G.adj u₀ w.1 ∧ ¬(u₀ = u₀ ∧ w.1 = w₀)) := by simp [h0ne]
            have := hdegU'.2 w
            simp only [bicontractW, deleteEdge] at this
            simpa [h1ne, h0ne] using this⟩
        have hadj_iff : ∀ u w, (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁' w₂').adj u w ↔
            (bicBothGraph G' u₀ u₁ u₂ w₀ hu₀ w₁' w₂').adj u w := fun u w ↦ by
          have hus1 : u_s ≠ u₁ := (hu_ne 0).2.1
          have hus2 : u_s ≠ u₂ := (hu_ne 0).2.2
          have hw12 : w₂'.1 ≠ w₁'.1 := fun hc ↦ hdegU'.1 (Subtype.ext hc.symm)
          simp only [bicBothGraph, bicontractU, bicontractW, G', deleteEdge, BipGraph.dual]
          split_ifs with hw hu
          · simp only [hus1.symm, hus2.symm, false_and, not_false_eq_true, and_true]
          · constructor
            · rintro (⟨h, hne⟩ | ⟨h, hne⟩)
              · by_cases heq : u.1.1 = u_s
                · right; exact ⟨⟨by rw [heq]; exact h20, fun hc ↦ hw12 hc.2⟩, fun hc ↦ w₂'.2 hc.2⟩
                · left; exact ⟨⟨h, fun hc ↦ heq hc.1⟩, hne⟩
              · right; exact ⟨⟨h, fun hc ↦ hw12 hc.2⟩, hne⟩
            · rintro (⟨⟨h, _⟩, hne⟩ | ⟨⟨h, _⟩, hne⟩)
              · left; exact ⟨h, hne⟩
              · right; exact ⟨h, hne⟩
          · simp only [hus1.symm, hus2.symm, false_and, not_false_eq_true, and_true]
          · have hww : w.1.1 ≠ w₁'.1 := fun hc ↦ hw (Subtype.ext hc)
            simp only [hww, and_false, not_false_eq_true, and_true]
        let eG : BipGraph.Iso (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁' w₂') (bicBothGraph G' u₀ u₁ u₂ w₀ hu₀ w₁' w₂') :=
          { eU := Equiv.refl _, eW := Equiv.refl _, map_adj := fun u w ↦ (hadj_iff u w).symm }
        have hHbr'G : (bicBothGraph G' u₀ u₁ u₂ w₀ hu₀ w₁' w₂').IsBrace := isBrace_of_iso eG hHbr'
        let M'G := SphereBipMap.ofIso eG M'
        let md := mapDartOfIso eG
        have hmd_σ : ∀ k d, (M'G.σ^[k]) (md d) = md ((M'.σ^[k]) d) := mapDartOfIso_σ_iter eG M'
        have hnotadj'G : ¬ (bicBothGraph G' u₀ u₁ u₂ w₀ hu₀ w₁' w₂').adj
            ⟨⟨u₁, hdegW'.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW' (congrArg Subtype.val h).symm⟩ ⟨w₁', hdegU'G.1⟩ := fun h ↦
          hnotadj' ((hadj_iff _ _).mpr h)
        have hsx'G : HasSplitX hdegW' hdegU'G M'G := by
          rcases hsx' with ⟨d₁x, d₂x, ht1x, ht2x, hnex, hpx, h2x, h1x⟩
          have hmd_σ1 : ∀ d, M'G.σ (md d) = md (M'.σ d) := mapDartOfIso_σ eG M'
          have hmd_σs : ∀ d, M'G.σ.symm (md d) = md (M'.σ.symm d) := fun d ↦ by
            apply M'G.σ.injective; rw [Equiv.apply_symm_apply, hmd_σ1, Equiv.apply_symm_apply]
          refine ⟨md d₁x, md d₂x, ?_, ?_, fun h ↦ hnex (md.injective h), ?_, ?_, ?_⟩
          · rcases d₁x with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simpa [md, mapDartOfIso, Dart.tail, eG] using ht1x
          · rcases d₂x with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simpa [md, mapDartOfIso, Dart.tail, eG] using ht2x
          · rw [hmd_σs]; exact ⟨hpx, fun hc ↦ (hu_ne 0).2.2 hc.1.symm⟩
          · intro w hw0 hw2 ⟨hadj2, _⟩
            obtain ⟨ha, harc⟩ := h2x w hw0 hw2 hadj2
            exact ⟨(hadj_iff _ _).mp ha, inCyclicArc_map md md.injective (fun d ↦ (hmd_σ1 d).symm) harc⟩
          · intro w hw0 hw2 ⟨hadj1, _⟩ hne_p
            rw [hmd_σs] at hne_p
            obtain ⟨ha, harc⟩ := h1x w hw0 hw2 hadj1 hne_p
            exact ⟨(hadj_iff _ _).mp ha, inCyclicArc_map md md.injective (fun d ↦ (hmd_σ1 d).symm) harc⟩
        have hsy'G : HasSplitY hdegW' hdegU'G M'G := by
          refine hasSplitY_of_orbit hdegW' hdegU'G M'G (md d_y0') ?_ m_y hm_y
            (by rw [hmd_σ m_y d_y0', hσy'_per])
            (fun r hr0 hrm h ↦ by rw [hmd_σ r d_y0'] at h; exact hσy'_min r hr0 hrm (md.injective h))
            (fun d hd ↦ by
              obtain ⟨d0, rfl⟩ := md.surjective d
              have hd0 : d0.tail = Sum.inr ⟨w₁', hdegU'.1⟩ := by
                rcases d0 with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simpa [md, mapDartOfIso, Dart.tail, eG] using hd
              obtain ⟨r, hr, hreq⟩ := hσy'_surj d0 hd0
              exact ⟨r, hr, by rw [hmd_σ r d_y0', hreq]⟩)
            0 2 (by omega) (by omega) (by omega) ?_ ?_ ?_
          · rcases d_y0' with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simpa [md, mapDartOfIso, Dart.tail, eG] using hdy0'_tail
          · simp only [show (2 : ℕ) ≠ 0 by omega, ↓reduceIte, show 2 - 1 = 1 by omega, hmd_σ]
            exact ⟨h21, fun hc ↦ hdegU'.1 (Subtype.ext hc.2.symm)⟩
          · intro r hr
            rw [hmd_σ r.val d_y0'] at hr
            have hlt2 : r.val < 2 := by by_contra hge; exact hno2 r (by omega) hr.1
            left; omega
          · intro r hr hne
            rw [hmd_σ r.val d_y0'] at hr
            simp only [show (2 : ℕ) ≠ 0 by omega, ↓reduceIte, show 2 - 1 = 1 by omega] at hne
            have hr0 : r.val ≠ 0 := fun h0 ↦ hr.2 ⟨by rw [h0]; rfl, rfl⟩
            right; omega
        obtain ⟨MG'⟩ := hdone hGbr' hpf' hadj' hdegW' hdegU'G hHbr'G M'G hnotadj'G hsx'G hsy'G
        exact sphereBipMap_of_deleteEdge_sphereBipMap (by omega) hpf h10 hGbr MG'
      · -- ¬ h11: direct planar split after swapW!
        let isoW := bicBoth_swapW_iso hdegW hdegU'
        have hdegU_sw : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₂' w₁' :=
          ⟨hdegU'.1.symm, fun w ↦ (hdegU'.2 w).trans or_comm⟩
        have hHbr_sw : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₂' w₁').IsBrace := isBrace_of_iso isoW hHbr'
        let M_sw := SphereBipMap.ofIso isoW M'
        let md := mapDartOfIso isoW
        have hmd_σ : ∀ k d, (M_sw.σ^[k]) (md d) = md ((M'.σ^[k]) d) := mapDartOfIso_σ_iter isoW M'
        have hnotadj_sw : ¬ (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₂' w₁').adj
            ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₂', hdegU_sw.1⟩ := fun h ↦ by
          have := (isoW.map_adj ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁', hdegU'.1⟩).mp
          exact hnotadj' (this (by simpa [isoW, bicBoth_swapW_iso] using h))
        have hsx_sw := hasSplitX_swapW hdegW hdegU' M' hnotadj' hsx'
        have hsy_sw : HasSplitY hdegW hdegU_sw M_sw := by
          refine hasSplitY_of_orbit hdegW hdegU_sw M_sw (md d_y0') ?_ m_y hm_y
            (by rw [hmd_σ m_y d_y0', hσy'_per])
            (fun r hr0 hrm h ↦ by rw [hmd_σ r d_y0'] at h; exact hσy'_min r hr0 hrm (md.injective h))
            (fun d hd ↦ by
              obtain ⟨d0, rfl⟩ := md.surjective d
              have hd0 : d0.tail = Sum.inr ⟨w₁', hdegU'.1⟩ := by
                rcases d0 with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simp [md, mapDartOfIso, Dart.tail, isoW, bicBoth_swapW_iso] at hd ⊢
                exact isoW.eW.injective (by simpa [isoW, bicBoth_swapW_iso] using hd)
              obtain ⟨r, hr, hreq⟩ := hσy'_surj d0 hd0
              exact ⟨r, hr, by rw [hmd_σ r d_y0', hreq]⟩)
            2 1 (by omega) (by omega) (by omega) ?_ ?_ ?_
          · rcases d_y0' with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simp [md, mapDartOfIso, Dart.tail, isoW, bicBoth_swapW_iso] at hdy0'_tail ⊢
            rw [hdy0'_tail]; simp
          · simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, Nat.sub_self, hmd_σ]; exact h10
          · intro r hr; rw [hmd_σ r.val d_y0'] at hr
            have hr1 : r.val ≠ 1 := fun h1 ↦ h11 (h1 ▸ hr)
            right; refine ⟨by omega, ?_⟩; omega
          · intro r hr hne; rw [hmd_σ r.val d_y0'] at hr
            simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, Nat.sub_self] at hne
            have hlt2 : r.val < 2 := by by_contra hge; exact hno2 r (by omega) hr
            left; omega
        exact hdone hGbr hpf hadj hdegW hdegU_sw hHbr_sw M_sw hnotadj_sw hsx_sw hsy_sw
    · -- obs4B1R
      by_cases h1p : G.adj ((M'.σ^[m_y - 2]) d_y0').1.1.1.1.1 w₁'.1
      · -- Peel (u_s, w₁'.1) where u_s = u((M'.σ^[m_y - 1]) d_y0')!
        let u_s := ((M'.σ^[m_y - 1]) d_y0').1.1.1.1.1
        let u_a := ((M'.σ^[0]) d_y0').1.1.1.1.1
        let u_b := ((M'.σ^[m_y - 2]) d_y0').1.1.1.1.1
        let G' := deleteEdge G u_s w₁'.1
        have hGbr' : G'.IsBrace := isBrace_deleteEdge_sharedW_bicBoth hGbr hadj hdegW hdegU' hHbr'
          u_s u_a u_b (hu_ne (m_y - 1)) (hu_ne 0) (hu_ne (m_y - 2))
          (fun h ↦ by have := hu_inj 0 (m_y - 2) (by omega) (by omega) h; omega)
          (fun h ↦ by have := hu_inj 0 (m_y - 1) (by omega) (by omega) h; omega)
          (fun h ↦ by have := hu_inj (m_y - 2) (m_y - 1) (by omega) (by omega) h; omega)
          h1m h2m h10 h1p
        have hpf' : HasBipartitePfaffianSigning G' :=
          hasBipartitePfaffianSigning_of_matchingMinor (hasMatchingMinor_of_deleteEdge G u_s w₁'.1) hpf
        have hadj' : G'.adj u₀ w₀ := ⟨hadj, fun h ↦ (hu_ne (m_y - 1)).1 h.1.symm⟩
        have hdegW' : HasDegTwoW (deleteEdge G' u₀ w₀) w₀ u₁ u₂ :=
          ⟨hdegW.1, fun u ↦ by
            have h0 := hdegW.2 u
            simp only [G', deleteEdge] at h0 ⊢
            simpa [w₁'.2.symm] using h0⟩
        have hdegU'G : HasDegTwoU (bicontractW (deleteEdge G' u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁' w₂' :=
          ⟨hdegU'.1, fun w ↦ by
            have h0ne : u₀ ≠ u_s := (hu_ne (m_y - 1)).1.symm
            have h1ne : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
            have := hdegU'.2 w
            simp only [bicontractW, G', deleteEdge] at this ⊢
            simpa [h1ne, h0ne] using this⟩
        have hadj_iff : ∀ u w, (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁' w₂').adj u w ↔
            (bicBothGraph G' u₀ u₁ u₂ w₀ hu₀ w₁' w₂').adj u w := fun u w ↦ by
          have hus1 : u_s ≠ u₁ := (hu_ne (m_y - 1)).2.1
          have hus2 : u_s ≠ u₂ := (hu_ne (m_y - 1)).2.2
          have hw12 : w₂'.1 ≠ w₁'.1 := fun hc ↦ hdegU'.1 (Subtype.ext hc.symm)
          simp only [bicBothGraph, bicontractU, bicontractW, G', deleteEdge, BipGraph.dual]
          split_ifs with hw hu
          · simp only [hus1.symm, hus2.symm, false_and, not_false_eq_true, and_true]
          · constructor
            · rintro (⟨h, hne⟩ | ⟨h, hne⟩)
              · by_cases heq : u.1.1 = u_s
                · right; exact ⟨⟨by rw [heq]; exact h2m, fun hc ↦ hw12 hc.2⟩, fun hc ↦ w₂'.2 hc.2⟩
                · left; exact ⟨⟨h, fun hc ↦ heq hc.1⟩, hne⟩
              · right; exact ⟨⟨h, fun hc ↦ hw12 hc.2⟩, hne⟩
            · rintro (⟨⟨h, _⟩, hne⟩ | ⟨⟨h, _⟩, hne⟩)
              · left; exact ⟨h, hne⟩
              · right; exact ⟨h, hne⟩
          · simp only [hus1.symm, hus2.symm, false_and, not_false_eq_true, and_true]
          · have hww : w.1.1 ≠ w₁'.1 := fun hc ↦ hw (Subtype.ext hc)
            simp only [hww, and_false, not_false_eq_true, and_true]
        let eG : BipGraph.Iso (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁' w₂') (bicBothGraph G' u₀ u₁ u₂ w₀ hu₀ w₁' w₂') :=
          { eU := Equiv.refl _, eW := Equiv.refl _, map_adj := fun u w ↦ (hadj_iff u w).symm }
        have hHbr'G : (bicBothGraph G' u₀ u₁ u₂ w₀ hu₀ w₁' w₂').IsBrace := isBrace_of_iso eG hHbr'
        let M'G := SphereBipMap.ofIso eG M'
        let md := mapDartOfIso eG
        have hmd_σ : ∀ k d, (M'G.σ^[k]) (md d) = md ((M'.σ^[k]) d) := mapDartOfIso_σ_iter eG M'
        have hnotadj'G : ¬ (bicBothGraph G' u₀ u₁ u₂ w₀ hu₀ w₁' w₂').adj
            ⟨⟨u₁, hdegW'.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW' (congrArg Subtype.val h).symm⟩ ⟨w₁', hdegU'G.1⟩ := fun h ↦
          hnotadj' ((hadj_iff _ _).mpr h)
        have hsx'G : HasSplitX hdegW' hdegU'G M'G := by
          rcases hsx' with ⟨d₁x, d₂x, ht1x, ht2x, hnex, hpx, h2x, h1x⟩
          have hmd_σ1 : ∀ d, M'G.σ (md d) = md (M'.σ d) := mapDartOfIso_σ eG M'
          have hmd_σs : ∀ d, M'G.σ.symm (md d) = md (M'.σ.symm d) := fun d ↦ by
            apply M'G.σ.injective; rw [Equiv.apply_symm_apply, hmd_σ1, Equiv.apply_symm_apply]
          refine ⟨md d₁x, md d₂x, ?_, ?_, fun h ↦ hnex (md.injective h), ?_, ?_, ?_⟩
          · rcases d₁x with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simpa [md, mapDartOfIso, Dart.tail, eG] using ht1x
          · rcases d₂x with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simpa [md, mapDartOfIso, Dart.tail, eG] using ht2x
          · rw [hmd_σs]; exact ⟨hpx, fun hc ↦ (hu_ne (m_y - 1)).2.2 hc.1.symm⟩
          · intro w hw0 hw2 ⟨hadj2, _⟩
            obtain ⟨ha, harc⟩ := h2x w hw0 hw2 hadj2
            exact ⟨(hadj_iff _ _).mp ha, inCyclicArc_map md md.injective (fun d ↦ (hmd_σ1 d).symm) harc⟩
          · intro w hw0 hw2 ⟨hadj1, _⟩ hne_p
            rw [hmd_σs] at hne_p
            obtain ⟨ha, harc⟩ := h1x w hw0 hw2 hadj1 hne_p
            exact ⟨(hadj_iff _ _).mp ha, inCyclicArc_map md md.injective (fun d ↦ (hmd_σ1 d).symm) harc⟩
        -- Now in G', w₁' is in [0..m_y-2] and w₂' is in {m_y-2, m_y-1}; swap w₁' ↔ w₂' and use a = 0, b = m_y - 1!
        let isoW := bicBoth_swapW_iso hdegW' hdegU'G
        have hdegU_sw : HasDegTwoU (bicontractW (deleteEdge G' u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₂' w₁' :=
          ⟨hdegU'G.1.symm, fun w ↦ (hdegU'G.2 w).trans or_comm⟩
        have hHbr_sw : (bicBothGraph G' u₀ u₁ u₂ w₀ hu₀ w₂' w₁').IsBrace := isBrace_of_iso isoW hHbr'G
        let M_sw := SphereBipMap.ofIso isoW M'G
        let md2 := mapDartOfIso isoW
        have hmd2_σ : ∀ k d, (M_sw.σ^[k]) (md2 d) = md2 ((M'G.σ^[k]) d) := mapDartOfIso_σ_iter isoW M'G
        have hnotadj_sw : ¬ (bicBothGraph G' u₀ u₁ u₂ w₀ hu₀ w₂' w₁').adj
            ⟨⟨u₁, hdegW'.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW' (congrArg Subtype.val h).symm⟩ ⟨w₂', hdegU_sw.1⟩ := fun h ↦ by
          have := (isoW.map_adj ⟨⟨u₁, hdegW'.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW' (congrArg Subtype.val h).symm⟩ ⟨w₁', hdegU'G.1⟩).mp
          exact hnotadj'G (this (by simpa [isoW, bicBoth_swapW_iso] using h))
        have hsx_sw := hasSplitX_swapW hdegW' hdegU'G M'G hnotadj'G hsx'G
        have hsy_sw : HasSplitY hdegW' hdegU_sw M_sw := by
          refine hasSplitY_of_orbit hdegW' hdegU_sw M_sw (md2 (md d_y0')) ?_ m_y hm_y
            (by rw [hmd2_σ m_y _, hmd_σ m_y d_y0', hσy'_per])
            (fun r hr0 hrm h ↦ by rw [hmd2_σ r _, hmd_σ r d_y0'] at h; exact hσy'_min r hr0 hrm (md.injective (md2.injective h)))
            (fun d hd ↦ by
              obtain ⟨d1, rfl⟩ := md2.surjective d
              obtain ⟨d0, rfl⟩ := md.surjective d1
              have hd0 : d0.tail = Sum.inr ⟨w₁', hdegU'.1⟩ := by
                rcases d0 with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simp [md2, md, mapDartOfIso, Dart.tail, eG, isoW, bicBoth_swapW_iso] at hd ⊢
                exact isoW.eW.injective (by simpa [isoW, bicBoth_swapW_iso] using hd)
              obtain ⟨r, hr, hreq⟩ := hσy'_surj d0 hd0
              exact ⟨r, hr, by rw [hmd2_σ r _, hmd_σ r d_y0', hreq]⟩)
            0 (m_y - 1) (by omega) (by omega) (by omega) ?_ ?_ ?_
          · rcases d_y0' with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simp [md2, md, mapDartOfIso, Dart.tail, eG, isoW, bicBoth_swapW_iso] at hdy0'_tail ⊢
            rw [hdy0'_tail]; simp
          · simp only [show m_y - 1 ≠ 0 by omega, ↓reduceIte, show m_y - 1 - 1 = m_y - 2 by omega, hmd2_σ, hmd_σ]
            exact ⟨h1p, fun hc ↦ by have := hu_inj (m_y - 2) (m_y - 1) (by omega) (by omega) hc.1; omega⟩
          · intro r hr; rw [hmd2_σ r.val _, hmd_σ r.val d_y0'] at hr
            have hrm : r.val ≠ m_y - 1 := fun hm' ↦ hr.2 ⟨by rw [hm']; rfl, rfl⟩
            left; omega
          · intro r hr hne; rw [hmd2_σ r.val _, hmd_σ r.val d_y0'] at hr
            simp only [show m_y - 1 ≠ 0 by omega, ↓reduceIte, show m_y - 1 - 1 = m_y - 2 by omega] at hne
            have hge : m_y - 2 ≤ r.val := by by_contra hlt; exact hno2 r (by omega) hr.1
            right; omega
        obtain ⟨MG'⟩ := hdone hGbr' hpf' hadj' hdegW' hdegU_sw hHbr_sw M_sw hnotadj_sw hsx_sw hsy_sw
        exact sphereBipMap_of_deleteEdge_sphereBipMap (by omega) hpf h1m hGbr MG'
      · -- ¬ h1p: direct planar split WITHOUT swapW! a = m_y - 2, b = 0!
        refine hdone hGbr hpf hadj hdegW hdegU' hHbr' M' hnotadj' hsx' ?_
        refine hasSplitY_of_orbit hdegW hdegU' M' d_y0' hdy0'_tail m_y hm_y hσy'_per hσy'_min hσy'_surj
          (m_y - 2) 0 (by omega) (by omega) (by omega) ?_ ?_ ?_
        · simp [h2m]
        · intro r hr
          have hge : m_y - 2 ≤ r.val := by by_contra hlt; exact hno2 r (by omega) hr
          right; omega
        · intro r hr hne
          simp at hne
          have hrp : r.val ≠ m_y - 2 := fun hp ↦ h1p (hp ▸ hr)
          left; omega
  -- Now dispatch all 6 cases of hy6 (using swapW for the 3 symmetric ones)
  rcases hy6 with h1 | h2 | h3 | h4 | h5' | h6
  · exact h3cases w₁ w₂ hdegU hHbr M hnotadj hsx d_y0 hdy0_tail hσy_per hσy_min hσy_surj (Or.inl h1)
  · let isoW := bicBoth_swapW_iso hdegW hdegU
    have hdegU' : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₂ w₁ :=
      ⟨hdegU.1.symm, fun w ↦ (hdegU.2 w).trans or_comm⟩
    have hHbr' := isBrace_of_iso isoW hHbr
    let M' := SphereBipMap.ofIso isoW M; let md := mapDartOfIso isoW
    have hmd_σ : ∀ k d, (M'.σ^[k]) (md d) = md ((M.σ^[k]) d) := mapDartOfIso_σ_iter isoW M
    have hnotadj' : ¬ (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₂ w₁).adj
        ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₂, hdegU'.1⟩ := fun h ↦ by
      have := (isoW.map_adj ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩).mp
      exact hnotadj (this (by simpa [isoW, bicBoth_swapW_iso] using h))
    refine h3cases w₂ w₁ hdegU' hHbr' M' hnotadj' (hasSplitX_swapW hdegW hdegU M hnotadj hsx) (md d_y0) ?_
      (by rw [hmd_σ m_y d_y0, hσy_per])
      (fun r hr0 hrm h ↦ by rw [hmd_σ r d_y0] at h; exact hσy_min r hr0 hrm (md.injective h))
      (fun d hd ↦ by
        obtain ⟨d0, rfl⟩ := md.surjective d
        have hd0 : d0.tail = Sum.inr ⟨w₁, hdegU.1⟩ := by
          rcases d0 with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simp [md, mapDartOfIso, Dart.tail, isoW, bicBoth_swapW_iso] at hd ⊢
          exact isoW.eW.injective (by simpa [isoW, bicBoth_swapW_iso] using hd)
        obtain ⟨r, hr, hreq⟩ := hσy_surj d0 hd0
        exact ⟨r, hr, by rw [hmd_σ r d_y0, hreq]⟩)
      (Or.inl (by simp only [hmd_σ]; exact h2))
    · rcases d_y0 with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simp [md, mapDartOfIso, Dart.tail, isoW, bicBoth_swapW_iso] at hdy0_tail ⊢
      rw [hdy0_tail]; simp
  · exact h3cases w₁ w₂ hdegU hHbr M hnotadj hsx d_y0 hdy0_tail hσy_per hσy_min hσy_surj (Or.inr (Or.inl h3))
  · let isoW := bicBoth_swapW_iso hdegW hdegU
    have hdegU' : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₂ w₁ :=
      ⟨hdegU.1.symm, fun w ↦ (hdegU.2 w).trans or_comm⟩
    have hHbr' := isBrace_of_iso isoW hHbr
    let M' := SphereBipMap.ofIso isoW M; let md := mapDartOfIso isoW
    have hmd_σ : ∀ k d, (M'.σ^[k]) (md d) = md ((M.σ^[k]) d) := mapDartOfIso_σ_iter isoW M
    have hnotadj' : ¬ (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₂ w₁).adj
        ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₂, hdegU'.1⟩ := fun h ↦ by
      have := (isoW.map_adj ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩).mp
      exact hnotadj (this (by simpa [isoW, bicBoth_swapW_iso] using h))
    refine h3cases w₂ w₁ hdegU' hHbr' M' hnotadj' (hasSplitX_swapW hdegW hdegU M hnotadj hsx) (md d_y0) ?_
      (by rw [hmd_σ m_y d_y0, hσy_per])
      (fun r hr0 hrm h ↦ by rw [hmd_σ r d_y0] at h; exact hσy_min r hr0 hrm (md.injective h))
      (fun d hd ↦ by
        obtain ⟨d0, rfl⟩ := md.surjective d
        have hd0 : d0.tail = Sum.inr ⟨w₁, hdegU.1⟩ := by
          rcases d0 with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simp [md, mapDartOfIso, Dart.tail, isoW, bicBoth_swapW_iso] at hd ⊢
          exact isoW.eW.injective (by simpa [isoW, bicBoth_swapW_iso] using hd)
        obtain ⟨r, hr, hreq⟩ := hσy_surj d0 hd0
        exact ⟨r, hr, by rw [hmd_σ r d_y0, hreq]⟩)
      (Or.inr (Or.inl (by simp only [hmd_σ]; exact ⟨h4.2.1, h4.1, h4.2.2⟩)))
    · rcases d_y0 with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simp [md, mapDartOfIso, Dart.tail, isoW, bicBoth_swapW_iso] at hdy0_tail ⊢
      rw [hdy0_tail]; simp
  · exact h3cases w₁ w₂ hdegU hHbr M hnotadj hsx d_y0 hdy0_tail hσy_per hσy_min hσy_surj (Or.inr (Or.inr h5'))
  · let isoW := bicBoth_swapW_iso hdegW hdegU
    have hdegU' : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₂ w₁ :=
      ⟨hdegU.1.symm, fun w ↦ (hdegU.2 w).trans or_comm⟩
    have hHbr' := isBrace_of_iso isoW hHbr
    let M' := SphereBipMap.ofIso isoW M; let md := mapDartOfIso isoW
    have hmd_σ : ∀ k d, (M'.σ^[k]) (md d) = md ((M.σ^[k]) d) := mapDartOfIso_σ_iter isoW M
    have hnotadj' : ¬ (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₂ w₁).adj
        ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₂, hdegU'.1⟩ := fun h ↦ by
      have := (isoW.map_adj ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩).mp
      exact hnotadj (this (by simpa [isoW, bicBoth_swapW_iso] using h))
    refine h3cases w₂ w₁ hdegU' hHbr' M' hnotadj' (hasSplitX_swapW hdegW hdegU M hnotadj hsx) (md d_y0) ?_
      (by rw [hmd_σ m_y d_y0, hσy_per])
      (fun r hr0 hrm h ↦ by rw [hmd_σ r d_y0] at h; exact hσy_min r hr0 hrm (md.injective h))
      (fun d hd ↦ by
        obtain ⟨d0, rfl⟩ := md.surjective d
        have hd0 : d0.tail = Sum.inr ⟨w₁, hdegU.1⟩ := by
          rcases d0 with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simp [md, mapDartOfIso, Dart.tail, isoW, bicBoth_swapW_iso] at hd ⊢
          exact isoW.eW.injective (by simpa [isoW, bicBoth_swapW_iso] using hd)
        obtain ⟨r, hr, hreq⟩ := hσy_surj d0 hd0
        exact ⟨r, hr, by rw [hmd_σ r d_y0, hreq]⟩)
      (Or.inr (Or.inr (by simp only [hmd_σ]; exact ⟨h6.2.1, h6.1, h6.2.2⟩)))
    · rcases d_y0 with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simp [md, mapDartOfIso, Dart.tail, isoW, bicBoth_swapW_iso] at hdy0_tail ⊢
      rw [hdy0_tail]; simp

/-- Finish when BOTH x and y satisfy IsPlanarOrObs4B! -/
private lemma case6_finish_of_x6_and_y6
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (M : SphereBipMap (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hnotadj : ¬ (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩)
    (d_x0 : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hdx0_tail : d_x0.tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩)
    (m_x : ℕ) (hm_x : 3 ≤ m_x)
    (hσx_per : (M.σ^[m_x]) d_x0 = d_x0)
    (hσx_min : ∀ r, 0 < r → r < m_x → (M.σ^[r]) d_x0 ≠ d_x0)
    (hσx_surj : ∀ d, d.tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ →
      ∃ r < m_x, (M.σ^[r]) d_x0 = d)
    (d_y0 : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hdy0_tail : d_y0.tail = Sum.inr ⟨w₁, hdegU.1⟩)
    (m_y : ℕ) (hm_y : 3 ≤ m_y)
    (hσy_per : (M.σ^[m_y]) d_y0 = d_y0)
    (hσy_min : ∀ r, 0 < r → r < m_y → (M.σ^[r]) d_y0 ≠ d_y0)
    (hσy_surj : ∀ d, d.tail = Sum.inr ⟨w₁, hdegU.1⟩ → ∃ r < m_y, (M.σ^[r]) d_y0 = d)
    (hx6 : IsPlanarOrObs4B m_x hm_x
      (fun r ↦ G.adj u₁ ((M.σ^[r.val]) d_x0).1.1.2.1.1)
      (fun r ↦ G.adj u₂ ((M.σ^[r.val]) d_x0).1.1.2.1.1))
    (hy6 : IsPlanarOrObs4B m_y hm_y
      (fun r ↦ G.adj ((M.σ^[r.val]) d_y0).1.1.1.1.1 w₁.1)
      (fun r ↦ G.adj ((M.σ^[r.val]) d_y0).1.1.1.1.1 w₂.1)) :
    Nonempty (SphereBipMap G) := by
  -- Helper: handle the 3 asymmetric cases (planar1, obs4B1L, obs4B1R) at x for any (u₁', u₂', M', d_x0', d_y0')
  have h3cases : ∀ (u₁' u₂' : U) (hu₀' : u₀ ≠ u₂')
      (hdegW' : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁' u₂')
      (hdegU' : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁' u₂') ⟨u₀, hu₀'⟩ w₁ w₂)
      (hHbr' : (bicBothGraph G u₀ u₁' u₂' w₀ hu₀' w₁ w₂).IsBrace)
      (M' : SphereBipMap (bicBothGraph G u₀ u₁' u₂' w₀ hu₀' w₁ w₂))
      (hnotadj' : ¬ (bicBothGraph G u₀ u₁' u₂' w₀ hu₀' w₁ w₂).adj
        ⟨⟨u₁', hdegW'.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW' (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU'.1⟩)
      (d_x0' : Dart (bicBothGraph G u₀ u₁' u₂' w₀ hu₀' w₁ w₂))
      (hdx0'_tail : d_x0'.tail = Sum.inl ⟨⟨u₁', hdegW'.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW' (congrArg Subtype.val h).symm⟩)
      (hσx'_per : (M'.σ^[m_x]) d_x0' = d_x0')
      (hσx'_min : ∀ r, 0 < r → r < m_x → (M'.σ^[r]) d_x0' ≠ d_x0')
      (hσx'_surj : ∀ d, d.tail = Sum.inl ⟨⟨u₁', hdegW'.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW' (congrArg Subtype.val h).symm⟩ →
        ∃ r < m_x, (M'.σ^[r]) d_x0' = d)
      (d_y0' : Dart (bicBothGraph G u₀ u₁' u₂' w₀ hu₀' w₁ w₂))
      (hdy0'_tail : d_y0'.tail = Sum.inr ⟨w₁, hdegU'.1⟩)
      (hσy'_per : (M'.σ^[m_y]) d_y0' = d_y0')
      (hσy'_min : ∀ r, 0 < r → r < m_y → (M'.σ^[r]) d_y0' ≠ d_y0')
      (hσy'_surj : ∀ d, d.tail = Sum.inr ⟨w₁, hdegU'.1⟩ → ∃ r < m_y, (M'.σ^[r]) d_y0' = d)
      (hy6' : IsPlanarOrObs4B m_y hm_y
        (fun r ↦ G.adj ((M'.σ^[r.val]) d_y0').1.1.1.1.1 w₁.1)
        (fun r ↦ G.adj ((M'.σ^[r.val]) d_y0').1.1.1.1.1 w₂.1)),
      ((∃ (k : ℕ) (hk : k + 1 < m_x), G.adj u₂' ((M'.σ^[k]) d_x0').1.1.2.1.1 ∧
        (∀ r : Fin m_x, G.adj u₂' ((M'.σ^[r.val]) d_x0').1.1.2.1.1 → r.val ≤ k) ∧
        (∀ r : Fin m_x, G.adj u₁' ((M'.σ^[r.val]) d_x0').1.1.2.1.1 → k ≤ r.val)) ∨
      (G.adj u₁' ((M'.σ^[0]) d_x0').1.1.2.1.1 ∧ G.adj u₂' ((M'.σ^[0]) d_x0').1.1.2.1.1 ∧
       G.adj u₁' ((M'.σ^[m_x - 1]) d_x0').1.1.2.1.1 ∧ ¬ G.adj u₂' ((M'.σ^[m_x - 1]) d_x0').1.1.2.1.1 ∧
       G.adj u₂' ((M'.σ^[1]) d_x0').1.1.2.1.1 ∧ ∀ r : Fin m_x, 2 ≤ r.val → ¬ G.adj u₂' ((M'.σ^[r.val]) d_x0').1.1.2.1.1) ∨
      (G.adj u₁' ((M'.σ^[m_x - 1]) d_x0').1.1.2.1.1 ∧ G.adj u₂' ((M'.σ^[m_x - 1]) d_x0').1.1.2.1.1 ∧
       G.adj u₁' ((M'.σ^[0]) d_x0').1.1.2.1.1 ∧ ¬ G.adj u₂' ((M'.σ^[0]) d_x0').1.1.2.1.1 ∧
       G.adj u₂' ((M'.σ^[m_x - 2]) d_x0').1.1.2.1.1 ∧ ∀ r : Fin m_x, r.val + 2 < m_x → ¬ G.adj u₂' ((M'.σ^[r.val]) d_x0').1.1.2.1.1)) →
      Nonempty (SphereBipMap G) := by
    intro u₁' u₂' hu₀' hdegW' hdegU' hHbr' M' hnotadj' d_x0' hdx0'_tail hσx'_per hσx'_min hσx'_surj
      d_y0' hdy0'_tail hσy'_per hσy'_min hσy'_surj hy6' hcase
    have htail_x : ∀ k, ((M'.σ^[k]) d_x0').tail = Sum.inl ⟨⟨u₁', hdegW'.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW' (congrArg Subtype.val h).symm⟩ := fun k ↦ by
      induction k with | zero => exact hdx0'_tail | succ k ih => rw [Function.iterate_succ_apply', M'.tail_σ, ih]
    have htail_y : ∀ k, ((M'.σ^[k]) d_y0').tail = Sum.inr ⟨w₁, hdegU'.1⟩ := fun k ↦ by
      induction k with | zero => exact hdy0'_tail | succ k ih => rw [Function.iterate_succ_apply', M'.tail_σ, ih]
    have hw_inj : ∀ a b, a < m_x → b < m_x →
        ((M'.σ^[a]) d_x0').1.1.2.1.1 = ((M'.σ^[b]) d_x0').1.1.2.1.1 → a = b := fun a b ha hb heq ↦ by
      apply orbit_inj_of_min_period M'.σ d_x0' hσx'_min ha hb
      have hta := htail_x a; have htb := htail_x b
      rcases hda : (M'.σ^[a]) d_x0' with ⟨⟨⟨ua, wa⟩, ba⟩, _⟩
      rcases hdb : (M'.σ^[b]) d_x0' with ⟨⟨⟨ub, wb⟩, bb⟩, _⟩
      rw [hda] at hta heq; rw [hdb] at htb heq
      cases ba <;> cases bb <;> simp [Dart.tail] at hta htb
      exact Subtype.ext (Prod.ext (Prod.ext (hta.trans htb.symm) (Subtype.ext (Subtype.ext heq))) rfl)
    have hw_ne : ∀ r, ((M'.σ^[r]) d_x0').1.1.2.1.1 ≠ w₀ ∧ ((M'.σ^[r]) d_x0').1.1.2.1.1 ≠ w₁.1 ∧ ((M'.σ^[r]) d_x0').1.1.2.1.1 ≠ w₂.1 := fun r ↦ by
      have htr := htail_x r
      rcases hdr : (M'.σ^[r]) d_x0' with ⟨⟨⟨ur, wr⟩, br⟩, hadjr⟩
      rw [hdr] at htr; cases br <;> simp [Dart.tail] at htr
      refine ⟨wr.1.2, fun h ↦ ?_, fun h ↦ wr.2 (Subtype.ext h)⟩
      have hyw : wr = ⟨w₁, hdegU'.1⟩ := Subtype.ext (Subtype.ext h)
      exact hnotadj' (htr ▸ hyw ▸ hadjr)
    -- Helper: peel shared edge (u₁', w_s) where w_s = w((M'.σ^[idx]) d_x0')
    have hpeel : ∀ (w_s : W) (hws_ne : w_s ≠ w₀ ∧ w_s ≠ w₁.1 ∧ w_s ≠ w₂.1)
        (hs1 : G.adj u₁' w_s) (hs2 : G.adj u₂' w_s) (hGbr_del : (deleteEdge G u₁' w_s).IsBrace),
        let G' := deleteEdge G u₁' w_s
        ∀ (hsplit : ∀ (hdegW'G : HasDegTwoW (deleteEdge G' u₀ w₀) w₀ u₁' u₂')
            (hdegU'G : HasDegTwoU (bicontractW (deleteEdge G' u₀ w₀) w₀ u₁' u₂') ⟨u₀, hu₀'⟩ w₁ w₂)
            (hHbr'G : (bicBothGraph G' u₀ u₁' u₂' w₀ hu₀' w₁ w₂).IsBrace)
            (M'G : SphereBipMap (bicBothGraph G' u₀ u₁' u₂' w₀ hu₀' w₁ w₂))
            (hnotadj'G : ¬ (bicBothGraph G' u₀ u₁' u₂' w₀ hu₀' w₁ w₂).adj
              ⟨⟨u₁', hdegW'G.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW'G (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU'G.1⟩)
            (eG : BipGraph.Iso (bicBothGraph G u₀ u₁' u₂' w₀ hu₀' w₁ w₂) (bicBothGraph G' u₀ u₁' u₂' w₀ hu₀' w₁ w₂))
            (_ : eG.eU = Equiv.refl _) (_ : eG.eW = Equiv.refl _) (_ : M'G = SphereBipMap.ofIso eG M'),
            let md := mapDartOfIso eG
            Nonempty (SphereBipMap G')),
          Nonempty (SphereBipMap G) := by
      intro w_s hws_ne hs1 hs2 hGbr_del G' hcont
      have hpf' : HasBipartitePfaffianSigning G' :=
        hasBipartitePfaffianSigning_of_matchingMinor (hasMatchingMinor_of_deleteEdge G u₁' w_s) hpf
      have hadj' : G'.adj u₀ w₀ := ⟨hadj, fun hc ↦ hws_ne.1 hc.2.symm⟩
      have hdegW'G : HasDegTwoW (deleteEdge G' u₀ w₀) w₀ u₁' u₂' :=
        ⟨hdegW'.1, fun u ↦ by
          have h0 := hdegW'.2 u
          simp only [G', deleteEdge] at h0 ⊢
          simpa [hws_ne.1.symm] using h0⟩
      have hdegU'G : HasDegTwoU (bicontractW (deleteEdge G' u₀ w₀) w₀ u₁' u₂') ⟨u₀, hu₀'⟩ w₁ w₂ :=
        ⟨hdegU'.1, fun w ↦ by
          have h01 : u₀ ≠ u₁' := u0_ne_u1_of_degW hdegW'
          have h0 := hdegU'.2 w
          simp only [bicontractW, G', deleteEdge] at h0 ⊢
          simpa [h01] using h0⟩
      have hadj_iff : ∀ u w, (bicBothGraph G u₀ u₁' u₂' w₀ hu₀' w₁ w₂).adj u w ↔
          (bicBothGraph G' u₀ u₁' u₂' w₀ hu₀' w₁ w₂).adj u w := fun u w ↦ by
        simp only [bicBothGraph, bicontractU, bicontractW, G', deleteEdge, BipGraph.dual]
        split_ifs with hw hu1 hu2
        · simp only [hws_ne.2.1.symm, hws_ne.2.2.symm, and_false, not_false_eq_true, and_true]
        · simp only [hws_ne.2.1.symm, hws_ne.2.2.symm, and_false, not_false_eq_true, and_true]
        · constructor
          · rintro (⟨h, hne⟩ | ⟨h, hne⟩)
            · by_cases heq : w.1.1 = w_s
              · right; exact ⟨⟨by rw [heq]; exact hs2, fun hc ↦ hdegW'.1 hc.1.symm⟩, fun hc ↦ w.1.2 hc.2⟩
              · left; exact ⟨⟨h, fun hc ↦ heq hc.2⟩, hne⟩
            · right; exact ⟨⟨h, fun hc ↦ hdegW'.1 hc.1.symm⟩, hne⟩
          · rintro (⟨⟨h, _⟩, hne⟩ | ⟨⟨h, _⟩, hne⟩)
            · left; exact ⟨h, hne⟩
            · right; exact ⟨h, hne⟩
        · simp only [hu2, false_and, not_false_eq_true, and_true]
      let eG : BipGraph.Iso (bicBothGraph G u₀ u₁' u₂' w₀ hu₀' w₁ w₂) (bicBothGraph G' u₀ u₁' u₂' w₀ hu₀' w₁ w₂) :=
        { eU := Equiv.refl _, eW := Equiv.refl _, map_adj := fun u w ↦ (hadj_iff u w).symm }
      have hHbr'G := isBrace_of_iso eG hHbr'
      let M'G := SphereBipMap.ofIso eG M'
      have hnotadj'G : ¬ (bicBothGraph G' u₀ u₁' u₂' w₀ hu₀' w₁ w₂).adj
          ⟨⟨u₁', hdegW'G.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW'G (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU'G.1⟩ := fun h ↦
        hnotadj' ((hadj_iff _ _).mpr h)
      obtain ⟨MG'⟩ := hcont hdegW'G hdegU'G hHbr'G M'G hnotadj'G eG rfl rfl rfl
      exact sphereBipMap_of_deleteEdge_sphereBipMap (by omega) hpf hs1 hGbr MG'
    rcases hcase with ⟨k, hk, h2k, h2, h1⟩ | ⟨h10, h20, h1m, hn2m, h21, hno2⟩ | ⟨h1m, h2m, h10, hn20, h2p, hno2⟩
    · -- planar1 at x: a = 0, b = k + 1
      have hsx : HasSplitX hdegW' hdegU' M' := by
        refine hasSplitX_of_orbit hdegW' hdegU' M' d_x0' hdx0'_tail m_x hm_x hσx'_per hσx'_min hσx'_surj
          0 (k + 1) (by omega) (by omega) (by omega) ?_ ?_ ?_
        · simp [h2k]
        · intro r hr; left; have := h2 r hr; omega
        · intro r hr hne; right; simp at hne; have := h1 r hr; omega
      exact case6_finish_of_splitX_and_y6 h5 hGbr hpf hadj hdegW' hdegU' hHbr' M' hnotadj' hsx
        d_y0' hdy0'_tail m_y hm_y hσy'_per hσy'_min hσy'_surj hy6'
    · -- obs4B1L at x
      by_cases h11 : G.adj u₁' ((M'.σ^[1]) d_x0').1.1.2.1.1
      · -- Peel (u₁', w_s) where w_s = w(d_x0')
        let w_s := ((M'.σ^[0]) d_x0').1.1.2.1.1
        let w_a := ((M'.σ^[1]) d_x0').1.1.2.1.1
        let w_b := ((M'.σ^[m_x - 1]) d_x0').1.1.2.1.1
        have hGbr_del : (deleteEdge G u₁' w_s).IsBrace :=
          isBrace_deleteEdge_sharedU_bicBoth hGbr hadj hdegW' hdegU' hHbr'
            w_s w_a w_b (hw_ne 0) (hw_ne 1) (hw_ne (m_x - 1))
            (fun h ↦ by have := hw_inj 1 (m_x - 1) (by omega) (by omega) h; omega)
            (fun h ↦ by have := hw_inj 1 0 (by omega) (by omega) h; omega)
            (fun h ↦ by have := hw_inj (m_x - 1) 0 (by omega) (by omega) h; omega)
            h10 h20 h11 h1m
        refine hpeel w_s (hw_ne 0) h10 h20 hGbr_del ?_
        intro hdegW'G hdegU'G hHbr'G M'G hnotadj'G eG heU heW hMG md
        subst hMG
        have hmd_σ : ∀ k d, ((SphereBipMap.ofIso eG M').σ^[k]) (md d) = md ((M'.σ^[k]) d) := mapDartOfIso_σ_iter eG M'
        have hmd_u : ∀ d, (md d).1.1.1.1.1 = d.1.1.1.1.1 := fun d ↦ by simp [md, mapDartOfIso, heU]
        have hmd_w : ∀ d, (md d).1.1.2.1.1 = d.1.1.2.1.1 := fun d ↦ by simp [md, mapDartOfIso, heW]
        have hsx' : HasSplitX hdegW'G hdegU'G (SphereBipMap.ofIso eG M') := by
          refine hasSplitX_of_orbit hdegW'G hdegU'G (SphereBipMap.ofIso eG M') (md d_x0') ?_ m_x hm_x
            (by rw [hmd_σ m_x d_x0', hσx'_per])
            (fun r hr0 hrm h ↦ by rw [hmd_σ r d_x0'] at h; exact hσx'_min r hr0 hrm (md.injective h))
            (fun d hd ↦ by
              obtain ⟨d0, rfl⟩ := md.surjective d
              have hd0 : d0.tail = Sum.inl ⟨⟨u₁', hdegW'.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW' (congrArg Subtype.val h).symm⟩ := by
                rcases d0 with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simpa [md, mapDartOfIso, Dart.tail, heU] using hd
              obtain ⟨r, hr, hreq⟩ := hσx'_surj d0 hd0
              exact ⟨r, hr, by rw [hmd_σ r d_x0', hreq]⟩)
            0 2 (by omega) (by omega) (by omega) ?_ ?_ ?_
          · rcases d_x0' with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simpa [md, mapDartOfIso, Dart.tail, heU] using hdx0'_tail
          · simp only [show (2 : ℕ) ≠ 0 by omega, ↓reduceIte, show 2 - 1 = 1 by omega, hmd_σ, hmd_w]
            exact ⟨h21, fun hc ↦ hdegW'.1 hc.1.symm⟩
          · intro r hr; rw [hmd_σ r.val d_x0', hmd_w] at hr
            have hlt2 : r.val < 2 := by by_contra hge; exact hno2 r (by omega) hr.1
            left; omega
          · intro r hr hne; rw [hmd_σ r.val d_x0', hmd_w] at hr
            simp only [show (2 : ℕ) ≠ 0 by omega, ↓reduceIte, show 2 - 1 = 1 by omega] at hne
            have hr0 : r.val ≠ 0 := fun h0 ↦ hr.2 ⟨rfl, by rw [h0]⟩
            right; omega
        have hG'_adj_w1 : ∀ u, (deleteEdge G u₁' w_s).adj u w₁.1 ↔ G.adj u w₁.1 := fun u ↦ by
          have hne1 : w₁.1 ≠ w_s := (hw_ne 0).2.1.symm; simp [deleteEdge, hne1]
        have hG'_adj_w2 : ∀ u, (deleteEdge G u₁' w_s).adj u w₂.1 ↔ G.adj u w₂.1 := fun u ↦ by
          have hne2 : w₂.1 ≠ w_s := (hw_ne 0).2.2.symm; simp [deleteEdge, hne2]
        exact case6_finish_of_splitX_and_y6 h5 hGbr_del
          (hasBipartitePfaffianSigning_of_matchingMinor (hasMatchingMinor_of_deleteEdge G u₁' w_s) hpf)
          ⟨hadj, fun hc ↦ (hw_ne 0).1 hc.2.symm⟩ hdegW'G hdegU'G hHbr'G (SphereBipMap.ofIso eG M') hnotadj'G hsx'
          (md d_y0') (by rcases d_y0' with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simpa [md, mapDartOfIso, Dart.tail, heW] using hdy0'_tail)
          m_y hm_y (by rw [hmd_σ m_y d_y0', hσy'_per])
          (fun r hr0 hrm h ↦ by rw [hmd_σ r d_y0'] at h; exact hσy'_min r hr0 hrm (md.injective h))
          (fun d hd ↦ by
            obtain ⟨d0, rfl⟩ := md.surjective d
            have hd0 : d0.tail = Sum.inr ⟨w₁, hdegU'.1⟩ := by
              rcases d0 with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simpa [md, mapDartOfIso, Dart.tail, heW] using hd
            obtain ⟨r, hr, hreq⟩ := hσy'_surj d0 hd0
            exact ⟨r, hr, by rw [hmd_σ r d_y0', hreq]⟩)
          (by simp only [hmd_σ, hmd_u, hG'_adj_w1, hG'_adj_w2]; exact hy6')
      · -- ¬ h11: swapU and direct split a = 2, b = 1!
        have hu₀_sw : u₀ ≠ u₁' := u0_ne_u1_of_degW hdegW'
        have hdegW_sw : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₂' u₁' :=
          ⟨hdegW'.1.symm, fun u ↦ (hdegW'.2 u).trans or_comm⟩
        have hdegU_sw := hasDegTwoU_swapU hdegW' hdegU'
        let isoU := bicBoth_swapU_iso (hu₀ := hu₀') (w₁ := w₁) (w₂ := w₂) hdegW'
        have hHbr_sw := isBrace_of_iso isoU hHbr'
        let M_sw := SphereBipMap.ofIso isoU M'; let md := mapDartOfIso isoU
        have hmd_σ : ∀ k d, (M_sw.σ^[k]) (md d) = md ((M'.σ^[k]) d) := mapDartOfIso_σ_iter isoU M'
        have hnotadj_sw : ¬ (bicBothGraph G u₀ u₂' u₁' w₀ hu₀_sw w₁ w₂).adj
            ⟨⟨u₂', hdegW_sw.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW_sw (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU_sw.1⟩ := fun h ↦ by
          have := (isoU.map_adj ⟨⟨u₁', hdegW'.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW' (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU'.1⟩).mp
          exact hnotadj' (this (by simpa [isoU, bicBoth_swapU_iso] using h))
        have hmd_y_u : ∀ r, ((M_sw.σ^[r]) (md d_y0')).1.1.1.1.1 = ((M'.σ^[r]) d_y0').1.1.1.1.1 := fun r ↦ by
          rw [hmd_σ r d_y0']
          have htr := htail_y r
          rcases hdr : (M'.σ^[r]) d_y0' with ⟨⟨⟨ur, wr⟩, br⟩, hadjr⟩
          rw [hdr] at htr; cases br <;> simp [Dart.tail] at htr
          have hne : ur.1.1 ≠ u₁' := fun heq ↦ by
            have hx : ur = ⟨⟨u₁', hdegW'.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW' (congrArg Subtype.val h).symm⟩ :=
              Subtype.ext (Subtype.ext heq)
            exact hnotadj' (hx ▸ htr ▸ hadjr)
          simp [md, mapDartOfIso, isoU, bicBoth_swapU_iso, hne]
        have hsx_sw : HasSplitX hdegW_sw hdegU_sw M_sw := by
          refine hasSplitX_of_orbit hdegW_sw hdegU_sw M_sw (md d_x0') ?_ m_x hm_x
            (by rw [hmd_σ m_x d_x0', hσx'_per])
            (fun r hr0 hrm h ↦ by rw [hmd_σ r d_x0'] at h; exact hσx'_min r hr0 hrm (md.injective h))
            (fun d hd ↦ by
              obtain ⟨d0, rfl⟩ := md.surjective d
              have hd0 : d0.tail = Sum.inl ⟨⟨u₁', hdegW'.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW' (congrArg Subtype.val h).symm⟩ := by
                rcases d0 with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simp [md, mapDartOfIso, Dart.tail] at hd ⊢
                exact isoU.eU.injective (hd.trans (Subtype.ext (Subtype.ext (by simp [isoU, bicBoth_swapU_iso]))))
              obtain ⟨r, hr, hreq⟩ := hσx'_surj d0 hd0
              exact ⟨r, hr, by rw [hmd_σ r d_x0', hreq]⟩)
            2 1 (by omega) (by omega) (by omega) ?_ ?_ ?_
          · rcases d_x0' with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simp [md, mapDartOfIso, Dart.tail] at hdx0'_tail ⊢
            rw [hdx0'_tail]; apply Subtype.ext; apply Subtype.ext; simp [isoU, bicBoth_swapU_iso]
          · simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, Nat.sub_self, hmd_σ]; exact h10
          · intro r hr; rw [hmd_σ r.val d_x0'] at hr
            have hr1 : r.val ≠ 1 := fun h1 ↦ h11 (h1 ▸ hr)
            right; refine ⟨by omega, ?_⟩; omega
          · intro r hr hne; rw [hmd_σ r.val d_x0'] at hr
            simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, Nat.sub_self] at hne
            have hlt2 : r.val < 2 := by by_contra hge; exact hno2 r (by omega) hr
            left; omega
        exact case6_finish_of_splitX_and_y6 h5 hGbr hpf hadj hdegW_sw hdegU_sw hHbr_sw M_sw hnotadj_sw hsx_sw
          (md d_y0') (by rcases d_y0' with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simpa [md, mapDartOfIso, Dart.tail, isoU, bicBoth_swapU_iso] using hdy0'_tail)
          m_y hm_y (by rw [hmd_σ m_y d_y0', hσy'_per])
          (fun r hr0 hrm h ↦ by rw [hmd_σ r d_y0'] at h; exact hσy'_min r hr0 hrm (md.injective h))
          (fun d hd ↦ by
            obtain ⟨d0, rfl⟩ := md.surjective d
            have hd0 : d0.tail = Sum.inr ⟨w₁, hdegU'.1⟩ := by
              rcases d0 with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simpa [md, mapDartOfIso, Dart.tail, isoU, bicBoth_swapU_iso] using hd
            obtain ⟨r, hr, hreq⟩ := hσy'_surj d0 hd0
            exact ⟨r, hr, by rw [hmd_σ r d_y0', hreq]⟩)
          (by simp only [hmd_y_u]; exact hy6')
    · -- obs4B1R at x
      by_cases h1p : G.adj u₁' ((M'.σ^[m_x - 2]) d_x0').1.1.2.1.1
      · -- Peel (u₁', w_s) where w_s = w((M'.σ^[m_x - 1]) d_x0'), then swapU!
        let w_s := ((M'.σ^[m_x - 1]) d_x0').1.1.2.1.1
        let w_a := ((M'.σ^[0]) d_x0').1.1.2.1.1
        let w_b := ((M'.σ^[m_x - 2]) d_x0').1.1.2.1.1
        have hGbr_del : (deleteEdge G u₁' w_s).IsBrace :=
          isBrace_deleteEdge_sharedU_bicBoth hGbr hadj hdegW' hdegU' hHbr'
            w_s w_a w_b (hw_ne (m_x - 1)) (hw_ne 0) (hw_ne (m_x - 2))
            (fun h ↦ by have := hw_inj 0 (m_x - 2) (by omega) (by omega) h; omega)
            (fun h ↦ by have := hw_inj 0 (m_x - 1) (by omega) (by omega) h; omega)
            (fun h ↦ by have := hw_inj (m_x - 2) (m_x - 1) (by omega) (by omega) h; omega)
            h1m h2m h10 h1p
        refine hpeel w_s (hw_ne (m_x - 1)) h1m h2m hGbr_del ?_
        intro hdegW'G hdegU'G hHbr'G M'G hnotadj'G eG heU heW hMG md
        subst hMG
        let G' := deleteEdge G u₁' w_s
        have hmd_σ : ∀ k d, ((SphereBipMap.ofIso eG M').σ^[k]) (md d) = md ((M'.σ^[k]) d) := mapDartOfIso_σ_iter eG M'
        have hmd_u : ∀ d, (md d).1.1.1.1.1 = d.1.1.1.1.1 := fun d ↦ by simp [md, mapDartOfIso, heU]
        have hmd_w : ∀ d, (md d).1.1.2.1.1 = d.1.1.2.1.1 := fun d ↦ by simp [md, mapDartOfIso, heW]
        -- Swap u₁' ↔ u₂' on G'
        have hu₀_sw : u₀ ≠ u₁' := u0_ne_u1_of_degW hdegW'G
        have hdegW_sw : HasDegTwoW (deleteEdge G' u₀ w₀) w₀ u₂' u₁' :=
          ⟨hdegW'G.1.symm, fun u ↦ (hdegW'G.2 u).trans or_comm⟩
        have hdegU_sw := hasDegTwoU_swapU hdegW'G hdegU'G
        let isoU := bicBoth_swapU_iso (hu₀ := hu₀') (w₁ := w₁) (w₂ := w₂) hdegW'G
        have hHbr_sw := isBrace_of_iso isoU hHbr'G
        let M_sw := SphereBipMap.ofIso isoU (SphereBipMap.ofIso eG M'); let md2 := mapDartOfIso isoU
        have hmd2_σ : ∀ k d, (M_sw.σ^[k]) (md2 d) = md2 (((SphereBipMap.ofIso eG M').σ^[k]) d) := mapDartOfIso_σ_iter isoU _
        have hnotadj_sw : ¬ (bicBothGraph G' u₀ u₂' u₁' w₀ hu₀_sw w₁ w₂).adj
            ⟨⟨u₂', hdegW_sw.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW_sw (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU_sw.1⟩ := fun h ↦ by
          have := (isoU.map_adj ⟨⟨u₁', hdegW'G.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW'G (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU'G.1⟩).mp
          exact hnotadj'G (this (by simpa [isoU, bicBoth_swapU_iso] using h))
        have hmd2_y_u : ∀ r, ((M_sw.σ^[r]) (md2 (md d_y0'))).1.1.1.1.1 = ((M'.σ^[r]) d_y0').1.1.1.1.1 := fun r ↦ by
          rw [hmd2_σ r _, hmd_σ r d_y0']
          have htr := htail_y r
          rcases hdr : (M'.σ^[r]) d_y0' with ⟨⟨⟨ur, wr⟩, br⟩, hadjr⟩
          rw [hdr] at htr
          cases br
          · simp [Dart.tail] at htr
          · simp [Dart.tail] at htr
            have hne : ur.1.1 ≠ u₁' := fun heq ↦ by
              have hx : ur = ⟨⟨u₁', hdegW'.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW' (congrArg Subtype.val h).symm⟩ :=
                Subtype.ext (Subtype.ext heq)
              exact hnotadj' (hx ▸ htr ▸ hadjr)
            have hne' : (md ⟨((ur, wr), true), hadjr⟩).1.1.1.1.1 ≠ u₁' := by rw [hmd_u]; exact hne
            have h1 : (md2 (md ⟨((ur, wr), true), hadjr⟩)).1.1.1.1.1 = (md ⟨((ur, wr), true), hadjr⟩).1.1.1.1.1 := by
              simp [md2, mapDartOfIso, isoU, bicBoth_swapU_iso, hne']
            rw [h1, hmd_u]
        have hsx_sw : HasSplitX hdegW_sw hdegU_sw M_sw := by
          refine hasSplitX_of_orbit hdegW_sw hdegU_sw M_sw (md2 (md d_x0')) ?_ m_x hm_x
            (by rw [hmd2_σ m_x _, hmd_σ m_x d_x0', hσx'_per])
            (fun r hr0 hrm h ↦ by rw [hmd2_σ r _, hmd_σ r d_x0'] at h; exact hσx'_min r hr0 hrm (md.injective (md2.injective h)))
            (fun d hd ↦ by
              obtain ⟨d1, rfl⟩ := md2.surjective d
              obtain ⟨d0, rfl⟩ := md.surjective d1
              have hd0 : d0.tail = Sum.inl ⟨⟨u₁', hdegW'.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW' (congrArg Subtype.val h).symm⟩ := by
                rcases d0 with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simp [md2, md, mapDartOfIso, Dart.tail, heU] at hd ⊢
                exact isoU.eU.injective (hd.trans (Subtype.ext (Subtype.ext (by simp [isoU, bicBoth_swapU_iso]))))
              obtain ⟨r, hr, hreq⟩ := hσx'_surj d0 hd0
              exact ⟨r, hr, by rw [hmd2_σ r _, hmd_σ r d_x0', hreq]⟩)
            0 (m_x - 1) (by omega) (by omega) (by omega) ?_ ?_ ?_
          · rcases d_x0' with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simp [md2, md, mapDartOfIso, Dart.tail, heU] at hdx0'_tail ⊢
            rw [hdx0'_tail]; apply Subtype.ext; apply Subtype.ext; simp [isoU, bicBoth_swapU_iso]
          · simp only [show m_x - 1 ≠ 0 by omega, ↓reduceIte, show m_x - 1 - 1 = m_x - 2 by omega, hmd2_σ, hmd_σ]
            have hmd2_w : ∀ d, (md2 d).1.1.2.1.1 = d.1.1.2.1.1 := fun _ ↦ rfl
            rw [hmd2_w, hmd_w]
            exact ⟨h1p, fun hc ↦ by have := hw_inj (m_x - 2) (m_x - 1) (by omega) (by omega) hc.2; omega⟩
          · intro r hr; rw [hmd2_σ r.val _, hmd_σ r.val d_x0'] at hr
            have hmd2_w : ∀ d, (md2 d).1.1.2.1.1 = d.1.1.2.1.1 := fun _ ↦ rfl
            rw [hmd2_w, hmd_w] at hr
            have hrm : r.val ≠ m_x - 1 := fun hm' ↦ hr.2 ⟨rfl, by rw [hm']⟩
            left; omega
          · intro r hr hne; rw [hmd2_σ r.val _, hmd_σ r.val d_x0'] at hr
            have hmd2_w : ∀ d, (md2 d).1.1.2.1.1 = d.1.1.2.1.1 := fun _ ↦ rfl
            rw [hmd2_w, hmd_w] at hr
            simp only [show m_x - 1 ≠ 0 by omega, ↓reduceIte, show m_x - 1 - 1 = m_x - 2 by omega] at hne
            have hge : m_x - 2 ≤ r.val := by by_contra hlt; exact hno2 r (by omega) hr.1
            right; omega
        have hG'_adj_w1 : ∀ u, (deleteEdge G u₁' w_s).adj u w₁.1 ↔ G.adj u w₁.1 := fun u ↦ by
          have hne1 : w₁.1 ≠ w_s := (hw_ne (m_x - 1)).2.1.symm; simp [deleteEdge, hne1]
        have hG'_adj_w2 : ∀ u, (deleteEdge G u₁' w_s).adj u w₂.1 ↔ G.adj u w₂.1 := fun u ↦ by
          have hne2 : w₂.1 ≠ w_s := (hw_ne (m_x - 1)).2.2.symm; simp [deleteEdge, hne2]
        exact case6_finish_of_splitX_and_y6 h5 hGbr_del
          (hasBipartitePfaffianSigning_of_matchingMinor (hasMatchingMinor_of_deleteEdge G u₁' w_s) hpf)
          ⟨hadj, fun hc ↦ (hw_ne (m_x - 1)).1 hc.2.symm⟩ hdegW_sw hdegU_sw hHbr_sw M_sw hnotadj_sw hsx_sw
          (md2 (md d_y0')) (by rcases d_y0' with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simpa [md2, md, mapDartOfIso, Dart.tail, heW, isoU, bicBoth_swapU_iso] using hdy0'_tail)
          m_y hm_y (by rw [hmd2_σ m_y _, hmd_σ m_y d_y0', hσy'_per])
          (fun r hr0 hrm h ↦ by rw [hmd2_σ r _, hmd_σ r d_y0'] at h; exact hσy'_min r hr0 hrm (md.injective (md2.injective h)))
          (fun d hd ↦ by
            obtain ⟨d1, rfl⟩ := md2.surjective d
            obtain ⟨d0, rfl⟩ := md.surjective d1
            have hd0 : d0.tail = Sum.inr ⟨w₁, hdegU'.1⟩ := by
              rcases d0 with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simpa [md2, md, mapDartOfIso, Dart.tail, heW, isoU, bicBoth_swapU_iso] using hd
            obtain ⟨r, hr, hreq⟩ := hσy'_surj d0 hd0
            exact ⟨r, hr, by rw [hmd2_σ r _, hmd_σ r d_y0', hreq]⟩)
          (by simp only [hmd2_y_u, hG'_adj_w1, hG'_adj_w2]; exact hy6')
      · -- ¬ h1p: direct split at x with a = m_x - 2, b = 0!
        have hsx : HasSplitX hdegW' hdegU' M' := by
          refine hasSplitX_of_orbit hdegW' hdegU' M' d_x0' hdx0'_tail m_x hm_x hσx'_per hσx'_min hσx'_surj
            (m_x - 2) 0 (by omega) (by omega) (by omega) ?_ ?_ ?_
          · simp [h2m]
          · intro r hr
            have hge : m_x - 2 ≤ r.val := by by_contra hlt; exact hno2 r (by omega) hr
            right; omega
          · intro r hr hne
            simp at hne
            have hrp : r.val ≠ m_x - 2 := fun hp ↦ h1p (hp ▸ hr)
            left; omega
        exact case6_finish_of_splitX_and_y6 h5 hGbr hpf hadj hdegW' hdegU' hHbr' M' hnotadj' hsx
          d_y0' hdy0'_tail m_y hm_y hσy'_per hσy'_min hσy'_surj hy6'
  -- Dispatch all 6 cases of hx6 (using swapU for the 3 symmetric ones)
  have hswapU_go :
      ((∃ (k : ℕ) (hk : k + 1 < m_x), G.adj u₁ ((M.σ^[k]) d_x0).1.1.2.1.1 ∧
        (∀ r : Fin m_x, G.adj u₁ ((M.σ^[r.val]) d_x0).1.1.2.1.1 → r.val ≤ k) ∧
        (∀ r : Fin m_x, G.adj u₂ ((M.σ^[r.val]) d_x0).1.1.2.1.1 → k ≤ r.val)) ∨
      (G.adj u₁ ((M.σ^[0]) d_x0).1.1.2.1.1 ∧ G.adj u₂ ((M.σ^[0]) d_x0).1.1.2.1.1 ∧
       G.adj u₂ ((M.σ^[m_x - 1]) d_x0).1.1.2.1.1 ∧ ¬ G.adj u₁ ((M.σ^[m_x - 1]) d_x0).1.1.2.1.1 ∧
       G.adj u₁ ((M.σ^[1]) d_x0).1.1.2.1.1 ∧ ∀ r : Fin m_x, 2 ≤ r.val → ¬ G.adj u₁ ((M.σ^[r.val]) d_x0).1.1.2.1.1) ∨
      (G.adj u₁ ((M.σ^[m_x - 1]) d_x0).1.1.2.1.1 ∧ G.adj u₂ ((M.σ^[m_x - 1]) d_x0).1.1.2.1.1 ∧
       G.adj u₂ ((M.σ^[0]) d_x0).1.1.2.1.1 ∧ ¬ G.adj u₁ ((M.σ^[0]) d_x0).1.1.2.1.1 ∧
       G.adj u₁ ((M.σ^[m_x - 2]) d_x0).1.1.2.1.1 ∧ ∀ r : Fin m_x, r.val + 2 < m_x → ¬ G.adj u₁ ((M.σ^[r.val]) d_x0).1.1.2.1.1)) →
      Nonempty (SphereBipMap G) := by
    intro hsw
    have hu₀_sw : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
    have hdegW_sw : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₂ u₁ :=
      ⟨hdegW.1.symm, fun u ↦ (hdegW.2 u).trans or_comm⟩
    have hdegU_sw := hasDegTwoU_swapU hdegW hdegU
    let isoU := bicBoth_swapU_iso (hu₀ := hu₀) (w₁ := w₁) (w₂ := w₂) hdegW
    have hHbr_sw := isBrace_of_iso isoU hHbr
    let M_sw := SphereBipMap.ofIso isoU M; let md := mapDartOfIso isoU
    have hmd_σ : ∀ k d, (M_sw.σ^[k]) (md d) = md ((M.σ^[k]) d) := mapDartOfIso_σ_iter isoU M
    have hnotadj_sw : ¬ (bicBothGraph G u₀ u₂ u₁ w₀ hu₀_sw w₁ w₂).adj
        ⟨⟨u₂, hdegW_sw.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW_sw (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU_sw.1⟩ := fun h ↦ by
      have := (isoU.map_adj ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩).mp
      exact hnotadj (this (by simpa [isoU, bicBoth_swapU_iso] using h))
    have htail_y : ∀ k, ((M.σ^[k]) d_y0).tail = Sum.inr ⟨w₁, hdegU.1⟩ := fun k ↦ by
      induction k with | zero => exact hdy0_tail | succ k ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
    have hmd_y_u : ∀ r, ((M_sw.σ^[r]) (md d_y0)).1.1.1.1.1 = ((M.σ^[r]) d_y0).1.1.1.1.1 := fun r ↦ by
      rw [hmd_σ r d_y0]
      have htr := htail_y r
      rcases hdr : (M.σ^[r]) d_y0 with ⟨⟨⟨ur, wr⟩, br⟩, hadjr⟩
      rw [hdr] at htr; cases br <;> simp [Dart.tail] at htr
      have hne : ur.1.1 ≠ u₁ := fun heq ↦ by
        have hx : ur = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ :=
          Subtype.ext (Subtype.ext heq)
        exact hnotadj (hx ▸ htr ▸ hadjr)
      simp [md, mapDartOfIso, isoU, bicBoth_swapU_iso, hne]
    refine h3cases u₂ u₁ hu₀_sw hdegW_sw hdegU_sw hHbr_sw M_sw hnotadj_sw (md d_x0) ?_
      (by rw [hmd_σ m_x d_x0, hσx_per])
      (fun r hr0 hrm h ↦ by rw [hmd_σ r d_x0] at h; exact hσx_min r hr0 hrm (md.injective h))
      (fun d hd ↦ by
        obtain ⟨d0, rfl⟩ := md.surjective d
        have hd0 : d0.tail = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ := by
          rcases d0 with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simp [md, mapDartOfIso, Dart.tail] at hd ⊢
          exact isoU.eU.injective (hd.trans (Subtype.ext (Subtype.ext (by simp [isoU, bicBoth_swapU_iso]))))
        obtain ⟨r, hr, hreq⟩ := hσx_surj d0 hd0
        exact ⟨r, hr, by rw [hmd_σ r d_x0, hreq]⟩)
      (md d_y0) (by rcases d_y0 with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simpa [md, mapDartOfIso, Dart.tail, isoU, bicBoth_swapU_iso] using hdy0_tail)
      (by rw [hmd_σ m_y d_y0, hσy_per])
      (fun r hr0 hrm h ↦ by rw [hmd_σ r d_y0] at h; exact hσy_min r hr0 hrm (md.injective h))
      (fun d hd ↦ by
        obtain ⟨d0, rfl⟩ := md.surjective d
        have hd0 : d0.tail = Sum.inr ⟨w₁, hdegU.1⟩ := by
          rcases d0 with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simpa [md, mapDartOfIso, Dart.tail, isoU, bicBoth_swapU_iso] using hd
        obtain ⟨r, hr, hreq⟩ := hσy_surj d0 hd0
        exact ⟨r, hr, by rw [hmd_σ r d_y0, hreq]⟩)
      (by simp only [hmd_y_u]; exact hy6) ?_
    · rcases d_x0 with ⟨⟨⟨u, w⟩, b⟩, _⟩; cases b <;> simp [md, mapDartOfIso, Dart.tail] at hdx0_tail ⊢
      rw [hdx0_tail]; apply Subtype.ext; apply Subtype.ext; simp [isoU, bicBoth_swapU_iso]
    · rcases hsw with h1 | h2 | h3
      · left; simp only [hmd_σ]; exact h1
      · right; left; simp only [hmd_σ]; exact ⟨h2.2.1, h2.1, h2.2.2⟩
      · right; right; simp only [hmd_σ]; exact ⟨h3.2.1, h3.1, h3.2.2⟩
  rcases hx6 with h1 | h2 | h3 | h4 | h5' | h6
  · exact h3cases u₁ u₂ hu₀ hdegW hdegU hHbr M hnotadj d_x0 hdx0_tail hσx_per hσx_min hσx_surj
      d_y0 hdy0_tail hσy_per hσy_min hσy_surj hy6 (Or.inl h1)
  · exact hswapU_go (Or.inl h2)
  · exact h3cases u₁ u₂ hu₀ hdegW hdegU hHbr M hnotadj d_x0 hdx0_tail hσx_per hσx_min hσx_surj
      d_y0 hdy0_tail hσy_per hσy_min hσy_surj hy6 (Or.inr (Or.inl h3))
  · exact hswapU_go (Or.inr (Or.inl h4))
  · exact h3cases u₁ u₂ hu₀ hdegW hdegU hHbr M hnotadj d_x0 hdx0_tail hσx_per hσx_min hσx_surj
      d_y0 hdy0_tail hσy_per hσy_min hσy_surj hy6 (Or.inr (Or.inr h5'))
  · exact hswapU_go (Or.inr (Or.inr h6))

/-! ### Part 5: Main unconditional Case 6 theorem -/

/-- **Unconditional Case 6 of McCuaig's Theorem 56 (Type 3, ¬ H.adj x y, x and y cofacing):**
If G is a Pfaffian brace (|U| ≥ 5) and H = bicBothGraph G ... admits a SphereBipMap M in which
x and y are non-adjacent and lie on a common face, then G itself admits a SphereBipMap! -/
theorem hbicBoth_case6
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (h5 : 5 ≤ Fintype.card U) (hGbr : G.IsBrace) (hpf : HasBipartitePfaffianSigning G)
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (hHbr : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).IsBrace)
    (M : SphereBipMap (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hnotadj : ¬ (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩)
    (d_x d_y : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂))
    (hface : M.faceOf d_x = M.faceOf d_y)
    (hdx_head : d_x.head = Sum.inl ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩)
    (hdy_head : d_y.head = Sum.inr ⟨w₁, hdegU.1⟩) :
    Nonempty (SphereBipMap G) := by
  classical
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  have h4H : 4 ≤ Fintype.card {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    bicBoth_card_U_ge_four h5 hGbr hpf hadj hdegW hdegU hHbr
  -- Extract facial cycle at d₀ = d_x
  let d₀ := d_x
  let F := M.faceOf d₀
  have hd₀_face : M.faceOf d₀ = F := rfl
  have hd₀_dir : d₀.dir = true := by
    rcases hd : d_x with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [hd] at hdx_head; cases b <;> simp [d₀, hd, Dart.head, Dart.dir] at hdx_head ⊢
  have hx_eq : d₀.1.1.1 = x := by
    rcases hd : d_x with ⟨⟨⟨u, w⟩, b⟩, _⟩
    have hdir : b = true := by simpa [d₀, hd, Dart.dir] using hd₀_dir
    subst hdir; rw [hd] at hdx_head; simp [d₀, hd, Dart.head] at hdx_head ⊢; exact hdx_head
  obtain ⟨L, hL_pos, hL_per, hL_min⟩ := exists_min_period M.φ d₀
  have hdir_iter : ∀ k, ((M.φ^[k]) d₀).1.2 = (k % 2 == 0) := fun k ↦ by
    induction k with
    | zero => exact hd₀_dir
    | succ k ih =>
      rw [Function.iterate_succ_apply', M.φ_dir, ih]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [Nat.add_mod, hk]
  have hL_even : L % 2 = 0 := by
    have h1 := hdir_iter L; rw [hL_per, show d₀.1.2 = true from hd₀_dir] at h1
    rcases Nat.mod_two_eq_zero_or_one L with h | h <;> simp [h] at h1; exact h
  let n := L / 2
  have h2n : 2 * n = L := by omega
  have hper : (M.φ^[2 * n]) d₀ = d₀ := by rw [h2n]; exact hL_per
  have hmin : ∀ r, 0 < r → r < 2 * n → (M.φ^[r]) d₀ ≠ d₀ := fun r hr0 hrn ↦ hL_min r hr0 (by omega)
  have hsurj : ∀ d, M.faceOf d = F → ∃ r < 2 * n, (M.φ^[r]) d₀ = d := fun d hd ↦ by
    obtain ⟨k, hk⟩ := (M.faceOf_eq_iff d₀ d).mp (hd₀_face.trans hd.symm)
    refine ⟨k % (2 * n), Nat.mod_lt k (by omega), ?_⟩
    rw [← orbit_mod_eq M.φ d₀ hper k]; exact hk
  -- Locate y on F via M.φ d_y (which has tail = Sum.inr y and face = F)
  have hφdy_face : M.faceOf (M.φ d_y) = F := by rw [M.faceOf_φ, ← hface]
  have hφdy_tail : (M.φ d_y).tail = Sum.inr y := by rw [M.tail_φ]; exact hdy_head
  obtain ⟨r_y, hr_y_lt, hr_y_eq⟩ := hsurj (M.φ d_y) hφdy_face
  have hry_dir : ((M.φ^[r_y]) d₀).1.2 = true := by
    rw [hr_y_eq]
    rcases hd : M.φ d_y with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [hd] at hφdy_tail; cases b <;> simp [Dart.tail] at hφdy_tail ⊢
  have hry_even : r_y % 2 = 0 := by
    have h1 := hdir_iter r_y; rw [hry_dir] at h1
    rcases Nat.mod_two_eq_zero_or_one r_y with h | h <;> simp [h] at h1; exact h
  let t := r_y / 2
  have h2t : 2 * t = r_y := by omega
  have htn : t < n := by omega
  have hy_eq : ((M.φ^[2 * t]) d₀).1.1.2 = y := by
    rw [h2t, hr_y_eq]
    rcases hd : M.φ d_y with ⟨⟨⟨u, w⟩, b⟩, _⟩
    rw [hd] at hφdy_tail; cases b <;> simp [Dart.tail] at hφdy_tail; exact hφdy_tail
  -- Since ¬ H.adj x y, t ≠ 0 and t ≠ 1, so 2 ≤ t < n and 3 ≤ n!
  have ht2 : 2 ≤ t := by
    by_contra hlt
    have h01 : t = 0 ∨ t = 1 := by omega
    rcases h01 with ht0 | ht1
    · rw [ht0] at hy_eq; simp only [Nat.mul_zero, Function.iterate_zero, id_eq] at hy_eq
      exact hnotadj (by change H.adj x y; rw [← hx_eq, ← hy_eq]; exact d₀.2)
    · rw [ht1] at hy_eq
      have hφ1_u : (M.φ d₀).1.1.1 = x := by
        have ht := M.tail_φ d₀
        have hd1 : (M.φ d₀).1.2 = false := by rw [M.φ_dir, show d₀.1.2 = true from hd₀_dir]; rfl
        rcases hfd : M.φ d₀ with ⟨⟨⟨u', w'⟩, b'⟩, _⟩
        rw [hfd] at hd1 ht; have hd1' : b' = false := hd1; subst hd1'
        rw [hdx_head] at ht; simp [Dart.tail] at ht; exact ht
      have hφ1_w : (M.φ d₀).1.1.2 = y := by
        have ht : ((M.φ^[2 * 1]) d₀).tail = (M.φ d₀).head := by
          rw [show 2 * 1 = 1 + 1 by omega, Function.iterate_succ_apply', Function.iterate_one, M.tail_φ]
        have hd1 : (M.φ d₀).1.2 = false := by rw [M.φ_dir, show d₀.1.2 = true from hd₀_dir]; rfl
        have hd2 : ((M.φ^[2 * 1]) d₀).1.2 = true := by rw [hdir_iter]; rfl
        rcases hfd2 : (M.φ^[2 * 1]) d₀ with ⟨⟨⟨u2, w2⟩, b2⟩, _⟩
        rcases hfd1 : M.φ d₀ with ⟨⟨⟨u1, w1⟩, b1⟩, _⟩
        rw [hfd2] at hd2 ht hy_eq; rw [hfd1] at hd1 ht; dsimp at hd1 hd2; subst hd1; subst hd2
        simp [Dart.tail, Dart.head] at ht; exact ht.symm.trans hy_eq
      exact hnotadj (by change H.adj x y; rw [← hφ1_u, ← hφ1_w]; exact (M.φ d₀).2)
  have hn : 3 ≤ n := by omega
  -- Extract σ-orbits at x (starting at M.φ d₀) and at y (starting at (M.φ^[2*t]) d₀)
  have hφd0_tail : (M.φ d₀).tail = Sum.inl x := by rw [M.tail_φ]; exact hdx_head
  have h2t_tail : ((M.φ^[2 * t]) d₀).tail = Sum.inr y := by rw [h2t, hr_y_eq]; exact hφdy_tail
  obtain ⟨m_x, hm_x, hσx_per, hσx_min, hσx_surj⟩ := sigma_orbit_extract_U M hHbr h4H (M.φ d₀) x hφd0_tail
  obtain ⟨m_y, hm_y, hσy_per, hσy_min, hσy_surj⟩ := sigma_orbit_extract_W M hHbr h4H ((M.φ^[2 * t]) d₀) y h2t_tail
  -- Relate r = 0 and r = m - 1 to facial neighbors at x and y!
  have hφd0_w : (M.φ d₀).1.1.2 = ((M.φ^[2]) d₀).1.1.2 := by
    have ht : ((M.φ^[2]) d₀).tail = (M.φ d₀).head := by
      rw [show (2 : ℕ) = 1 + 1 by omega, Function.iterate_succ_apply', Function.iterate_one, M.tail_φ]
    have hd1 : (M.φ d₀).1.2 = false := by rw [M.φ_dir, show d₀.1.2 = true from hd₀_dir]; rfl
    have hd2 : ((M.φ^[2]) d₀).1.2 = true := by rw [hdir_iter]; rfl
    rcases hfd2 : (M.φ^[2]) d₀ with ⟨⟨⟨u2, w2⟩, b2⟩, _⟩
    rcases hfd1 : M.φ d₀ with ⟨⟨⟨u1, w1⟩, b1⟩, _⟩
    rw [hfd2] at hd2 ht; rw [hfd1] at hd1 ht; dsimp at hd1 hd2; subst hd1; subst hd2
    simp [Dart.tail, Dart.head] at ht; exact ht.symm
  have hσx_last : ((M.σ^[m_x - 1]) (M.φ d₀)).1.1.2 = d₀.1.1.2 := by
    have h1 : (M.σ^[m_x - 1]) (M.φ d₀) = M.σ.symm (M.φ d₀) := by
      rw [show M.φ d₀ = (M.σ^[0]) (M.φ d₀) from rfl, orbit_symm_eq M.σ (M.φ d₀) (by omega) hσx_per (by omega)]
      simp
    rw [h1]
    have h2 : M.σ.symm (M.φ d₀) = Dart.rev d₀ := by
      change M.σ.symm (M.σ (Dart.rev d₀)) = Dart.rev d₀; exact Equiv.symm_apply_apply M.σ _
    rw [h2]; rfl
  have hσy_last : ((M.σ^[m_y - 1]) ((M.φ^[2 * t]) d₀)).1.1.1 = ((M.φ^[2 * (t - 1)]) d₀).1.1.1 := by
    have h1 : (M.σ^[m_y - 1]) ((M.φ^[2 * t]) d₀) = M.σ.symm ((M.φ^[2 * t]) d₀) := by
      rw [show (M.φ^[2 * t]) d₀ = (M.σ^[0]) ((M.φ^[2 * t]) d₀) from rfl,
        orbit_symm_eq M.σ ((M.φ^[2 * t]) d₀) (by omega) hσy_per (by omega)]
      simp
    rw [h1]
    have h2 : M.σ.symm ((M.φ^[2 * t]) d₀) = Dart.rev ((M.φ^[2 * t - 1]) d₀) := by
      conv_lhs => rw [show 2 * t = (2 * t - 1) + 1 by omega, Function.iterate_succ_apply']
      change M.σ.symm (M.σ (Dart.rev ((M.φ^[2 * t - 1]) d₀))) = _
      exact Equiv.symm_apply_apply M.σ _
    rw [h2]
    change ((M.φ^[2 * t - 1]) d₀).1.1.1 = _
    have htail_odd : ((M.φ^[2 * t - 1]) d₀).tail = ((M.φ^[2 * (t - 1)]) d₀).head := by
      rw [show 2 * t - 1 = 2 * (t - 1) + 1 by omega, Function.iterate_succ_apply', M.tail_φ]
    have hde : ((M.φ^[2 * (t - 1)]) d₀).1.2 = true := by rw [hdir_iter]; simp
    have hdo : ((M.φ^[2 * t - 1]) d₀).1.2 = false := by
      rw [show 2 * t - 1 = 2 * (t - 1) + 1 by omega, hdir_iter]; simp
    rcases hd_e : (M.φ^[2 * (t - 1)]) d₀ with ⟨⟨⟨ue, we⟩, be⟩, _⟩
    rcases hd_o : (M.φ^[2 * t - 1]) d₀ with ⟨⟨⟨uo, wo⟩, bo⟩, _⟩
    rw [hd_e] at hde htail_odd; rw [hd_o] at hdo htail_odd; dsimp at hde hdo; subst hde; subst hdo
    simp [Dart.tail, Dart.head] at htail_odd; exact htail_odd
  -- Define A₁, A₂ at x and B₁, B₂ at y, verify hcov, hc1, hc2!
  let A₁ : Fin m_x → Prop := fun r ↦ G.adj u₁ ((M.σ^[r.val]) (M.φ d₀)).1.1.2.1.1
  let A₂ : Fin m_x → Prop := fun r ↦ G.adj u₂ ((M.σ^[r.val]) (M.φ d₀)).1.1.2.1.1
  let B₁ : Fin m_y → Prop := fun r ↦ G.adj ((M.σ^[r.val]) ((M.φ^[2 * t]) d₀)).1.1.1.1.1 w₁.1
  let B₂ : Fin m_y → Prop := fun r ↦ G.adj ((M.σ^[r.val]) ((M.φ^[2 * t]) d₀)).1.1.1.1.1 w₂.1
  have hcovA : ∀ r : Fin m_x, A₁ r ∨ A₂ r := fun r ↦ by
    have htr : ((M.σ^[r.val]) (M.φ d₀)).tail = Sum.inl x := by
      induction r.val with | zero => exact hφd0_tail | succ k ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
    rcases hdr : (M.σ^[r.val]) (M.φ d₀) with ⟨⟨⟨ur, wr⟩, br⟩, hadjr⟩
    rw [hdr] at htr; cases br <;> simp [Dart.tail] at htr
    have hwr_ne : wr ≠ y := fun heq ↦ hnotadj (by change H.adj x y; rw [← htr, ← heq]; exact hadjr)
    have hwr1 : wr.1 ≠ w₁ := fun heq ↦ hwr_ne (Subtype.ext heq)
    dsimp only [A₁, A₂]; rw [hdr]
    rw [htr] at hadjr
    simp only [H, bicBothGraph, bicontractU, bicontractW, deleteEdge, BipGraph.dual, x, ite_true, hwr1, ↓reduceIte] at hadjr
    rcases hadjr with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  have hcovB : ∀ r : Fin m_y, B₁ r ∨ B₂ r := fun r ↦ by
    have htr : ((M.σ^[r.val]) ((M.φ^[2 * t]) d₀)).tail = Sum.inr y := by
      induction r.val with | zero => exact h2t_tail | succ k ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
    rcases hdr : (M.σ^[r.val]) ((M.φ^[2 * t]) d₀) with ⟨⟨⟨ur, wr⟩, br⟩, hadjr⟩
    rw [hdr] at htr; cases br <;> simp [Dart.tail] at htr
    have hur_ne : ur ≠ x := fun heq ↦ hnotadj (by change H.adj x y; rw [← heq, ← htr]; exact hadjr)
    have hur1 : ur.1.1 ≠ u₁ := fun heq ↦ hur_ne (Subtype.ext (Subtype.ext heq))
    dsimp only [B₁, B₂]; rw [hdr]
    rw [htr] at hadjr
    simp only [H, bicBothGraph, bicontractU, bicontractW, deleteEdge, BipGraph.dual, y, ite_true, hur1, ↓reduceIte] at hadjr
    rcases hadjr with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  -- Card ≥ 2 for A₁, A₂ (each u₁, u₂ has ≥ 3 neighbors in G, at most w₀ is outside H, since ¬ H.adj x y means neither is adj to w₁, w₂!)
  have hdegG := card_neighbors_ge_three_of_isBrace hGbr (by omega)
  have hno_u1_w1 : ¬ G.adj u₁ w₁.1 := fun h ↦ hnotadj (by
    simp only [H, bicBothGraph, bicontractU, bicontractW, deleteEdge, BipGraph.dual, x, y, ite_true]
    left; left; exact ⟨h, fun hc ↦ w₁.2 hc.2⟩)
  have hno_u1_w2 : ¬ G.adj u₁ w₂.1 := fun h ↦ hnotadj (by
    simp only [H, bicBothGraph, bicontractU, bicontractW, deleteEdge, BipGraph.dual, x, y, ite_true]
    right; left; exact ⟨h, fun hc ↦ w₂.2 hc.2⟩)
  have hno_u2_w1 : ¬ G.adj u₂ w₁.1 := fun h ↦ hnotadj (by
    simp only [H, bicBothGraph, bicontractU, bicontractW, deleteEdge, BipGraph.dual, x, y, ite_true]
    left; right; exact ⟨h, fun hc ↦ w₁.2 hc.2⟩)
  have hno_u2_w2 : ¬ G.adj u₂ w₂.1 := fun h ↦ hnotadj (by
    simp only [H, bicBothGraph, bicontractU, bicontractW, deleteEdge, BipGraph.dual, x, y, ite_true]
    right; right; exact ⟨h, fun hc ↦ w₂.2 hc.2⟩)
  have hcA : ∀ (ui : U) (hui : ui = u₁ ∨ ui = u₂),
      2 ≤ (Finset.univ.filter (fun r : Fin m_x ↦ G.adj ui ((M.σ^[r.val]) (M.φ d₀)).1.1.2.1.1)).card := by
    intro ui hui
    let S := (Finset.univ.filter (fun w : W ↦ G.adj ui w)).erase w₀
    have hS_card : 2 ≤ S.card := by
      have := hdegG.1 ui
      have := Finset.pred_card_le_card_erase (s := Finset.univ.filter (fun w : W ↦ G.adj ui w)) (a := w₀)
      dsimp only [S]; omega
    have hS_sub : ∀ w ∈ S, ∃ r : Fin m_x, G.adj ui ((M.σ^[r.val]) (M.φ d₀)).1.1.2.1.1 ∧ ((M.σ^[r.val]) (M.φ d₀)).1.1.2.1.1 = w := by
      intro w hw
      have hw0 : w ≠ w₀ := (Finset.mem_erase.mp hw).1
      have hadjw : G.adj ui w := (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).2
      have hw2 : (⟨w, hw0⟩ : {w : W // w ≠ w₀}) ≠ w₂ := fun heq ↦ by
        have : w = w₂.1 := congrArg Subtype.val heq
        rw [this] at hadjw; rcases hui with rfl | rfl <;> [exact hno_u1_w2 hadjw; exact hno_u2_w2 hadjw]
      have hHad : H.adj x ⟨⟨w, hw0⟩, hw2⟩ := by
        simp only [H, bicBothGraph, bicontractU, bicontractW, deleteEdge, BipGraph.dual, x, ite_true]
        split_ifs with hw1
        · exfalso; have : w = w₁.1 := congrArg Subtype.val hw1
          rw [this] at hadjw; rcases hui with rfl | rfl <;> [exact hno_u1_w1 hadjw; exact hno_u2_w1 hadjw]
        · rcases hui with rfl | rfl
          · left; exact ⟨hadjw, fun hc ↦ hw0 hc.2⟩
          · right; exact ⟨hadjw, fun hc ↦ hw0 hc.2⟩
      obtain ⟨r, hr, hreq⟩ := hσx_surj ⟨((x, ⟨⟨w, hw0⟩, hw2⟩), false), hHad⟩ rfl
      exact ⟨⟨r, hr⟩, by rw [hreq]; exact hadjw, by rw [hreq]⟩
    have hle : S.card ≤ (Finset.univ.filter (fun r : Fin m_x ↦ G.adj ui ((M.σ^[r.val]) (M.φ d₀)).1.1.2.1.1)).card := by
      refine Finset.card_le_card_of_injOn
        (fun w ↦ if h : w ∈ S then Classical.choose (hS_sub w h) else ⟨0, by omega⟩) ?_ ?_
      · intro w hw
        have hw' : w ∈ S := Finset.mem_coe.mp hw
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hw', ↓reduceDIte]
        exact (Classical.choose_spec (hS_sub w hw')).1
      · intro a ha b hb heq
        have ha' : a ∈ S := Finset.mem_coe.mp ha
        have hb' : b ∈ S := Finset.mem_coe.mp hb
        simp only [ha', hb', ↓reduceDIte] at heq
        have h1 := (Classical.choose_spec (hS_sub a ha')).2
        have h2 := (Classical.choose_spec (hS_sub b hb')).2
        rw [heq] at h1; exact h1.symm.trans h2
    omega
  have hcB : ∀ (wi : {w : W // w ≠ w₀}) (hwi : wi = w₁ ∨ wi = w₂),
      2 ≤ (Finset.univ.filter (fun r : Fin m_y ↦ G.adj ((M.σ^[r.val]) ((M.φ^[2 * t]) d₀)).1.1.1.1.1 wi.1)).card := by
    intro wi hwi
    let S := (Finset.univ.filter (fun u : U ↦ G.adj u wi.1)).erase u₀
    have hS_card : 2 ≤ S.card := by
      have := hdegG.2 wi.1
      have := Finset.pred_card_le_card_erase (s := Finset.univ.filter (fun u : U ↦ G.adj u wi.1)) (a := u₀)
      dsimp only [S]; omega
    have hS_sub : ∀ u ∈ S, ∃ r : Fin m_y, G.adj ((M.σ^[r.val]) ((M.φ^[2 * t]) d₀)).1.1.1.1.1 wi.1 ∧
        ((M.σ^[r.val]) ((M.φ^[2 * t]) d₀)).1.1.1.1.1 = u := by
      intro u hu
      have hu0 : u ≠ u₀ := (Finset.mem_erase.mp hu).1
      have hadju : G.adj u wi.1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2
      have hu2 : u ≠ u₂ := fun heq ↦ by
        rw [heq] at hadju; rcases hwi with rfl | rfl <;> [exact hno_u2_w1 hadju; exact hno_u2_w2 hadju]
      have hu1 : u ≠ u₁ := fun heq ↦ by
        rw [heq] at hadju; rcases hwi with rfl | rfl <;> [exact hno_u1_w1 hadju; exact hno_u1_w2 hadju]
      have hHad : H.adj ⟨⟨u, hu2⟩, fun hc ↦ hu0 (congrArg Subtype.val hc)⟩ y := by
        simp only [H, bicBothGraph, bicontractU, bicontractW, deleteEdge, BipGraph.dual, y, ite_true, hu1, ↓reduceIte]
        rcases hwi with rfl | rfl
        · left; exact ⟨hadju, fun hc ↦ wi.2 hc.2⟩
        · right; exact ⟨hadju, fun hc ↦ wi.2 hc.2⟩
      obtain ⟨r, hr, hreq⟩ := hσy_surj ⟨((⟨⟨u, hu2⟩, fun hc ↦ hu0 (congrArg Subtype.val hc)⟩, y), true), hHad⟩ rfl
      exact ⟨⟨r, hr⟩, by rw [hreq]; exact hadju, by rw [hreq]⟩
    have hle : S.card ≤ (Finset.univ.filter (fun r : Fin m_y ↦ G.adj ((M.σ^[r.val]) ((M.φ^[2 * t]) d₀)).1.1.1.1.1 wi.1)).card := by
      refine Finset.card_le_card_of_injOn
        (fun u ↦ if h : u ∈ S then Classical.choose (hS_sub u h) else ⟨0, by omega⟩) ?_ ?_
      · intro u hu
        have hu' : u ∈ S := Finset.mem_coe.mp hu
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hu', ↓reduceDIte]
        exact (Classical.choose_spec (hS_sub u hu')).1
      · intro a ha b hb heq
        have ha' : a ∈ S := Finset.mem_coe.mp ha
        have hb' : b ∈ S := Finset.mem_coe.mp hb
        simp only [ha', hb', ↓reduceDIte] at heq
        have h1 := (Classical.choose_spec (hS_sub a ha')).2
        have h2 := (Classical.choose_spec (hS_sub b hb')).2
        rw [heq] at h1; exact h1.symm.trans h2
    omega
  -- Invoke case4_combinatorial_dichotomy at both x and y!
  have hOutX := case4_combinatorial_dichotomy hm_x A₁ A₂ hcovA (hcA u₁ (Or.inl rfl)) (hcA u₂ (Or.inr rfl))
  have hOutY := case4_combinatorial_dichotomy hm_y B₁ B₂ hcovB (hcB w₁ (Or.inl rfl)) (hcB w₂ (Or.inr rfl))
  -- Classify each outcome into: pure_obs4A ∨ (opp_colors ∧ nonplanar_obs) ∨ (opp_colors ∧ planar_or_obs4B)
  have hclassify : ∀ {m : ℕ} (hm : 3 ≤ m) (P₁ P₂ : Fin m → Prop) [DecidablePred P₁] [DecidablePred P₂],
      (∀ r, P₁ r ∨ P₂ r) → Case4Outcome m hm P₁ P₂ →
      ((P₁ ⟨m - 1, by omega⟩ ∧ P₁ ⟨0, by omega⟩ ∧ ∃ i j : Fin m, 1 ≤ i.val ∧ i.val < j.val ∧ j.val + 1 < m ∧ P₂ i ∧ P₂ j) ∨
       (P₂ ⟨m - 1, by omega⟩ ∧ P₂ ⟨0, by omega⟩ ∧ ∃ i j : Fin m, 1 ≤ i.val ∧ i.val < j.val ∧ j.val + 1 < m ∧ P₁ i ∧ P₁ j)) ∨
      (((P₁ ⟨m - 1, by omega⟩ ∧ P₂ ⟨0, by omega⟩) ∨ (P₂ ⟨m - 1, by omega⟩ ∧ P₁ ⟨0, by omega⟩)) ∧
        ((P₁ ⟨m - 1, by omega⟩ ∧ P₂ ⟨m - 1, by omega⟩ ∧ P₁ ⟨0, by omega⟩ ∧ P₂ ⟨0, by omega⟩) ∨
         (P₁ ⟨m - 1, by omega⟩ ∧ P₂ ⟨0, by omega⟩ ∧ ∃ i j : Fin m, 1 ≤ i.val ∧ i.val < j.val ∧ j.val + 1 < m ∧ P₁ i ∧ P₂ j) ∨
         (P₂ ⟨m - 1, by omega⟩ ∧ P₁ ⟨0, by omega⟩ ∧ ∃ i j : Fin m, 1 ≤ i.val ∧ i.val < j.val ∧ j.val + 1 < m ∧ P₂ i ∧ P₁ j))) ∨
      (((P₁ ⟨m - 1, by omega⟩ ∧ P₂ ⟨0, by omega⟩) ∨ (P₂ ⟨m - 1, by omega⟩ ∧ P₁ ⟨0, by omega⟩)) ∧
        IsPlanarOrObs4B m hm P₁ P₂) := by
    intro m hm P₁ P₂ _ _ hcov hout
    rcases hout with ⟨k, hk, h2k, h2, h1⟩ | ⟨k, hk, h1k, h1, h2⟩ | ⟨h10, h20, h1m, h2m⟩ |
      ⟨h10, h1m, i, j, hi, hij, hj, h2i, h2j⟩ | ⟨h20, h2m, i, j, hi, hij, hj, h1i, h1j⟩ |
      ⟨h20, h1m, i, j, hi, hij, hj, h1i, h2j⟩ | ⟨h10, h2m, i, j, hi, hij, hj, h2i, h1j⟩ |
      ⟨h10, h20, h1m, hn2m, h21, hno2⟩ | ⟨h10, h20, h2m, hn1m, h11, hno1⟩ |
      ⟨h1m, h2m, h10, hn20, h2p, hno2⟩ | ⟨h1m, h2m, h20, hn10, h1p, hno1⟩
    · right; right
      have h20 : P₂ ⟨0, by omega⟩ := by
        by_cases hk0 : k = 0
        · subst hk0; exact h2k
        · rcases hcov ⟨0, by omega⟩ with h | h
          · exfalso; have := h1 ⟨0, by omega⟩ h; dsimp at this; omega
          · exact h
      have h1m : P₁ ⟨m - 1, by omega⟩ := by
        rcases hcov ⟨m - 1, by omega⟩ with h | h
        · exact h
        · exfalso; have := h2 ⟨m - 1, by omega⟩ h; dsimp at this; omega
      exact ⟨Or.inl ⟨h1m, h20⟩, Or.inl ⟨k, hk, h2k, h2, h1⟩⟩
    · right; right
      have h10 : P₁ ⟨0, by omega⟩ := by
        by_cases hk0 : k = 0
        · subst hk0; exact h1k
        · rcases hcov ⟨0, by omega⟩ with h | h
          · exact h
          · exfalso; have := h2 ⟨0, by omega⟩ h; dsimp at this; omega
      have h2m : P₂ ⟨m - 1, by omega⟩ := by
        rcases hcov ⟨m - 1, by omega⟩ with h | h
        · exfalso; have := h1 ⟨m - 1, by omega⟩ h; dsimp at this; omega
        · exact h
      exact ⟨Or.inr ⟨h2m, h10⟩, Or.inr (Or.inl ⟨k, hk, h1k, h1, h2⟩)⟩
    · right; left; exact ⟨Or.inl ⟨h1m, h20⟩, Or.inl ⟨h1m, h2m, h10, h20⟩⟩
    · left; exact Or.inl ⟨h1m, h10, i, j, hi, hij, hj, h2i, h2j⟩
    · left; exact Or.inr ⟨h2m, h20, i, j, hi, hij, hj, h1i, h1j⟩
    · right; left; exact ⟨Or.inl ⟨h1m, h20⟩, Or.inr (Or.inl ⟨h1m, h20, i, j, hi, hij, hj, h1i, h2j⟩)⟩
    · right; left; exact ⟨Or.inr ⟨h2m, h10⟩, Or.inr (Or.inr ⟨h2m, h10, i, j, hi, hij, hj, h2i, h1j⟩)⟩
    · right; right; exact ⟨Or.inl ⟨h1m, h20⟩, Or.inr (Or.inr (Or.inl ⟨h10, h20, h1m, hn2m, h21, hno2⟩))⟩
    · right; right; exact ⟨Or.inr ⟨h2m, h10⟩, Or.inr (Or.inr (Or.inr (Or.inl ⟨h10, h20, h2m, hn1m, h11, hno1⟩)))⟩
    · right; right; exact ⟨Or.inr ⟨h2m, h10⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1m, h2m, h10, hn20, h2p, hno2⟩))))⟩
    · right; right; exact ⟨Or.inl ⟨h1m, h20⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1m, h2m, h20, hn10, h1p, hno1⟩))))⟩
  have hCX := hclassify hm_x A₁ A₂ hcovA hOutX
  have hCY := hclassify hm_y B₁ B₂ hcovB hOutY
  -- Helper rewrites translating A₁/A₂ at 0, m_x-1 and B₁/B₂ at 0, m_y-1 to facial darts
  have hA_0 : ∀ u, G.adj u ((M.σ^[0]) (M.φ d₀)).1.1.2.1.1 ↔ G.adj u ((M.φ^[2]) d₀).1.1.2.1.1 := fun u ↦ by
    simp only [Function.iterate_zero, id_eq, hφd0_w]
  have hA_m : ∀ u, G.adj u ((M.σ^[m_x - 1]) (M.φ d₀)).1.1.2.1.1 ↔ G.adj u d₀.1.1.2.1.1 := fun u ↦ by
    rw [hσx_last]
  have hB_0 : ∀ w, G.adj ((M.σ^[0]) ((M.φ^[2 * t]) d₀)).1.1.1.1.1 w ↔ G.adj ((M.φ^[2 * t]) d₀).1.1.1.1.1 w := fun w ↦ by
    simp only [Function.iterate_zero, id_eq]
  have hB_m : ∀ w, G.adj ((M.σ^[m_y - 1]) ((M.φ^[2 * t]) d₀)).1.1.1.1.1 w ↔ G.adj ((M.φ^[2 * (t - 1)]) d₀).1.1.1.1.1 w := fun w ↦ by
    rw [hσy_last]
  -- Dispatch the 3 × 3 matrix!
  rcases hCX with hx4A | ⟨hx_opp, hx_obs⟩ | ⟨hx_opp, hx_pl⟩
  · -- x is obs4A*
    rcases hCY with hy4A | ⟨hy_opp, _⟩ | ⟨hy_opp, _⟩
    · -- Both obs4A* → case6_kill_pure_same_color!
      exfalso
      refine case6_kill_pure_same_color h5 hGbr hpf hadj hdegW hdegU hHbr M hnotadj F n hn d₀
        hd₀_face hd₀_dir hper hmin hsurj hx_eq t ht2 htn hy_eq m_x hm_x hσx_per hσx_min
        m_y hm_y hσy_per hσy_min ?_ ?_
      · rcases hx4A with ⟨h1m, h10, i, j, hi, hij, hj, h2i, h2j⟩ | ⟨h2m, h20, i, j, hi, hij, hj, h1i, h1j⟩
        · exact Or.inl ⟨(hA_m u₁).mp h1m, (hA_0 u₁).mp h10, i.val, j.val, hi, hij, hj, h2i, h2j⟩
        · exact Or.inr ⟨(hA_m u₂).mp h2m, (hA_0 u₂).mp h20, i.val, j.val, hi, hij, hj, h1i, h1j⟩
      · rcases hy4A with ⟨h1m, h10, k, l, hk, hkl, hl, h2k, h2l⟩ | ⟨h2m, h20, k, l, hk, hkl, hl, h1k, h1l⟩
        · exact Or.inl ⟨(hB_m w₁.1).mp h1m, (hB_0 w₁.1).mp h10, k.val, l.val, hk, hkl, hl, h2k, h2l⟩
        · exact Or.inr ⟨(hB_m w₂.1).mp h2m, (hB_0 w₂.1).mp h20, k.val, l.val, hk, hkl, hl, h1k, h1l⟩
    · -- x is obs4A*, y has opp_colors → case6_kill_x_of_opp_y!
      exfalso
      refine case6_kill_x_of_opp_y h5 hGbr hpf hadj hdegW hdegU hHbr M hnotadj F n hn d₀
        hd₀_face hd₀_dir hper hmin hsurj hx_eq t ht2 htn hy_eq m_x hm_x hσx_per hσx_min hσx_surj ?_ ?_
      · rcases hy_opp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨(hB_m w₁.1).mp h1, (hB_0 w₂.1).mp h2⟩
        · exact Or.inr ⟨(hB_m w₂.1).mp h1, (hB_0 w₁.1).mp h2⟩
      · rcases hx4A with ⟨h1m, h10, i, j, hi, hij, hj, h2i, h2j⟩ | ⟨h2m, h20, i, j, hi, hij, hj, h1i, h1j⟩
        · exact Or.inr (Or.inl ⟨(hA_m u₁).mp h1m, (hA_0 u₁).mp h10, i.val, j.val, hi, hij, hj, h2i, h2j⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨(hA_m u₂).mp h2m, (hA_0 u₂).mp h20, i.val, j.val, hi, hij, hj, h1i, h1j⟩))
    · -- x is obs4A*, y has opp_colors → case6_kill_x_of_opp_y!
      exfalso
      refine case6_kill_x_of_opp_y h5 hGbr hpf hadj hdegW hdegU hHbr M hnotadj F n hn d₀
        hd₀_face hd₀_dir hper hmin hsurj hx_eq t ht2 htn hy_eq m_x hm_x hσx_per hσx_min hσx_surj ?_ ?_
      · rcases hy_opp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨(hB_m w₁.1).mp h1, (hB_0 w₂.1).mp h2⟩
        · exact Or.inr ⟨(hB_m w₂.1).mp h1, (hB_0 w₁.1).mp h2⟩
      · rcases hx4A with ⟨h1m, h10, i, j, hi, hij, hj, h2i, h2j⟩ | ⟨h2m, h20, i, j, hi, hij, hj, h1i, h1j⟩
        · exact Or.inr (Or.inl ⟨(hA_m u₁).mp h1m, (hA_0 u₁).mp h10, i.val, j.val, hi, hij, hj, h2i, h2j⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨(hA_m u₂).mp h2m, (hA_0 u₂).mp h20, i.val, j.val, hi, hij, hj, h1i, h1j⟩))
  · -- x has opp_colors ∧ nonplanar_obs (bothShared / obs4D*)
    rcases hCY with hy4A | ⟨hy_opp, _⟩ | ⟨hy_opp, _⟩
    · -- y is obs4A*, x has opp_colors → case6_kill_y_of_opp_x!
      exfalso
      refine case6_kill_y_of_opp_x h5 hGbr hpf hadj hdegW hdegU hHbr M hnotadj F n hn d₀
        hd₀_face hd₀_dir hper hmin hsurj hx_eq t ht2 htn hy_eq m_y hm_y hσy_per hσy_min hσy_surj ?_ ?_
      · rcases hx_opp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨(hA_m u₁).mp h1, (hA_0 u₂).mp h2⟩
        · exact Or.inr ⟨(hA_m u₂).mp h1, (hA_0 u₁).mp h2⟩
      · rcases hy4A with ⟨h1m, h10, k, l, hk, hkl, hl, h2k, h2l⟩ | ⟨h2m, h20, k, l, hk, hkl, hl, h1k, h1l⟩
        · exact Or.inr (Or.inl ⟨(hB_m w₁.1).mp h1m, (hB_0 w₁.1).mp h10, k.val, l.val, hk, hkl, hl, h2k, h2l⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨(hB_m w₂.1).mp h2m, (hB_0 w₂.1).mp h20, k.val, l.val, hk, hkl, hl, h1k, h1l⟩))
    · -- y has opp_colors, x has bothShared/obs4D* → case6_kill_x_of_opp_y!
      exfalso
      refine case6_kill_x_of_opp_y h5 hGbr hpf hadj hdegW hdegU hHbr M hnotadj F n hn d₀
        hd₀_face hd₀_dir hper hmin hsurj hx_eq t ht2 htn hy_eq m_x hm_x hσx_per hσx_min hσx_surj ?_ ?_
      · rcases hy_opp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨(hB_m w₁.1).mp h1, (hB_0 w₂.1).mp h2⟩
        · exact Or.inr ⟨(hB_m w₂.1).mp h1, (hB_0 w₁.1).mp h2⟩
      · rcases hx_obs with ⟨h1m, h2m, h10, h20⟩ | ⟨h1m, h20, i, j, hi, hij, hj, h1i, h2j⟩ | ⟨h2m, h10, i, j, hi, hij, hj, h2i, h1j⟩
        · exact Or.inl ⟨(hA_m u₁).mp h1m, (hA_m u₂).mp h2m, (hA_0 u₁).mp h10, (hA_0 u₂).mp h20⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(hA_m u₁).mp h1m, (hA_0 u₂).mp h20, i.val, j.val, hi, hij, hj, h1i, h2j⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(hA_m u₂).mp h2m, (hA_0 u₁).mp h10, i.val, j.val, hi, hij, hj, h2i, h1j⟩)))
    · -- y has opp_colors, x has bothShared/obs4D* → case6_kill_x_of_opp_y!
      exfalso
      refine case6_kill_x_of_opp_y h5 hGbr hpf hadj hdegW hdegU hHbr M hnotadj F n hn d₀
        hd₀_face hd₀_dir hper hmin hsurj hx_eq t ht2 htn hy_eq m_x hm_x hσx_per hσx_min hσx_surj ?_ ?_
      · rcases hy_opp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨(hB_m w₁.1).mp h1, (hB_0 w₂.1).mp h2⟩
        · exact Or.inr ⟨(hB_m w₂.1).mp h1, (hB_0 w₁.1).mp h2⟩
      · rcases hx_obs with ⟨h1m, h2m, h10, h20⟩ | ⟨h1m, h20, i, j, hi, hij, hj, h1i, h2j⟩ | ⟨h2m, h10, i, j, hi, hij, hj, h2i, h1j⟩
        · exact Or.inl ⟨(hA_m u₁).mp h1m, (hA_m u₂).mp h2m, (hA_0 u₁).mp h10, (hA_0 u₂).mp h20⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(hA_m u₁).mp h1m, (hA_0 u₂).mp h20, i.val, j.val, hi, hij, hj, h1i, h2j⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(hA_m u₂).mp h2m, (hA_0 u₁).mp h10, i.val, j.val, hi, hij, hj, h2i, h1j⟩)))
  · -- x has opp_colors ∧ planar_or_obs4B
    rcases hCY with hy4A | ⟨_, hy_obs⟩ | ⟨_, hy_pl⟩
    · -- y is obs4A*, x has opp_colors → case6_kill_y_of_opp_x!
      exfalso
      refine case6_kill_y_of_opp_x h5 hGbr hpf hadj hdegW hdegU hHbr M hnotadj F n hn d₀
        hd₀_face hd₀_dir hper hmin hsurj hx_eq t ht2 htn hy_eq m_y hm_y hσy_per hσy_min hσy_surj ?_ ?_
      · rcases hx_opp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨(hA_m u₁).mp h1, (hA_0 u₂).mp h2⟩
        · exact Or.inr ⟨(hA_m u₂).mp h1, (hA_0 u₁).mp h2⟩
      · rcases hy4A with ⟨h1m, h10, k, l, hk, hkl, hl, h2k, h2l⟩ | ⟨h2m, h20, k, l, hk, hkl, hl, h1k, h1l⟩
        · exact Or.inr (Or.inl ⟨(hB_m w₁.1).mp h1m, (hB_0 w₁.1).mp h10, k.val, l.val, hk, hkl, hl, h2k, h2l⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨(hB_m w₂.1).mp h2m, (hB_0 w₂.1).mp h20, k.val, l.val, hk, hkl, hl, h1k, h1l⟩))
    · -- y has bothShared/obs4D*, x has opp_colors → case6_kill_y_of_opp_x!
      exfalso
      refine case6_kill_y_of_opp_x h5 hGbr hpf hadj hdegW hdegU hHbr M hnotadj F n hn d₀
        hd₀_face hd₀_dir hper hmin hsurj hx_eq t ht2 htn hy_eq m_y hm_y hσy_per hσy_min hσy_surj ?_ ?_
      · rcases hx_opp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨(hA_m u₁).mp h1, (hA_0 u₂).mp h2⟩
        · exact Or.inr ⟨(hA_m u₂).mp h1, (hA_0 u₁).mp h2⟩
      · rcases hy_obs with ⟨h1m, h2m, h10, h20⟩ | ⟨h1m, h20, k, l, hk, hkl, hl, h1k, h2l⟩ | ⟨h2m, h10, k, l, hk, hkl, hl, h2k, h1l⟩
        · exact Or.inl ⟨(hB_m w₁.1).mp h1m, (hB_m w₂.1).mp h2m, (hB_0 w₁.1).mp h10, (hB_0 w₂.1).mp h20⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(hB_m w₁.1).mp h1m, (hB_0 w₂.1).mp h20, k.val, l.val, hk, hkl, hl, h1k, h2l⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(hB_m w₂.1).mp h2m, (hB_0 w₁.1).mp h10, k.val, l.val, hk, hkl, hl, h2k, h1l⟩)))
    · -- BOTH planar_or_obs4B → case6_finish_of_x6_and_y6!
      exact case6_finish_of_x6_and_y6 h5 hGbr hpf hadj hdegW hdegU hHbr M hnotadj
        (M.φ d₀) hφd0_tail m_x hm_x hσx_per hσx_min hσx_surj
        ((M.φ^[2 * t]) d₀) h2t_tail m_y hm_y hσy_per hσy_min hσy_surj hx_pl hy_pl

end Case6Assemble

end MathLean.Erdos151.D5.BicBoth
