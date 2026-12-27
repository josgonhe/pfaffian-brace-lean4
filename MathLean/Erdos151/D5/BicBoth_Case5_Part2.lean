module

public import MathLean.Erdos151.D5.BicBoth_Case5_Part1

@[expose] public section
-- === Merged from hbicBoth_caseB_case5_part10.lean ===
namespace MathLean.Erdos151.D5.BicBoth

open MathLean.Erdos151.C1 MathLean.Erdos151.C3 MathLean.Erdos151.C4
open MathLean.Erdos151.D1 MathLean.Erdos151.D2 MathLean.Erdos151.D3 MathLean.Erdos151.D4
open MathLean.Erdos151.D5 MathLean.Erdos151.D5.SphereMap MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.CaseB2 MathLean.Erdos151.D5.BicW MathLean.Erdos151.D5.BicWCaseB

/-! ## Case 5 Part 10: Planar 4-Fan Cycle Separation & Empty-Side Ear Extractor -/

section PlanarFourFan

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- Helper: in any `SphereBipMap H`, `S` from `faceBdryMap M S = xC` flips across `M.σ d` iff `xC d.edge ≠ 0`. -/
lemma faceColor_sigma_iff {H : BipGraph U W} (M : SphereBipMap H)
    {xC : SphereMap.Edge H → ZMod 2} {S : M.F → ZMod 2}
    (hS_rev : ∀ d : Dart H, xC d.edge = 0 → S (M.faceOf d) = S (M.faceOf (Dart.rev d)))
    (hS_rev_C : ∀ d : Dart H, xC d.edge ≠ 0 → S (M.faceOf (Dart.rev d)) ≠ S (M.faceOf d))
    (d : Dart H) :
    (xC d.edge = 0 → S (M.faceOf (M.σ d)) = S (M.faceOf d)) ∧
    (xC d.edge ≠ 0 → S (M.faceOf (M.σ d)) ≠ S (M.faceOf d)) := by
  have hφ : M.σ d = M.φ (Dart.rev d) := by
    change M.σ d = M.σ (Dart.rev (Dart.rev d)); rw [Dart.rev_rev]
  rw [hφ, M.faceOf_φ]
  exact ⟨fun h0 ↦ (hS_rev d h0).symm, hS_rev_C d⟩

/-- Helper: from `faceBdryMap M S = xC`, if `xC d.edge ≠ 0` then `S (M.faceOf (Dart.rev d)) ≠ S (M.faceOf d)`. -/
lemma faceColor_rev_ne_of_bdry {H : BipGraph U W} (M : SphereBipMap H)
    {xC : SphereMap.Edge H → ZMod 2} {S : M.F → ZMod 2}
    (hbdry : faceBdryMap M S = xC) (d : Dart H) (hC : xC d.edge ≠ 0) :
    S (M.faceOf (Dart.rev d)) ≠ S (M.faceOf d) := by
  have he := congrFun hbdry d.edge
  change S (M.faceOf ⟨(d.1.1, false), d.2⟩) + S (M.faceOf ⟨(d.1.1, true), d.2⟩) = xC d.edge at he
  intro heq
  cases hb : d.1.2 with
  | false =>
    have h1 : (⟨(d.1.1, false), d.2⟩ : Dart H) = d := by ext <;> simp [hb]
    have h2 : (⟨(d.1.1, true), d.2⟩ : Dart H) = Dart.rev d := by ext <;> simp [Dart.rev, hb]
    rw [h1, h2, heq] at he
    have hz : ∀ a : ZMod 2, a + a = 0 := by decide
    exact hC (he.symm.trans (hz _))
  | true =>
    have h1 : (⟨(d.1.1, true), d.2⟩ : Dart H) = d := by ext <;> simp [hb]
    have h2 : (⟨(d.1.1, false), d.2⟩ : Dart H) = Dart.rev d := by ext <;> simp [Dart.rev, hb]
    rw [h1, h2, heq] at he
    have hz : ∀ a : ZMod 2, a + a = 0 := by decide
    exact hC (he.symm.trans (hz _))

/-- Helper: every vertex `u ∈ P` on an `AltChain H pm x y P` (disjoint from a barrier `B` except at `x, y`)
is `BipReachAvoiding H B` from `Sum.inr (pm (P.head hP_ne))`. -/
lemma altChain_bipReachAvoiding {H : BipGraph U W} {pm : U ≃ W} (hpm : ∀ u, H.adj u (pm u))
    {x : U} {y : W} {P : List U} (hP : AltChain H pm x y P) (hP_ne : P ≠ [])
    (B : Set (U ⊕ W)) (hPB : ∀ u ∈ P, Sum.inl u ∉ B ∧ Sum.inr (pm u) ∉ B) :
    ∀ u ∈ P, BipReachAvoiding H B (Sum.inr (pm (P.head hP_ne))) (Sum.inl u) := by
  intro u hu
  rcases List.getElem_of_mem hu with ⟨i, hi, rfl⟩
  induction i with
  | zero =>
    rw [List.head_eq_getElem_zero]
    exact BipReachAvoiding.stepW (BipReachAvoiding.refl (hPB _ (List.getElem_mem hi)).2)
      (hpm _) (hPB _ (List.getElem_mem hi)).1
  | succ k ih =>
    have hk : k < P.length := by omega
    have h1 := ih hk (List.getElem_mem hk)
    have h2 : BipReachAvoiding H B (Sum.inr (pm (P.head hP_ne))) (Sum.inr (pm (P[k + 1]'hi))) :=
      BipReachAvoiding.stepU h1 (hP.mid_adj k hi) (hPB _ (List.getElem_mem hi)).2
    exact BipReachAvoiding.stepW h2 (hpm _) (hPB _ (List.getElem_mem hi)).1

/-- **Planar 4-Fan Cycle `C₀₁ = P0 ∪ P1` Jordan Separation:**
Given a `WellFittedFourFan H x y` `K` in a planar brace `(H, M)`, constructs the cycle `C₀₁`
and its Jordan 2-coloring `S : M.F → ZMod 2`, proving:
1. `S` flips across `M.σ d` at `x` iff `d.1.1.2 ∈ {K.firstW 0, K.firstW 1}`.
2. Every vertex of `K.P2` (resp. `K.P3`) has the SAME `S`-value as the dart `((x, K.firstW 2), false)`
   (resp. `((x, K.firstW 3), false)`).
3. On any side `s : ZMod 2` with `S(d₂) ≠ s` and `S(d₃) ≠ s`, `mccuaig_lemma44_xy` yields an ear `Q`
   strictly on side `s` (hence disjoint from `P0, P1, P2, P3`), either Fwd (`P0 ∪ {sy} → P1`) or Bwd (`P1 → P0 ∪ {x}`). -/
theorem fourFan_cycle_S_and_ear {H : BipGraph U W} (hbr : H.IsBrace) (h4 : 4 ≤ Fintype.card U)
    (M : SphereBipMap H) {x : U} {y : W} (hnonadj : ¬ H.adj x y)
    (hnc : ¬ ∃ (d1 d2 : Dart H), d1.tail = Sum.inl x ∧ d2.tail = Sum.inr y ∧ M.faceOf d1 = M.faceOf d2)
    (K : WellFittedFourFan H x y) :
    let d0 : Dart H := ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩
    let d1 : Dart H := ⟨((x, K.firstW 1), false), K.firstW_adj 1⟩
    let d2 : Dart H := ⟨((x, K.firstW 2), false), K.firstW_adj 2⟩
    let d3 : Dart H := ⟨((x, K.firstW 3), false), K.firstW_adj 3⟩
    ∃ (xC : SphereMap.Edge H → ZMod 2) (S : M.F → ZMod 2),
      (∀ d : Dart H, d.tail = Sum.inl x → (xC d.edge ≠ 0 ↔ d.1.1.2 = K.firstW 0 ∨ d.1.1.2 = K.firstW 1)) ∧
      (∀ d : Dart H, xC d.edge = 0 → S (M.faceOf (M.σ d)) = S (M.faceOf d)) ∧
      (∀ d : Dart H, xC d.edge ≠ 0 → S (M.faceOf (M.σ d)) ≠ S (M.faceOf d)) ∧
      (∀ d : Dart H, xC d.edge = 0 → S (M.faceOf d) = S (M.faceOf (Dart.rev d))) ∧
      (∀ d : Dart H, xC d.edge ≠ 0 → S (M.faceOf (Dart.rev d)) ≠ S (M.faceOf d)) ∧
      (∀ u ∈ K.P2, ∀ d : Dart H, d.tail = Sum.inl u → S (M.faceOf d) = S (M.faceOf d2)) ∧
      (∀ u ∈ K.P3, ∀ d : Dart H, d.tail = Sum.inl u → S (M.faceOf d) = S (M.faceOf d3)) ∧
      (∀ u : U, u ≠ x → u ≠ K.pm.symm y → u ∉ K.P0 → u ∉ K.P1 →
        ∀ d₁ d₂ : Dart H, d₁.tail = Sum.inl u → d₂.tail = Sum.inl u → S (M.faceOf d₁) = S (M.faceOf d₂)) ∧
      (∀ (B : Set (U ⊕ W)),
        (∀ u, (u = x ∨ u = K.pm.symm y ∨ u ∈ K.P0 ∨ u ∈ K.P1) → Sum.inl u ∈ B ∧ Sum.inr (K.pm u) ∈ B) →
        ∀ {v₁ v₂ : U ⊕ W}, BipReachAvoiding H B v₁ v₂ →
        ∀ d₁ d₂ : Dart H, d₁.tail = v₁ → d₂.tail = v₂ → S (M.faceOf d₁) = S (M.faceOf d₂)) ∧
      (∀ s : ZMod 2, S (M.faceOf d2) ≠ s → S (M.faceOf d3) ≠ s →
        (∃ (b a : U) (Q : List U),
          (b = K.pm.symm y ∨ b ∈ K.P0) ∧ a ∈ K.P1 ∧
          AltChain H K.pm b (K.pm a) Q ∧
          (∀ u ∈ Q, u ≠ x ∧ u ≠ K.pm.symm y) ∧
          (∀ u ∈ Q, u ∉ K.P0) ∧ (∀ u ∈ Q, u ∉ K.P1) ∧
          (∀ u ∈ Q, u ∉ K.P2) ∧ (∀ u ∈ Q, u ∉ K.P3) ∧
          (∀ u ∈ Q, ∀ d : Dart H, d.tail = Sum.inl u → S (M.faceOf d) = s) ∧
          (Q = [] → ∃ d : Dart H, d.1.1 = (b, K.pm a) ∧ S (M.faceOf d) = s)) ∨
        (∃ (a b : U) (Q : List U),
          a ∈ K.P1 ∧ (b = x ∨ b ∈ K.P0) ∧
          AltChain H K.pm a (K.pm b) Q ∧
          (∀ u ∈ Q, u ≠ x ∧ u ≠ K.pm.symm y) ∧
          (∀ u ∈ Q, u ∉ K.P0) ∧ (∀ u ∈ Q, u ∉ K.P1) ∧
          (∀ u ∈ Q, u ∉ K.P2) ∧ (∀ u ∈ Q, u ∉ K.P3) ∧
          (∀ u ∈ Q, ∀ d : Dart H, d.tail = Sum.inl u → S (M.faceOf d) = s) ∧
          (Q = [] → ∃ d : Dart H, d.1.1 = (a, K.pm b) ∧ S (M.faceOf d) = s))) := by
  classical
  let d0 : Dart H := ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩
  let d1 : Dart H := ⟨((x, K.firstW 1), false), K.firstW_adj 1⟩
  let d2 : Dart H := ⟨((x, K.firstW 2), false), K.firstW_adj 2⟩
  let d3 : Dart H := ⟨((x, K.firstW 3), false), K.firstW_adj 3⟩
  let Clist : List U := x :: K.P1 ++ (K.pm.symm y) :: K.P0
  let t : ℕ := 1 + K.P1.length
  let n : ℕ := Clist.length
  have hP1pos : 0 < K.P1.length := List.length_pos_iff_ne_nil.mpr K.hP1_ne
  have hn_eq : n = 1 + K.P1.length + 1 + K.P0.length := by simp [n, Clist]; omega
  have ht1 : 1 ≤ t := by omega
  have htn : t < n := by omega
  have hn2 : 2 ≤ n := by omega
  have hClist_nd : Clist.Nodup := by
    have hnd1 : (x :: K.P1).Nodup := List.nodup_cons.mpr ⟨fun h ↦ (K.hP1_av x h).1 rfl, K.hP1.nodup⟩
    have hnd2 : ((K.pm.symm y) :: K.P0).Nodup := List.nodup_cons.mpr ⟨fun h ↦ (K.hP0_av _ h).2 rfl, K.hP0.nodup⟩
    rw [show Clist = (x :: K.P1) ++ ((K.pm.symm y) :: K.P0) from rfl, List.nodup_append]
    refine ⟨hnd1, hnd2, fun u hu1 v hv2 heq ↦ ?_⟩
    subst heq
    rcases List.mem_cons.mp hu1 with rfl | h1
    · rcases List.mem_cons.mp hv2 with h | h0
      · exact K.hxy (by have := congrArg K.pm h; simpa using this)
      · exact (K.hP0_av _ h0).1 rfl
    · rcases List.mem_cons.mp hv2 with rfl | h0
      · exact (K.hP1_av _ h1).2 rfl
      · exact K.h01 u h0 h1
  let uC : Fin n → U := fun r ↦ Clist[r.val]'r.isLt
  let wC : Fin n → W := fun r ↦ K.pm (uC r)
  have huC_inj : Function.Injective uC := fun a b h ↦ by
    have := (List.nodup_iff_injective_getElem.mp hClist_nd) (a₁ := a) (a₂ := b) h
    exact this
  have hwC_inj : Function.Injective wC := K.pm.injective.comp huC_inj
  have huC_0 : uC ⟨0, by omega⟩ = x := rfl
  have hwC_t : wC ⟨t, htn⟩ = y := by
    have ht_eq : uC ⟨t, htn⟩ = K.pm.symm y := by
      dsimp [uC, Clist, t]
      have h1 : (x :: (K.P1 ++ K.pm.symm y :: K.P0))[1 + K.P1.length]'(by simp; omega) = (K.P1 ++ K.pm.symm y :: K.P0)[K.P1.length]'(by simp) := by
        have hidx : 1 + K.P1.length = K.P1.length + 1 := by omega
        simp only [hidx, List.getElem_cons_succ]
      rw [h1, List.getElem_append_right (le_refl _)]; simp
    simp [wC, ht_eq]
  have huC_mem_iff : ∀ u, (∃ r : Fin n, u = uC r) ↔ u = x ∨ u = K.pm.symm y ∨ u ∈ K.P0 ∨ u ∈ K.P1 := by
    intro u; constructor
    · rintro ⟨r, rfl⟩
      have hm : uC r ∈ Clist := List.getElem_mem r.isLt
      rcases List.mem_cons.mp hm with h | hm1
      · exact Or.inl h
      · rcases List.mem_append.mp hm1 with h1 | hm2
        · exact Or.inr (Or.inr (Or.inr h1))
        · rcases List.mem_cons.mp hm2 with h | h0
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h0))
    · intro h
      have hm : u ∈ Clist := by
        rcases h with rfl | rfl | h0 | h1
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ h0))
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ h1)
      rcases List.getElem_of_mem hm with ⟨i, hi, heq⟩
      exact ⟨⟨i, hi⟩, heq.symm⟩
  have hfull_ac : AltChain H K.pm x (K.pm x) (K.P1 ++ (K.pm.symm y) :: K.P0) :=
    altChain_append_mid (by rw [Equiv.apply_symm_apply]; exact K.hP1) K.hP0
      (fun h ↦ (K.hP1_av _ h).2 rfl) (fun h ↦ (K.hP0_av _ h).2 rfl) (fun u h1 h0 ↦ K.h01 u h0 h1)
  have hadj_next : ∀ r : Fin n, H.adj (uC r) (wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := fun r ↦
    altChain_to_cycle_adj hfull_ac (by simp) r.val r.isLt
  let xC := altCycleVec K.pm K.hpm n hn2 uC wC (fun _ ↦ rfl) hadj_next
  have hconn : IsBipConnected H := isBipConnected_of_isBrace hbr h4
  have : Nonempty (U ⊕ W) := ⟨Sum.inl x⟩
  have : Nonempty M.F := ⟨M.faceOf d0⟩
  obtain ⟨S, hS_bdry, hS_rev, hS_reach⟩ :=
    sphereBipMap_cycle_separates M hconn xC (altCycleVec_mem_cycleSpace K.pm K.hpm n hn2 uC wC (fun _ ↦ rfl) hadj_next)
  have hS_rev_C : ∀ d : Dart H, xC d.edge ≠ 0 → S (M.faceOf (Dart.rev d)) ≠ S (M.faceOf d) :=
    fun d hC ↦ faceColor_rev_ne_of_bdry M hS_bdry d hC
  have hxC_iff : ∀ d : Dart H, xC d.edge ≠ 0 ↔
      ∃ r : Fin n, d.1.1 = (uC r, wC r) ∨ d.1.1 = (uC r, wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) :=
    altCycleVec_ne_zero_iff K.pm K.hpm n hn2 uC wC huC_inj hwC_inj (fun _ ↦ rfl) hadj_next
  have huC_1 : uC ⟨1, by omega⟩ = K.P1.head K.hP1_ne := by
    dsimp [uC, Clist]; rw [List.getElem_append_left hP1pos, List.head_eq_getElem_zero]
  have hxC_x : ∀ d : Dart H, d.tail = Sum.inl x →
      (xC d.edge ≠ 0 ↔ d.1.1.2 = K.firstW 0 ∨ d.1.1.2 = K.firstW 1) := by
    intro d hd
    have hdb : d.1.2 = false := by cases hb : d.1.2 <;> simp [Dart.tail, hb] at hd; rfl
    have hdu : d.1.1.1 = x := by simp [Dart.tail, hdb] at hd; exact hd
    rw [hxC_iff d]
    constructor
    · rintro ⟨r, h1 | h2⟩
      · have hr0 : r = ⟨0, by omega⟩ := huC_inj (by rw [huC_0, ← hdu]; exact (congrArg Prod.fst h1).symm)
        subst hr0; left; exact congrArg Prod.snd h1
      · have hr0 : r = ⟨0, by omega⟩ := huC_inj (by rw [huC_0, ← hdu]; exact (congrArg Prod.fst h2).symm)
        subst hr0; right
        have hmod : (0 + 1) % n = 1 := Nat.mod_eq_of_lt (by omega)
        have h1' : wC ⟨(0 + 1) % n, Nat.mod_lt _ (by omega)⟩ = K.firstW 1 := by
          dsimp [wC, WellFittedFourFan.firstW]; congr 1
          exact (congrArg uC (Fin.ext hmod)).trans huC_1
        exact (congrArg Prod.snd h2).trans h1'
    · rintro (hw0 | hw1)
      · exact ⟨⟨0, by omega⟩, Or.inl (Prod.ext hdu hw0)⟩
      · refine ⟨⟨0, by omega⟩, Or.inr (Prod.ext hdu ?_)⟩
        have hmod : (0 + 1) % n = 1 := Nat.mod_eq_of_lt (by omega)
        have h1' : wC ⟨(0 + 1) % n, Nat.mod_lt _ (by omega)⟩ = K.firstW 1 := by
          dsimp [wC, WellFittedFourFan.firstW]; congr 1
          exact (congrArg uC (Fin.ext hmod)).trans huC_1
        exact hw1.trans h1'.symm
  have hB_ok : ∀ (B : Set (U ⊕ W)),
      (∀ u, (u = x ∨ u = K.pm.symm y ∨ u ∈ K.P0 ∨ u ∈ K.P1) → Sum.inl u ∈ B ∧ Sum.inr (K.pm u) ∈ B) →
      ∀ d : Dart H, xC d.edge ≠ 0 → d.tail ∈ B := by
    intro B hB d hC
    rcases (hxC_iff d).mp hC with ⟨r, h1 | h2⟩
    · cases hb : d.1.2 with
      | false =>
        have hdu : d.1.1.1 = uC r := congrArg Prod.fst h1
        simpa [Dart.tail, hb, hdu] using (hB (uC r) ((huC_mem_iff _).mp ⟨r, rfl⟩)).1
      | true =>
        have hdw : d.1.1.2 = K.pm (uC r) := congrArg Prod.snd h1
        simpa [Dart.tail, hb, hdw] using (hB (uC r) ((huC_mem_iff _).mp ⟨r, rfl⟩)).2
    · cases hb : d.1.2 with
      | false =>
        have hdu : d.1.1.1 = uC r := congrArg Prod.fst h2
        simpa [Dart.tail, hb, hdu] using (hB (uC r) ((huC_mem_iff _).mp ⟨r, rfl⟩)).1
      | true =>
        let r' : Fin n := ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩
        have hdw : d.1.1.2 = K.pm (uC r') := congrArg Prod.snd h2
        simpa [Dart.tail, hb, hdw] using (hB (uC r') ((huC_mem_iff _).mp ⟨r', rfl⟩)).2
  let B01 : Set (U ⊕ W) := {v | ∃ u, (u = x ∨ u = K.pm.symm y ∨ u ∈ K.P0 ∨ u ∈ K.P1) ∧ (v = Sum.inl u ∨ v = Sum.inr (K.pm u))}
  have hB01_cov : ∀ u, (u = x ∨ u = K.pm.symm y ∨ u ∈ K.P0 ∨ u ∈ K.P1) → Sum.inl u ∈ B01 ∧ Sum.inr (K.pm u) ∈ B01 :=
    fun u hu ↦ ⟨⟨u, hu, Or.inl rfl⟩, ⟨u, hu, Or.inr rfl⟩⟩
  have hS_P_const : ∀ (P : List U) (hP : AltChain H K.pm x y P) (hP_ne : P ≠ [])
      (hP_av : ∀ u ∈ P, u ≠ x ∧ u ≠ K.pm.symm y)
      (hP0 : ∀ u ∈ P, u ∉ K.P0) (hP1 : ∀ u ∈ P, u ∉ K.P1)
      (dP : Dart H) (hdP : dP.1.1 = (x, K.pm (P.head hP_ne))) (hdPb : dP.1.2 = false),
      ∀ u ∈ P, ∀ d : Dart H, d.tail = Sum.inl u → S (M.faceOf d) = S (M.faceOf dP) := by
    intro P hP hP_ne hP_av hP0 hP1 dP hdP hdPb u hu d hd
    have hnotB : ∀ v ∈ P, Sum.inl v ∉ B01 ∧ Sum.inr (K.pm v) ∉ B01 := by
      intro v hv
      have hnot : ¬ (v = x ∨ v = K.pm.symm y ∨ v ∈ K.P0 ∨ v ∈ K.P1) := by
        rintro (h | h | h | h)
        · exact (hP_av v hv).1 h
        · exact (hP_av v hv).2 h
        · exact hP0 v hv h
        · exact hP1 v hv h
      refine ⟨?_, ?_⟩
      · rintro ⟨w, hw, heq | heq⟩
        · exact hnot ((Sum.inl.inj heq) ▸ hw)
        · cases heq
      · rintro ⟨w, hw, heq | heq⟩
        · cases heq
        · exact hnot ((K.pm.injective (Sum.inr.inj heq)) ▸ hw)
    have hreach := altChain_bipReachAvoiding K.hpm hP hP_ne B01 hnotB u hu
    have hrev_tail : (Dart.rev dP).tail = Sum.inr (K.pm (P.head hP_ne)) := by
      simp [Dart.tail, Dart.rev, hdPb, hdP]
    have hxC_dP : xC dP.edge = 0 := by
      by_contra hne
      have hdP_tail : dP.tail = Sum.inl x := by simp [Dart.tail, hdPb, hdP]
      rcases (hxC_x dP hdP_tail).mp hne with hw0 | hw1
      · have heq : K.pm (P.head hP_ne) = K.pm x := by simpa [hdP, WellFittedFourFan.firstW] using hw0
        exact (hP_av _ (List.head_mem hP_ne)).1 (K.pm.injective heq)
      · have heq : K.pm (P.head hP_ne) = K.pm (K.P1.head K.hP1_ne) := by simpa [hdP, WellFittedFourFan.firstW] using hw1
        exact hP1 _ (List.head_mem hP_ne) ((K.pm.injective heq) ▸ List.head_mem K.hP1_ne)
    rw [hS_rev dP hxC_dP]
    exact (hS_reach B01 (hB_ok B01 hB01_cov) hreach (Dart.rev dP) d hrev_tail hd).symm
  refine ⟨xC, S, hxC_x,
    fun d h ↦ (faceColor_sigma_iff M hS_rev hS_rev_C d).1 h,
    fun d h ↦ (faceColor_sigma_iff M hS_rev hS_rev_C d).2 h,
    hS_rev, hS_rev_C,
    hS_P_const K.P2 K.hP2 K.hP2_ne K.hP2_av (fun u h2 h0 ↦ K.h02 u h0 h2) (fun u h2 h1 ↦ K.h12 u h1 h2) d2 rfl rfl,
    hS_P_const K.P3 K.hP3 K.hP3_ne K.hP3_av (fun u h3 h0 ↦ K.h03 u h0 h3) (fun u h3 h1 ↦ K.h13 u h1 h3) d3 rfl rfl,
    ?_,
    fun B hB v₁ v₂ hreach d₁ d₂ h1 h2 ↦ hS_reach B (hB_ok B hB) hreach d₁ d₂ h1 h2,
    ?_⟩
  · intro u hux husy hu0 hu1 d₁ d₂ h1 h2
    have hnotB : Sum.inl u ∉ B01 := by
      rintro ⟨w, hw, heq | heq⟩
      · have : u = w := Sum.inl.inj heq; subst this
        rcases hw with rfl | rfl | h0 | h1'; exact hux rfl; exact husy rfl; exact hu0 h0; exact hu1 h1'
      · cases heq
    exact hS_reach B01 (hB_ok B01 hB01_cov) (BipReachAvoiding.refl hnotB) d₁ d₂ h1 h2
  · intro s hs2 hs3
    have hP2_const := hS_P_const K.P2 K.hP2 K.hP2_ne K.hP2_av (fun u h2 h0 ↦ K.h02 u h0 h2) (fun u h2 h1 ↦ K.h12 u h1 h2) d2 rfl rfl
    have hP3_const := hS_P_const K.P3 K.hP3 K.hP3_ne K.hP3_av (fun u h3 h0 ↦ K.h03 u h0 h3) (fun u h3 h1 ↦ K.h13 u h1 h3) d3 rfl rfl
    have hL44 := mccuaig_lemma44_xy hbr M K.pm K.hpm n hn2 t ht1 htn uC wC huC_inj hwC_inj
      (fun _ ↦ rfl) hadj_next (by rw [huC_0, hwC_t]; exact hnonadj) (by rw [huC_0, hwC_t]; exact hnc)
      xC hxC_iff S (fun d h ↦ (hS_rev d h).symm) hS_rev_C hS_reach s
    have hnotC_to_av : ∀ L : List U, (∀ u ∈ L, ∀ r : Fin n, u ≠ uC r) →
        (∀ u ∈ L, u ≠ x ∧ u ≠ K.pm.symm y) ∧ (∀ u ∈ L, u ∉ K.P0) ∧ (∀ u ∈ L, u ∉ K.P1) := by
      intro L hL
      have h1 : ∀ u ∈ L, ¬ (u = x ∨ u = K.pm.symm y ∨ u ∈ K.P0 ∨ u ∈ K.P1) := fun u hu hm ↦ by
        rcases (huC_mem_iff u).mpr hm with ⟨r, hr⟩; exact hL u hu r hr
      exact ⟨fun u hu ↦ ⟨fun h ↦ h1 u hu (Or.inl h), fun h ↦ h1 u hu (Or.inr (Or.inl h))⟩,
        fun u hu h0 ↦ h1 u hu (Or.inr (Or.inr (Or.inl h0))),
        fun u hu h1' ↦ h1 u hu (Or.inr (Or.inr (Or.inr h1')))⟩
    have hS_not_P23 : ∀ L : List U, (∀ u ∈ L, ∀ d : Dart H, d.tail = Sum.inl u → S (M.faceOf d) = s) →
        (∀ u ∈ L, u ∉ K.P2) ∧ (∀ u ∈ L, u ∉ K.P3) := by
      intro L hLS
      refine ⟨fun u hu h2 ↦ ?_, fun u hu h3 ↦ ?_⟩
      · let du : Dart H := ⟨((u, K.pm u), false), K.hpm u⟩
        exact hs2 ((hP2_const u h2 du rfl).symm.trans (hLS u hu du rfl))
      · let du : Dart H := ⟨((u, K.pm u), false), K.hpm u⟩
        exact hs3 ((hP3_const u h3 du rfl).symm.trans (hLS u hu du rfl))
    have huC_A : ∀ i : Fin n, 1 ≤ i.val → i.val < t → uC i ∈ K.P1 := by
      intro i hi1 hit
      have : uC i = K.P1[i.val - 1]'(by omega) := by
        dsimp [uC, Clist]
        have hi' : i.val = (i.val - 1) + 1 := by omega
        have h1 : (x :: (K.P1 ++ K.pm.symm y :: K.P0))[i.val]'i.isLt = (K.P1 ++ K.pm.symm y :: K.P0)[i.val - 1]'(by have := i.isLt; simp [n, Clist] at this ⊢; omega) := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i.val ≠ 0)
          simp only [hm, List.getElem_cons_succ, Nat.succ_sub_one]
        rw [h1, List.getElem_append_left (by omega)]
      rw [this]; exact List.getElem_mem _
    have huC_B_sy : ∀ i : Fin n, t ≤ i.val → uC i = K.pm.symm y ∨ uC i ∈ K.P0 := by
      intro i hit
      by_cases heq : i.val = t
      · left
        have : i = ⟨t, htn⟩ := Fin.ext heq
        rw [this]
        have := hwC_t; dsimp [wC] at this; exact K.pm.injective (this.trans (Equiv.apply_symm_apply K.pm y).symm)
      · right
        have hlt : t < i.val := by omega
        have : uC i = K.P0[i.val - t - 1]'(by omega) := by
          dsimp [uC, Clist]
          have h1 : (x :: (K.P1 ++ K.pm.symm y :: K.P0))[i.val]'i.isLt = (K.P1 ++ K.pm.symm y :: K.P0)[i.val - 1]'(by have := i.isLt; simp [n, Clist] at this ⊢; omega) := by
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i.val ≠ 0)
            simp only [hm, List.getElem_cons_succ, Nat.succ_sub_one]
          rw [h1, List.getElem_append_right (by dsimp [t] at hlt; omega)]
          have hidx : i.val - 1 - K.P1.length = (i.val - t - 1) + 1 := by dsimp [t]; omega
          simp only [hidx, List.getElem_cons_succ]
        rw [this]; exact List.getElem_mem _
    have huC_B_x : ∀ j : Fin n, (t < j.val ∨ j.val = 0) → uC j = x ∨ uC j ∈ K.P0 := by
      intro j hj
      rcases hj with hlt | h0
      · exact Or.inr ((huC_B_sy j (by omega)).resolve_left (fun h ↦ by
          have : j = ⟨t, htn⟩ := huC_inj (h.trans (by
            have := hwC_t; dsimp [wC] at this; exact (K.pm.injective (this.trans (Equiv.apply_symm_apply K.pm y).symm)).symm))
          have := congrArg Fin.val this; dsimp at this; omega))
      · left; exact (congrArg uC (Fin.ext h0)).trans huC_0
    rcases hL44 with ⟨i, j, L, hi1, hit, hj, hL, hLnotC, hLS, hLnil⟩ | ⟨i, j, L, hit, hj1, hjt, hL, hLnotC, hLS, hLnil⟩
    · right
      obtain ⟨hav, h0, h1⟩ := hnotC_to_av L hLnotC
      obtain ⟨h2, h3⟩ := hS_not_P23 L hLS
      exact ⟨uC i, uC j, L, huC_A i hi1 hit, huC_B_x j hj, hL, hav, h0, h1, h2, h3, hLS, hLnil⟩
    · left
      obtain ⟨hav, h0, h1⟩ := hnotC_to_av L hLnotC
      obtain ⟨h2, h3⟩ := hS_not_P23 L hLS
      exact ⟨uC i, uC j, L, huC_B_sy i hit, huC_A j hj1 hjt, hL, hav, h0, h1, h2, h3, hLS, hLnil⟩

end PlanarFourFan

end MathLean.Erdos151.D5.BicBoth

-- === Merged from hbicBoth_caseB_case5_part11.lean ===
namespace MathLean.Erdos151.D5.BicBoth

open MathLean.Erdos151.C1 MathLean.Erdos151.C3 MathLean.Erdos151.C4
open MathLean.Erdos151.D1 MathLean.Erdos151.D2 MathLean.Erdos151.D3 MathLean.Erdos151.D4
open MathLean.Erdos151.D5 MathLean.Erdos151.D5.SphereMap MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.CaseB2 MathLean.Erdos151.D5.BicW MathLean.Erdos151.D5.BicWCaseB

/-! ## Case 5 Part 11: Cyclic Order at `x`, Planar Separation, and `H34a` (`not_pfaffian_bicBoth_fourFan_H34a`) -/

section PlanarH34a

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- Two-flip arithmetic on a `ZMod 2`-valued function along an orbit `(π^[k]) d0`:
if `f (k + 1) ≠ f k` iff `k = a ∨ k = b` (with `a < b < m`), then:
- for `k ≤ a` or `b < k ≤ m`, `f k = f 0`,
- for `a < k ≤ b`, `f k = f 0 + 1`. -/
lemma zmod2_two_flips (f : ℕ → ZMod 2) (a b m : ℕ) (hab : a < b) (hbm : b < m)
    (hstep : ∀ k < m, (k = a ∨ k = b → f (k + 1) ≠ f k) ∧ (k ≠ a → k ≠ b → f (k + 1) = f k)) :
    (∀ k ≤ a, f k = f 0) ∧
    (∀ k, a < k → k ≤ b → f k = f 0 + 1) ∧
    (∀ k, b < k → k ≤ m → f k = f 0) := by
  have hneq_add1 : ∀ x y : ZMod 2, x ≠ y → x = y + 1 := by decide
  have hadd1_add1 : ∀ x : ZMod 2, x + 1 + 1 = x := by decide
  have h1 : ∀ k ≤ a, f k = f 0 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ j ih =>
      rw [(hstep j (by omega)).2 (by omega) (by omega), ih (by omega)]
  have h2 : ∀ k, a < k → k ≤ b → f k = f 0 + 1 := by
    intro k hak hkb
    induction k with
    | zero => omega
    | succ j ih =>
      by_cases hja : j = a
      · subst hja
        have hne := (hstep j (by omega)).1 (Or.inl rfl)
        rw [hneq_add1 _ _ hne, h1 j (le_refl j)]
      · rw [(hstep j (by omega)).2 hja (by omega), ih (by omega) (by omega)]
  have h3 : ∀ k, b < k → k ≤ m → f k = f 0 := by
    intro k hbk hkm
    induction k with
    | zero => omega
    | succ j ih =>
      by_cases hjb : j = b
      · subst hjb
        have hne := (hstep j (by omega)).1 (Or.inr rfl)
        rw [hneq_add1 _ _ hne, h2 j hab (le_refl j), hadd1_add1]
      · rw [(hstep j (by omega)).2 (by omega) hjb, ih (by omega) (by omega)]
  exact ⟨h1, h2, h3⟩

/-- Minimal orbit period of a dart `d0` under `M.σ`, and unique indices `< m` for all darts with the same tail. -/
lemma sphereBipMap_sigma_orbit {H : BipGraph U W} (M : SphereBipMap H) (d0 : Dart H) :
    ∃ m : ℕ, 0 < m ∧
      (M.σ^[m]) d0 = d0 ∧
      (∀ r, 0 < r → r < m → (M.σ^[r]) d0 ≠ d0) ∧
      (∀ i j, i < m → j < m → (M.σ^[i]) d0 = (M.σ^[j]) d0 → i = j) ∧
      (∀ d : Dart H, d.tail = d0.tail → ∃ r < m, (M.σ^[r]) d0 = d) := by
  classical
  have hex : ∃ m : ℕ, 0 < m ∧ (M.σ^[m]) d0 = d0 :=
    ⟨orderOf M.σ, orderOf_pos M.σ, by rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl⟩
  let m := Nat.find hex
  have hm_pos : 0 < m := (Nat.find_spec hex).1
  have hm_per : (M.σ^[m]) d0 = d0 := (Nat.find_spec hex).2
  have hm_min : ∀ r, 0 < r → r < m → (M.σ^[r]) d0 ≠ d0 := fun r hr0 hrm h ↦
    Nat.find_min hex hrm ⟨hr0, h⟩
  have hm_inj : ∀ i j, i < m → j < m → (M.σ^[i]) d0 = (M.σ^[j]) d0 → i = j := by
    intro i j hi hj heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (M.σ^[j - i]) d0 = d0 := by
        apply M.σ.injective.iterate i
        rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]; exact heq.symm
      exact hm_min (j - i) (by omega) (by omega) h1
    · have h1 : (M.σ^[i - j]) d0 = d0 := by
        apply M.σ.injective.iterate j
        rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]; exact heq
      exact hm_min (i - j) (by omega) (by omega) h1
  have hm_surj : ∀ d : Dart H, d.tail = d0.tail → ∃ r < m, (M.σ^[r]) d0 = d := by
    intro d hd
    rcases M.σ_trans d0 d hd.symm with ⟨k, rfl⟩
    refine ⟨k % m, Nat.mod_lt k hm_pos, ?_⟩
    have hdiv : ∀ q r, (M.σ^[m * q + r]) d0 = (M.σ^[r]) d0 := by
      intro q r; induction q with
      | zero => simp
      | succ q' ih =>
        rw [show m * (q' + 1) + r = (m * q' + r) + m by ring, Function.iterate_add_apply, hm_per, ih]
    have hkm : m * (k / m) + k % m = k := Nat.div_add_mod k m
    conv_rhs => rw [← hkm, hdiv]
  exact ⟨m, hm_pos, hm_per, hm_min, hm_inj, hm_surj⟩

/-- Helper: `BipReachAvoiding` along a `DirPath` (or `AltChain`) avoiding a barrier `B`. -/
lemma altChain_bipReach_u_to_w {H : BipGraph U W} {pm : U → W} (hpm : ∀ u, H.adj u (pm u))
    {a : U} {b : W} {L : List U} (hL : AltChain H pm a b L)
    (B : Set (U ⊕ W)) (haB : Sum.inl a ∉ B) (hbB : Sum.inr b ∉ B)
    (hLB : ∀ u ∈ L, Sum.inl u ∉ B ∧ Sum.inr (pm u) ∉ B) :
    BipReachAvoiding H B (Sum.inl a) (Sum.inr b) := by
  by_cases hlen : L.length = 0
  · exact BipReachAvoiding.stepU (BipReachAvoiding.refl haB) (hL.empty_adj hlen) hbB
  · have hpos : 0 < L.length := Nat.pos_of_ne_zero hlen
    have hwalk : ∀ i (hi : i < L.length), BipReachAvoiding H B (Sum.inl a) (Sum.inl (L[i]'hi)) := by
      intro i
      induction i with
      | zero =>
        intro hi
        have h1 : BipReachAvoiding H B (Sum.inl a) (Sum.inr (pm (L[0]'hi))) :=
          BipReachAvoiding.stepU (BipReachAvoiding.refl haB) (hL.head_adj hi) (hLB _ (List.getElem_mem hi)).2
        exact BipReachAvoiding.stepW h1 (hpm _) (hLB _ (List.getElem_mem hi)).1
      | succ k ih =>
        intro hi
        have hprev := ih (by omega)
        have h1 : BipReachAvoiding H B (Sum.inl a) (Sum.inr (pm (L[k + 1]'hi))) :=
          BipReachAvoiding.stepU hprev (hL.mid_adj k hi) (hLB _ (List.getElem_mem hi)).2
        exact BipReachAvoiding.stepW h1 (hpm _) (hLB _ (List.getElem_mem hi)).1
    exact BipReachAvoiding.stepU (hwalk (L.length - 1) (by omega)) (hL.last_adj hpos) hbB

/-- Helper: `BipReachAvoiding` from `u ∈ P` to `Sum.inr (K.pm u)` or vice versa is 1 step. -/
lemma bipReachAvoiding_symm {H : BipGraph U W} {B : Set (U ⊕ W)} {v₁ v₂ : U ⊕ W}
    (h : BipReachAvoiding H B v₁ v₂) : BipReachAvoiding H B v₂ v₁ := by
  induction h with
  | refl hv => exact BipReachAvoiding.refl hv
  | stepU h' hadj hw ih =>
    have htrans : ∀ {a b c}, BipReachAvoiding H B a b → BipReachAvoiding H B b c → BipReachAvoiding H B a c := by
      intro a b c h1 h2; induction h2 with
      | refl _ => exact h1
      | stepU _ ha hw' ih2 => exact BipReachAvoiding.stepU ih2 ha hw'
      | stepW _ ha hu' ih2 => exact BipReachAvoiding.stepW ih2 ha hu'
    have hu_notB : ∀ {v x}, BipReachAvoiding H B v x → x ∉ B := by
      intro v x hx; cases hx with
      | refl h => exact h
      | stepU _ _ h => exact h
      | stepW _ _ h => exact h
    exact htrans (BipReachAvoiding.stepW (BipReachAvoiding.refl hw) hadj (hu_notB h')) ih
  | stepW h' hadj hu ih =>
    have htrans : ∀ {a b c}, BipReachAvoiding H B a b → BipReachAvoiding H B b c → BipReachAvoiding H B a c := by
      intro a b c h1 h2; induction h2 with
      | refl _ => exact h1
      | stepU _ ha hw' ih2 => exact BipReachAvoiding.stepU ih2 ha hw'
      | stepW _ ha hu' ih2 => exact BipReachAvoiding.stepW ih2 ha hu'
    have hw_notB : ∀ {v x}, BipReachAvoiding H B v x → x ∉ B := by
      intro v x hx; cases hx with
      | refl h => exact h
      | stepU _ _ h => exact h
      | stepW _ _ h => exact h
    exact htrans (BipReachAvoiding.stepU (BipReachAvoiding.refl hu) hadj (hw_notB h')) ih

/-- **Planar Separation Helper:** Given `K : WellFittedFourFan H x y` with cyclic orbit
`d1 = σ^[k1] d0`, `d2 = σ^[k2] d0`, `d3 = σ^[k3] d0` (`0 < k1 < k2 < k3 < m`):
1. No `AltChain H K.pm a (K.pm b) L` avoiding `{x, K.pm.symm y} ∪ P0 ∪ P2` can connect `a ∈ P1` and `b ∈ P3` (either direction).
2. No `AltChain H K.pm a (K.pm b) L` avoiding `{x, K.pm.symm y} ∪ P1 ∪ P3` can connect `a ∈ P2` and `b ∈ x :: P0` (or `b ∈ (K.pm.symm y) :: P0` to `a ∈ P2`). -/
lemma fourFan_no_cross_P1_P3 {H : BipGraph U W} (hbr : H.IsBrace) (h4 : 4 ≤ Fintype.card U)
    (M : SphereBipMap H) {x : U} {y : W} (hnonadj : ¬ H.adj x y)
    (hnc : ¬ ∃ (d1 d2 : Dart H), d1.tail = Sum.inl x ∧ d2.tail = Sum.inr y ∧ M.faceOf d1 = M.faceOf d2)
    (K : WellFittedFourFan H x y)
    (m k1 k2 k3 : ℕ) (hk1 : 0 < k1) (hk12 : k1 < k2) (hk23 : k2 < k3) (hk3m : k3 < m)
    (hm_inj : ∀ i j, i < m → j < m → (M.σ^[i]) ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩ =
      (M.σ^[j]) ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩ → i = j)
    (hd1 : (M.σ^[k1]) ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩ = ⟨((x, K.firstW 1), false), K.firstW_adj 1⟩)
    (hd2 : (M.σ^[k2]) ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩ = ⟨((x, K.firstW 2), false), K.firstW_adj 2⟩)
    (hd3 : (M.σ^[k3]) ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩ = ⟨((x, K.firstW 3), false), K.firstW_adj 3⟩) :
    (∀ a b L, a ∈ K.P1 → b ∈ K.P3 → AltChain H K.pm a (K.pm b) L →
      (∀ u ∈ L, u ≠ x ∧ u ≠ K.pm.symm y ∧ u ∉ K.P0 ∧ u ∉ K.P2) → False) ∧
    (∀ a b L, a ∈ K.P3 → b ∈ K.P1 → AltChain H K.pm a (K.pm b) L →
      (∀ u ∈ L, u ≠ x ∧ u ≠ K.pm.symm y ∧ u ∉ K.P0 ∧ u ∉ K.P2) → False) := by
  let d0 : Dart H := ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩
  let d1 : Dart H := ⟨((x, K.firstW 1), false), K.firstW_adj 1⟩
  let d2 : Dart H := ⟨((x, K.firstW 2), false), K.firstW_adj 2⟩
  let d3 : Dart H := ⟨((x, K.firstW 3), false), K.firstW_adj 3⟩
  let K02 := K.swap12
  obtain ⟨xC, S, hxC_x, hσ0, hσ1, _, _, hP1_S, hP3_S, _, hS_reach, _⟩ :=
    fourFan_cycle_S_and_ear hbr h4 M hnonadj hnc K02
  have htail_iter : ∀ k, ((M.σ^[k]) d0).tail = Sum.inl x := fun k ↦ by
    induction k with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
  have hf_step : ∀ k < m,
      (k = 0 ∨ k = k2 → S (M.faceOf ((M.σ^[k + 1]) d0)) ≠ S (M.faceOf ((M.σ^[k]) d0))) ∧
      (k ≠ 0 → k ≠ k2 → S (M.faceOf ((M.σ^[k + 1]) d0)) = S (M.faceOf ((M.σ^[k]) d0))) := by
    intro k hk
    have hiff := hxC_x ((M.σ^[k]) d0) (htail_iter k)
    have hfw0 : K02.firstW 0 = K.firstW 0 := rfl
    have hfw1 : K02.firstW 1 = K.firstW 2 := rfl
    have hkeq : xC ((M.σ^[k]) d0).edge ≠ 0 ↔ k = 0 ∨ k = k2 := by
      rw [hiff, hfw0, hfw1]; constructor
      · rintro (h | h)
        · left; apply hm_inj k 0 hk (by omega)
          have hdb : ((M.σ^[k]) d0).1.2 = false := by
            have ht := htail_iter k; cases hb : ((M.σ^[k]) d0).1.2 <;> simp [Dart.tail, hb] at ht; rfl
          have hdu : ((M.σ^[k]) d0).1.1.1 = x := by
            have ht := htail_iter k; simp [Dart.tail, hdb] at ht; exact ht
          exact Subtype.ext (Prod.ext (Prod.ext hdu h) hdb)
        · right; apply hm_inj k k2 hk (by omega)
          rw [hd2]
          have hdb : ((M.σ^[k]) d0).1.2 = false := by
            have ht := htail_iter k; cases hb : ((M.σ^[k]) d0).1.2 <;> simp [Dart.tail, hb] at ht; rfl
          have hdu : ((M.σ^[k]) d0).1.1.1 = x := by
            have ht := htail_iter k; simp [Dart.tail, hdb] at ht; exact ht
          exact Subtype.ext (Prod.ext (Prod.ext hdu h) hdb)
      · rintro (rfl | rfl); exact Or.inl rfl; rw [hd2]; exact Or.inr rfl
    rw [Function.iterate_succ_apply']
    refine ⟨fun h ↦ hσ1 _ (hkeq.mpr h), fun h1 h2 ↦ hσ0 _ (by by_contra hne; rcases hkeq.mp hne with rfl | rfl; exact h1 rfl; exact h2 rfl)⟩
  obtain ⟨_, hmid, hhi⟩ := zmod2_two_flips (fun k ↦ S (M.faceOf ((M.σ^[k]) d0))) 0 k2 m (by omega) (by omega) hf_step
  have hS_d1_ne_d3 : S (M.faceOf d1) ≠ S (M.faceOf d3) := by
    dsimp only [d1, d3]; rw [← hd1, ← hd3, hmid k1 hk1 (by omega), hhi k3 hk23 (by omega)]
    intro h; exact (by decide : (1 : ZMod 2) ≠ 0) (by simpa using h)
  let B02 : Set (U ⊕ W) := {v | ∃ u, (u = x ∨ u = K.pm.symm y ∨ u ∈ K.P0 ∨ u ∈ K.P2) ∧ (v = Sum.inl u ∨ v = Sum.inr (K.pm u))}
  have hB02 : ∀ u, (u = x ∨ u = K02.pm.symm y ∨ u ∈ K02.P0 ∨ u ∈ K02.P1) → Sum.inl u ∈ B02 ∧ Sum.inr (K02.pm u) ∈ B02 :=
    fun u hu ↦ ⟨⟨u, hu, Or.inl rfl⟩, ⟨u, hu, Or.inr rfl⟩⟩
  have hnotB : ∀ u, u ≠ x → u ≠ K.pm.symm y → u ∉ K.P0 → u ∉ K.P2 → Sum.inl u ∉ B02 ∧ Sum.inr (K.pm u) ∉ B02 := by
    intro u hux husy h0 h2
    have hn : ¬ (u = x ∨ u = K.pm.symm y ∨ u ∈ K.P0 ∨ u ∈ K.P2) := by
      rintro (h | h | h | h); exact hux h; exact husy h; exact h0 h; exact h2 h
    refine ⟨?_, ?_⟩
    · rintro ⟨w, hw, heq | heq⟩; exact hn ((Sum.inl.inj heq) ▸ hw); cases heq
    · rintro ⟨w, hw, heq | heq⟩; cases heq; exact hn ((K.pm.injective (Sum.inr.inj heq)) ▸ hw)
  constructor
  · intro a b L ha hb hL hLav
    have haB := hnotB a (K.hP1_av a ha).1 (K.hP1_av a ha).2 (fun h ↦ K.h01 a h ha) (K.h12 a ha)
    have hbB := hnotB b (K.hP3_av b hb).1 (K.hP3_av b hb).2 (fun h ↦ K.h03 b h hb) (fun h ↦ K.h23 b h hb)
    have hreach := BipReachAvoiding.stepW
      (altChain_bipReach_u_to_w K.hpm hL B02 haB.1 hbB.2 (fun u hu ↦ hnotB u (hLav u hu).1 (hLav u hu).2.1 (hLav u hu).2.2.1 (hLav u hu).2.2.2))
      (K.hpm b) hbB.1
    let da : Dart H := ⟨((a, K.pm a), false), K.hpm a⟩
    let db : Dart H := ⟨((b, K.pm b), false), K.hpm b⟩
    have hEq := hS_reach B02 hB02 hreach da db rfl rfl
    rw [hP1_S a ha da rfl, hP3_S b hb db rfl] at hEq
    exact hS_d1_ne_d3 hEq
  · intro a b L ha hb hL hLav
    have haB := hnotB a (K.hP3_av a ha).1 (K.hP3_av a ha).2 (fun h ↦ K.h03 a h ha) (fun h ↦ K.h23 a h ha)
    have hbB := hnotB b (K.hP1_av b hb).1 (K.hP1_av b hb).2 (fun h ↦ K.h01 b h hb) (K.h12 b hb)
    have hreach := BipReachAvoiding.stepW
      (altChain_bipReach_u_to_w K.hpm hL B02 haB.1 hbB.2 (fun u hu ↦ hnotB u (hLav u hu).1 (hLav u hu).2.1 (hLav u hu).2.2.1 (hLav u hu).2.2.2))
      (K.hpm b) hbB.1
    let da : Dart H := ⟨((a, K.pm a), false), K.hpm a⟩
    let db : Dart H := ⟨((b, K.pm b), false), K.hpm b⟩
    have hEq := hS_reach B02 hB02 hreach da db rfl rfl
    rw [hP3_S a ha da rfl, hP1_S b hb db rfl] at hEq
    exact hS_d1_ne_d3 hEq.symm

/-- **Planar Separation Helper 2:** Same for `P2` vs `{x, K.pm.symm y} ∪ P0` across `C₁₃ = P1 ∪ P3`. -/
lemma fourFan_no_cross_P2_P0 {H : BipGraph U W} (hbr : H.IsBrace) (h4 : 4 ≤ Fintype.card U)
    (M : SphereBipMap H) {x : U} {y : W} (hnonadj : ¬ H.adj x y)
    (hnc : ¬ ∃ (d1 d2 : Dart H), d1.tail = Sum.inl x ∧ d2.tail = Sum.inr y ∧ M.faceOf d1 = M.faceOf d2)
    (K : WellFittedFourFan H x y)
    (m k1 k2 k3 : ℕ) (hk1 : 0 < k1) (hk12 : k1 < k2) (hk23 : k2 < k3) (hk3m : k3 < m)
    (hm_inj : ∀ i j, i < m → j < m → (M.σ^[i]) ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩ =
      (M.σ^[j]) ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩ → i = j)
    (hd1 : (M.σ^[k1]) ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩ = ⟨((x, K.firstW 1), false), K.firstW_adj 1⟩)
    (hd2 : (M.σ^[k2]) ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩ = ⟨((x, K.firstW 2), false), K.firstW_adj 2⟩)
    (hd3 : (M.σ^[k3]) ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩ = ⟨((x, K.firstW 3), false), K.firstW_adj 3⟩) :
    (∀ a b L, a ∈ K.P2 → (b = x ∨ b ∈ K.P0) → AltChain H K.pm a (K.pm b) L →
      (∀ u ∈ L, u ≠ x ∧ u ≠ K.pm.symm y ∧ u ∉ K.P1 ∧ u ∉ K.P3) → False) ∧
    (∀ b a L, (b = K.pm.symm y ∨ b ∈ K.P0) → a ∈ K.P2 → AltChain H K.pm b (K.pm a) L →
      (∀ u ∈ L, u ≠ x ∧ u ≠ K.pm.symm y ∧ u ∉ K.P1 ∧ u ∉ K.P3) → False) := by
  let d0 : Dart H := ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩
  let d1 : Dart H := ⟨((x, K.firstW 1), false), K.firstW_adj 1⟩
  let d2 : Dart H := ⟨((x, K.firstW 2), false), K.firstW_adj 2⟩
  let d3 : Dart H := ⟨((x, K.firstW 3), false), K.firstW_adj 3⟩
  let K13 := K.flip01.swap13
  obtain ⟨xC, S, hxC_x, hσ0, hσ1, hS_rev, _, hP2_S, hP0_S, _, hS_reach, _⟩ :=
    fourFan_cycle_S_and_ear hbr h4 M hnonadj hnc K13
  have hfw0 : K13.firstW 0 = K.firstW 1 := K.flip01_firstW.1
  have hfw1 : K13.firstW 1 = K.firstW 3 := K.flip01_firstW.2.2.2
  have hfw2 : K13.firstW 2 = K.firstW 2 := K.flip01_firstW.2.2.1
  have hfw3 : K13.firstW 3 = K.firstW 0 := K.flip01_firstW.2.1
  have htail_iter : ∀ k, ((M.σ^[k]) d0).tail = Sum.inl x := fun k ↦ by
    induction k with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
  have hf_step : ∀ k < m,
      (k = k1 ∨ k = k3 → S (M.faceOf ((M.σ^[k + 1]) d0)) ≠ S (M.faceOf ((M.σ^[k]) d0))) ∧
      (k ≠ k1 → k ≠ k3 → S (M.faceOf ((M.σ^[k + 1]) d0)) = S (M.faceOf ((M.σ^[k]) d0))) := by
    intro k hk
    have hiff := hxC_x ((M.σ^[k]) d0) (htail_iter k)
    have hkeq : xC ((M.σ^[k]) d0).edge ≠ 0 ↔ k = k1 ∨ k = k3 := by
      rw [hiff, hfw0, hfw1]; constructor
      · rintro (h | h)
        · left; apply hm_inj k k1 hk (by omega)
          rw [hd1]
          have hdb : ((M.σ^[k]) d0).1.2 = false := by
            have ht := htail_iter k; cases hb : ((M.σ^[k]) d0).1.2 <;> simp [Dart.tail, hb] at ht; rfl
          have hdu : ((M.σ^[k]) d0).1.1.1 = x := by
            have ht := htail_iter k; simp [Dart.tail, hdb] at ht; exact ht
          exact Subtype.ext (Prod.ext (Prod.ext hdu h) hdb)
        · right; apply hm_inj k k3 hk (by omega)
          rw [hd3]
          have hdb : ((M.σ^[k]) d0).1.2 = false := by
            have ht := htail_iter k; cases hb : ((M.σ^[k]) d0).1.2 <;> simp [Dart.tail, hb] at ht; rfl
          have hdu : ((M.σ^[k]) d0).1.1.1 = x := by
            have ht := htail_iter k; simp [Dart.tail, hdb] at ht; exact ht
          exact Subtype.ext (Prod.ext (Prod.ext hdu h) hdb)
      · rintro (rfl | rfl); rw [hd1]; exact Or.inl rfl; rw [hd3]; exact Or.inr rfl
    rw [Function.iterate_succ_apply']
    refine ⟨fun h ↦ hσ1 _ (hkeq.mpr h), fun h1 h2 ↦ hσ0 _ (by by_contra hne; rcases hkeq.mp hne with rfl | rfl; exact h1 rfl; exact h2 rfl)⟩
  obtain ⟨hlo, hmid, _⟩ := zmod2_two_flips (fun k ↦ S (M.faceOf ((M.σ^[k]) d0))) k1 k3 m (by omega) (by omega) hf_step
  have hS_d2_ne_d0 : S (M.faceOf d2) ≠ S (M.faceOf d0) := by
    dsimp only [d2]; rw [← hd2, hmid k2 hk12 (by omega)]
    simp only [Function.iterate_zero, id_eq]
    intro h; exact (by decide : (1 : ZMod 2) ≠ 0) (by simpa using h)
  -- Notice K13.P0 ∪ {K13.pm.symm y} = K.P1 (as sets!), K13.P1 = K.P3, K13.P2 = K.P2, K13.P3 = (K.pm.symm y :: K.P0).reverse!
  have hK13_P0_sub : ∀ u, u ∈ K13.P0 → u ∈ K.P1 := by
    intro u hu
    change u ∈ K.flip01.P0 at hu
    dsimp [WellFittedFourFan.flip01] at hu
    exact List.mem_of_mem_dropLast (List.mem_reverse.mp hu)
  have hK13_sy : K13.pm.symm y = K.P1.getLast K.hP1_ne := K.flip01_lastU.1
  have hK13_P3_mem : ∀ u, u = K.pm.symm y ∨ u ∈ K.P0 → u ∈ K13.P3 := by
    intro u hu
    change u ∈ K.flip01.P1
    dsimp [WellFittedFourFan.flip01]
    rw [List.mem_reverse]; exact List.mem_cons.mpr hu
  have hK13_pm_on_C : ∀ u, (u = x ∨ u = K13.pm.symm y ∨ u ∈ K13.P0 ∨ u ∈ K13.P1) →
      K13.pm u = y ∨ ∃ v, (v ∈ K.P1 ∨ v ∈ K.P3) ∧ K13.pm u = K.pm v := by
    intro u hu
    rcases hu with rfl | rfl | h0 | h1
    · right; exact ⟨K.P1.head K.hP1_ne, Or.inl (List.head_mem K.hP1_ne), hfw0⟩
    · left; exact Equiv.apply_symm_apply K13.pm y
    · have hu1 : u ∈ K.P1 := hK13_P0_sub u h0
      have hne_last : u ≠ K.P1.getLast K.hP1_ne := by
        rw [← hK13_sy]; exact (K13.hP0_av u h0).2
      -- K13.pm u = K.pm (next vertex on K.P1)!
      change K.flip01.pm u = y ∨ _
      -- Wait: u ∈ K13.P0 ⊆ K.P1, so in flip01, u is on C = x :: K.P1 ++ K.pm.symm y :: K.P0!
      -- Easier: K13.pm u ≠ K.pm v for any v ∉ K.P1 ∪ K.P3!
      by_contra hnot
      push Not at hnot
      have h1' : K13.pm u ≠ y := hnot.1
      -- Actually K13.pm u is on K.pm(K.P1) because K13.pm = (cycPermList (x :: K.P1 ++ sy :: K.P0)).trans K.pm!
      -- Wait: K.P1.getLast maps to K.pm (sy) = y, and all other elements of K.P1 map to elements of K.P1!
      -- Let's check: we can just use K13.pm.symm!
      -- Wait: K13.pm u = K.pm v where v = cycPermList ... u. Since u ∈ K.P1 and u ≠ K.P1.getLast, v ∈ K.P1!
      have : K.pm.symm (K13.pm u) ∈ K.P1 := by
        -- K13.pm = K.flip01.pm; if v = K.pm.symm (K13.pm u), then v ≠ x, v ≠ sy, v ∉ K.P0!
        -- Actually, K.flip01.pm u = K.pm (σ u), and u ∈ K.P1, u ≠ K.P1.getLast => σ u ∈ K.P1!
        rcases List.getElem_of_mem hu1 with ⟨i, hi, heq⟩
        have hlt : i + 1 < K.P1.length := by
          by_contra hge
          have : i = K.P1.length - 1 := by omega
          apply hne_last; rw [← heq, List.getLast_eq_getElem]; congr 1
        have hσ : K.pm.symm (K13.pm u) = K.P1[i + 1]'hlt := by
          change K.pm.symm (K.pm (cycPermList (x :: K.P1 ++ K.pm.symm y :: K.P0) _ _ u)) = K.P1[i + 1]'hlt
          rw [Equiv.symm_apply_apply]
          let C := x :: K.P1 ++ K.pm.symm y :: K.P0
          have hC_i : C[i + 1]'(by simp [C]; omega) = u := by
            dsimp only [C]; rw [List.getElem_append_left (by simp; omega : i + 1 < (x :: K.P1).length), List.getElem_cons_succ, heq]
          have hstep := cycPermList_getElem C (by
            change (x :: K.P1 ++ K.pm.symm y :: K.P0).Nodup
            have hnd1 : (x :: K.P1).Nodup := List.nodup_cons.mpr ⟨fun h ↦ (K.hP1_av x h).1 rfl, K.hP1.nodup⟩
            have hnd2 : ((K.pm.symm y) :: K.P0).Nodup := List.nodup_cons.mpr ⟨fun h ↦ (K.hP0_av _ h).2 rfl, K.hP0.nodup⟩
            rw [show x :: K.P1 ++ K.pm.symm y :: K.P0 = (x :: K.P1) ++ ((K.pm.symm y) :: K.P0) from rfl, List.nodup_append]
            refine ⟨hnd1, hnd2, fun a ha1 b hb2 hab ↦ ?_⟩; subst hab
            rcases List.mem_cons.mp ha1 with rfl | h1a
            · rcases List.mem_cons.mp hb2 with h | h0a
              · exact K.hxy (by have := congrArg K.pm h; simpa using this)
              · exact (K.hP0_av _ h0a).1 rfl
            · rcases List.mem_cons.mp hb2 with rfl | h0a
              · exact (K.hP1_av _ h1a).2 rfl
              · exact K.h01 a h0a h1a) (by simp [C]) (i + 1) (by simp [C]; omega)
          rw [hC_i] at hstep; rw [hstep]
          have hmod : (i + 1 + 1) % C.length = i + 2 := Nat.mod_eq_of_lt (by simp [C]; omega)
          have h2 : C[(i + 1 + 1) % C.length]'(Nat.mod_lt _ (by simp [C])) = C[i + 2]'(by simp [C]; omega) := by congr 1
          rw [h2]; dsimp only [C]; rw [List.getElem_append_left (by simp; omega : i + 2 < (x :: K.P1).length), List.getElem_cons_succ]
        rw [hσ]; exact List.getElem_mem hlt
      exact hnot.2 (K.pm.symm (K13.pm u)) (Or.inl this) (Equiv.apply_symm_apply K.pm _).symm
    · right; refine ⟨u, Or.inr h1, ?_⟩
      change K.flip01.pm u = K.pm u
      dsimp [WellFittedFourFan.flip01]
      congr 1; apply cycPermList_notMem
      intro hm; rcases List.mem_cons.mp hm with rfl | hm1
      · exact (K.hP3_av _ h1).1 rfl
      · rcases List.mem_append.mp hm1 with h1' | hm2
        · exact K.h13 u h1' h1
        · rcases List.mem_cons.mp hm2 with rfl | h0'
          · exact (K.hP3_av _ h1).2 rfl
          · exact K.h03 u h0' h1
  let B13 : Set (U ⊕ W) := {v | ∃ u, (u = x ∨ u = K13.pm.symm y ∨ u ∈ K13.P0 ∨ u ∈ K13.P1) ∧ (v = Sum.inl u ∨ v = Sum.inr (K13.pm u))}
  have hB13 : ∀ u, (u = x ∨ u = K13.pm.symm y ∨ u ∈ K13.P0 ∨ u ∈ K13.P1) → Sum.inl u ∈ B13 ∧ Sum.inr (K13.pm u) ∈ B13 :=
    fun u hu ↦ ⟨⟨u, hu, Or.inl rfl⟩, ⟨u, hu, Or.inr rfl⟩⟩
  have hnotB_U : ∀ u, u ≠ x → u ∉ K.P1 → u ∉ K.P3 → Sum.inl u ∉ B13 := by
    intro u hux h1 h3
    rintro ⟨w, hw, heq | heq⟩
    · have : u = w := Sum.inl.inj heq; subst this
      rcases hw with rfl | rfl | h0 | h3'
      · exact hux rfl
      · exact h1 (hK13_sy ▸ List.getLast_mem K.hP1_ne)
      · exact h1 (hK13_P0_sub _ h0)
      · exact h3 h3'
    · cases heq
  have hnotB_W : ∀ u, u ≠ K.pm.symm y → u ∉ K.P1 → u ∉ K.P3 → Sum.inr (K.pm u) ∉ B13 := by
    intro u husy h1 h3
    rintro ⟨w, hw, heq | heq⟩
    · cases heq
    · have hpm_eq : K.pm u = K13.pm w := Sum.inr.inj heq
      rcases hK13_pm_on_C w hw with hy | ⟨v, hv1 | hv3, hv_eq⟩
      · exact husy (K.pm.injective (hpm_eq.trans (hy.trans (Equiv.apply_symm_apply K.pm y).symm)))
      · exact h1 ((K.pm.injective (hpm_eq.trans hv_eq)) ▸ hv1)
      · exact h3 ((K.pm.injective (hpm_eq.trans hv_eq)) ▸ hv3)
  have hS_d2_eq : ∀ u ∈ K.P2, ∀ d : Dart H, d.tail = Sum.inl u → S (M.faceOf d) = S (M.faceOf d2) := by
    intro u hu d hd
    have h := hP2_S u hu d hd
    have hd2_eq : (⟨((x, K13.firstW 2), false), K13.firstW_adj 2⟩ : Dart H) = d2 := by
      ext <;> simp [d2, hfw2]
    rwa [hd2_eq] at h
  have hS_d0_eq : ∀ u, (u = K.pm.symm y ∨ u ∈ K.P0) → ∀ d : Dart H, d.tail = Sum.inl u → S (M.faceOf d) = S (M.faceOf d0) := by
    intro u hu d hd
    have h := hP0_S u (hK13_P3_mem u hu) d hd
    have hd0_eq : (⟨((x, K13.firstW 3), false), K13.firstW_adj 3⟩ : Dart H) = d0 := by
      ext <;> simp [d0, hfw3]
    rwa [hd0_eq] at h
  constructor
  · intro a b L ha hb hL hLav
    have haB : Sum.inl a ∉ B13 := hnotB_U a (K.hP2_av a ha).1 (fun h ↦ K.h12 a h ha) (K.h23 a ha)
    have hbB : Sum.inr (K.pm b) ∉ B13 := by
      rcases hb with hbx | hb0
      · rw [hbx]; exact hnotB_W x (fun h ↦ K.hxy (by have := congrArg K.pm h; simpa using this))
          (fun h ↦ (K.hP1_av x h).1 rfl) (fun h ↦ (K.hP3_av x h).1 rfl)
      · exact hnotB_W b (K.hP0_av b hb0).2 (K.h01 b hb0) (K.h03 b hb0)
    have hreach := altChain_bipReach_u_to_w K.hpm hL B13 haB hbB (fun u hu ↦
      ⟨hnotB_U u (hLav u hu).1 (hLav u hu).2.2.1 (hLav u hu).2.2.2,
       hnotB_W u (hLav u hu).2.1 (hLav u hu).2.2.1 (hLav u hu).2.2.2⟩)
    let da : Dart H := ⟨((a, K.pm a), false), K.hpm a⟩
    rcases hb with hbx | hb0
    · subst hbx
      have hxC_d0 : xC d0.edge = 0 := by
        by_contra hne
        rcases (hxC_x d0 rfl).mp hne with h | h
        · rw [hfw0] at h; exact (by decide : (0 : Fin 4) ≠ 1) (K.firstW_inj h)
        · rw [hfw1] at h; exact (by decide : (0 : Fin 4) ≠ 3) (K.firstW_inj h)
      have hEq := hS_reach B13 hB13 hreach da (Dart.rev d0) rfl rfl
      rw [hS_d2_eq a ha da rfl, ← hS_rev d0 hxC_d0] at hEq
      exact hS_d2_ne_d0 hEq
    · have hbU : Sum.inl b ∉ B13 := hnotB_U b (K.hP0_av b hb0).1 (K.h01 b hb0) (K.h03 b hb0)
      have hreach' := BipReachAvoiding.stepW hreach (K.hpm b) hbU
      let db : Dart H := ⟨((b, K.pm b), false), K.hpm b⟩
      have hEq := hS_reach B13 hB13 hreach' da db rfl rfl
      rw [hS_d2_eq a ha da rfl, hS_d0_eq b (Or.inr hb0) db rfl] at hEq
      exact hS_d2_ne_d0 hEq
  · intro b a L hb ha hL hLav
    have hbB : Sum.inl b ∉ B13 := by
      rcases hb with rfl | hb0
      · exact hnotB_U _ (fun h ↦ K.hxy (by have := congrArg K.pm h; simpa using this.symm))
          (fun h ↦ (K.hP1_av _ h).2 rfl) (fun h ↦ (K.hP3_av _ h).2 rfl)
      · exact hnotB_U b (K.hP0_av b hb0).1 (K.h01 b hb0) (K.h03 b hb0)
    have haB_W : Sum.inr (K.pm a) ∉ B13 := hnotB_W a (K.hP2_av a ha).2 (fun h ↦ K.h12 a h ha) (K.h23 a ha)
    have haB_U : Sum.inl a ∉ B13 := hnotB_U a (K.hP2_av a ha).1 (fun h ↦ K.h12 a h ha) (K.h23 a ha)
    have hreach := BipReachAvoiding.stepW
      (altChain_bipReach_u_to_w K.hpm hL B13 hbB haB_W (fun u hu ↦
        ⟨hnotB_U u (hLav u hu).1 (hLav u hu).2.2.1 (hLav u hu).2.2.2,
         hnotB_W u (hLav u hu).2.1 (hLav u hu).2.2.1 (hLav u hu).2.2.2⟩))
      (K.hpm a) haB_U
    let db : Dart H := ⟨((b, K.pm b), false), K.hpm b⟩
    let da : Dart H := ⟨((a, K.pm a), false), K.hpm a⟩
    have hEq := hS_reach B13 hB13 hreach db da rfl rfl
    rw [hS_d0_eq b hb db rfl, hS_d2_eq a ha da rfl] at hEq
    exact hS_d2_ne_d0 hEq.symm

end PlanarH34a

end MathLean.Erdos151.D5.BicBoth

-- === Merged from hbicBoth_caseB_case5_part12.lean ===
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace MathLean.Erdos151.D5.BicBoth

open MathLean.Erdos151.C4 MathLean.Erdos151.D1 MathLean.Erdos151.D2 MathLean.Erdos151.D3
open MathLean.Erdos151.D4 MathLean.Erdos151.D5 MathLean.Erdos151.D5.SphereMap MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.CaseB2 MathLean.Erdos151.D5.BicW MathLean.Erdos151.D5.BicWCaseB

section PlanarH34aClose

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

lemma dirPath_to_altChain {H : BipGraph U W} {pm : U ≃ W}
    (T : DirPath H pm) (hlen : 2 ≤ T.verts.length) :
    AltChain H pm T.head (pm T.last) T.verts.tail.dropLast := by
  let L := T.verts.tail.dropLast
  have hL_len : L.length = T.verts.length - 2 := by
    simp only [L, List.length_dropLast, List.length_tail]; omega
  have hL_get : ∀ (k : ℕ) (hk : k < L.length),
      L[k]'hk = T.verts[k + 1]'(by omega) := by
    intro k hk
    dsimp only [L]
    rw [List.getElem_dropLast, List.getElem_tail]
  have hhd : T.verts[0]'(by omega) = T.head := (List.head_eq_getElem_zero T.hne).symm
  have hlt : T.verts[T.verts.length - 1]'(by omega) = T.last := (List.getLast_eq_getElem T.hne).symm
  refine ⟨(T.hnodup.sublist (List.tail_sublist _)).sublist (List.dropLast_sublist _), ?_, ?_, ?_, ?_⟩
  · intro h0
    change L.length = 0 at h0
    have hlen2 : T.verts.length = 2 := by omega
    have hst := T.hstep 0 (by omega)
    rw [hhd] at hst
    have h1 : T.verts[1]'(by omega) = T.last := by rw [← hlt]; congr 1; omega
    rwa [h1] at hst
  · intro hpos
    rw [hL_get 0 hpos, ← hhd]
    exact T.hstep 0 (by omega)
  · intro k hk
    change k + 1 < L.length at hk
    rw [hL_get k (by omega), hL_get (k + 1) hk]
    exact T.hstep (k + 1) (by omega)
  · intro hpos
    change 0 < L.length at hpos
    rw [hL_get (L.length - 1) (by omega), ← hlt]
    have h1 : L.length - 1 + 1 = T.verts.length - 2 := by omega
    have h2 : T.verts.length - 2 + 1 = T.verts.length - 1 := by omega
    have hst := T.hstep (T.verts.length - 2) (by omega)
    have heq1 : T.verts[L.length - 1 + 1]'(by omega) = T.verts[T.verts.length - 2]'(by omega) := by congr 1
    have heq2 : T.verts[T.verts.length - 2 + 1]'(by omega) = T.verts[T.verts.length - 1]'(by omega) := by congr 1
    rw [heq1, ← heq2]
    exact hst

lemma fourFan_K32_pm_props {H : BipGraph U W} {x : U} {y : W}
    (K : WellFittedFourFan H x y) :
    let K32 := K.swap13.flip01.swap12
    (∀ u, u ≠ x → u ≠ K.pm.symm y → u ∉ K.P0 → u ∉ K.P3 → K32.pm u = K.pm u) ∧
    (∀ u, u ∈ K32.P0 ↔ u ∈ K.P3.dropLast) ∧
    K32.pm.symm y = K.P3.getLast K.hP3_ne ∧
    K32.P1 = K.P2 ∧
    (∀ u, u ∈ K32.P2 ↔ u = K.pm.symm y ∨ u ∈ K.P0) ∧
    K32.P3 = K.P1 ∧
    (∀ b, b = x ∨ b ∈ K32.P0 → ∃ b' ∈ K.P3, K32.pm b = K.pm b') := by
  intro K32
  have hK32_P0 : K32.P0 = K.P3.dropLast.reverse := rfl
  have hK32_P1 : K32.P1 = K.P2 := rfl
  have hK32_P2 : K32.P2 = (K.pm.symm y :: K.P0).reverse := rfl
  have hK32_P3 : K32.P3 = K.P1 := rfl
  have hK32_sy : K32.pm.symm y = K.P3.getLast K.hP3_ne := K.swap13.flip01_lastU.1
  let C : List U := (x :: K.P3) ++ (K.pm.symm y :: K.P0)
  have hx_ne_py : x ≠ K.pm.symm y := fun h ↦ K.hxy ((congrArg K.pm h).trans (K.pm.apply_symm_apply y))
  have hC_ne : C ≠ [] := List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _
  have hC_nd : C.Nodup := by
    rw [List.nodup_append]
    refine ⟨List.nodup_cons.mpr ⟨fun h ↦ (K.hP3_av x h).1 rfl, K.hP3.nodup⟩,
            List.nodup_cons.mpr ⟨fun h ↦ (K.hP0_av _ h).2 rfl, K.hP0.nodup⟩, ?_⟩
    intro u hu1 v hv2 huv; subst huv
    rcases List.mem_cons.mp hu1 with rfl | h3
    · rcases List.mem_cons.mp hv2 with h | h
      · exact hx_ne_py h
      · exact (K.hP0_av u h).1 rfl
    · rcases List.mem_cons.mp hv2 with h | h
      · exact (K.hP3_av _ h3).2 h
      · exact K.h03 _ h h3
  have hK32_pm_eq : ∀ u, K32.pm u = K.pm (cycPermList C hC_nd hC_ne u) := fun u ↦ rfl
  refine ⟨?_, ?_, hK32_sy, hK32_P1, ?_, hK32_P3, ?_⟩
  · intro u hux husy hu0 hu3
    rw [hK32_pm_eq, cycPermList_notMem C hC_nd hC_ne u]
    simp [C, hux, husy, hu0, hu3]
  · intro u; rw [hK32_P0, List.mem_reverse]
  · intro u; rw [hK32_P2, List.mem_reverse, List.mem_cons]
  · intro b hb
    rcases hb with rfl | hb0
    · refine ⟨K.P3.head K.hP3_ne, List.head_mem K.hP3_ne, ?_⟩
      exact K.swap13.flip01_firstW.1
    · rw [hK32_P0, List.mem_reverse] at hb0
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hb0
      rw [List.length_dropLast] at hi
      rw [List.getElem_dropLast] at heq
      have hi1 : i + 1 < K.P3.length := by omega
      refine ⟨K.P3[i + 1]'hi1, List.getElem_mem hi1, ?_⟩
      rw [hK32_pm_eq]
      have hC_i : C[i + 1]'(by simp [C]; omega) = b := by
        dsimp only [C]
        rw [List.getElem_append_left (by simp; omega : i + 1 < (x :: K.P3).length),
            List.getElem_cons_succ, heq]
      rw [← hC_i, cycPermList_getElem C hC_nd hC_ne (i + 1) (by simp [C]; omega)]
      have hmod : (i + 1 + 1) % C.length = i + 2 := Nat.mod_eq_of_lt (by simp [C]; omega)
      have h2 : C[(i + 1 + 1) % C.length]'(Nat.mod_lt _ (by simp [C])) =
          C[i + 2]'(by simp [C]; omega) := by congr 1
      rw [h2]; dsimp only [C]
      rw [List.getElem_append_left (by simp; omega : i + 2 < (x :: K.P3).length),
          List.getElem_cons_succ]

theorem not_pfaffian_bicBoth_fourFan_H34a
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
    (uA uB : U) (huAB : (uA = u₁ ∧ uB = u₂) ∨ (uA = u₂ ∧ uB = u₁))
    (wA wB : W) (hwAB : (wA = w₁.1 ∧ wB = w₂.1) ∨ (wA = w₂.1 ∧ wB = w₁.1))
    (K : WellFittedFourFan (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂)
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩)
    (m k1 k2 k3 : ℕ) (hk1 : 0 < k1) (hk12 : k1 < k2) (hk23 : k2 < k3) (hk3m : k3 < m)
    (hm_inj : ∀ i j, i < m → j < m →
      (M.σ^[i]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, K.firstW 0), false), K.firstW_adj 0⟩ =
      (M.σ^[j]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, K.firstW 0), false), K.firstW_adj 0⟩ → i = j)
    (hd1 : (M.σ^[k1]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, K.firstW 0), false), K.firstW_adj 0⟩ =
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, K.firstW 1), false), K.firstW_adj 1⟩)
    (hd2 : (M.σ^[k2]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, K.firstW 0), false), K.firstW_adj 0⟩ =
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, K.firstW 2), false), K.firstW_adj 2⟩)
    (hd3 : (M.σ^[k3]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, K.firstW 0), false), K.firstW_adj 0⟩ =
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, K.firstW 3), false), K.firstW_adj 3⟩)
    (h0x : G.adj uB (K.firstW 0).1.1) (h0y : G.adj (K.lastU 0).1.1 wB)
    (h1x : G.adj uA (K.firstW 1).1.1) (h1y : G.adj (K.lastU 1).1.1 wA)
    (h2x : G.adj uA (K.firstW 2).1.1) (h2y : G.adj (K.lastU 2).1.1 wA)
    (h3x : G.adj uB (K.firstW 3).1.1) (h3y : G.adj (K.lastU 3).1.1 wB) :
    False := by
  classical
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  let d0 : Dart H := ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩
  let d1 : Dart H := ⟨((x, K.firstW 1), false), K.firstW_adj 1⟩
  let d2 : Dart H := ⟨((x, K.firstW 2), false), K.firstW_adj 2⟩
  let d3 : Dart H := ⟨((x, K.firstW 3), false), K.firstW_adj 3⟩
  have htail_iter : ∀ k, ((M.σ^[k]) d0).tail = Sum.inl x := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
  obtain ⟨xC1, S1, hxC1_x, hσ1_0, hσ1_1, _, _, hS1_P2, hS1_P3, _, hS1_reach, hEar1⟩ :=
    fourFan_cycle_S_and_ear hbr h4 M hnonadj hnc K
  have hfl1 : ∀ k < m, (S1 (M.faceOf ((M.σ^[k + 1]) d0)) ≠ S1 (M.faceOf ((M.σ^[k]) d0))) ↔ (k = 0 ∨ k = k1) := by
    intro k hk
    rw [Function.iterate_succ_apply']
    have hfl : (S1 (M.faceOf (M.σ ((M.σ^[k]) d0))) ≠ S1 (M.faceOf ((M.σ^[k]) d0))) ↔
        xC1 ((M.σ^[k]) d0).edge ≠ 0 := by
      constructor
      · intro hne hx0; exact hne (hσ1_0 _ hx0)
      · intro hx1; exact hσ1_1 _ hx1
    rw [hfl, hxC1_x _ (htail_iter k)]
    constructor
    · rintro (h | h)
      · left; exact hm_inj k 0 hk (by omega) (by
          have ht := htail_iter k
          rcases hd : (M.σ^[k]) d0 with ⟨⟨⟨u', w'⟩, b'⟩, hadj'⟩
          rw [hd] at ht h
          cases b'; · simp [Dart.tail] at ht; subst ht; simp at h; subst h; rfl
          · simp [Dart.tail] at ht)
      · right; exact hm_inj k k1 hk (by omega) (by
          rw [hd1]
          have ht := htail_iter k
          rcases hd : (M.σ^[k]) d0 with ⟨⟨⟨u', w'⟩, b'⟩, hadj'⟩
          rw [hd] at ht h
          cases b'; · simp [Dart.tail] at ht; subst ht; simp at h; subst h; rfl
          · simp [Dart.tail] at ht)
    · rintro (rfl | rfl)
      · left; rfl
      · right; rw [hd1]
  obtain ⟨_, h1_mid, h1_hi⟩ := zmod2_two_flips (fun k ↦ S1 (M.faceOf ((M.σ^[k]) d0))) 0 k1 m hk1 (by omega)
    (fun k hk ↦ ⟨(hfl1 k hk).mpr, fun h1 h2 ↦ Classical.byContradiction fun hne ↦ by rcases (hfl1 k hk).mp hne with rfl | rfl <;> contradiction⟩)
  have hS1_d2 : S1 (M.faceOf d2) = S1 (M.faceOf d0) := by
    dsimp only [d2]; rw [← hd2]; exact h1_hi k2 hk12 (by omega)
  have hS1_d3 : S1 (M.faceOf d3) = S1 (M.faceOf d0) := by
    dsimp only [d3]; rw [← hd3]; exact h1_hi k3 (by omega) (by omega)
  let s1 : ZMod 2 := S1 (M.faceOf d0) + 1
  have hs1_ne2 : S1 (M.faceOf d2) ≠ s1 := by
    rw [hS1_d2]; dsimp only [s1]; intro h; exact (by decide : (1 : ZMod 2) ≠ 0) (by simpa using h.symm)
  have hs1_ne3 : S1 (M.faceOf d3) ≠ s1 := by
    rw [hS1_d3]; dsimp only [s1]; intro h; exact (by decide : (1 : ZMod 2) ≠ 0) (by simpa using h.symm)
  have hQ1_or := hEar1 s1 hs1_ne2 hs1_ne3
  let K32 := K.swap13.flip01.swap12
  obtain ⟨hK32_pm_out, hK32_P0_mem, hK32_sy, hK32_P1, hK32_P2_mem, hK32_P3, hK32_pm_P0⟩ :=
    fourFan_K32_pm_props K
  have hK32_fw0 : K32.firstW 0 = K.firstW 3 := K.swap13.flip01_firstW.1
  have hK32_fw1 : K32.firstW 1 = K.firstW 2 := K.swap13.flip01_firstW.2.2.1
  have hK32_fw2 : K32.firstW 2 = K.firstW 0 := K.swap13.flip01_firstW.2.1
  have hK32_fw3 : K32.firstW 3 = K.firstW 1 := K.swap13.flip01_firstW.2.2.2
  obtain ⟨xC2, S2, hxC2_x, hσ2_0, hσ2_1, _, _, hS2_P0, hS2_P1, _, hS2_reach, hEar2⟩ :=
    fourFan_cycle_S_and_ear hbr h4 M hnonadj hnc K32
  have hfl2 : ∀ k < m, (S2 (M.faceOf ((M.σ^[k + 1]) d0)) ≠ S2 (M.faceOf ((M.σ^[k]) d0))) ↔ (k = k2 ∨ k = k3) := by
    intro k hk
    rw [Function.iterate_succ_apply']
    have hfl : (S2 (M.faceOf (M.σ ((M.σ^[k]) d0))) ≠ S2 (M.faceOf ((M.σ^[k]) d0))) ↔
        xC2 ((M.σ^[k]) d0).edge ≠ 0 := by
      constructor
      · intro hne hx0; exact hne (hσ2_0 _ hx0)
      · intro hx1; exact hσ2_1 _ hx1
    rw [hfl, hxC2_x _ (htail_iter k), hK32_fw0, hK32_fw1]
    constructor
    · rintro (h | h)
      · right; exact hm_inj k k3 hk (by omega) (by
          rw [hd3]
          have ht := htail_iter k
          rcases hd : (M.σ^[k]) d0 with ⟨⟨⟨u', w'⟩, b'⟩, hadj'⟩
          rw [hd] at ht h
          cases b'; · simp [Dart.tail] at ht; subst ht; simp at h; subst h; rfl
          · simp [Dart.tail] at ht)
      · left; exact hm_inj k k2 hk (by omega) (by
          rw [hd2]
          have ht := htail_iter k
          rcases hd : (M.σ^[k]) d0 with ⟨⟨⟨u', w'⟩, b'⟩, hadj'⟩
          rw [hd] at ht h
          cases b'; · simp [Dart.tail] at ht; subst ht; simp at h; subst h; rfl
          · simp [Dart.tail] at ht)
    · rintro (rfl | rfl)
      · right; rw [hd2]
      · left; rw [hd3]
  obtain ⟨h2_lo, _, _⟩ := zmod2_two_flips (fun k ↦ S2 (M.faceOf ((M.σ^[k]) d0))) k2 k3 m hk23 hk3m
    (fun k hk ↦ ⟨(hfl2 k hk).mpr, fun h1 h2 ↦ Classical.byContradiction fun hne ↦ by rcases (hfl2 k hk).mp hne with rfl | rfl <;> contradiction⟩)
  have hS2_d1 : S2 (M.faceOf d1) = S2 (M.faceOf d0) := by
    dsimp only [d1]; rw [← hd1]; exact h2_lo k1 (by omega)
  let s2 : ZMod 2 := S2 (M.faceOf d0) + 1
  have hs2_ne0 : S2 (M.faceOf ⟨((x, K32.firstW 2), false), K32.firstW_adj 2⟩) ≠ s2 := by
    have heq : (⟨((x, K32.firstW 2), false), K32.firstW_adj 2⟩ : Dart H) = d0 := by
      ext <;> simp [d0, hK32_fw2]
    rw [heq]; dsimp only [s2]; intro h; exact (by decide : (1 : ZMod 2) ≠ 0) (by simpa using h.symm)
  have hs2_ne1 : S2 (M.faceOf ⟨((x, K32.firstW 3), false), K32.firstW_adj 3⟩) ≠ s2 := by
    have heq : (⟨((x, K32.firstW 3), false), K32.firstW_adj 3⟩ : Dart H) = d1 := by
      ext <;> simp [d1, hK32_fw3]
    rw [heq, hS2_d1]; dsimp only [s2]; intro h; exact (by decide : (1 : ZMod 2) ≠ 0) (by simpa using h.symm)
  have hQ2_raw := hEar2 s2 hs2_ne0 hs2_ne1
  have hQ2_or :
      (∃ b a Q2, b ∈ K.P3 ∧ a ∈ K.P2 ∧ AltChain H K.pm b (K.pm a) Q2 ∧
        (∀ u ∈ Q2, u ≠ x ∧ u ≠ K.pm.symm y) ∧
        (∀ u ∈ Q2, u ∉ K.P0) ∧ (∀ u ∈ Q2, u ∉ K.P1) ∧
        (∀ u ∈ Q2, u ∉ K.P2) ∧ (∀ u ∈ Q2, u ∉ K.P3) ∧
        (∀ u ∈ Q2, ∀ d : Dart H, d.tail = Sum.inl u → S2 (M.faceOf d) = s2)) ∨
      (∃ a b Q2, a ∈ K.P2 ∧ b ∈ K.P3 ∧ AltChain H K.pm a (K.pm b) Q2 ∧
        (∀ u ∈ Q2, u ≠ x ∧ u ≠ K.pm.symm y) ∧
        (∀ u ∈ Q2, u ∉ K.P0) ∧ (∀ u ∈ Q2, u ∉ K.P1) ∧
        (∀ u ∈ Q2, u ∉ K.P2) ∧ (∀ u ∈ Q2, u ∉ K.P3) ∧
        (∀ u ∈ Q2, ∀ d : Dart H, d.tail = Sum.inl u → S2 (M.faceOf d) = s2)) := by
    have htr_K32 : ∀ {s t L}, AltChain H K32.pm s t L →
        (∀ u ∈ L, K32.pm u = K.pm u) → AltChain H K.pm s t L := by
      intro s t L hL heq
      refine ⟨hL.nodup, hL.empty_adj, ?_, ?_, hL.last_adj⟩
      · intro hpos; rw [← heq _ (List.getElem_mem hpos)]; exact hL.head_adj hpos
      · intro k hk; rw [← heq _ (List.getElem_mem hk)]; exact hL.mid_adj k hk
    rcases hQ2_raw with
      ⟨b, a, Q2, hb, ha, hQ2, hQ2_av, hQ2_0, hQ2_1, hQ2_2, hQ2_3, hQ2_S⟩ |
      ⟨a, b, Q2, ha, hb, hQ2, hQ2_av, hQ2_0, hQ2_1, hQ2_2, hQ2_3, hQ2_S⟩
    · left
      have ha2 : a ∈ K.P2 := hK32_P1 ▸ ha
      have hb3 : b ∈ K.P3 := by
        rcases hb with rfl | hb0
        · rw [hK32_sy]; exact List.getLast_mem K.hP3_ne
        · exact List.dropLast_subset _ ((hK32_P0_mem b).mp hb0)
      have hQ2_av' : ∀ u ∈ Q2, u ≠ x ∧ u ≠ K.pm.symm y := fun u hu ↦
        ⟨(hQ2_av u hu).1, fun h ↦ hQ2_2 u hu ((hK32_P2_mem u).mpr (Or.inl h))⟩
      have hQ2_0' : ∀ u ∈ Q2, u ∉ K.P0 := fun u hu h0 ↦ hQ2_2 u hu ((hK32_P2_mem u).mpr (Or.inr h0))
      have hQ2_1' : ∀ u ∈ Q2, u ∉ K.P1 := fun u hu h1 ↦ hQ2_3 u hu (hK32_P3.symm ▸ h1)
      have hQ2_2' : ∀ u ∈ Q2, u ∉ K.P2 := fun u hu h2 ↦ hQ2_1 u hu (hK32_P1.symm ▸ h2)
      have hQ2_3' : ∀ u ∈ Q2, u ∉ K.P3 := fun u hu h3 ↦ by
        by_cases hlast : u = K.P3.getLast K.hP3_ne
        · exact (hQ2_av u hu).2 (hlast.trans hK32_sy.symm)
        · exact hQ2_0 u hu ((hK32_P0_mem u).mpr (List.mem_dropLast_of_mem_of_ne_getLast h3 hlast))
      have hpm_a : K32.pm a = K.pm a :=
        hK32_pm_out a (K.hP2_av a ha2).1 (K.hP2_av a ha2).2 (fun h ↦ K.h02 a h ha2) (K.h23 a ha2)
      have hQ2' : AltChain H K.pm b (K.pm a) Q2 := by
        rw [← hpm_a]
        exact htr_K32 hQ2 (fun u hu ↦ hK32_pm_out u (hQ2_av' u hu).1 (hQ2_av' u hu).2 (hQ2_0' u hu) (hQ2_3' u hu))
      exact ⟨b, a, Q2, hb3, ha2, hQ2', hQ2_av', hQ2_0', hQ2_1', hQ2_2', hQ2_3', hQ2_S.1⟩
    · right
      have ha2 : a ∈ K.P2 := hK32_P1 ▸ ha
      obtain ⟨b', hb'3, hpm_b⟩ := hK32_pm_P0 b hb
      have hQ2_av' : ∀ u ∈ Q2, u ≠ x ∧ u ≠ K.pm.symm y := fun u hu ↦
        ⟨(hQ2_av u hu).1, fun h ↦ hQ2_2 u hu ((hK32_P2_mem u).mpr (Or.inl h))⟩
      have hQ2_0' : ∀ u ∈ Q2, u ∉ K.P0 := fun u hu h0 ↦ hQ2_2 u hu ((hK32_P2_mem u).mpr (Or.inr h0))
      have hQ2_1' : ∀ u ∈ Q2, u ∉ K.P1 := fun u hu h1 ↦ hQ2_3 u hu (hK32_P3.symm ▸ h1)
      have hQ2_2' : ∀ u ∈ Q2, u ∉ K.P2 := fun u hu h2 ↦ hQ2_1 u hu (hK32_P1.symm ▸ h2)
      have hQ2_3' : ∀ u ∈ Q2, u ∉ K.P3 := fun u hu h3 ↦ by
        by_cases hlast : u = K.P3.getLast K.hP3_ne
        · exact (hQ2_av u hu).2 (hlast.trans hK32_sy.symm)
        · exact hQ2_0 u hu ((hK32_P0_mem u).mpr (List.mem_dropLast_of_mem_of_ne_getLast h3 hlast))
      have hQ2' : AltChain H K.pm a (K.pm b') Q2 := by
        rw [← hpm_b]
        exact htr_K32 hQ2 (fun u hu ↦ hK32_pm_out u (hQ2_av' u hu).1 (hQ2_av' u hu).2 (hQ2_0' u hu) (hQ2_3' u hu))
      exact ⟨a, b', Q2, ha2, hb'3, hQ2', hQ2_av', hQ2_0', hQ2_1', hQ2_2', hQ2_3', hQ2_S.1⟩
  let B01 : Set _ := {v | ∃ u, (u = x ∨ u = K.pm.symm y ∨ u ∈ K.P0 ∨ u ∈ K.P1) ∧
    (v = Sum.inl u ∨ v = Sum.inr (K.pm u))}
  have hB01 : ∀ u, u = x ∨ u = K.pm.symm y ∨ u ∈ K.P0 ∨ u ∈ K.P1 →
      Sum.inl u ∈ B01 ∧ Sum.inr (K.pm u) ∈ B01 := fun u hu ↦
    ⟨⟨u, hu, Or.inl rfl⟩, ⟨u, hu, Or.inr rfl⟩⟩
  have hnotB01_U : ∀ u, u ≠ x → u ≠ K.pm.symm y → u ∉ K.P0 → u ∉ K.P1 → Sum.inl u ∉ B01 := by
    intro u hux husy hu0 hu1 ⟨u', hu', h⟩
    rcases h with h | h; · cases h; rcases hu' with rfl | rfl | h | h <;> contradiction
    · cases h
  have hnotB01_W : ∀ u, u ≠ x → u ≠ K.pm.symm y → u ∉ K.P0 → u ∉ K.P1 → Sum.inr (K.pm u) ∉ B01 := by
    intro u hux husy hu0 hu1 ⟨u', hu', h⟩
    rcases h with h | h; · cases h
    · have heq := Sum.inr.inj h; have := K.pm.injective heq; subst this; rcases hu' with rfl | rfl | h | h <;> contradiction
  let B32 : Set _ := {v | ∃ u, (u = x ∨ u = K32.pm.symm y ∨ u ∈ K32.P0 ∨ u ∈ K32.P1) ∧
    (v = Sum.inl u ∨ v = Sum.inr (K32.pm u))}
  have hB32 : ∀ u, u = x ∨ u = K32.pm.symm y ∨ u ∈ K32.P0 ∨ u ∈ K32.P1 →
      Sum.inl u ∈ B32 ∧ Sum.inr (K32.pm u) ∈ B32 := fun u hu ↦
    ⟨⟨u, hu, Or.inl rfl⟩, ⟨u, hu, Or.inr rfl⟩⟩
  have hnotB32_U : ∀ u, u ≠ x → u ∉ K.P2 → u ∉ K.P3 → Sum.inl u ∉ B32 := by
    intro u hux hu2 hu3 ⟨u', hu', h⟩
    rcases h with h | h
    · cases h
      rcases hu' with rfl | hsy | h0 | h1
      · exact hux rfl
      · exact hu3 (hsy ▸ hK32_sy ▸ List.getLast_mem K.hP3_ne)
      · exact hu3 (List.dropLast_subset _ ((hK32_P0_mem _).mp h0))
      · exact hu2 (hK32_P1 ▸ h1)
    · cases h
  have hnotB32_W : ∀ u, u ≠ x → u ≠ K.pm.symm y → u ∉ K.P0 → u ∉ K.P2 → u ∉ K.P3 → Sum.inr (K.pm u) ∉ B32 := by
    intro u hux husy hu0 hu2 hu3 ⟨u', hu', h⟩
    rcases h with h | h
    · cases h
    · have heq := Sum.inr.inj h
      rcases hu' with rfl | hsy | h0 | h1
      · obtain ⟨b', hb'3, hpm'⟩ := hK32_pm_P0 x (Or.inl rfl)
        rw [hpm'] at heq; exact hu3 (K.pm.injective heq ▸ hb'3)
      · rw [hsy, K32.pm.apply_symm_apply] at heq
        exact husy (K.pm.injective (by rw [heq, K.pm.apply_symm_apply]))
      · obtain ⟨b', hb'3, hpm'⟩ := hK32_pm_P0 u' (Or.inr h0)
        rw [hpm'] at heq; exact hu3 (K.pm.injective heq ▸ hb'3)
      · have hu'2 : u' ∈ K.P2 := hK32_P1 ▸ h1
        rw [hK32_pm_out u' (K.hP2_av u' hu'2).1 (K.hP2_av u' hu'2).2 (fun h ↦ K.h02 u' h hu'2) (K.h23 u' hu'2)] at heq
        exact hu2 (K.pm.injective heq ▸ hu'2)
  have hdisj_from_Q2 : ∀ {L Q2 : List _},
      (∀ u ∈ L, u ≠ x ∧ u ≠ K.pm.symm y ∧ u ∉ K.P0 ∧ u ∉ K.P1 ∧ u ∉ K.P2 ∧ u ∉ K.P3) →
      (∀ u ∈ L, ∃ a ∈ K.P1, BipReachAvoiding H B32 (Sum.inl u) (Sum.inl a)) →
      (∀ u ∈ Q2, ∀ d : Dart H, d.tail = Sum.inl u → S2 (M.faceOf d) = s2) →
      ∀ u ∈ L, u ∉ Q2 := by
    intro L Q2 hLav hreach hQ2_S u hu hu2
    obtain ⟨a, ha1, hr⟩ := hreach u hu
    let du : Dart H := ⟨((u, K.pm u), false), K.hpm u⟩
    let da : Dart H := ⟨((a, K.pm a), false), K.hpm a⟩
    have hEq := hS2_reach B32 hB32 hr du da rfl rfl
    rw [hQ2_S u hu2 du rfl, hS2_P1 a (hK32_P3.symm ▸ ha1) da rfl] at hEq
    exact hs2_ne1 hEq.symm
  have hdisj_from_Q1 : ∀ {L Q1 : List _},
      (∀ u ∈ L, u ≠ x ∧ u ≠ K.pm.symm y ∧ u ∉ K.P0 ∧ u ∉ K.P1 ∧ u ∉ K.P2 ∧ u ∉ K.P3) →
      (∀ u ∈ L, ∃ a ∈ K.P2, BipReachAvoiding H B01 (Sum.inl u) (Sum.inl a)) →
      (∀ u ∈ Q1, ∀ d : Dart H, d.tail = Sum.inl u → S1 (M.faceOf d) = s1) →
      ∀ u ∈ Q1, u ∉ L := by
    intro L Q1 hLav hreach hQ1_S u hu1 huL
    obtain ⟨a, ha2, hr⟩ := hreach u huL
    let du : Dart H := ⟨((u, K.pm u), false), K.hpm u⟩
    let da : Dart H := ⟨((a, K.pm a), false), K.hpm a⟩
    have hEq := hS1_reach B01 hB01 hr du da rfl rfl
    rw [hQ1_S u hu1 du rfl, hS1_P2 a ha2 da rfl] at hEq
    exact hs1_ne2 hEq.symm
  have hreach_to_end : ∀ {B s t L}, AltChain H K.pm s (K.pm t) L →
      Sum.inl t ∉ B → Sum.inr (K.pm t) ∉ B →
      (∀ u ∈ L, Sum.inl u ∉ B ∧ Sum.inr (K.pm u) ∉ B) →
      ∀ u ∈ L, BipReachAvoiding H B (Sum.inl u) (Sum.inl t) := by
    intro B s t L hL htU htW hLB u hu
    obtain ⟨_, hL2⟩ := altChain_split hL hu
    exact BipReachAvoiding.stepW (altChain_bipReach_u_to_w K.hpm hL2 B (hLB u hu).1 htW (fun v hv ↦ hLB v (List.mem_of_mem_drop hv))) (K.hpm t) htU
  have hreach_to_start : ∀ {B s t L}, AltChain H K.pm s (K.pm t) L →
      Sum.inl s ∉ B →
      (∀ u ∈ L, Sum.inl u ∉ B ∧ Sum.inr (K.pm u) ∉ B) →
      ∀ u ∈ L, BipReachAvoiding H B (Sum.inl u) (Sum.inl s) := by
    intro B s t L hL hsU hLB u hu
    obtain ⟨hL1, _⟩ := altChain_split hL hu
    have hr := BipReachAvoiding.stepW (altChain_bipReach_u_to_w K.hpm hL1 B hsU (hLB u hu).2 (fun v hv ↦ hLB v (List.mem_of_mem_take hv))) (K.hpm u) (hLB u hu).1
    exact bipReachAvoiding_symm hr
  rcases hQ1_or with
    ⟨b1, a1, Q1, hb1, ha1, hQ1, hQ1_av, hQ1_0, hQ1_1, hQ1_2, hQ1_3, hQ1_S⟩ |
    ⟨a1, b1, Q1, ha1, hb1, hQ1, hQ1_av, hQ1_0, hQ1_1, hQ1_2, hQ1_3, hQ1_S⟩ <;>
  rcases hQ2_or with
    ⟨b2, a2, Q2, hb2, ha2, hQ2, hQ2_av, hQ2_0, hQ2_1, hQ2_2, hQ2_3, hQ2_S⟩ |
    ⟨a2, b2, Q2, ha2, hb2, hQ2, hQ2_av, hQ2_0, hQ2_1, hQ2_2, hQ2_3, hQ2_S⟩
  · let U_arc : Finset _ := (K.P1 ++ K.P2).toFinset
    let target : Finset _ := (x :: (K.P0 ++ K.P3)).toFinset
    have hU_ne : U_arc.Nonempty := ⟨K.P1.head K.hP1_ne, by simp [U_arc, List.head_mem K.hP1_ne]⟩
    have ht_ne : target.Nonempty := ⟨x, by simp [target]⟩
    have hdisj : Disjoint U_arc target := by
      rw [Finset.disjoint_left]
      intro u hu ht
      simp only [U_arc, target, List.mem_toFinset, List.mem_append, List.mem_cons] at hu ht
      rcases hu with h1 | h2 <;> rcases ht with rfl | h0 | h3
      · exact (K.hP1_av x h1).1 rfl
      · exact K.h01 u h0 h1
      · exact K.h13 u h1 h3
      · exact (K.hP2_av x h2).1 rfl
      · exact K.h02 u h0 h2
      · exact K.h23 u h2 h3
    have hskip_U : K.pm.symm y ∉ U_arc := by
      simp only [U_arc, List.mem_toFinset, List.mem_append, not_or]
      exact ⟨fun h ↦ (K.hP1_av _ h).2 rfl, fun h ↦ (K.hP2_av _ h).2 rfl⟩
    have hskip_t : K.pm.symm y ∉ target := by
      simp only [target, List.mem_toFinset, List.mem_cons, List.mem_append, not_or]
      exact ⟨fun h ↦ K.hxy ((congrArg K.pm h.symm).trans (K.pm.apply_symm_apply y)),
        ⟨fun h ↦ (K.hP0_av _ h).2 rfl, fun h ↦ (K.hP3_av _ h).2 rfl⟩⟩
    obtain ⟨T, hT_hd, hT_lt, hT_len, hT_int⟩ :=
      exists_dirPath_to_target_of_isBrace hbr K.pm K.hpm U_arc target (K.pm.symm y) hU_ne hdisj hskip_U hskip_t ht_ne
    let L := T.verts.tail.dropLast
    have hL : AltChain H K.pm T.head (K.pm T.last) L := dirPath_to_altChain T hT_len
    have hL_av : ∀ u ∈ L, u ≠ x ∧ u ≠ K.pm.symm y := fun u hu ↦
      ⟨fun h ↦ (hT_int u hu).2.1 (by simp [target, h]), (hT_int u hu).2.2⟩
    have hL_0 : ∀ u ∈ L, u ∉ K.P0 := fun u hu h ↦ (hT_int u hu).2.1 (by simp [target, h])
    have hL_1 : ∀ u ∈ L, u ∉ K.P1 := fun u hu h ↦ (hT_int u hu).1 (by simp [U_arc, h])
    have hL_2 : ∀ u ∈ L, u ∉ K.P2 := fun u hu h ↦ (hT_int u hu).1 (by simp [U_arc, h])
    have hL_3 : ∀ u ∈ L, u ∉ K.P3 := fun u hu h ↦ (hT_int u hu).2.1 (by simp [target, h])
    simp only [U_arc, target, List.mem_toFinset, List.mem_append, List.mem_cons] at hT_hd hT_lt
    rcases hT_hd with ha1' | ha2' <;> rcases hT_lt with hb_x | hb0' | hb3'
    · have hLQ2 : ∀ u ∈ L, u ∉ Q2 := hdisj_from_Q2
        (fun u hu ↦ ⟨(hL_av u hu).1, (hL_av u hu).2, hL_0 u hu, hL_1 u hu, hL_2 u hu, hL_3 u hu⟩)
        (fun u hu ↦ ⟨T.head, ha1', hreach_to_start hL
          (hnotB32_U _ (K.hP1_av _ ha1').1 (K.h12 _ ha1') (K.h13 _ ha1'))
          (fun v hv ↦ ⟨hnotB32_U v (hL_av v hv).1 (hL_2 v hv) (hL_3 v hv),
            hnotB32_W v (hL_av v hv).1 (hL_av v hv).2 (hL_0 v hv) (hL_2 v hv) (hL_3 v hv)⟩) u hu⟩)
        hQ2_S
      exact not_pfaffian_bicBoth_fourFan_matching_ears_bwd hpf hadj hdegW hdegU uA uB huAB wA wB hwAB K
        h0y h1x h2x h2y h3x h3y T.head T.last ha1' (Or.inl hb_x) L hL hL_av hL_0 hL_1 hL_2 hL_3
        b2 a2 hb2 ha2 Q2 hQ2 hQ2_av hQ2_0 hQ2_1 hQ2_2 hQ2_3 hLQ2
    · have hLQ2 : ∀ u ∈ L, u ∉ Q2 := hdisj_from_Q2
        (fun u hu ↦ ⟨(hL_av u hu).1, (hL_av u hu).2, hL_0 u hu, hL_1 u hu, hL_2 u hu, hL_3 u hu⟩)
        (fun u hu ↦ ⟨T.head, ha1', hreach_to_start hL
          (hnotB32_U _ (K.hP1_av _ ha1').1 (K.h12 _ ha1') (K.h13 _ ha1'))
          (fun v hv ↦ ⟨hnotB32_U v (hL_av v hv).1 (hL_2 v hv) (hL_3 v hv),
            hnotB32_W v (hL_av v hv).1 (hL_av v hv).2 (hL_0 v hv) (hL_2 v hv) (hL_3 v hv)⟩) u hu⟩)
        hQ2_S
      exact not_pfaffian_bicBoth_fourFan_matching_ears_bwd hpf hadj hdegW hdegU uA uB huAB wA wB hwAB K
        h0y h1x h2x h2y h3x h3y T.head T.last ha1' (Or.inr hb0') L hL hL_av hL_0 hL_1 hL_2 hL_3
        b2 a2 hb2 ha2 Q2 hQ2 hQ2_av hQ2_0 hQ2_1 hQ2_2 hQ2_3 hLQ2
    · exact (fourFan_no_cross_P1_P3 hbr h4 M hnonadj hnc K m k1 k2 k3 hk1 hk12 hk23 hk3m hm_inj hd1 hd2 hd3).1
        T.head T.last L ha1' hb3' hL (fun u hu ↦ ⟨(hL_av u hu).1, (hL_av u hu).2, hL_0 u hu, hL_2 u hu⟩)
    · exact (fourFan_no_cross_P2_P0 hbr h4 M hnonadj hnc K m k1 k2 k3 hk1 hk12 hk23 hk3m hm_inj hd1 hd2 hd3).1
        T.head T.last L ha2' (Or.inl hb_x) hL (fun u hu ↦ ⟨(hL_av u hu).1, (hL_av u hu).2, hL_1 u hu, hL_3 u hu⟩)
    · exact (fourFan_no_cross_P2_P0 hbr h4 M hnonadj hnc K m k1 k2 k3 hk1 hk12 hk23 hk3m hm_inj hd1 hd2 hd3).1
        T.head T.last L ha2' (Or.inr hb0') hL (fun u hu ↦ ⟨(hL_av u hu).1, (hL_av u hu).2, hL_1 u hu, hL_3 u hu⟩)
    · have hQ1L : ∀ u ∈ Q1, u ∉ L := hdisj_from_Q1
        (fun u hu ↦ ⟨(hL_av u hu).1, (hL_av u hu).2, hL_0 u hu, hL_1 u hu, hL_2 u hu, hL_3 u hu⟩)
        (fun u hu ↦ ⟨T.head, ha2', hreach_to_start hL
          (hnotB01_U _ (K.hP2_av _ ha2').1 (K.hP2_av _ ha2').2 (fun h ↦ K.h02 _ h ha2') (fun h ↦ K.h12 _ h ha2'))
          (fun v hv ↦ ⟨hnotB01_U v (hL_av v hv).1 (hL_av v hv).2 (hL_0 v hv) (hL_1 v hv),
            hnotB01_W v (hL_av v hv).1 (hL_av v hv).2 (hL_0 v hv) (hL_1 v hv)⟩) u hu⟩)
        hQ1_S.1
      exact not_pfaffian_bicBoth_fourFan_matching_ears_fwd hpf hadj hdegW hdegU uA uB huAB wA wB hwAB K
        h0x h1y h2x h2y h3x h3y b1 a1 hb1 ha1 Q1 hQ1 hQ1_av hQ1_0 hQ1_1 hQ1_2 hQ1_3
        T.head T.last ha2' hb3' L hL hL_av hL_0 hL_1 hL_2 hL_3 hQ1L
  · have hQ12 : ∀ u ∈ Q1, u ∉ Q2 := hdisj_from_Q2
      (fun u hu ↦ ⟨(hQ1_av u hu).1, (hQ1_av u hu).2, hQ1_0 u hu, hQ1_1 u hu, hQ1_2 u hu, hQ1_3 u hu⟩)
      (fun u hu ↦ ⟨a1, ha1, hreach_to_end hQ1
        (hnotB32_U _ (K.hP1_av _ ha1).1 (K.h12 _ ha1) (K.h13 _ ha1))
        (hnotB32_W _ (K.hP1_av _ ha1).1 (K.hP1_av _ ha1).2 (fun h ↦ K.h01 _ h ha1) (K.h12 _ ha1) (K.h13 _ ha1))
        (fun v hv ↦ ⟨hnotB32_U v (hQ1_av v hv).1 (hQ1_2 v hv) (hQ1_3 v hv),
          hnotB32_W v (hQ1_av v hv).1 (hQ1_av v hv).2 (hQ1_0 v hv) (hQ1_2 v hv) (hQ1_3 v hv)⟩) u hu⟩)
      hQ2_S
    exact not_pfaffian_bicBoth_fourFan_matching_ears_fwd hpf hadj hdegW hdegU uA uB huAB wA wB hwAB K
      h0x h1y h2x h2y h3x h3y b1 a1 hb1 ha1 Q1 hQ1 hQ1_av hQ1_0 hQ1_1 hQ1_2 hQ1_3
      a2 b2 ha2 hb2 Q2 hQ2 hQ2_av hQ2_0 hQ2_1 hQ2_2 hQ2_3 hQ12
  · have hQ12 : ∀ u ∈ Q1, u ∉ Q2 := hdisj_from_Q2
      (fun u hu ↦ ⟨(hQ1_av u hu).1, (hQ1_av u hu).2, hQ1_0 u hu, hQ1_1 u hu, hQ1_2 u hu, hQ1_3 u hu⟩)
      (fun u hu ↦ ⟨a1, ha1, hreach_to_start hQ1
        (hnotB32_U _ (K.hP1_av _ ha1).1 (K.h12 _ ha1) (K.h13 _ ha1))
        (fun v hv ↦ ⟨hnotB32_U v (hQ1_av v hv).1 (hQ1_2 v hv) (hQ1_3 v hv),
          hnotB32_W v (hQ1_av v hv).1 (hQ1_av v hv).2 (hQ1_0 v hv) (hQ1_2 v hv) (hQ1_3 v hv)⟩) u hu⟩)
      hQ2_S
    exact not_pfaffian_bicBoth_fourFan_matching_ears_bwd hpf hadj hdegW hdegU uA uB huAB wA wB hwAB K
      h0y h1x h2x h2y h3x h3y a1 b1 ha1 hb1 Q1 hQ1 hQ1_av hQ1_0 hQ1_1 hQ1_2 hQ1_3
      b2 a2 hb2 ha2 Q2 hQ2 hQ2_av hQ2_0 hQ2_1 hQ2_2 hQ2_3 hQ12
  · let U_arc : Finset _ := (K.pm.symm y :: (K.P0 ++ K.P3)).toFinset
    let target : Finset _ := (K.P1 ++ K.P2).toFinset
    have hU_ne : U_arc.Nonempty := ⟨K.pm.symm y, by simp [U_arc]⟩
    have ht_ne : target.Nonempty := ⟨K.P1.head K.hP1_ne, by simp [target, List.head_mem K.hP1_ne]⟩
    have hdisj : Disjoint U_arc target := by
      rw [Finset.disjoint_left]
      intro u hu ht
      simp only [U_arc, target, List.mem_toFinset, List.mem_append, List.mem_cons] at hu ht
      rcases hu with rfl | h0 | h3 <;> rcases ht with h1 | h2
      · exact (K.hP1_av _ h1).2 rfl
      · exact (K.hP2_av _ h2).2 rfl
      · exact K.h01 u h0 h1
      · exact K.h02 u h0 h2
      · exact K.h13 u h1 h3
      · exact K.h23 u h2 h3
    have hskip_U : x ∉ U_arc := by
      simp only [U_arc, List.mem_toFinset, List.mem_cons, List.mem_append, not_or]
      exact ⟨fun h ↦ K.hxy ((congrArg K.pm h).trans (K.pm.apply_symm_apply y)),
        ⟨fun h ↦ (K.hP0_av x h).1 rfl, fun h ↦ (K.hP3_av x h).1 rfl⟩⟩
    have hskip_t : x ∉ target := by
      simp only [target, List.mem_toFinset, List.mem_append, not_or]
      exact ⟨fun h ↦ (K.hP1_av x h).1 rfl, fun h ↦ (K.hP2_av x h).1 rfl⟩
    obtain ⟨T, hT_hd, hT_lt, hT_len, hT_int⟩ :=
      exists_dirPath_to_target_of_isBrace hbr K.pm K.hpm U_arc target x hU_ne hdisj hskip_U hskip_t ht_ne
    let L := T.verts.tail.dropLast
    have hL : AltChain H K.pm T.head (K.pm T.last) L := dirPath_to_altChain T hT_len
    have hL_av : ∀ u ∈ L, u ≠ x ∧ u ≠ K.pm.symm y := fun u hu ↦
      ⟨(hT_int u hu).2.2, fun h ↦ (hT_int u hu).1 (by simp [U_arc, h])⟩
    have hL_0 : ∀ u ∈ L, u ∉ K.P0 := fun u hu h ↦ (hT_int u hu).1 (by simp [U_arc, h])
    have hL_1 : ∀ u ∈ L, u ∉ K.P1 := fun u hu h ↦ (hT_int u hu).2.1 (by simp [target, h])
    have hL_2 : ∀ u ∈ L, u ∉ K.P2 := fun u hu h ↦ (hT_int u hu).2.1 (by simp [target, h])
    have hL_3 : ∀ u ∈ L, u ∉ K.P3 := fun u hu h ↦ (hT_int u hu).1 (by simp [U_arc, h])
    simp only [U_arc, target, List.mem_toFinset, List.mem_append, List.mem_cons] at hT_hd hT_lt
    rcases hT_hd with hb_sy | hb0' | hb3' <;> rcases hT_lt with ha1' | ha2'
    · have hLQ2 : ∀ u ∈ L, u ∉ Q2 := hdisj_from_Q2
        (fun u hu ↦ ⟨(hL_av u hu).1, (hL_av u hu).2, hL_0 u hu, hL_1 u hu, hL_2 u hu, hL_3 u hu⟩)
        (fun u hu ↦ ⟨T.last, ha1', hreach_to_end hL
          (hnotB32_U _ (K.hP1_av _ ha1').1 (K.h12 _ ha1') (K.h13 _ ha1'))
          (hnotB32_W _ (K.hP1_av _ ha1').1 (K.hP1_av _ ha1').2 (fun h ↦ K.h01 _ h ha1') (K.h12 _ ha1') (K.h13 _ ha1'))
          (fun v hv ↦ ⟨hnotB32_U v (hL_av v hv).1 (hL_2 v hv) (hL_3 v hv),
            hnotB32_W v (hL_av v hv).1 (hL_av v hv).2 (hL_0 v hv) (hL_2 v hv) (hL_3 v hv)⟩) u hu⟩)
        hQ2_S
      exact not_pfaffian_bicBoth_fourFan_matching_ears_fwd hpf hadj hdegW hdegU uA uB huAB wA wB hwAB K
        h0x h1y h2x h2y h3x h3y T.head T.last (Or.inl hb_sy) ha1' L hL hL_av hL_0 hL_1 hL_2 hL_3
        a2 b2 ha2 hb2 Q2 hQ2 hQ2_av hQ2_0 hQ2_1 hQ2_2 hQ2_3 hLQ2
    · exact (fourFan_no_cross_P2_P0 hbr h4 M hnonadj hnc K m k1 k2 k3 hk1 hk12 hk23 hk3m hm_inj hd1 hd2 hd3).2
        T.head T.last L (Or.inl hb_sy) ha2' hL (fun u hu ↦ ⟨(hL_av u hu).1, (hL_av u hu).2, hL_1 u hu, hL_3 u hu⟩)
    · have hLQ2 : ∀ u ∈ L, u ∉ Q2 := hdisj_from_Q2
        (fun u hu ↦ ⟨(hL_av u hu).1, (hL_av u hu).2, hL_0 u hu, hL_1 u hu, hL_2 u hu, hL_3 u hu⟩)
        (fun u hu ↦ ⟨T.last, ha1', hreach_to_end hL
          (hnotB32_U _ (K.hP1_av _ ha1').1 (K.h12 _ ha1') (K.h13 _ ha1'))
          (hnotB32_W _ (K.hP1_av _ ha1').1 (K.hP1_av _ ha1').2 (fun h ↦ K.h01 _ h ha1') (K.h12 _ ha1') (K.h13 _ ha1'))
          (fun v hv ↦ ⟨hnotB32_U v (hL_av v hv).1 (hL_2 v hv) (hL_3 v hv),
            hnotB32_W v (hL_av v hv).1 (hL_av v hv).2 (hL_0 v hv) (hL_2 v hv) (hL_3 v hv)⟩) u hu⟩)
        hQ2_S
      exact not_pfaffian_bicBoth_fourFan_matching_ears_fwd hpf hadj hdegW hdegU uA uB huAB wA wB hwAB K
        h0x h1y h2x h2y h3x h3y T.head T.last (Or.inr hb0') ha1' L hL hL_av hL_0 hL_1 hL_2 hL_3
        a2 b2 ha2 hb2 Q2 hQ2 hQ2_av hQ2_0 hQ2_1 hQ2_2 hQ2_3 hLQ2
    · exact (fourFan_no_cross_P2_P0 hbr h4 M hnonadj hnc K m k1 k2 k3 hk1 hk12 hk23 hk3m hm_inj hd1 hd2 hd3).2
        T.head T.last L (Or.inr hb0') ha2' hL (fun u hu ↦ ⟨(hL_av u hu).1, (hL_av u hu).2, hL_1 u hu, hL_3 u hu⟩)
    · exact (fourFan_no_cross_P1_P3 hbr h4 M hnonadj hnc K m k1 k2 k3 hk1 hk12 hk23 hk3m hm_inj hd1 hd2 hd3).2
        T.head T.last L hb3' ha1' hL (fun u hu ↦ ⟨(hL_av u hu).1, (hL_av u hu).2, hL_0 u hu, hL_2 u hu⟩)
    · have hQ1L : ∀ u ∈ Q1, u ∉ L := hdisj_from_Q1
        (fun u hu ↦ ⟨(hL_av u hu).1, (hL_av u hu).2, hL_0 u hu, hL_1 u hu, hL_2 u hu, hL_3 u hu⟩)
        (fun u hu ↦ ⟨T.last, ha2', hreach_to_end hL
          (hnotB01_U _ (K.hP2_av _ ha2').1 (K.hP2_av _ ha2').2 (fun h ↦ K.h02 _ h ha2') (fun h ↦ K.h12 _ h ha2'))
          (hnotB01_W _ (K.hP2_av _ ha2').1 (K.hP2_av _ ha2').2 (fun h ↦ K.h02 _ h ha2') (fun h ↦ K.h12 _ h ha2'))
          (fun v hv ↦ ⟨hnotB01_U v (hL_av v hv).1 (hL_av v hv).2 (hL_0 v hv) (hL_1 v hv),
            hnotB01_W v (hL_av v hv).1 (hL_av v hv).2 (hL_0 v hv) (hL_1 v hv)⟩) u hu⟩)
        hQ1_S.1
      exact not_pfaffian_bicBoth_fourFan_matching_ears_bwd hpf hadj hdegW hdegU uA uB huAB wA wB hwAB K
        h0y h1x h2x h2y h3x h3y a1 b1 ha1 hb1 Q1 hQ1 hQ1_av hQ1_0 hQ1_1 hQ1_2 hQ1_3
        T.head T.last hb3' ha2' L hL hL_av hL_0 hL_1 hL_2 hL_3 hQ1L

end PlanarH34aClose

end MathLean.Erdos151.D5.BicBoth

-- === Merged from hbicBoth_caseB_case5_part13.lean ===
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace MathLean.Erdos151.D5.BicBoth

open MathLean.Erdos151.C4 MathLean.Erdos151.D1 MathLean.Erdos151.D2 MathLean.Erdos151.D3
open MathLean.Erdos151.D4 MathLean.Erdos151.D5 MathLean.Erdos151.D5.SphereMap MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.CaseB2 MathLean.Erdos151.D5.BicW MathLean.Erdos151.D5.BicWCaseB

section PlanarH34cHelpers

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

private lemma bicBoth_adj_inner {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W}
    {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    {h12 : u₁ ≠ u₂} {h01 : (⟨u₁, h12⟩ : {u : U // u ≠ u₂}) ≠ ⟨u₀, hu₀⟩} {hw12 : w₁ ≠ w₂}
    {u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}}
    {w : {w : {w : W // w ≠ w₀} // w ≠ w₂}}
    (h : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj u w)
    (hux : u ≠ ⟨⟨u₁, h12⟩, h01⟩)
    (hwy : w ≠ ⟨w₁, hw12⟩) : G.adj u.1.1 w.1.1 := by
  have hu1 : u.1.1 ≠ u₁ := fun heq ↦ hux (Subtype.ext (Subtype.ext heq))
  have hw1 : w.1 ≠ w₁ := fun heq ↦ hwy (Subtype.ext heq)
  simp [bicBothGraph, bicontractU, bicontractW, BipGraph.dual, deleteEdge, hu1, hw1] at h
  exact h.1

lemma altChain_truncate_at_list {H : BipGraph U W} {pm : U ≃ W} {s : U} {t : W} {L M : List U}
    (hL : AltChain H pm s t L) (hhit : ∃ u ∈ L, u ∈ M) :
    ∃ (v : U) (L' : List U), v ∈ M ∧ v ∈ L ∧ AltChain H pm s (pm v) L' ∧
      (∀ u ∈ L', u ∈ L) ∧ (∀ u ∈ L', u ∉ M) := by
  classical
  let S : Finset ℕ := (Finset.range L.length).filter (fun i ↦ ∃ hi : i < L.length, L[i]'hi ∈ M)
  have hSne : S.Nonempty := by
    obtain ⟨u, huL, huM⟩ := hhit
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp huL
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, huM⟩⟩
  let i₀ := S.min' hSne
  have hi₀_mem := S.min'_mem hSne
  obtain ⟨hi₀_lt, hi₀_M⟩ := (Finset.mem_filter.mp hi₀_mem).2
  let v := L[i₀]'hi₀_lt
  have hvL : v ∈ L := List.getElem_mem hi₀_lt
  have hidx : L.idxOf v = i₀ := by
    have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hvL)
    have h2 : L[L.idxOf v]'(List.idxOf_lt_length_of_mem hvL) = L[i₀]'hi₀_lt := h1
    exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hL.nodup)
      (a₁ := ⟨L.idxOf v, List.idxOf_lt_length_of_mem hvL⟩) (a₂ := ⟨i₀, hi₀_lt⟩) h2)
  obtain ⟨hL1, _⟩ := altChain_split hL hvL
  refine ⟨v, L.take (L.idxOf v), hi₀_M, hvL, hL1, fun u hu ↦ List.mem_of_mem_take hu, ?_⟩
  intro u hu huM
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
  rw [List.length_take] at hj
  have hj_lt : j < i₀ := by omega
  have hj_L : j < L.length := by omega
  rw [List.getElem_take] at huM
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_L, hj_L, huM⟩
  have hle : i₀ ≤ j := S.min'_le j hjS
  omega

lemma altChain_to_dirPath {H : BipGraph U W} {pm : U ≃ W} {s t : U} {L : List U}
    (hL : AltChain H pm s (pm t) L) (hst : s ≠ t) (hsL : s ∉ L) (htL : t ∉ L) :
    ∃ P : DirPath H pm, P.head = s ∧ P.last = t ∧ 2 ≤ P.verts.length ∧
      P.verts.tail.dropLast = L := by
  let vs : List U := s :: (L ++ [t])
  have hne : vs ≠ [] := List.cons_ne_nil _ _
  have hnd : vs.Nodup := by
    rw [List.nodup_cons]
    refine ⟨fun h ↦ ?_, ?_⟩
    · rcases List.mem_append.mp h with h1 | h1
      · exact hsL h1
      · exact hst (List.mem_singleton.mp h1)
    · rw [List.nodup_append]
      refine ⟨hL.nodup, List.nodup_singleton t, fun u hu v hv huv ↦ ?_⟩
      subst huv; exact htL (List.mem_singleton.mp hv ▸ hu)
  have hlen : vs.length = L.length + 2 := by simp [vs]
  have hstep : ∀ i (hi : i + 1 < vs.length), H.adj (vs[i]'(Nat.lt_of_succ_lt hi)) (pm (vs[i + 1]'hi)) := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      dsimp only [vs]
      rw [List.getElem_cons_zero, List.getElem_cons_succ]
      by_cases hL0 : L.length = 0
      · have hLnil : L = [] := List.eq_nil_of_length_eq_zero hL0
        subst hLnil; simp only [List.nil_append, List.getElem_singleton]; exact hL.empty_adj rfl
      · have hpos : 0 < L.length := by omega
        rw [List.getElem_append_left hpos]; exact hL.head_adj hpos
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      dsimp only [vs]
      rw [List.getElem_cons_succ, List.getElem_cons_succ]
      by_cases hlast : j + 1 < L.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hlast]
        exact hL.mid_adj j hlast
      · have hpos : 0 < L.length := by omega
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hz : j + 1 - L.length = 0 := by omega
        simp only [hz, List.getElem_singleton]
        have hl := hL.last_adj hpos
        have heq : j = L.length - 1 := by omega
        simpa [heq] using hl
  refine ⟨⟨vs, hne, hnd, hstep⟩, rfl, ?_, by change 2 ≤ vs.length; omega, ?_⟩
  · change vs.getLast hne = t; simp [vs]
  · change (L ++ [t]).dropLast = L; simp [List.dropLast_append_of_ne_nil]

lemma fourFan_lemma31_step0 {H : BipGraph U W} (hbr : H.IsBrace) {x : U} {y : W}
    (K : WellFittedFourFan H x y) :
    ∃ (K' : WellFittedFourFan H x y) (t0 : U) (Q0 : List U),
      K'.pm = K.pm ∧ K'.P1 = K.P1 ∧ K'.P2 = K.P2 ∧ K'.P3 = K.P3 ∧
      (∀ i : Fin 4, K'.firstW i = K.firstW i) ∧ (∀ i : Fin 4, K'.lastU i = K.lastU i) ∧
      (t0 ∈ K.P1 ∨ t0 ∈ K.P2 ∨ t0 ∈ K.P3) ∧
      AltChain H K.pm (K.pm.symm y) (K.pm t0) Q0 ∧
      (∀ u ∈ Q0, u ≠ x ∧ u ≠ K.pm.symm y) ∧
      (∀ u ∈ Q0, u ∉ K'.P0) ∧ (∀ u ∈ Q0, u ∉ K.P1) ∧
      (∀ u ∈ Q0, u ∉ K.P2) ∧ (∀ u ∈ Q0, u ∉ K.P3) := by
  classical
  have hsy_ne_x : K.pm.symm y ≠ x := fun h ↦ K.hxy ((congrArg K.pm h.symm).trans (K.pm.apply_symm_apply y))
  let T : Finset U := (x :: (K.P1 ++ K.P2 ++ K.P3)).toFinset
  have hT2 : 2 ≤ T.card := by
    have hxT : x ∈ T := by simp [T]
    have h1T : K.P1.head K.hP1_ne ∈ T := by simp [T, List.head_mem K.hP1_ne]
    have hne : x ≠ K.P1.head K.hP1_ne := fun h ↦ (K.hP1_av (K.P1.head K.hP1_ne) (List.head_mem K.hP1_ne)).1 h.symm
    exact Finset.one_lt_card.mpr ⟨x, hxT, K.P1.head K.hP1_ne, h1T, hne⟩
  have hsyT : K.pm.symm y ∉ T := by
    simp only [T, List.mem_toFinset, List.mem_cons, List.mem_append, not_or]
    exact ⟨hsy_ne_x, ⟨⟨fun h ↦ (K.hP1_av _ h).2 rfl, fun h ↦ (K.hP2_av _ h).2 rfl⟩, fun h ↦ (K.hP3_av _ h).2 rfl⟩⟩
  obtain ⟨P, hP_hd, hP_lt, hP_len, hP_int_eq⟩ := altChain_to_dirPath K.hP0 hsy_ne_x
    (fun h ↦ (K.hP0_av _ h).2 rfl) (fun h ↦ (K.hP0_av x h).1 rfl)
  have hP_lt_T : P.last ∈ T := by rw [hP_lt]; simp [T]
  have hP_int : ∀ u ∈ P.verts.tail.dropLast, u ≠ K.pm.symm y ∧ u ∉ T := by
    intro u hu; rw [hP_int_eq] at hu
    refine ⟨(K.hP0_av u hu).2, ?_⟩
    simp only [T, List.mem_toFinset, List.mem_cons, List.mem_append, not_or]
    exact ⟨(K.hP0_av u hu).1, ⟨⟨K.h01 u hu, K.h02 u hu⟩, K.h03 u hu⟩⟩
  obtain ⟨Q, R, hQ_hd, hR_hd, hQ_lt, hR_lt, hR_ne, hQ_len, hR_len, hQR, hQ_int, hR_int⟩ :=
    mccuaig_lemma30b hbr K.pm K.hpm (K.pm.symm y) T hT2 hsyT P hP_hd hP_lt_T hP_len hP_int
  let P0' := Q.verts.tail.dropLast
  let Q0 := R.verts.tail.dropLast
  have hQ_lt_x : Q.last = x := hQ_lt.trans hP_lt
  have hP0' : AltChain H K.pm (K.pm.symm y) (K.pm x) P0' := by
    have := dirPath_to_altChain Q hQ_len; rwa [hQ_hd, hQ_lt_x] at this
  have hQ0 : AltChain H K.pm (K.pm.symm y) (K.pm R.last) Q0 := by
    have := dirPath_to_altChain R hR_len; rwa [hR_hd] at this
  have hP0'_av : ∀ u ∈ P0', u ≠ x ∧ u ≠ K.pm.symm y := fun u hu ↦
    ⟨fun h ↦ (hQ_int u hu).2 (by simp [T, h]), (hQ_int u hu).1⟩
  have hP0'_1 : ∀ u ∈ P0', u ∉ K.P1 := fun u hu h ↦ (hQ_int u hu).2 (by simp [T, h])
  have hP0'_2 : ∀ u ∈ P0', u ∉ K.P2 := fun u hu h ↦ (hQ_int u hu).2 (by simp [T, h])
  have hP0'_3 : ∀ u ∈ P0', u ∉ K.P3 := fun u hu h ↦ (hQ_int u hu).2 (by simp [T, h])
  let K' : WellFittedFourFan H x y := {
    pm := K.pm, hpm := K.hpm, hxy := K.hxy,
    P0 := P0', P1 := K.P1, P2 := K.P2, P3 := K.P3,
    hP0 := hP0', hP1 := K.hP1, hP2 := K.hP2, hP3 := K.hP3,
    hP1_ne := K.hP1_ne, hP2_ne := K.hP2_ne, hP3_ne := K.hP3_ne,
    hP0_av := hP0'_av, hP1_av := K.hP1_av, hP2_av := K.hP2_av, hP3_av := K.hP3_av,
    h01 := hP0'_1, h02 := hP0'_2, h03 := hP0'_3,
    h12 := K.h12, h13 := K.h13, h23 := K.h23 }
  have hR_lt' : R.last ∈ K.P1 ∨ R.last ∈ K.P2 ∨ R.last ∈ K.P3 := by
    simp only [T, List.mem_toFinset, List.mem_cons, List.mem_append] at hR_lt
    rcases hR_lt with h | (h | h) | h
    · exact absurd (h.trans hP_lt.symm) hR_ne
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  refine ⟨K', R.last, Q0, rfl, rfl, rfl, rfl, fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl, hR_lt', hQ0, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun u hu ↦ ⟨fun h ↦ (hR_int u hu).2 (by simp [T, h]), (hR_int u hu).1⟩
  · exact fun u hu h0 ↦ hQR u (List.dropLast_subset _ h0) (List.dropLast_subset _ hu)
  · exact fun u hu h ↦ (hR_int u hu).2 (by simp [T, h])
  · exact fun u hu h ↦ (hR_int u hu).2 (by simp [T, h])
  · exact fun u hu h ↦ (hR_int u hu).2 (by simp [T, h])

/-- Helper: split a nonempty path `P : AltChain H pm x y P` at `t ∈ P` into
`A : AltChain G pmG uStart (pm t).1.1` and `M : MatchedChain G pmG (P.getLast).1.1 (pm t).1.1`
disjoint from each other, with all elements in `(P.map (·.1.1)) \ {(P.getLast).1.1}`. -/
lemma split_P_for_H34e
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (pm : ({u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) ≃ ({w : {w : W // w ≠ w₀} // w ≠ w₂}))
    (pmG : U ≃ W)
    (hpmG_int : ∀ u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩},
      u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ →
      u ≠ pm.symm ⟨w₁, hdegU.1⟩ → pmG u.1.1 = (pm u).1.1)
    (uStart : U) (P : List {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) (hP_ne : P ≠ [])
    (hP : AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) pm
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩ P)
    (hP_av : ∀ u ∈ P, u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧
      u ≠ pm.symm ⟨w₁, hdegU.1⟩)
    (hPx : G.adj uStart (pm (P.head hP_ne)).1.1)
    (t : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) (ht : t ∈ P) :
    ∃ (A M : List U),
      AltChain G pmG uStart (pm t).1.1 A ∧
      MatchedChain G pmG (P.getLast hP_ne).1.1 (pm t).1.1 M ∧
      (∀ u ∈ A, ∃ v ∈ P, v ≠ P.getLast hP_ne ∧ u = v.1.1) ∧
      (∀ u ∈ M, ∃ v ∈ P, v ≠ P.getLast hP_ne ∧ u = v.1.1) ∧
      (∀ u ∈ A, u ∉ M) := by
  classical
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  have hinj : Function.Injective (fun u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ u.1.1) :=
    fun a b h ↦ Subtype.ext (Subtype.ext h)
  have hty : pm t ≠ y := fun h ↦ (hP_av t ht).2 (pm.injective (by rwa [pm.apply_symm_apply]))
  obtain ⟨P_lo, P_hi, hPlo, hPhi, hlo_sub, hhi_sub, ht_not_lo, ht_not_hi, hdisj_lh, hlo_hd0, hlo_hd, hhi_lt0, hhi_lt⟩ :=
    altChain_split_exists hP hP_ne ht
  have hlo_ne_last : ∀ u ∈ P_lo, u ≠ P.getLast hP_ne := fun u hu heq ↦ by
    by_cases hhi0 : P_hi = []
    · rw [← hhi_lt0 hhi0] at heq; exact ht_not_lo (heq ▸ hu)
    · have hpos : 0 < P_hi.length := List.length_pos_of_ne_nil hhi0
      have := hhi_lt hpos; rw [← this] at heq
      exact hdisj_lh u hu (heq ▸ List.getElem_mem (by omega))
  -- Build A := P_lo.map (·.1.1)
  have hA : AltChain G pmG uStart (pm t).1.1 (P_lo.map fun u ↦ u.1.1) := by
    refine ⟨hPlo.nodup.map hinj, ?_, ?_, ?_, ?_⟩
    · intro hlen; rw [List.length_map] at hlen
      have hnil : P_lo = [] := List.eq_nil_of_length_eq_zero hlen
      rw [hlo_hd0 hnil]; exact hPx
    · intro hpos; rw [List.length_map] at hpos
      rw [List.getElem_map, hpmG_int _ (hP_av _ (hlo_sub _ (List.getElem_mem hpos))).1 (hP_av _ (hlo_sub _ (List.getElem_mem hpos))).2]
      rw [hlo_hd hpos]; exact hPx
    · intro k hk; rw [List.length_map] at hk
      rw [List.getElem_map, List.getElem_map, hpmG_int _ (hP_av _ (hlo_sub _ (List.getElem_mem hk))).1 (hP_av _ (hlo_sub _ (List.getElem_mem hk))).2]
      have hne_y : pm (P_lo[k + 1]'hk) ≠ y := fun h ↦ (hP_av _ (hlo_sub _ (List.getElem_mem hk))).2 (pm.injective (by rwa [pm.apply_symm_apply]))
      exact bicBoth_adj_inner (hPlo.mid_adj k hk) (hP_av _ (hlo_sub _ (List.getElem_mem (by omega)))).1 hne_y
    · intro hpos; rw [List.length_map] at hpos
      simp only [List.length_map, List.getElem_map]
      exact bicBoth_adj_inner (hPlo.last_adj hpos) (hP_av _ (hlo_sub _ (List.getElem_mem (by omega)))).1 hty
  -- Build M depending on whether P_hi = [] (i.e. t = P.getLast)
  by_cases hhi0 : P_hi = []
  · have ht_last : t = P.getLast hP_ne := hhi_lt0 hhi0
    have hM : MatchedChain G pmG (P.getLast hP_ne).1.1 (pm t).1.1 [] := by
      refine ⟨List.nodup_nil, fun _ ↦ ?_, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      rw [← ht_last, hpmG_int t (hP_av t ht).1 (hP_av t ht).2]
    exact ⟨P_lo.map (·.1.1), [], hA, hM,
      fun u hu ↦ by obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu; exact ⟨v, hlo_sub v hv, hlo_ne_last v hv, rfl⟩,
      fun _ h ↦ by simp at h, fun _ _ h ↦ by simp at h⟩
  · have hhi_pos : 0 < P_hi.length := List.length_pos_of_ne_nil hhi0
    have hlast_eq : P_hi[P_hi.length - 1]'(by omega) = P.getLast hP_ne := hhi_lt hhi_pos
    have ht_ne_last : t ≠ P.getLast hP_ne := fun h ↦ ht_not_hi (h ▸ hlast_eq ▸ List.getElem_mem (by omega))
    -- Lift P_hi.dropLast to AltChain G pmG t.1.1 (pm (P.getLast hP_ne)).1.1
    let D := P_hi.dropLast
    have hD_len : D.length = P_hi.length - 1 := List.length_dropLast
    have hD_sub : ∀ u ∈ D, u ∈ P_hi := fun u hu ↦ List.dropLast_subset _ hu
    have hD_ne_last : ∀ u ∈ D, u ≠ P.getLast hP_ne := fun u hu heq ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
      rw [List.getElem_dropLast] at heq
      have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hPhi.nodup)
        (a₁ := ⟨i, by omega⟩) (a₂ := ⟨P_hi.length - 1, by omega⟩) (heq.trans hlast_eq.symm))
      dsimp at this; omega
    have hD_alt : AltChain G pmG t.1.1 (pm (P.getLast hP_ne)).1.1 (D.map fun u ↦ u.1.1) := by
      have hly : pm (P.getLast hP_ne) ≠ y := fun h ↦ (hP_av _ (List.getLast_mem hP_ne)).2 (pm.injective (by rwa [pm.apply_symm_apply]))
      refine ⟨(hPhi.nodup.sublist (List.dropLast_sublist _)).map hinj, ?_, ?_, ?_, ?_⟩
      · intro hlen; rw [List.length_map] at hlen
        have hlen1 : P_hi.length = 1 := by omega
        have h0 := hPhi.head_adj hhi_pos
        have heq0 : P_hi[0]'hhi_pos = P.getLast hP_ne := by rw [← hlast_eq]; congr 1; omega
        rw [heq0] at h0; exact bicBoth_adj_inner h0 (hP_av t ht).1 hly
      · intro hpos; rw [List.length_map] at hpos
        rw [List.getElem_map, hpmG_int _ (hP_av _ (hhi_sub _ (hD_sub _ (List.getElem_mem hpos)))).1 (hP_av _ (hhi_sub _ (hD_sub _ (List.getElem_mem hpos)))).2]
        have hne_y : pm (D[0]'hpos) ≠ y := fun h ↦ (hP_av _ (hhi_sub _ (hD_sub _ (List.getElem_mem hpos)))).2 (pm.injective (by rwa [pm.apply_symm_apply]))
        have h0 := hPhi.head_adj hhi_pos
        have heq0 : D[0]'hpos = P_hi[0]'hhi_pos := List.getElem_dropLast hpos
        rw [heq0] at hne_y ⊢; exact bicBoth_adj_inner h0 (hP_av t ht).1 hne_y
      · intro k hk; rw [List.length_map] at hk
        rw [List.getElem_map, List.getElem_map, hpmG_int _ (hP_av _ (hhi_sub _ (hD_sub _ (List.getElem_mem hk)))).1 (hP_av _ (hhi_sub _ (hD_sub _ (List.getElem_mem hk)))).2]
        have hne_y : pm (D[k + 1]'hk) ≠ y := fun h ↦ (hP_av _ (hhi_sub _ (hD_sub _ (List.getElem_mem hk)))).2 (pm.injective (by rwa [pm.apply_symm_apply]))
        have hm := hPhi.mid_adj k (by omega)
        have heq1 : D[k]'(by omega) = P_hi[k]'(by omega) := List.getElem_dropLast (by change k < D.length; omega)
        have heq2 : D[k + 1]'hk = P_hi[k + 1]'(by omega) := List.getElem_dropLast hk
        rw [heq2] at hne_y; rw [heq1, heq2]
        exact bicBoth_adj_inner hm (hP_av _ (hhi_sub _ (List.getElem_mem (by omega)))).1 hne_y
      · intro hpos; rw [List.length_map] at hpos
        simp only [List.length_map, List.getElem_map]
        have hm := hPhi.mid_adj (D.length - 1) (by omega)
        have heq1 : D[D.length - 1]'(by omega) = P_hi[D.length - 1]'(by omega) := List.getElem_dropLast (by change D.length - 1 < D.length; omega)
        have heq2 : P_hi[D.length - 1 + 1]'(by omega) = P.getLast hP_ne := by rw [← hlast_eq]; congr 1; omega
        rw [heq2] at hm; rw [heq1]
        exact bicBoth_adj_inner hm (hP_av _ (hhi_sub _ (List.getElem_mem (by omega)))).1 hly
    have ht_not_D : t.1.1 ∉ D.map (fun u ↦ u.1.1) := fun h ↦ by
      obtain ⟨v, hv, heq⟩ := List.mem_map.mp h
      exact ht_not_hi (hinj heq ▸ hD_sub v hv)
    have hM := altChain_to_matchedChain_rev hD_alt
      (hpmG_int _ (hP_av _ (List.getLast_mem hP_ne)).1 (hP_av _ (List.getLast_mem hP_ne)).2)
      (hpmG_int t (hP_av t ht).1 (hP_av t ht).2) ht_not_D
    refine ⟨P_lo.map (·.1.1), (D.map (·.1.1)).reverse ++ [t.1.1], hA, hM, ?_, ?_, ?_⟩
    · intro u hu; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu; exact ⟨v, hlo_sub v hv, hlo_ne_last v hv, rfl⟩
    · intro u hu
      rcases List.mem_append.mp hu with h1 | h1
      · rw [List.mem_reverse] at h1; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h1
        exact ⟨v, hhi_sub v (hD_sub v hv), hD_ne_last v hv, rfl⟩
      · rw [List.mem_singleton.mp h1]; exact ⟨t, ht, ht_ne_last, rfl⟩
    · intro u hu1 hu2
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu1
      rcases List.mem_append.mp hu2 with h1 | h1
      · rw [List.mem_reverse] at h1; obtain ⟨w, hw, heq⟩ := List.mem_map.mp h1
        exact hdisj_lh v hv (hinj heq ▸ hD_sub w hw)
      · exact ht_not_lo (hinj (List.mem_singleton.mp h1) ▸ hv)

theorem hasMatchingMinor_heawood_of_H34e_H
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (uA uB : U) (huAB : (uA = u₁ ∧ uB = u₂) ∨ (uA = u₂ ∧ uB = u₁))
    (wA wB : W) (hwAB : (wA = w₁.1 ∧ wB = w₂.1) ∨ (wA = w₂.1 ∧ wB = w₁.1))
    (K : WellFittedFourFan (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂)
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩)
    (h0x : G.adj uB (K.firstW 0).1.1) (h0y : G.adj (K.lastU 0).1.1 wB)
    (h1x : G.adj uA (K.firstW 1).1.1) (h1y : G.adj (K.lastU 1).1.1 wA)
    (h2x : G.adj uB (K.firstW 2).1.1) (h2y : G.adj (K.lastU 2).1.1 wB)
    (h3x : G.adj uA (K.firstW 3).1.1) (h3y : G.adj (K.lastU 3).1.1 wA)
    (t0 t1 t2 t3 : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
    (ht0 : t0 ∈ K.P1) (ht1 : t1 ∈ K.P2) (ht2 : t2 ∈ K.P3)
    (ht3 : t3 = ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∨ t3 ∈ K.P0)
    (Q0 Q1 Q2 Q3 : List {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
    (hQ0 : AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) K.pm (K.lastU 0) (K.pm t0) Q0)
    (hQ1 : AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) K.pm (K.lastU 1) (K.pm t1) Q1)
    (hQ2 : AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) K.pm (K.lastU 2) (K.pm t2) Q2)
    (hQ3 : AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) K.pm (K.lastU 3) (K.pm t3) Q3)
    (hQ_av : ∀ Q ∈ ([Q0, Q1, Q2, Q3] : List _), ∀ u ∈ Q,
      u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧
      u ≠ K.pm.symm ⟨w₁, hdegU.1⟩ ∧ u ∉ K.P0 ∧ u ∉ K.P1 ∧ u ∉ K.P2 ∧ u ∉ K.P3)
    (hQ_disj : ∀ (p q : Fin 4), p ≠ q → ∀ u ∈ (![Q0, Q1, Q2, Q3] : Fin 4 → List _) p,
      u ∉ (![Q0, Q1, Q2, Q3] : Fin 4 → List _) q) :
    HasMatchingMinor HeawoodGraph.toBipGraph G := by
  classical
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  have hinj : Function.Injective (fun u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} ↦ u.1.1) :=
    fun a b h ↦ Subtype.ext (Subtype.ext h)
  have hu01 : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
  have hu12 : u₁ ≠ u₂ := hdegW.1
  have hw12 : w₁.1 ≠ w₂.1 := fun h ↦ hdegU.1 (Subtype.ext h)
  have hw0A : w₀ ≠ wA := by rcases hwAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact w₁.2.symm; exact w₂.2.symm
  have hw0B : w₀ ≠ wB := by rcases hwAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact w₂.2.symm; exact w₁.2.symm
  have hwAB_ne : wA ≠ wB := by rcases hwAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hw12; exact hw12.symm
  have hu0A : u₀ ≠ uA := by rcases huAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu01; exact hu₀
  have hu0B : u₀ ≠ uB := by rcases huAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu₀; exact hu01
  have huAB_ne : uA ≠ uB := by rcases huAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu12; exact hu12.symm
  have hadj10 : G.adj u₁ w₀ := ((hdegW.2 u₁).mpr (Or.inl rfl)).1
  have hadj20 : G.adj u₂ w₀ := ((hdegW.2 u₂).mpr (Or.inr rfl)).1
  have hadj01 : G.adj u₀ w₁.1 := by
    have h := (hdegU.2 w₁).mpr (Or.inl rfl)
    simp only [bicontractW, deleteEdge, hu01] at h; exact h.1
  have hadj02 : G.adj u₀ w₂.1 := by
    have h := (hdegU.2 w₂).mpr (Or.inr rfl)
    simp only [bicontractW, deleteEdge, hu01] at h; exact h.1
  have hadj0A : G.adj u₀ wA := by rcases hwAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hadj01; exact hadj02
  have hadj0B : G.adj u₀ wB := by rcases hwAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hadj02; exact hadj01
  have hadjB0 : G.adj uB w₀ := by rcases huAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hadj20; exact hadj10
  have hadjA0 : G.adj uA w₀ := by rcases huAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hadj10; exact hadj20
  obtain ⟨pmG, hpmG_u0, hpmG_uA, hpmG_uB, hpmG_sy, hpmG_int⟩ :=
    liftPM_bicBoth_gen_spec hdegW hdegU K.pm K.hxy uA uB huAB wB wA (hwAB.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) (fun h ↦ Or.inl ⟨h.2, h.1⟩))
  have hpmG : ∀ u : U, G.adj u (pmG u) := by
    intro u
    by_cases h0 : u = u₀; · subst h0; rw [hpmG_u0]; exact hadj0A
    by_cases hA : u = uA; · subst hA; rw [hpmG_uA]; exact hadjA0
    by_cases hB : u = uB; · subst hB; rw [hpmG_uB]; exact h0x
    have hu2 : u ≠ u₂ := by rcases huAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hu1 : u ≠ u₁ := by rcases huAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    let uH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u, hu2⟩, fun h ↦ h0 (congrArg Subtype.val h)⟩
    have huH_ne_x : uH ≠ x := fun h ↦ hu1 (congrArg (fun z ↦ z.1.1) h)
    by_cases hsy : uH = K.pm.symm y
    · have : u = (K.pm.symm y).1.1 := congrArg (fun z ↦ z.1.1) hsy
      rw [this, hpmG_sy]; exact h0y
    · rw [show u = uH.1.1 from rfl, hpmG_int uH huH_ne_x hsy]
      have hne_y : K.pm uH ≠ y := fun h ↦ hsy (K.pm.injective (by rwa [K.pm.apply_symm_apply]))
      exact bicBoth_adj_inner (K.hpm uH) huH_ne_x hne_y
  have hne_u0AB : ∀ u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}, u ≠ x → u.1.1 ≠ u₀ ∧ u.1.1 ≠ uA ∧ u.1.1 ≠ uB := by
    intro u hux
    have h0 : u.1.1 ≠ u₀ := fun h ↦ u.2 (Subtype.ext h)
    have h1 : u.1.1 ≠ u₁ := fun h ↦ hux (Subtype.ext (Subtype.ext h))
    have h2 : u.1.1 ≠ u₂ := u.1.2
    rcases huAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨h0, by assumption, by assumption⟩
  have hne_w0AB : ∀ w : {w : {w : W // w ≠ w₀} // w ≠ w₂}, w ≠ y → w.1.1 ≠ w₀ ∧ w.1.1 ≠ wA ∧ w.1.1 ≠ wB := by
    intro w hwy
    have h0 : w.1.1 ≠ w₀ := w.1.2
    have h1 : w.1.1 ≠ w₁.1 := fun h ↦ hwy (Subtype.ext (Subtype.ext h))
    have h2 : w.1.1 ≠ w₂.1 := fun h ↦ w.2 (Subtype.ext h)
    rcases hwAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨h0, by assumption, by assumption⟩
  have hlift_alt : ∀ {s t : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}} {L : List _}
      (hL : AltChain H K.pm s (K.pm t) L),
      s ≠ x → t ≠ K.pm.symm y → (∀ u ∈ L, u ≠ x ∧ u ≠ K.pm.symm y) →
      AltChain G pmG s.1.1 (K.pm t).1.1 (L.map fun u ↦ u.1.1) := by
    intro s t L hL hsx htsy hLav
    have hty : K.pm t ≠ y := fun h ↦ htsy (K.pm.injective (by rwa [K.pm.apply_symm_apply]))
    refine ⟨hL.nodup.map hinj, ?_, ?_, ?_, ?_⟩
    · intro hlen; rw [List.length_map] at hlen; exact bicBoth_adj_inner (hL.empty_adj hlen) hsx hty
    · intro hpos; rw [List.length_map] at hpos
      rw [List.getElem_map, hpmG_int _ (hLav _ (List.getElem_mem hpos)).1 (hLav _ (List.getElem_mem hpos)).2]
      have hne_y : K.pm (L[0]'hpos) ≠ y := fun h ↦ (hLav _ (List.getElem_mem hpos)).2 (K.pm.injective (by rwa [K.pm.apply_symm_apply]))
      exact bicBoth_adj_inner (hL.head_adj hpos) hsx hne_y
    · intro k hk; rw [List.length_map] at hk
      rw [List.getElem_map, List.getElem_map, hpmG_int _ (hLav _ (List.getElem_mem hk)).1 (hLav _ (List.getElem_mem hk)).2]
      have hne_y : K.pm (L[k + 1]'hk) ≠ y := fun h ↦ (hLav _ (List.getElem_mem hk)).2 (K.pm.injective (by rwa [K.pm.apply_symm_apply]))
      exact bicBoth_adj_inner (hL.mid_adj k hk) (hLav _ (List.getElem_mem (by omega))).1 hne_y
    · intro hpos; rw [List.length_map] at hpos
      simp only [List.length_map, List.getElem_map]
      exact bicBoth_adj_inner (hL.last_adj hpos) (hLav _ (List.getElem_mem (by omega))).1 hty
  -- Split P1, P2, P3 via split_P_for_H34e
  obtain ⟨A1, M1, hA1, hM1, hA1_sub, hM1_sub, hAM1⟩ :=
    split_P_for_H34e hdegW hdegU K.pm pmG hpmG_int uA K.P1 K.hP1_ne K.hP1 K.hP1_av h1x t0 ht0
  obtain ⟨A2, M2, hA2, hM2, hA2_sub, hM2_sub, hAM2⟩ :=
    split_P_for_H34e hdegW hdegU K.pm pmG hpmG_int uB K.P2 K.hP2_ne K.hP2 K.hP2_av h2x t1 ht1
  obtain ⟨A3, M3, hA3, hM3, hA3_sub, hM3_sub, hAM3⟩ :=
    split_P_for_H34e hdegW hdegU K.pm pmG hpmG_int uA K.P3 K.hP3_ne K.hP3 K.hP3_av h3x t2 ht2
  -- Split P0 at t3 (either t3 = x or t3 ∈ K.P0)
  have hAM0_ex : ∃ (A0 M0 : List U),
      AltChain G pmG (K.pm.symm y).1.1 (K.pm t3).1.1 A0 ∧
      MatchedChain G pmG uB (K.pm t3).1.1 M0 ∧
      (∀ u ∈ A0, ∃ v ∈ K.P0, u = v.1.1) ∧
      (∀ u ∈ M0, ∃ v ∈ K.P0, u = v.1.1) ∧
      (∀ u ∈ A0, u ∉ M0) := by
    have hsy_ne_x : K.pm.symm y ≠ x := fun h ↦ K.hxy ((congrArg K.pm h.symm).trans (K.pm.apply_symm_apply y))
    rcases ht3 with rfl | ht3_0
    · refine ⟨K.P0.map (·.1.1), [], hlift_alt K.hP0 hsy_ne_x hsy_ne_x.symm K.hP0_av, ?_, ?_, fun _ h ↦ by simp at h, fun _ _ h ↦ by simp at h⟩
      · exact ⟨List.nodup_nil, fun _ ↦ hpmG_uB, fun h ↦ by simp at h, fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      · intro u hu; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu; exact ⟨v, hv, rfl⟩
    · obtain ⟨P0_lo, P0_hi, hP0lo, hP0hi, hlo_sub, hhi_sub, ht3_not_lo, ht3_not_hi, hdisj0, _, _, _, _⟩ :=
        altChain_split_exists K.hP0 (List.ne_nil_of_mem ht3_0) ht3_0
      have hA0 := hlift_alt hP0lo hsy_ne_x (K.hP0_av t3 ht3_0).2 (fun u hu ↦ K.hP0_av u (hlo_sub u hu))
      have hP0hi_G := hlift_alt hP0hi (K.hP0_av t3 ht3_0).1 hsy_ne_x.symm (fun u hu ↦ K.hP0_av u (hhi_sub u hu))
      have ht3_not_hiG : t3.1.1 ∉ P0_hi.map (fun u ↦ u.1.1) := fun h ↦ by
        obtain ⟨v, hv, heq⟩ := List.mem_map.mp h; exact ht3_not_hi (hinj heq ▸ hv)
      have hM0 := altChain_to_matchedChain_rev hP0hi_G hpmG_uB (hpmG_int t3 (K.hP0_av t3 ht3_0).1 (K.hP0_av t3 ht3_0).2) ht3_not_hiG
      refine ⟨P0_lo.map (·.1.1), (P0_hi.map (·.1.1)).reverse ++ [t3.1.1], hA0, hM0, ?_, ?_, ?_⟩
      · intro u hu; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu; exact ⟨v, hlo_sub v hv, rfl⟩
      · intro u hu
        rcases List.mem_append.mp hu with h1 | h1
        · rw [List.mem_reverse] at h1; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h1; exact ⟨v, hhi_sub v hv, rfl⟩
        · rw [List.mem_singleton.mp h1]; exact ⟨t3, ht3_0, rfl⟩
      · intro u hu1 hu2
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu1
        rcases List.mem_append.mp hu2 with h1 | h1
        · rw [List.mem_reverse] at h1; obtain ⟨w, hw, heq⟩ := List.mem_map.mp h1; exact hdisj0 v hv (hinj heq ▸ hw)
        · exact ht3_not_lo (hinj (List.mem_singleton.mp h1).symm ▸ hv)
  obtain ⟨A0, M0, hA0, hM0, hA0_sub, hM0_sub, hAM0⟩ := hAM0_ex
  -- Lift Q0, Q1, Q2, Q3
  have hsy_ne_x : K.pm.symm y ≠ x := fun h ↦ K.hxy ((congrArg K.pm h.symm).trans (K.pm.apply_symm_apply y))
  have ht3_ne_sy : t3 ≠ K.pm.symm y := by
    rcases ht3 with rfl | h0; exact hsy_ne_x.symm; exact (K.hP0_av t3 h0).2
  have hQ0G := hlift_alt hQ0 hsy_ne_x (K.hP1_av t0 ht0).2 (fun u hu ↦ ⟨(hQ_av Q0 (by simp) u hu).1, (hQ_av Q0 (by simp) u hu).2.1⟩)
  have hQ1G := hlift_alt hQ1 (K.hP1_av _ (List.getLast_mem K.hP1_ne)).1 (K.hP2_av t1 ht1).2 (fun u hu ↦ ⟨(hQ_av Q1 (by simp) u hu).1, (hQ_av Q1 (by simp) u hu).2.1⟩)
  have hQ2G := hlift_alt hQ2 (K.hP2_av _ (List.getLast_mem K.hP2_ne)).1 (K.hP3_av t2 ht2).2 (fun u hu ↦ ⟨(hQ_av Q2 (by simp) u hu).1, (hQ_av Q2 (by simp) u hu).2.1⟩)
  have hQ3G := hlift_alt hQ3 (K.hP3_av _ (List.getLast_mem K.hP3_ne)).1 ht3_ne_sy (fun u hu ↦ ⟨(hQ_av Q3 (by simp) u hu).1, (hQ_av Q3 (by simp) u hu).2.1⟩)
  -- Injectivity of fU and fW
  have hfU_inj : Function.Injective (![u₀, (K.lastU 0).1.1, uB, uA, (K.lastU 1).1.1, (K.lastU 2).1.1, (K.lastU 3).1.1] : Fin 7 → U) := by
    intro i j hij
    have ha0_ne := hne_u0AB (K.lastU 0) hsy_ne_x
    have ha1_ne := hne_u0AB (K.lastU 1) (K.hP1_av _ (List.getLast_mem K.hP1_ne)).1
    have ha2_ne := hne_u0AB (K.lastU 2) (K.hP2_av _ (List.getLast_mem K.hP2_ne)).1
    have ha3_ne := hne_u0AB (K.lastU 3) (K.hP3_av _ (List.getLast_mem K.hP3_ne)).1
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    all_goals first
      | exact absurd hij.symm ha0_ne.1 | exact absurd hij ha0_ne.1
      | exact absurd hij.symm ha0_ne.2.1 | exact absurd hij ha0_ne.2.1
      | exact absurd hij.symm ha0_ne.2.2 | exact absurd hij ha0_ne.2.2
      | exact absurd hij.symm ha1_ne.1 | exact absurd hij ha1_ne.1
      | exact absurd hij.symm ha1_ne.2.1 | exact absurd hij ha1_ne.2.1
      | exact absurd hij.symm ha1_ne.2.2 | exact absurd hij ha1_ne.2.2
      | exact absurd hij.symm ha2_ne.1 | exact absurd hij ha2_ne.1
      | exact absurd hij.symm ha2_ne.2.1 | exact absurd hij ha2_ne.2.1
      | exact absurd hij.symm ha2_ne.2.2 | exact absurd hij ha2_ne.2.2
      | exact absurd hij.symm ha3_ne.1 | exact absurd hij ha3_ne.1
      | exact absurd hij.symm ha3_ne.2.1 | exact absurd hij ha3_ne.2.1
      | exact absurd hij.symm ha3_ne.2.2 | exact absurd hij ha3_ne.2.2
      | exact absurd hij hu0A | exact absurd hij.symm hu0A
      | exact absurd hij hu0B | exact absurd hij.symm hu0B
      | exact absurd hij huAB_ne | exact absurd hij.symm huAB_ne
      | exact (by decide : _ ≠ _) (K.lastU_inj (hinj hij))
  have hfW_inj : Function.Injective (![wA, wB, (K.pm t3).1.1, w₀, (K.pm t0).1.1, (K.pm t1).1.1, (K.pm t2).1.1] : Fin 7 → W) := by
    intro i j hij
    have hinjW : Function.Injective (fun w : {w : {w : W // w ≠ w₀} // w ≠ w₂} ↦ w.1.1) := fun a b h ↦ Subtype.ext (Subtype.ext h)
    have ht0y : K.pm t0 ≠ y := fun h ↦ (K.hP1_av t0 ht0).2 (K.pm.injective (by rwa [K.pm.apply_symm_apply]))
    have ht1y : K.pm t1 ≠ y := fun h ↦ (K.hP2_av t1 ht1).2 (K.pm.injective (by rwa [K.pm.apply_symm_apply]))
    have ht2y : K.pm t2 ≠ y := fun h ↦ (K.hP3_av t2 ht2).2 (K.pm.injective (by rwa [K.pm.apply_symm_apply]))
    have ht3y : K.pm t3 ≠ y := fun h ↦ ht3_ne_sy (K.pm.injective (by rwa [K.pm.apply_symm_apply]))
    have hb0_ne := hne_w0AB (K.pm t3) ht3y
    have hb1_ne := hne_w0AB (K.pm t0) ht0y
    have hb2_ne := hne_w0AB (K.pm t1) ht1y
    have hb3_ne := hne_w0AB (K.pm t2) ht2y
    have ht03 : t3 ≠ t0 := fun h ↦ ht3.elim (fun htx ↦ (K.hP1_av t0 ht0).1 (h.symm.trans htx)) (fun h0 ↦ K.h01 _ h0 (h ▸ ht0))
    have ht13 : t3 ≠ t1 := fun h ↦ ht3.elim (fun htx ↦ (K.hP2_av t1 ht1).1 (h.symm.trans htx)) (fun h0 ↦ K.h02 _ h0 (h ▸ ht1))
    have ht23 : t3 ≠ t2 := fun h ↦ ht3.elim (fun htx ↦ (K.hP3_av t2 ht2).1 (h.symm.trans htx)) (fun h0 ↦ K.h03 _ h0 (h ▸ ht2))
    have ht01 : t0 ≠ t1 := fun h ↦ K.h12 _ ht0 (h ▸ ht1)
    have ht02 : t0 ≠ t2 := fun h ↦ K.h13 _ ht0 (h ▸ ht2)
    have ht12 : t1 ≠ t2 := fun h ↦ K.h23 _ ht1 (h ▸ ht2)
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    all_goals first
      | exact absurd hij hwAB_ne | exact absurd hij.symm hwAB_ne
      | exact absurd hij hw0A | exact absurd hij.symm hw0A
      | exact absurd hij hw0B | exact absurd hij.symm hw0B
      | exact absurd hij hb0_ne.1 | exact absurd hij.symm hb0_ne.1
      | exact absurd hij hb0_ne.2.1 | exact absurd hij.symm hb0_ne.2.1
      | exact absurd hij hb0_ne.2.2 | exact absurd hij.symm hb0_ne.2.2
      | exact absurd hij hb1_ne.1 | exact absurd hij.symm hb1_ne.1
      | exact absurd hij hb1_ne.2.1 | exact absurd hij.symm hb1_ne.2.1
      | exact absurd hij hb1_ne.2.2 | exact absurd hij.symm hb1_ne.2.2
      | exact absurd hij hb2_ne.1 | exact absurd hij.symm hb2_ne.1
      | exact absurd hij hb2_ne.2.1 | exact absurd hij.symm hb2_ne.2.1
      | exact absurd hij hb2_ne.2.2 | exact absurd hij.symm hb2_ne.2.2
      | exact absurd hij hb3_ne.1 | exact absurd hij.symm hb3_ne.1
      | exact absurd hij hb3_ne.2.1 | exact absurd hij.symm hb3_ne.2.1
      | exact absurd hij hb3_ne.2.2 | exact absurd hij.symm hb3_ne.2.2
      | exact absurd (K.pm.injective (hinjW hij)) ht03 | exact absurd (K.pm.injective (hinjW hij)).symm ht03
      | exact absurd (K.pm.injective (hinjW hij)) ht13 | exact absurd (K.pm.injective (hinjW hij)).symm ht13
      | exact absurd (K.pm.injective (hinjW hij)) ht23 | exact absurd (K.pm.injective (hinjW hij)).symm ht23
      | exact absurd (K.pm.injective (hinjW hij)) ht01 | exact absurd (K.pm.injective (hinjW hij)).symm ht01
      | exact absurd (K.pm.injective (hinjW hij)) ht02 | exact absurd (K.pm.injective (hinjW hij)).symm ht02
      | exact absurd (K.pm.injective (hinjW hij)) ht12 | exact absurd (K.pm.injective (hinjW hij)).symm ht12
  -- Avoidance and pairwise disjointness
  have hav_v : ∀ v : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩},
      v ≠ x → v ≠ K.lastU 0 → v ≠ K.lastU 1 → v ≠ K.lastU 2 → v ≠ K.lastU 3 →
      v.1.1 ∉ Set.range (![u₀, (K.lastU 0).1.1, uB, uA, (K.lastU 1).1.1, (K.lastU 2).1.1, (K.lastU 3).1.1] : Fin 7 → U) := by
    intro v hvx hv0 hv1 hv2 hv3 ⟨k, hk⟩
    have hne := hne_u0AB v hvx
    fin_cases k <;> simp at hk
    · exact hne.1 hk.symm
    · exact hv0 (hinj hk.symm)
    · exact hne.2.2 hk.symm
    · exact hne.2.1 hk.symm
    · exact hv1 (hinj hk.symm)
    · exact hv2 (hinj hk.symm)
    · exact hv3 (hinj hk.symm)
  refine hasMatchingMinor_heawood_of_H34e pmG hpmG
    u₀ uB uA (K.lastU 0).1.1 (K.lastU 1).1.1 (K.lastU 2).1.1 (K.lastU 3).1.1
    w₀ wB wA (K.pm t3).1.1 (K.pm t0).1.1 (K.pm t1).1.1 (K.pm t2).1.1
    hfU_inj hfW_inj hpmG_u0 hpmG_sy hpmG_uA hadj hadj0B hadjB0 h1y h2y h3y
    M0 M1 M2 M3 A0 A1 A2 A3 (Q0.map (·.1.1)) (Q1.map (·.1.1)) (Q2.map (·.1.1)) (Q3.map (·.1.1))
    hM0 hM1 hM2 hM3 hA0 hA1 hA2 hA3 hQ0G hQ1G hQ2G hQ3G ?_ ?_
  · intro L hL u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨v, hv, rfl⟩ := hM0_sub u hu; exact hav_v v (K.hP0_av v hv).1 (K.hP0_av v hv).2 (fun h ↦ K.h01 v hv (h ▸ List.getLast_mem K.hP1_ne)) (fun h ↦ K.h02 v hv (h ▸ List.getLast_mem K.hP2_ne)) (fun h ↦ K.h03 v hv (h ▸ List.getLast_mem K.hP3_ne))
    · obtain ⟨v, hv, hne, rfl⟩ := hM1_sub u hu; exact hav_v v (K.hP1_av v hv).1 (K.hP1_av v hv).2 hne (fun h ↦ K.h12 v hv (h ▸ List.getLast_mem K.hP2_ne)) (fun h ↦ K.h13 v hv (h ▸ List.getLast_mem K.hP3_ne))
    · obtain ⟨v, hv, hne, rfl⟩ := hM2_sub u hu; exact hav_v v (K.hP2_av v hv).1 (K.hP2_av v hv).2 (fun h ↦ K.h12 v (h ▸ List.getLast_mem K.hP1_ne) hv) hne (fun h ↦ K.h23 v hv (h ▸ List.getLast_mem K.hP3_ne))
    · obtain ⟨v, hv, hne, rfl⟩ := hM3_sub u hu; exact hav_v v (K.hP3_av v hv).1 (K.hP3_av v hv).2 (fun h ↦ K.h13 v (h ▸ List.getLast_mem K.hP1_ne) hv) (fun h ↦ K.h23 v (h ▸ List.getLast_mem K.hP2_ne) hv) hne
    · obtain ⟨v, hv, rfl⟩ := hA0_sub u hu; exact hav_v v (K.hP0_av v hv).1 (K.hP0_av v hv).2 (fun h ↦ K.h01 v hv (h ▸ List.getLast_mem K.hP1_ne)) (fun h ↦ K.h02 v hv (h ▸ List.getLast_mem K.hP2_ne)) (fun h ↦ K.h03 v hv (h ▸ List.getLast_mem K.hP3_ne))
    · obtain ⟨v, hv, hne, rfl⟩ := hA1_sub u hu; exact hav_v v (K.hP1_av v hv).1 (K.hP1_av v hv).2 hne (fun h ↦ K.h12 v hv (h ▸ List.getLast_mem K.hP2_ne)) (fun h ↦ K.h13 v hv (h ▸ List.getLast_mem K.hP3_ne))
    · obtain ⟨v, hv, hne, rfl⟩ := hA2_sub u hu; exact hav_v v (K.hP2_av v hv).1 (K.hP2_av v hv).2 (fun h ↦ K.h12 v (h ▸ List.getLast_mem K.hP1_ne) hv) hne (fun h ↦ K.h23 v hv (h ▸ List.getLast_mem K.hP3_ne))
    · obtain ⟨v, hv, hne, rfl⟩ := hA3_sub u hu; exact hav_v v (K.hP3_av v hv).1 (K.hP3_av v hv).2 (fun h ↦ K.h13 v (h ▸ List.getLast_mem K.hP1_ne) hv) (fun h ↦ K.h23 v (h ▸ List.getLast_mem K.hP2_ne) hv) hne
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu; have hq := hQ_av Q0 (by simp) v hv; exact hav_v v hq.1 hq.2.1 (fun h ↦ hq.2.2.2.1 (h ▸ List.getLast_mem K.hP1_ne)) (fun h ↦ hq.2.2.2.2.1 (h ▸ List.getLast_mem K.hP2_ne)) (fun h ↦ hq.2.2.2.2.2 (h ▸ List.getLast_mem K.hP3_ne))
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu; have hq := hQ_av Q1 (by simp) v hv; exact hav_v v hq.1 hq.2.1 (fun h ↦ hq.2.2.2.1 (h ▸ List.getLast_mem K.hP1_ne)) (fun h ↦ hq.2.2.2.2.1 (h ▸ List.getLast_mem K.hP2_ne)) (fun h ↦ hq.2.2.2.2.2 (h ▸ List.getLast_mem K.hP3_ne))
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu; have hq := hQ_av Q2 (by simp) v hv; exact hav_v v hq.1 hq.2.1 (fun h ↦ hq.2.2.2.1 (h ▸ List.getLast_mem K.hP1_ne)) (fun h ↦ hq.2.2.2.2.1 (h ▸ List.getLast_mem K.hP2_ne)) (fun h ↦ hq.2.2.2.2.2 (h ▸ List.getLast_mem K.hP3_ne))
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu; have hq := hQ_av Q3 (by simp) v hv; exact hav_v v hq.1 hq.2.1 (fun h ↦ hq.2.2.2.1 (h ▸ List.getLast_mem K.hP1_ne)) (fun h ↦ hq.2.2.2.2.1 (h ▸ List.getLast_mem K.hP2_ne)) (fun h ↦ hq.2.2.2.2.2 (h ▸ List.getLast_mem K.hP3_ne))
  · intro p q hpq u hup huq
    let Ls : Fin 12 → List U := ![M0, M1, M2, M3, A0, A1, A2, A3, Q0.map (·.1.1), Q1.map (·.1.1), Q2.map (·.1.1), Q3.map (·.1.1)]
    let bkt : Fin 12 → Fin 8 := ![0, 1, 2, 3, 0, 1, 2, 3, 4, 5, 6, 7]
    let memBkt : Fin 8 → {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} → Prop := fun b v ↦
      match b with
      | 0 => v ∈ K.P0 | 1 => v ∈ K.P1 | 2 => v ∈ K.P2 | 3 => v ∈ K.P3
      | 4 => v ∈ Q0 | 5 => v ∈ Q1 | 6 => v ∈ Q2 | 7 => v ∈ Q3
    have hmem : ∀ (r : Fin 12) (z : U), z ∈ Ls r → ∃ v, z = v.1.1 ∧ memBkt (bkt r) v := by
      intro r z hz
      fin_cases r <;> simp only [Ls, bkt, memBkt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hz ⊢
      · obtain ⟨v, hv, rfl⟩ := hM0_sub z hz; exact ⟨v, rfl, hv⟩
      · obtain ⟨v, hv, _, rfl⟩ := hM1_sub z hz; exact ⟨v, rfl, hv⟩
      · obtain ⟨v, hv, _, rfl⟩ := hM2_sub z hz; exact ⟨v, rfl, hv⟩
      · obtain ⟨v, hv, _, rfl⟩ := hM3_sub z hz; exact ⟨v, rfl, hv⟩
      · obtain ⟨v, hv, rfl⟩ := hA0_sub z hz; exact ⟨v, rfl, hv⟩
      · obtain ⟨v, hv, _, rfl⟩ := hA1_sub z hz; exact ⟨v, rfl, hv⟩
      · obtain ⟨v, hv, _, rfl⟩ := hA2_sub z hz; exact ⟨v, rfl, hv⟩
      · obtain ⟨v, hv, _, rfl⟩ := hA3_sub z hz; exact ⟨v, rfl, hv⟩
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz; exact ⟨v, rfl, hv⟩
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz; exact ⟨v, rfl, hv⟩
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz; exact ⟨v, rfl, hv⟩
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz; exact ⟨v, rfl, hv⟩
    have hbkt_disj : ∀ (b1 b2 : Fin 8), b1 ≠ b2 → ∀ v, memBkt b1 v → ¬memBkt b2 v := by
      intro b1 b2 hne v h1 h2
      have hQ0av := fun hv ↦ hQ_av Q0 (by simp) v hv
      have hQ1av := fun hv ↦ hQ_av Q1 (by simp) v hv
      have hQ2av := fun hv ↦ hQ_av Q2 (by simp) v hv
      have hQ3av := fun hv ↦ hQ_av Q3 (by simp) v hv
      fin_cases b1 <;> fin_cases b2 <;> simp only [memBkt] at h1 h2
      all_goals first
        | exact hne rfl
        | exact K.h01 v h1 h2 | exact K.h01 v h2 h1
        | exact K.h02 v h1 h2 | exact K.h02 v h2 h1
        | exact K.h03 v h1 h2 | exact K.h03 v h2 h1
        | exact K.h12 v h1 h2 | exact K.h12 v h2 h1
        | exact K.h13 v h1 h2 | exact K.h13 v h2 h1
        | exact K.h23 v h1 h2 | exact K.h23 v h2 h1
        | exact (hQ0av h1).2.2.1 h2 | exact (hQ0av h2).2.2.1 h1
        | exact (hQ0av h1).2.2.2.1 h2 | exact (hQ0av h2).2.2.2.1 h1
        | exact (hQ0av h1).2.2.2.2.1 h2 | exact (hQ0av h2).2.2.2.2.1 h1
        | exact (hQ0av h1).2.2.2.2.2 h2 | exact (hQ0av h2).2.2.2.2.2 h1
        | exact (hQ1av h1).2.2.1 h2 | exact (hQ1av h2).2.2.1 h1
        | exact (hQ1av h1).2.2.2.1 h2 | exact (hQ1av h2).2.2.2.1 h1
        | exact (hQ1av h1).2.2.2.2.1 h2 | exact (hQ1av h2).2.2.2.2.1 h1
        | exact (hQ1av h1).2.2.2.2.2 h2 | exact (hQ1av h2).2.2.2.2.2 h1
        | exact (hQ2av h1).2.2.1 h2 | exact (hQ2av h2).2.2.1 h1
        | exact (hQ2av h1).2.2.2.1 h2 | exact (hQ2av h2).2.2.2.1 h1
        | exact (hQ2av h1).2.2.2.2.1 h2 | exact (hQ2av h2).2.2.2.2.1 h1
        | exact (hQ2av h1).2.2.2.2.2 h2 | exact (hQ2av h2).2.2.2.2.2 h1
        | exact (hQ3av h1).2.2.1 h2 | exact (hQ3av h2).2.2.1 h1
        | exact (hQ3av h1).2.2.2.1 h2 | exact (hQ3av h2).2.2.2.1 h1
        | exact (hQ3av h1).2.2.2.2.1 h2 | exact (hQ3av h2).2.2.2.2.1 h1
        | exact (hQ3av h1).2.2.2.2.2 h2 | exact (hQ3av h2).2.2.2.2.2 h1
        | exact hQ_disj 0 1 (by decide) v h1 h2 | exact hQ_disj 1 0 (by decide) v h1 h2
        | exact hQ_disj 0 2 (by decide) v h1 h2 | exact hQ_disj 2 0 (by decide) v h1 h2
        | exact hQ_disj 0 3 (by decide) v h1 h2 | exact hQ_disj 3 0 (by decide) v h1 h2
        | exact hQ_disj 1 2 (by decide) v h1 h2 | exact hQ_disj 2 1 (by decide) v h1 h2
        | exact hQ_disj 1 3 (by decide) v h1 h2 | exact hQ_disj 3 1 (by decide) v h1 h2
        | exact hQ_disj 2 3 (by decide) v h1 h2 | exact hQ_disj 3 2 (by decide) v h1 h2
    by_cases hbeq : bkt p = bkt q
    · have hpair : (p = 0 ∧ q = 4) ∨ (p = 4 ∧ q = 0) ∨ (p = 1 ∧ q = 5) ∨ (p = 5 ∧ q = 1) ∨
          (p = 2 ∧ q = 6) ∨ (p = 6 ∧ q = 2) ∨ (p = 3 ∧ q = 7) ∨ (p = 7 ∧ q = 3) := by
        exact (by decide : ∀ p q : Fin 12, p ≠ q → (![0, 1, 2, 3, 0, 1, 2, 3, 4, 5, 6, 7] : Fin 12 → Fin 8) p = (![0, 1, 2, 3, 0, 1, 2, 3, 4, 5, 6, 7] : Fin 12 → Fin 8) q → (p = 0 ∧ q = 4) ∨ (p = 4 ∧ q = 0) ∨ (p = 1 ∧ q = 5) ∨ (p = 5 ∧ q = 1) ∨ (p = 2 ∧ q = 6) ∨ (p = 6 ∧ q = 2) ∨ (p = 3 ∧ q = 7) ∨ (p = 7 ∧ q = 3)) p q hpq hbeq
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hAM0 u huq hup
      · exact hAM0 u hup huq
      · exact hAM1 u huq hup
      · exact hAM1 u hup huq
      · exact hAM2 u huq hup
      · exact hAM2 u hup huq
      · exact hAM3 u huq hup
      · exact hAM3 u hup huq
    · obtain ⟨v, rfl, hv1⟩ := hmem p u hup
      obtain ⟨w, hvw, hw2⟩ := hmem q v.1.1 huq
      exact hbkt_disj (bkt p) (bkt q) hbeq v hv1 (hinj hvw ▸ hw2)

end PlanarH34cHelpers

end MathLean.Erdos151.D5.BicBoth

-- === Merged from hbicBoth_caseB_case5_part14.lean ===
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace MathLean.Erdos151.D5.BicBoth

open MathLean.Erdos151.C4 MathLean.Erdos151.D1 MathLean.Erdos151.D2 MathLean.Erdos151.D3
open MathLean.Erdos151.D4 MathLean.Erdos151.D5 MathLean.Erdos151.D5.SphereMap MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.CaseB2 MathLean.Erdos151.D5.BicW MathLean.Erdos151.D5.BicWCaseB

section PlanarH34cClose

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

private lemma altChain_change_pm {H : BipGraph U W} {pm1 pm2 : U → W} {a : U} {b : W} {L : List U}
    (hL : AltChain H pm1 a b L) (heq : ∀ u ∈ L, pm2 u = pm1 u) :
    AltChain H pm2 a b L :=
  ⟨hL.nodup, hL.empty_adj,
   fun h ↦ by rw [heq _ (List.getElem_mem h)]; exact hL.head_adj h,
   fun k hk ↦ by rw [heq _ (List.getElem_mem hk)]; exact hL.mid_adj k hk,
   hL.last_adj⟩

/-- Exact matching and path properties of `K.flip01`. -/
lemma fourFan_flip01_pm_props {H : BipGraph U W} {x : U} {y : W}
    (K : WellFittedFourFan H x y) :
    let Kf := K.flip01
    (∀ u, u ≠ x → u ≠ K.pm.symm y → u ∉ K.P0 → u ∉ K.P1 → Kf.pm u = K.pm u) ∧
    Kf.P0 = K.P1.dropLast.reverse ∧
    Kf.P1 = (K.pm.symm y :: K.P0).reverse ∧
    Kf.pm.symm y = K.lastU 1 ∧
    (∀ b, b = x ∨ b ∈ Kf.P0 → ∃ b' ∈ K.P1, Kf.pm b = K.pm b') ∧
    (∀ b ∈ Kf.P1, ∃ b', (b' = x ∨ b' ∈ K.P0) ∧ Kf.pm b = K.pm b') ∧
    (∀ t ∈ K.P1, ∃ b, (b = x ∨ b ∈ Kf.P0) ∧ Kf.pm b = K.pm t) := by
  intro Kf
  have hKf_P0 : Kf.P0 = K.P1.dropLast.reverse := rfl
  have hKf_P1 : Kf.P1 = (K.pm.symm y :: K.P0).reverse := rfl
  have hKf_sy : Kf.pm.symm y = K.lastU 1 := K.flip01_lastU.1
  let C : List U := (x :: K.P1) ++ (K.pm.symm y :: K.P0)
  have hx_ne_py : x ≠ K.pm.symm y := fun h ↦ K.hxy ((congrArg K.pm h).trans (K.pm.apply_symm_apply y))
  have hC_ne : C ≠ [] := List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _
  have hC_nd : C.Nodup := by
    rw [List.nodup_append]
    refine ⟨List.nodup_cons.mpr ⟨fun h ↦ (K.hP1_av x h).1 rfl, K.hP1.nodup⟩,
            List.nodup_cons.mpr ⟨fun h ↦ (K.hP0_av _ h).2 rfl, K.hP0.nodup⟩, ?_⟩
    intro u hu1 v hv2 huv; subst huv
    rcases List.mem_cons.mp hu1 with rfl | h1
    · rcases List.mem_cons.mp hv2 with h | h
      · exact hx_ne_py h
      · exact (K.hP0_av u h).1 rfl
    · rcases List.mem_cons.mp hv2 with h | h
      · exact (K.hP1_av _ h1).2 h
      · exact K.h01 _ h h1
  have hKf_pm_eq : ∀ u, Kf.pm u = K.pm (cycPermList C hC_nd hC_ne u) := fun u ↦ rfl
  have hC_len : C.length = 1 + K.P1.length + 1 + K.P0.length := by simp [C]; omega
  refine ⟨?_, hKf_P0, hKf_P1, hKf_sy, ?_, ?_, ?_⟩
  · intro u hux husy hu0 hu1
    rw [hKf_pm_eq, cycPermList_notMem C hC_nd hC_ne u]
    simp [C, hux, husy, hu0, hu1]
  · intro b hb
    rcases hb with rfl | hb0
    · exact ⟨K.P1.head K.hP1_ne, List.head_mem K.hP1_ne, K.flip01_firstW.1⟩
    · rw [hKf_P0, List.mem_reverse] at hb0
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hb0
      rw [List.length_dropLast] at hi
      rw [List.getElem_dropLast] at heq
      have hi1 : i + 1 < K.P1.length := by omega
      refine ⟨K.P1[i + 1]'hi1, List.getElem_mem hi1, ?_⟩
      rw [hKf_pm_eq]
      have hC_i : C[i + 1]'(by omega) = b := by
        dsimp only [C]
        rw [List.getElem_append_left (by simp; omega : i + 1 < (x :: K.P1).length),
            List.getElem_cons_succ, heq]
      rw [← hC_i, cycPermList_getElem C hC_nd hC_ne (i + 1) (by omega)]
      have hmod : (i + 1 + 1) % C.length = i + 2 := Nat.mod_eq_of_lt (by omega)
      have h2 : C[(i + 1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) =
          C[i + 2]'(by omega) := by congr 1
      rw [h2]; dsimp only [C]
      rw [List.getElem_append_left (by simp; omega : i + 2 < (x :: K.P1).length),
          List.getElem_cons_succ]
  · intro b hb
    rw [hKf_P1, List.mem_reverse, List.mem_cons] at hb
    rcases hb with rfl | hb0
    · cases hP0 : K.P0 with
      | nil =>
        refine ⟨x, Or.inl rfl, ?_⟩
        rw [hKf_pm_eq]
        have hlen0 : C.length = 2 + K.P1.length := by simp [C, hP0]; omega
        have hC_i : C[1 + K.P1.length]'(by omega) = K.pm.symm y := by
          dsimp only [C]; rw [List.getElem_append_right (by simp)]
          have hsub : 1 + K.P1.length - (x :: K.P1).length = 0 := by simp; omega
          simp only [hsub, List.getElem_cons_zero]
        rw [← hC_i, cycPermList_getElem C hC_nd hC_ne (1 + K.P1.length) (by omega)]
        have hmod : (1 + K.P1.length + 1) % C.length = 0 := by
          have : 1 + K.P1.length + 1 = C.length := by omega
          rw [this]; exact Nat.mod_self _
        have h2 : C[(1 + K.P1.length + 1) % C.length]'(Nat.mod_lt _ (by omega)) =
            C[0]'(by omega) := by congr 1
        rw [h2]; rfl
      | cons u₀ rest =>
        refine ⟨u₀, Or.inr (by simp), ?_⟩
        rw [hKf_pm_eq]
        have hC_i : C[1 + K.P1.length]'(by omega) = K.pm.symm y := by
          dsimp only [C]; rw [List.getElem_append_right (by simp)]
          have hsub : 1 + K.P1.length - (x :: K.P1).length = 0 := by simp; omega
          simp only [hsub, List.getElem_cons_zero]
        rw [← hC_i, cycPermList_getElem C hC_nd hC_ne (1 + K.P1.length) (by omega)]
        have hmod : (1 + K.P1.length + 1) % C.length = 2 + K.P1.length := by
          have hlt : 1 + K.P1.length + 1 < C.length := by simp [C, hP0]; omega
          rw [Nat.mod_eq_of_lt hlt]; omega
        have h2 : C[(1 + K.P1.length + 1) % C.length]'(Nat.mod_lt _ (by omega)) =
            C[2 + K.P1.length]'(by simp [C, hP0]; omega) := by congr 1
        rw [h2]; dsimp only [C]
        rw [List.getElem_append_right (by dsimp; omega)]
        have hsub : 2 + K.P1.length - (x :: K.P1).length = 1 := by simp; omega
        rw [show (K.pm.symm y :: K.P0)[2 + K.P1.length - (x :: K.P1).length]'(by simp [hP0]; omega) =
            (K.pm.symm y :: K.P0)[1]'(by simp [hP0]) by congr 1]
        simp [hP0]
    · obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hb0
      have hC_i : C[2 + K.P1.length + i]'(by omega) = b := by
        dsimp only [C]
        rw [List.getElem_append_right (by simp; omega)]
        have hsub : 2 + K.P1.length + i - (x :: K.P1).length = i + 1 := by simp; omega
        simp only [hsub, List.getElem_cons_succ, heq]
      by_cases hlast : i + 1 < K.P0.length
      · refine ⟨K.P0[i + 1]'hlast, Or.inr (List.getElem_mem hlast), ?_⟩
        rw [hKf_pm_eq, ← hC_i, cycPermList_getElem C hC_nd hC_ne (2 + K.P1.length + i) (by omega)]
        have hmod : (2 + K.P1.length + i + 1) % C.length = 2 + K.P1.length + (i + 1) :=
          Nat.mod_eq_of_lt (by omega)
        have h2 : C[(2 + K.P1.length + i + 1) % C.length]'(Nat.mod_lt _ (by omega)) =
            C[2 + K.P1.length + (i + 1)]'(by omega) := by congr 1
        rw [h2]; dsimp only [C]
        rw [List.getElem_append_right (by simp; omega)]
        have hsub : 2 + K.P1.length + (i + 1) - (x :: K.P1).length = i + 2 := by simp; omega
        simp only [hsub, List.getElem_cons_succ]
      · refine ⟨x, Or.inl rfl, ?_⟩
        rw [hKf_pm_eq, ← hC_i, cycPermList_getElem C hC_nd hC_ne (2 + K.P1.length + i) (by omega)]
        have hmod : (2 + K.P1.length + i + 1) % C.length = 0 := by
          have : 2 + K.P1.length + i + 1 = C.length := by omega
          rw [this]; exact Nat.mod_self _
        have h2 : C[(2 + K.P1.length + i + 1) % C.length]'(Nat.mod_lt _ (by omega)) =
            C[0]'(by omega) := by congr 1
        rw [h2]; rfl
  · intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
    cases i with
    | zero =>
      refine ⟨x, Or.inl rfl, ?_⟩
      have hhd : K.P1.head K.hP1_ne = K.P1[0]'hi := List.head_eq_getElem_zero K.hP1_ne
      rw [← hhd]; exact K.flip01_firstW.1
    | succ j =>
      have hj_dl : j < K.P1.dropLast.length := by rw [List.length_dropLast]; omega
      refine ⟨K.P1.dropLast[j]'hj_dl, Or.inr (by rw [hKf_P0, List.mem_reverse]; exact List.getElem_mem hj_dl), ?_⟩
      rw [hKf_pm_eq]
      have hC_j : C[j + 1]'(by omega) = K.P1.dropLast[j]'hj_dl := by
        dsimp only [C]
        rw [List.getElem_append_left (by simp; omega : j + 1 < (x :: K.P1).length),
            List.getElem_cons_succ, List.getElem_dropLast]
      rw [← hC_j, cycPermList_getElem C hC_nd hC_ne (j + 1) (by omega)]
      have hmod : (j + 1 + 1) % C.length = j + 2 := Nat.mod_eq_of_lt (by omega)
      have h2 : C[(j + 1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) =
          C[j + 2]'(by omega) := by congr 1
      rw [h2]; dsimp only [C]
      rw [List.getElem_append_left (by simp; omega : j + 2 < (x :: K.P1).length),
          List.getElem_cons_succ]

/-- Extend an ear `Q : AltChain H K.pm s (K.pm t) Q` with `t ∈ K.P1` along `K.flip01.P0` to `K.flip01.pm x`. -/
lemma fourFan_flip01_extend_to_x {H : BipGraph U W} {x : U} {y : W}
    (K : WellFittedFourFan H x y) {s t : U} {Q : List U}
    (ht : t ∈ K.P1) (hQ : AltChain H K.pm s (K.pm t) Q)
    (hQ_av : ∀ u ∈ Q, u ≠ x ∧ u ≠ K.pm.symm y ∧ u ∉ K.P0 ∧ u ∉ K.P1) :
    ∃ Q_ext : List U,
      AltChain H K.flip01.pm s (K.flip01.pm x) Q_ext ∧
      (∀ u ∈ Q_ext, u ∈ Q ∨ u ∈ K.flip01.P0) := by
  obtain ⟨hpm_out, hKf_P0, _, _, _, _, ht_prev⟩ := fourFan_flip01_pm_props K
  obtain ⟨b, hb, hbpm⟩ := ht_prev t ht
  have hQ_f : AltChain H K.flip01.pm s (K.flip01.pm b) Q := by
    rw [hbpm]
    exact altChain_change_pm hQ fun u hu ↦
      hpm_out u (hQ_av u hu).1 (hQ_av u hu).2.1 (hQ_av u hu).2.2.1 (hQ_av u hu).2.2.2
  rcases hb with rfl | hb0
  · exact ⟨Q, hQ_f, fun u hu ↦ Or.inl hu⟩
  · obtain ⟨_, hSuf⟩ := altChain_split K.flip01.hP0 hb0
    let R := K.flip01.P0.drop (K.flip01.P0.idxOf b + 1)
    have hdisj : ∀ u ∈ Q, u ∉ R := fun u hu hR ↦ by
      have hmem0 : u ∈ K.flip01.P0 := List.mem_of_mem_drop hR
      rw [hKf_P0, List.mem_reverse] at hmem0
      exact (hQ_av u hu).2.2.2 (List.dropLast_subset _ hmem0)
    have hb_not_Q : b ∉ Q := fun hbQ ↦ by
      rw [hKf_P0, List.mem_reverse] at hb0
      exact (hQ_av b hbQ).2.2.2 (List.dropLast_subset _ hb0)
    have hb_not_R : b ∉ R := by
      intro hbR
      obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hbR
      rw [List.length_drop] at hj
      rw [List.getElem_drop] at heq
      have hidx_lt : K.flip01.P0.idxOf b < K.flip01.P0.length := List.idxOf_lt_length_of_mem hb0
      have h1 := List.getElem_idxOf hidx_lt
      have heq_idx := (List.nodup_iff_injective_getElem.mp K.flip01.hP0.nodup)
        (a₁ := ⟨K.flip01.P0.idxOf b + 1 + j, by omega⟩) (a₂ := ⟨K.flip01.P0.idxOf b, hidx_lt⟩) (heq.trans h1.symm)
      have : K.flip01.P0.idxOf b + 1 + j = K.flip01.P0.idxOf b := congrArg Fin.val heq_idx
      omega
    refine ⟨Q ++ b :: R, altChain_append_mid hQ_f hSuf hb_not_Q hb_not_R hdisj, ?_⟩
    intro u hu
    rcases List.mem_append.mp hu with h1 | h2
    · exact Or.inl h1
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact Or.inr hb0
      · exact Or.inr (List.mem_of_mem_drop h3)

/-- **Reusable Lemma 31 Step on `P1`:**
Modifies `K.P1` (keeping `P0, P2, P3, firstW, lastU` fixed!) to get an ear `Q_out` from `K.lastU 1`
to `t_out ∈ ({x} ∪ K'.P0) ∪ K'.P2 ∪ K'.P3`, AND preserves an existing ear `Q_in` ending in `K.P1`
(either rerouting it into `K'.P1` disjoint from `Q_out`, or merging it with `Q_out` into a cross-ear
from `s_in` to `t_out`). -/
lemma fourFan_lemma31_step_P1 {H : BipGraph U W} (hbr : H.IsBrace) {x : U} {y : W}
    (K : WellFittedFourFan H x y) {s_in t_in : U} {Q_in : List U}
    (ht_in : t_in ∈ K.P1) (hQ_in : AltChain H K.pm s_in (K.pm t_in) Q_in)
    (hQ_in_av : ∀ u ∈ Q_in, u ≠ x ∧ u ≠ K.pm.symm y ∧ u ∉ K.P0 ∧ u ∉ K.P1 ∧ u ∉ K.P2 ∧ u ∉ K.P3) :
    ∃ (K' : WellFittedFourFan H x y) (t_out : U) (Q_out : List U),
      K'.P0 = K.P0 ∧ K'.P2 = K.P2 ∧ K'.P3 = K.P3 ∧
      (∀ i : Fin 4, K'.firstW i = K.firstW i) ∧ (∀ i : Fin 4, K'.lastU i = K.lastU i) ∧
      (∀ u, u ≠ x → u ≠ K.pm.symm y → u ∉ K.P0 → u ∉ K.P1 → u ∉ K'.P1 → K'.pm u = K.pm u) ∧
      (∀ u ∈ K.P0, K'.pm u = K.pm u) ∧ K'.pm.symm y = K.pm.symm y ∧
      (∀ u ∈ K'.P1, u ≠ x ∧ u ≠ K.pm.symm y ∧ u ∉ K.P0 ∧ u ∉ K.P2 ∧ u ∉ K.P3) ∧
      (∀ v ∈ K'.P1, v ∉ K.P1 → ∃ t' ∈ K'.P1, K'.pm t' = K.pm v) ∧
      ((t_out = x ∨ t_out ∈ K'.P0) ∨ t_out ∈ K'.P2 ∨ t_out ∈ K'.P3) ∧
      AltChain H K'.pm (K'.lastU 1) (K'.pm t_out) Q_out ∧
      (∀ u ∈ Q_out, u ≠ x ∧ u ≠ K'.pm.symm y ∧ u ∉ K'.P0 ∧ u ∉ K'.P1 ∧ u ∉ K'.P2 ∧ u ∉ K'.P3) ∧
      ((∃ (t_in' : U) (Q_in' : List U),
          t_in' ∈ K'.P1 ∧ AltChain H K'.pm s_in (K'.pm t_in') Q_in' ∧
          (∀ u ∈ Q_in', u ∈ Q_in ∨ u ∈ K.P1.dropLast) ∧
          (∀ u ∈ Q_in', u ≠ x ∧ u ≠ K'.pm.symm y ∧ u ∉ K'.P0 ∧ u ∉ K'.P1 ∧ u ∉ K'.P2 ∧ u ∉ K'.P3) ∧
          (∀ u ∈ Q_in', u ∉ Q_out)) ∨
       (∃ (Q_cross : List U),
          AltChain H K'.pm s_in (K'.pm t_out) Q_cross ∧
          (∀ u ∈ Q_cross, u ≠ x ∧ u ≠ K'.pm.symm y ∧ u ∉ K'.P0 ∧ u ∉ K'.P1 ∧ u ∉ K'.P2 ∧ u ∉ K'.P3))) := by
  classical
  obtain ⟨Kf_pm_out, hKf_P0_eq, hKf_P1_eq, hKf_sy, _, hKf_P1_pm, _⟩ := fourFan_flip01_pm_props K
  obtain ⟨Kf, t_raw, Q_out, hKf_pm, hKf_P1, hKf_P2, hKf_P3, hKf_fw, hKf_lu,
          ht_raw, hQ_out_raw, hQ_out_av_raw, hQ_out_0, hQ_out_1, hQ_out_2, hQ_out_3⟩ :=
    fourFan_lemma31_step0 hbr K.flip01
  let K' : WellFittedFourFan H x y := Kf.flip01
  obtain ⟨hK'_pm_out, hK'_P0_eq, hK'_P1_eq, hK'_sy_raw, hK'_P0_pm, hK'_P1_pm, _⟩ :=
    fourFan_flip01_pm_props Kf
  have hK'_P0 : K'.P0 = K.P0 := by
    rw [hK'_P0_eq, hKf_P1, hKf_P1_eq]
    simp [List.dropLast_append_of_ne_nil]
  have hK'_P2 : K'.P2 = K.P2 := hKf_P2
  have hK'_P3 : K'.P3 = K.P3 := hKf_P3
  have hK'_fw : ∀ i : Fin 4, K'.firstW i = K.firstW i := fun i ↦ by
    fin_cases i
    · exact Kf.flip01_firstW.1.trans ((hKf_fw 1).trans K.flip01_firstW.2.1)
    · exact Kf.flip01_firstW.2.1.trans ((hKf_fw 0).trans K.flip01_firstW.1)
    · exact Kf.flip01_firstW.2.2.1.trans ((hKf_fw 2).trans K.flip01_firstW.2.2.1)
    · exact Kf.flip01_firstW.2.2.2.trans ((hKf_fw 3).trans K.flip01_firstW.2.2.2)
  have hK'_lu : ∀ i : Fin 4, K'.lastU i = K.lastU i := fun i ↦ by
    fin_cases i
    · exact Kf.flip01_lastU.1.trans ((hKf_lu 1).trans K.flip01_lastU.2.1)
    · exact Kf.flip01_lastU.2.1.trans ((hKf_lu 0).trans K.flip01_lastU.1)
    · exact Kf.flip01_lastU.2.2.1.trans ((hKf_lu 2).trans K.flip01_lastU.2.2.1)
    · exact Kf.flip01_lastU.2.2.2.trans ((hKf_lu 3).trans K.flip01_lastU.2.2.2)
  have hK'_sy : K'.pm.symm y = K.pm.symm y := hK'_lu 0
  have hKf_sy_eq : Kf.pm.symm y = K.lastU 1 := by rw [hKf_pm]; exact hKf_sy
  have hK'_P1_mem : ∀ u, u ∈ K'.P1 ↔ u = K.lastU 1 ∨ u ∈ Kf.P0 := by
    intro u; rw [hK'_P1_eq, List.mem_reverse, List.mem_cons, hKf_sy_eq]
  have hK'_pm_eq_Kf : ∀ u, u ≠ x → u ≠ K.lastU 1 → u ∉ Kf.P0 → u ≠ K.pm.symm y → u ∉ K.P0 →
      K'.pm u = Kf.pm u := by
    intro u hux hulu1 huKf0 husy hu0
    apply hK'_pm_out u hux (by rw [hKf_sy_eq]; exact hulu1) huKf0
    rw [hKf_P1, hKf_P1_eq, List.mem_reverse, List.mem_cons]; push Not; exact ⟨husy, hu0⟩
  have hK'_pm_eq_K_out : ∀ u, u ≠ x → u ≠ K.pm.symm y → u ∉ K.P0 → u ∉ K.P1 → u ∉ K'.P1 →
      K'.pm u = K.pm u := by
    intro u hux husy hu0 hu1 hu1'
    have hulu1 : u ≠ K.lastU 1 := fun h ↦ hu1' ((hK'_P1_mem u).mpr (Or.inl h))
    have huKf0 : u ∉ Kf.P0 := fun h ↦ hu1' ((hK'_P1_mem u).mpr (Or.inr h))
    rw [hK'_pm_eq_Kf u hux hulu1 huKf0 husy hu0, hKf_pm]
    exact Kf_pm_out u hux husy hu0 hu1
  have hK'_pm_P0 : ∀ u ∈ K.P0, K'.pm u = K.pm u := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    let CK : List U := (x :: K.P1) ++ (K.pm.symm y :: K.P0)
    let CKf : List U := (x :: Kf.P1) ++ (Kf.pm.symm y :: Kf.P0)
    have hCK_ne : CK ≠ [] := List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _
    have hCKf_ne : CKf ≠ [] := List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _
    have hx_ne_sy : x ≠ K.pm.symm y := fun h ↦ K.hxy ((congrArg K.pm h).trans (K.pm.apply_symm_apply y))
    have hx_ne_fsy : x ≠ Kf.pm.symm y := fun h ↦ Kf.hxy ((congrArg Kf.pm h).trans (Kf.pm.apply_symm_apply y))
    have hCK_nd : CK.Nodup := by
      rw [List.nodup_append]
      refine ⟨List.nodup_cons.mpr ⟨fun h ↦ (K.hP1_av x h).1 rfl, K.hP1.nodup⟩,
              List.nodup_cons.mpr ⟨fun h ↦ (K.hP0_av _ h).2 rfl, K.hP0.nodup⟩, ?_⟩
      intro a ha b hb hab; subst hab
      rcases List.mem_cons.mp ha with rfl | h1
      · rcases List.mem_cons.mp hb with h | h
        · exact hx_ne_sy h
        · exact (K.hP0_av a h).1 rfl
      · rcases List.mem_cons.mp hb with h | h
        · exact (K.hP1_av _ h1).2 h
        · exact K.h01 _ h h1
    have hCKf_nd : CKf.Nodup := by
      rw [List.nodup_append]
      refine ⟨List.nodup_cons.mpr ⟨fun h ↦ (Kf.hP1_av x h).1 rfl, Kf.hP1.nodup⟩,
              List.nodup_cons.mpr ⟨fun h ↦ (Kf.hP0_av _ h).2 rfl, Kf.hP0.nodup⟩, ?_⟩
      intro a ha b hb hab; subst hab
      rcases List.mem_cons.mp ha with rfl | h1
      · rcases List.mem_cons.mp hb with h | h
        · exact hx_ne_fsy h
        · exact (Kf.hP0_av a h).1 rfl
      · rcases List.mem_cons.mp hb with h | h
        · exact (Kf.hP1_av _ h1).2 h
        · exact Kf.h01 _ h h1
    have hK'_eq : K'.pm (K.P0[i]'hi) = K.pm (cycPermList CK hCK_nd hCK_ne (cycPermList CKf hCKf_nd hCKf_ne (K.P0[i]'hi))) := by
      change Kf.pm (cycPermList CKf hCKf_nd hCKf_ne (K.P0[i]'hi)) = _
      rw [hKf_pm]; rfl
    rw [hK'_eq]; congr 1
    have hKf_P1_len : Kf.P1.length = K.P0.length + 1 := by rw [hKf_P1, hKf_P1_eq]; simp
    have hCKf_len : CKf.length = 1 + Kf.P1.length + 1 + Kf.P0.length := by simp [CKf]; omega
    have hCK_len : CK.length = 1 + K.P1.length + 1 + K.P0.length := by simp [CK]; omega
    have hidx_f : K.P0.length - i < CKf.length := by omega
    have hCKf_at : CKf[K.P0.length - i]'hidx_f = K.P0[i]'hi := by
      dsimp only [CKf]
      rw [List.getElem_append_left (by simp [hKf_P1_len]; omega : K.P0.length - i < (x :: Kf.P1).length)]
      have hpos : K.P0.length - i = (K.P0.length - 1 - i) + 1 := by omega
      simp only [hpos, List.getElem_cons_succ, hKf_P1, hKf_P1_eq, List.getElem_reverse]
      have hsub : (K.pm.symm y :: K.P0).length - 1 - (K.P0.length - 1 - i) = i + 1 := by simp; omega
      simp only [hsub, List.getElem_cons_succ]
    conv_lhs => rw [← hCKf_at]
    rw [cycPermList_getElem CKf hCKf_nd hCKf_ne (K.P0.length - i) hidx_f]
    have hmod_f : (K.P0.length - i + 1) % CKf.length = K.P0.length - i + 1 := Nat.mod_eq_of_lt (by omega)
    have hCKf_next : CKf[(K.P0.length - i + 1) % CKf.length]'(Nat.mod_lt _ (by omega)) =
        CKf[K.P0.length - i + 1]'(by omega) := by congr 1
    rw [hCKf_next]
    cases i with
    | zero =>
      have hstep : CKf[K.P0.length - 0 + 1]'(by omega) = K.pm.symm y := by
        dsimp only [CKf]
        rw [List.getElem_append_left (by simp [hKf_P1_len] : K.P0.length - 0 + 1 < (x :: Kf.P1).length)]
        simp only [Nat.sub_zero, List.getElem_cons_succ, hKf_P1, hKf_P1_eq, List.getElem_reverse]
        have hsub : (K.pm.symm y :: K.P0).length - 1 - K.P0.length = 0 := by simp
        simp only [hsub, List.getElem_cons_zero]
      rw [hstep]
      have hCK_at : CK[1 + K.P1.length]'(by omega) = K.pm.symm y := by
        dsimp only [CK]; rw [List.getElem_append_right (by simp)]
        have hsub : 1 + K.P1.length - (x :: K.P1).length = 0 := by simp; omega
        simp only [hsub, List.getElem_cons_zero]
      rw [← hCK_at, cycPermList_getElem CK hCK_nd hCK_ne (1 + K.P1.length) (by omega)]
      have hmod : (1 + K.P1.length + 1) % CK.length = 2 + K.P1.length := by
        have hlt : 1 + K.P1.length + 1 < CK.length := by omega
        rw [Nat.mod_eq_of_lt hlt]; omega
      have h2 : CK[(1 + K.P1.length + 1) % CK.length]'(Nat.mod_lt _ (by omega)) =
          CK[2 + K.P1.length]'(by omega) := by congr 1
      rw [h2]; dsimp only [CK]; rw [List.getElem_append_right (by dsimp; omega)]
      have hsub : 2 + K.P1.length - (x :: K.P1).length = 1 := by simp; omega
      simp only [hsub, List.getElem_cons_succ]
    | succ j =>
      have hstep : CKf[K.P0.length - (j + 1) + 1]'(by omega) = K.P0[j]'(by omega) := by
        dsimp only [CKf]
        rw [List.getElem_append_left (by dsimp; rw [hKf_P1_len]; omega : K.P0.length - (j + 1) + 1 < (x :: Kf.P1).length)]
        simp only [List.getElem_cons_succ, hKf_P1, hKf_P1_eq, List.getElem_reverse]
        have hsub : (K.pm.symm y :: K.P0).length - 1 - (K.P0.length - (j + 1)) = j + 1 := by simp; omega
        simp only [hsub, List.getElem_cons_succ]
      rw [hstep]
      have hCK_at : CK[2 + K.P1.length + j]'(by omega) = K.P0[j]'(by omega) := by
        dsimp only [CK]; rw [List.getElem_append_right (by simp; omega)]
        have hsub : 2 + K.P1.length + j - (x :: K.P1).length = j + 1 := by simp; omega
        simp only [hsub, List.getElem_cons_succ]
      rw [← hCK_at, cycPermList_getElem CK hCK_nd hCK_ne (2 + K.P1.length + j) (by omega)]
      have hmod : (2 + K.P1.length + j + 1) % CK.length = 2 + K.P1.length + (j + 1) :=
        Nat.mod_eq_of_lt (by omega)
      have h2 : CK[(2 + K.P1.length + j + 1) % CK.length]'(Nat.mod_lt _ (by omega)) =
          CK[2 + K.P1.length + (j + 1)]'(by omega) := by congr 1
      rw [h2]; dsimp only [CK]; rw [List.getElem_append_right (by simp; omega)]
      have hsub : 2 + K.P1.length + (j + 1) - (x :: K.P1).length = j + 2 := by simp; omega
      simp only [hsub, List.getElem_cons_succ]
  -- Translate t_raw and Q_out to K'.pm
  have hQ_out_av : ∀ u ∈ Q_out, u ≠ x ∧ u ≠ K'.pm.symm y ∧ u ∉ K'.P0 ∧ u ∉ K'.P1 ∧ u ∉ K'.P2 ∧ u ∉ K'.P3 := by
    intro u hu
    have h1 := hQ_out_av_raw u hu
    have h2 := hQ_out_0 u hu
    have h3 := hQ_out_1 u hu
    rw [hKf_P1_eq, List.mem_reverse, List.mem_cons] at h3
    push Not at h3
    refine ⟨h1.1, by rw [hK'_sy]; exact h3.1, by rw [hK'_P0]; exact h3.2, ?_,
            by rw [hK'_P2]; exact hQ_out_2 u hu, by rw [hK'_P3]; exact hQ_out_3 u hu⟩
    rw [hK'_P1_mem]; push Not; exact ⟨by rw [← hKf_sy]; exact h1.2, h2⟩
  have hQ_out_pm : ∀ u ∈ Q_out, K'.pm u = Kf.pm u := fun u hu ↦ by
    have ha := hQ_out_av u hu
    exact hK'_pm_eq_Kf u ha.1 (fun h ↦ ha.2.2.2.1 ((hK'_P1_mem u).mpr (Or.inl h)))
      (fun h ↦ ha.2.2.2.1 ((hK'_P1_mem u).mpr (Or.inr h))) (by rw [← hK'_sy]; exact ha.2.1)
      (by rw [← hK'_P0]; exact ha.2.2.1)
  have ht_out_ex : ∃ t_out, ((t_out = x ∨ t_out ∈ K'.P0) ∨ t_out ∈ K'.P2 ∨ t_out ∈ K'.P3) ∧
      K'.pm t_out = K.flip01.pm t_raw := by
    rcases ht_raw with h1 | h2 | h3
    · obtain ⟨b', hb', hbpm⟩ := hKf_P1_pm t_raw h1
      refine ⟨b', Or.inl (by rw [hK'_P0]; exact hb'), ?_⟩
      rcases hb' with rfl | hb0
      · rw [hbpm]; exact hK'_fw 0
      · rw [hK'_pm_P0 b' hb0, ← hbpm]
    · refine ⟨t_raw, Or.inr (Or.inl (by rw [hK'_P2]; exact h2)), ?_⟩
      have ha := K.hP2_av t_raw h2
      have hulu1 : t_raw ≠ K.lastU 1 := fun h ↦ K.h12 _ (h ▸ List.getLast_mem K.hP1_ne) h2
      have huKf0 : t_raw ∉ Kf.P0 := fun h ↦ Kf.h02 _ h (by rw [hKf_P2]; exact h2)
      rw [hK'_pm_eq_Kf t_raw ha.1 hulu1 huKf0 ha.2 (fun h ↦ K.h02 _ h h2), hKf_pm]
    · refine ⟨t_raw, Or.inr (Or.inr (by rw [hK'_P3]; exact h3)), ?_⟩
      have ha := K.hP3_av t_raw h3
      have hulu1 : t_raw ≠ K.lastU 1 := fun h ↦ K.h13 _ (h ▸ List.getLast_mem K.hP1_ne) h3
      have huKf0 : t_raw ∉ Kf.P0 := fun h ↦ Kf.h03 _ h (by rw [hKf_P3]; exact h3)
      rw [hK'_pm_eq_Kf t_raw ha.1 hulu1 huKf0 ha.2 (fun h ↦ K.h03 _ h h3), hKf_pm]
  obtain ⟨t_out, ht_out, ht_out_pm⟩ := ht_out_ex
  have hQ_out : AltChain H K'.pm (K'.lastU 1) (K'.pm t_out) Q_out := by
    rw [hK'_lu 1, ← hKf_sy, ht_out_pm]
    exact altChain_change_pm hQ_out_raw fun u hu ↦ by rw [hQ_out_pm u hu, hKf_pm]
  -- Extend Q_in along K.flip01.P0 to x, then truncate at Kf.P0 ++ Q_out
  obtain ⟨Q_ext, hQ_ext, hQ_ext_sub⟩ := fourFan_flip01_extend_to_x K ht_in hQ_in
    (fun u hu ↦ ⟨(hQ_in_av u hu).1, (hQ_in_av u hu).2.1, (hQ_in_av u hu).2.2.1, (hQ_in_av u hu).2.2.2.1⟩)
  have hQ_ext_av_base : ∀ u ∈ Q_ext, u ≠ x ∧ u ≠ K.pm.symm y ∧ u ∉ K.P0 ∧ u ∉ K.P2 ∧ u ∉ K.P3 ∧ u ≠ K.lastU 1 := by
    intro u hu
    rcases hQ_ext_sub u hu with h1 | h2
    · have ha := hQ_in_av u h1
      exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2,
        fun h ↦ ha.2.2.2.1 (h ▸ List.getLast_mem K.hP1_ne)⟩
    · rw [hKf_P0_eq, List.mem_reverse] at h2
      have h1 := List.dropLast_subset _ h2
      have ha := K.hP1_av u h1
      refine ⟨ha.1, ha.2, fun h ↦ K.h01 _ h h1, fun h ↦ K.h12 _ h1 h, fun h ↦ K.h13 _ h1 h, ?_⟩
      intro heq
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp h2
      rw [List.length_dropLast] at hj
      rw [List.getElem_dropLast] at hget
      have hlast : K.P1[K.P1.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil K.hP1_ne) Nat.one_pos) = K.lastU 1 :=
        (List.getLast_eq_getElem K.hP1_ne).symm
      have hinj := (List.nodup_iff_injective_getElem.mp K.hP1.nodup)
        (a₁ := ⟨j, by omega⟩) (a₂ := ⟨K.P1.length - 1, by omega⟩) (hget.trans (heq.trans hlast.symm))
      have : j = K.P1.length - 1 := congrArg Fin.val hinj
      omega
  have hKf0_to_K'P1 : ∀ v ∈ Kf.P0, ∃ t_in' ∈ K'.P1, K'.pm t_in' = K.flip01.pm v := by
    intro v hv0
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv0
    let CKf : List U := (x :: Kf.P1) ++ (Kf.pm.symm y :: Kf.P0)
    have hCKf_ne : CKf ≠ [] := List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _
    have hx_ne_fsy : x ≠ Kf.pm.symm y := fun h ↦ Kf.hxy ((congrArg Kf.pm h).trans (Kf.pm.apply_symm_apply y))
    have hCKf_nd : CKf.Nodup := by
      rw [List.nodup_append]
      refine ⟨List.nodup_cons.mpr ⟨fun h ↦ (Kf.hP1_av x h).1 rfl, Kf.hP1.nodup⟩,
              List.nodup_cons.mpr ⟨fun h ↦ (Kf.hP0_av _ h).2 rfl, Kf.hP0.nodup⟩, ?_⟩
      intro a ha b hb hab; subst hab
      rcases List.mem_cons.mp ha with rfl | h1
      · rcases List.mem_cons.mp hb with h | h
        · exact hx_ne_fsy h
        · exact (Kf.hP0_av a h).1 rfl
      · rcases List.mem_cons.mp hb with h | h
        · exact (Kf.hP1_av _ h1).2 h
        · exact Kf.h01 _ h h1
    have hCKf_len : CKf.length = 1 + Kf.P1.length + 1 + Kf.P0.length := by simp [CKf]; omega
    cases j with
    | zero =>
      refine ⟨Kf.pm.symm y, (hK'_P1_mem _).mpr (Or.inl hKf_sy_eq), ?_⟩
      change Kf.pm (cycPermList CKf hCKf_nd hCKf_ne (Kf.pm.symm y)) = _
      rw [← hKf_pm]; congr 1
      have hC_at : CKf[1 + Kf.P1.length]'(by omega) = Kf.pm.symm y := by
        dsimp only [CKf]; rw [List.getElem_append_right (by simp)]
        have hsub : 1 + Kf.P1.length - (x :: Kf.P1).length = 0 := by simp; omega
        simp only [hsub, List.getElem_cons_zero]
      rw [← hC_at, cycPermList_getElem CKf hCKf_nd hCKf_ne (1 + Kf.P1.length) (by omega)]
      have hmod : (1 + Kf.P1.length + 1) % CKf.length = 2 + Kf.P1.length := by
        have hlt : 1 + Kf.P1.length + 1 < CKf.length := by omega
        rw [Nat.mod_eq_of_lt hlt]; omega
      have h2 : CKf[(1 + Kf.P1.length + 1) % CKf.length]'(Nat.mod_lt _ (by omega)) =
          CKf[2 + Kf.P1.length]'(by omega) := by congr 1
      rw [h2]; dsimp only [CKf]; rw [List.getElem_append_right (by dsimp; omega)]
      have hsub : 2 + Kf.P1.length - (x :: Kf.P1).length = 1 := by simp; omega
      simp only [hsub, List.getElem_cons_succ]
    | succ k =>
      refine ⟨Kf.P0[k]'(by omega), (hK'_P1_mem _).mpr (Or.inr (List.getElem_mem (by omega))), ?_⟩
      change Kf.pm (cycPermList CKf hCKf_nd hCKf_ne (Kf.P0[k]'(by omega))) = _
      rw [← hKf_pm]; congr 1
      have hC_at : CKf[2 + Kf.P1.length + k]'(by omega) = Kf.P0[k]'(by omega) := by
        dsimp only [CKf]; rw [List.getElem_append_right (by simp; omega)]
        have hsub : 2 + Kf.P1.length + k - (x :: Kf.P1).length = k + 1 := by simp; omega
        simp only [hsub, List.getElem_cons_succ]
      rw [← hC_at, cycPermList_getElem CKf hCKf_nd hCKf_ne (2 + Kf.P1.length + k) (by omega)]
      have hmod : (2 + Kf.P1.length + k + 1) % CKf.length = 2 + Kf.P1.length + (k + 1) :=
        Nat.mod_eq_of_lt (by omega)
      have h2 : CKf[(2 + Kf.P1.length + k + 1) % CKf.length]'(Nat.mod_lt _ (by omega)) =
          CKf[2 + Kf.P1.length + (k + 1)]'(by omega) := by congr 1
      rw [h2]; dsimp only [CKf]; rw [List.getElem_append_right (by simp; omega)]
      have hsub : 2 + Kf.P1.length + (k + 1) - (x :: Kf.P1).length = k + 2 := by simp; omega
      simp only [hsub, List.getElem_cons_succ]
  have hK'P1_pm_K : ∀ v ∈ K'.P1, v ∉ K.P1 → ∃ t' ∈ K'.P1, K'.pm t' = K.pm v := by
    intro v hv1' hv1
    rcases (hK'_P1_mem v).mp hv1' with rfl | hv0
    · exact absurd (List.getLast_mem K.hP1_ne) hv1
    · obtain ⟨t', ht', hpm'⟩ := hKf0_to_K'P1 v hv0
      refine ⟨t', ht', hpm'.trans ?_⟩
      exact Kf_pm_out v (K'.hP1_av v hv1').1 (by rw [← hK'_sy]; exact (K'.hP1_av v hv1').2)
        (by rw [← hK'_P0]; exact fun h ↦ K'.h01 _ h hv1') hv1
  refine ⟨K', t_out, Q_out, hK'_P0, hK'_P2, hK'_P3, hK'_fw, hK'_lu, hK'_pm_eq_K_out, hK'_pm_P0, hK'_sy,
    fun u hu ↦ ⟨(K'.hP1_av u hu).1, by rw [← hK'_sy]; exact (K'.hP1_av u hu).2,
      by rw [← hK'_P0]; exact fun h ↦ K'.h01 _ h hu,
      by rw [← hK'_P2]; exact fun h ↦ K'.h12 _ hu h,
      by rw [← hK'_P3]; exact fun h ↦ K'.h13 _ hu h⟩,
    hK'P1_pm_K, ht_out, hQ_out, hQ_out_av, ?_⟩
  by_cases hhit : ∃ u ∈ Q_ext, u ∈ Kf.P0 ++ Q_out
  · obtain ⟨v, L', hvM, hvE, hL', hL'_sub, hL'_noM⟩ := altChain_truncate_at_list hQ_ext hhit
    have hL'_av : ∀ u ∈ L', u ≠ x ∧ u ≠ K'.pm.symm y ∧ u ∉ K'.P0 ∧ u ∉ K'.P1 ∧ u ∉ K'.P2 ∧ u ∉ K'.P3 := by
      intro u hu
      have hb := hQ_ext_av_base u (hL'_sub u hu)
      have hno := hL'_noM u hu
      rw [List.mem_append] at hno; push Not at hno
      refine ⟨hb.1, by rw [hK'_sy]; exact hb.2.1, by rw [hK'_P0]; exact hb.2.2.1, ?_,
              by rw [hK'_P2]; exact hb.2.2.2.1, by rw [hK'_P3]; exact hb.2.2.2.2.1⟩
      rw [hK'_P1_mem]; push Not; exact ⟨hb.2.2.2.2.2, hno.1⟩
    have hL'_pm : ∀ u ∈ L', K'.pm u = K.flip01.pm u := fun u hu ↦ by
      have ha := hL'_av u hu
      have hb := hQ_ext_av_base u (hL'_sub u hu)
      have hno := hL'_noM u hu; rw [List.mem_append] at hno; push Not at hno
      rw [← hKf_pm]; exact hK'_pm_eq_Kf u ha.1 hb.2.2.2.2.2 hno.1 hb.2.1 hb.2.2.1
    rcases List.mem_append.mp hvM with hv0 | hvQ
    · -- Hit Kf.P0: K.flip01.pm v = Kf.pm v = K'.pm t_in' for some t_in' ∈ K'.P1!
      obtain ⟨t_in', ht_in', hpm_in'⟩ := hKf0_to_K'P1 v hv0
      left
      refine ⟨t_in', L', ht_in', ?_, fun u hu ↦ by
        rcases hQ_ext_sub u (hL'_sub u hu) with h1 | h2
        · exact Or.inl h1
        · rw [hKf_P0_eq, List.mem_reverse] at h2; exact Or.inr h2,
        hL'_av, fun u hu hQ ↦ hL'_noM u hu (List.mem_append_right _ hQ)⟩
      rw [hpm_in']
      exact altChain_change_pm hL' hL'_pm
    · -- Hit Q_out: merge L' with suffix of Q_out to get Q_cross!
      right
      obtain ⟨_, hQ_suf⟩ := altChain_split hQ_out hvQ
      let R := Q_out.drop (Q_out.idxOf v + 1)
      have hL'_K' : AltChain H K'.pm s_in (K'.pm v) L' := by
        rw [hQ_out_pm v hvQ, hKf_pm]
        exact altChain_change_pm hL' hL'_pm
      have hdisj : ∀ u ∈ L', u ∉ R := fun u hu hR ↦
        hL'_noM u hu (List.mem_append_right _ (List.mem_of_mem_drop hR))
      have hv_not_L' : v ∉ L' := fun hvL ↦ hL'_noM v hvL (List.mem_append_right _ hvQ)
      have hv_not_R : v ∉ R := by
        intro hvR
        obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hvR
        rw [List.length_drop] at hj; rw [List.getElem_drop] at heq
        have hidx_lt : Q_out.idxOf v < Q_out.length := List.idxOf_lt_length_of_mem hvQ
        have heq_idx := (List.nodup_iff_injective_getElem.mp hQ_out.nodup)
          (a₁ := ⟨Q_out.idxOf v + 1 + j, by omega⟩) (a₂ := ⟨Q_out.idxOf v, hidx_lt⟩)
          (heq.trans (List.getElem_idxOf hidx_lt).symm)
        have : Q_out.idxOf v + 1 + j = Q_out.idxOf v := congrArg Fin.val heq_idx
        omega
      refine ⟨L' ++ v :: R, altChain_append_mid hL'_K' hQ_suf hv_not_L' hv_not_R hdisj, ?_⟩
      intro u hu
      rcases List.mem_append.mp hu with h1 | h2
      · exact hL'_av u h1
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact hQ_out_av u hvQ
        · exact hQ_out_av u (List.mem_of_mem_drop h3)
  · -- Q_ext never hits Kf.P0 ++ Q_out: it reaches K.flip01.pm x = K.firstW 1 = K'.firstW 1 = K'.pm (K'.P1.head)!
    push Not at hhit
    have hQ_ext_av : ∀ u ∈ Q_ext, u ≠ x ∧ u ≠ K'.pm.symm y ∧ u ∉ K'.P0 ∧ u ∉ K'.P1 ∧ u ∉ K'.P2 ∧ u ∉ K'.P3 := by
      intro u hu
      have hb := hQ_ext_av_base u hu
      have hno := hhit u hu; rw [List.mem_append] at hno; push Not at hno
      refine ⟨hb.1, by rw [hK'_sy]; exact hb.2.1, by rw [hK'_P0]; exact hb.2.2.1, ?_,
              by rw [hK'_P2]; exact hb.2.2.2.1, by rw [hK'_P3]; exact hb.2.2.2.2.1⟩
      rw [hK'_P1_mem]; push Not; exact ⟨hb.2.2.2.2.2, hno.1⟩
    have hQ_ext_pm : ∀ u ∈ Q_ext, K'.pm u = K.flip01.pm u := fun u hu ↦ by
      have ha := hQ_ext_av u hu
      have hb := hQ_ext_av_base u hu
      have hno := hhit u hu; rw [List.mem_append] at hno; push Not at hno
      rw [← hKf_pm]; exact hK'_pm_eq_Kf u ha.1 hb.2.2.2.2.2 hno.1 hb.2.1 hb.2.2.1
    left
    refine ⟨K'.P1.head K'.hP1_ne, Q_ext, List.head_mem K'.hP1_ne, ?_, fun u hu ↦ by
      rcases hQ_ext_sub u hu with h1 | h2
      · exact Or.inl h1
      · rw [hKf_P0_eq, List.mem_reverse] at h2; exact Or.inr h2,
      hQ_ext_av, fun u hu hQ ↦ hhit u hu (List.mem_append_right _ hQ)⟩
    have hpm_hd : K'.pm (K'.P1.head K'.hP1_ne) = K.flip01.pm x := by
      change K'.firstW 1 = K.flip01.firstW 0
      rw [hK'_fw 1, K.flip01_firstW.1]
    rw [hpm_hd]
    exact altChain_change_pm hQ_ext hQ_ext_pm


/-- Planar Disjointness Helper 1 (P1 vs P3 across C02 = P0 U P2). -/
lemma fourFan_disjoint_P1_P3 {H : BipGraph U W} (hbr : H.IsBrace) (h4 : 4 ≤ Fintype.card U)
    (M : SphereBipMap H) {x : U} {y : W} (hnonadj : ¬ H.adj x y)
    (hnc : ¬ ∃ (d1 d2 : Dart H), d1.tail = Sum.inl x ∧ d2.tail = Sum.inr y ∧ M.faceOf d1 = M.faceOf d2)
    (K : WellFittedFourFan H x y)
    (m k1 k2 k3 : ℕ) (hk1 : 0 < k1) (hk12 : k1 < k2) (hk23 : k2 < k3) (hk3m : k3 < m)
    (hm_inj : ∀ i j, i < m → j < m → (M.σ^[i]) ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩ =
      (M.σ^[j]) ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩ → i = j)
    (hd1 : (M.σ^[k1]) ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩ = ⟨((x, K.firstW 1), false), K.firstW_adj 1⟩)
    (hd2 : (M.σ^[k2]) ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩ = ⟨((x, K.firstW 2), false), K.firstW_adj 2⟩)
    (hd3 : (M.σ^[k3]) ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩ = ⟨((x, K.firstW 3), false), K.firstW_adj 3⟩)
    {a1 : U} {b1 : W} {L1 : List U} (hL1 : AltChain H K.pm a1 b1 L1)
    (hL1_av : ∀ u ∈ L1, u ≠ x ∧ u ≠ K.pm.symm y ∧ u ∉ K.P0 ∧ u ∉ K.P2)
    (hL1_P1 : a1 ∈ K.P1 ∨ ∃ t1 ∈ K.P1, b1 = K.pm t1)
    {a3 : U} {b3 : W} {L3 : List U} (hL3 : AltChain H K.pm a3 b3 L3)
    (hL3_av : ∀ u ∈ L3, u ≠ x ∧ u ≠ K.pm.symm y ∧ u ∉ K.P0 ∧ u ∉ K.P2)
    (hL3_P3 : a3 ∈ K.P3 ∨ ∃ t3 ∈ K.P3, b3 = K.pm t3) :
    ∀ u ∈ L1, u ∉ L3 := by
  let d0 : Dart H := ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩
  let d1 : Dart H := ⟨((x, K.firstW 1), false), K.firstW_adj 1⟩
  let d2 : Dart H := ⟨((x, K.firstW 2), false), K.firstW_adj 2⟩
  let d3 : Dart H := ⟨((x, K.firstW 3), false), K.firstW_adj 3⟩
  let K02 := K.swap12
  obtain ⟨xC, S, hxC_x, hσ0, hσ1, _, _, hP1_S, hP3_S, _, hS_reach, _⟩ :=
    fourFan_cycle_S_and_ear hbr h4 M hnonadj hnc K02
  have htail_iter : ∀ k, ((M.σ^[k]) d0).tail = Sum.inl x := fun k ↦ by
    induction k with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
  have hf_step : ∀ k < m,
      (k = 0 ∨ k = k2 → S (M.faceOf ((M.σ^[k + 1]) d0)) ≠ S (M.faceOf ((M.σ^[k]) d0))) ∧
      (k ≠ 0 → k ≠ k2 → S (M.faceOf ((M.σ^[k + 1]) d0)) = S (M.faceOf ((M.σ^[k]) d0))) := by
    intro k hk
    have hiff := hxC_x ((M.σ^[k]) d0) (htail_iter k)
    have hkeq : xC ((M.σ^[k]) d0).edge ≠ 0 ↔ k = 0 ∨ k = k2 := by
      rw [hiff]; change ((M.σ^[k]) d0).1.1.2 = K.firstW 0 ∨ ((M.σ^[k]) d0).1.1.2 = K.firstW 2 ↔ _
      constructor
      · rintro (h | h)
        · left; exact hm_inj k 0 hk (by omega) (by
            have ht := htail_iter k; rcases hd : (M.σ^[k]) d0 with ⟨⟨⟨u', w'⟩, b'⟩, hadj'⟩
            rw [hd] at ht h; cases b'; · simp [Dart.tail] at ht; subst ht; simp at h; subst h; rfl
            · simp [Dart.tail] at ht)
        · right; exact hm_inj k k2 hk (by omega) (by
            rw [hd2]; have ht := htail_iter k; rcases hd : (M.σ^[k]) d0 with ⟨⟨⟨u', w'⟩, b'⟩, hadj'⟩
            rw [hd] at ht h; cases b'; · simp [Dart.tail] at ht; subst ht; simp at h; subst h; rfl
            · simp [Dart.tail] at ht)
      · rintro (rfl | rfl)
        · left; rfl
        · right; rw [hd2]
    exact ⟨fun h ↦ by rw [Function.iterate_succ_apply']; exact hσ1 _ (hkeq.mpr h),
      fun h0 h2 ↦ by rw [Function.iterate_succ_apply']; exact hσ0 _ (Classical.byContradiction fun hne ↦ by
        rcases hkeq.mp hne with rfl | rfl <;> contradiction)⟩
  obtain ⟨_, hmid, hhi⟩ := zmod2_two_flips (fun k ↦ S (M.faceOf ((M.σ^[k]) d0))) 0 k2 m (by omega) (by omega) hf_step
  have hS_d1_ne_d3 : S (M.faceOf d1) ≠ S (M.faceOf d3) := by
    dsimp only [d1, d3]; rw [← hd1, ← hd3, hmid k1 hk1 (by omega), hhi k3 hk23 (by omega)]
    intro h; exact (by decide : (1 : ZMod 2) ≠ 0) (by simpa using h)
  let B02 : Set (U ⊕ W) := {v | ∃ u, (u = x ∨ u = K.pm.symm y ∨ u ∈ K.P0 ∨ u ∈ K.P2) ∧ (v = Sum.inl u ∨ v = Sum.inr (K.pm u))}
  have hB02 : ∀ u, (u = x ∨ u = K02.pm.symm y ∨ u ∈ K02.P0 ∨ u ∈ K02.P1) → Sum.inl u ∈ B02 ∧ Sum.inr (K02.pm u) ∈ B02 :=
    fun u hu ↦ ⟨⟨u, hu, Or.inl rfl⟩, ⟨u, hu, Or.inr rfl⟩⟩
  have hnotB : ∀ u, u ≠ x → u ≠ K.pm.symm y → u ∉ K.P0 → u ∉ K.P2 → Sum.inl u ∉ B02 ∧ Sum.inr (K.pm u) ∉ B02 := by
    intro u hux husy h0 h2
    have hn : ¬ (u = x ∨ u = K.pm.symm y ∨ u ∈ K.P0 ∨ u ∈ K.P2) := by
      rintro (h | h | h | h); exact hux h; exact husy h; exact h0 h; exact h2 h
    refine ⟨?_, ?_⟩
    · rintro ⟨w, hw, heq | heq⟩; exact hn ((Sum.inl.inj heq) ▸ hw); cases heq
    · rintro ⟨w, hw, heq | heq⟩; cases heq; exact hn ((K.pm.injective (Sum.inr.inj heq)) ▸ hw)
  intro u hu1 hu3
  have hS_u_1 : S (M.faceOf ⟨((u, K.pm u), false), K.hpm u⟩) = S (M.faceOf d1) := by
    have hL1_ne : L1 ≠ [] := List.ne_nil_of_mem hu1
    have hreach_hd := altChain_bipReachAvoiding K.hpm hL1 hL1_ne B02
      (fun v hv ↦ hnotB v (hL1_av v hv).1 (hL1_av v hv).2.1 (hL1_av v hv).2.2.1 (hL1_av v hv).2.2.2) u hu1
    rcases hL1_P1 with ha1 | ⟨t1, ht1, rfl⟩
    · have haB := hnotB a1 (K.hP1_av a1 ha1).1 (K.hP1_av a1 ha1).2 (fun h ↦ K.h01 a1 h ha1) (K.h12 a1 ha1)
      have hhd_B := hnotB (L1.head hL1_ne) (hL1_av _ (List.head_mem hL1_ne)).1 (hL1_av _ (List.head_mem hL1_ne)).2.1
        (hL1_av _ (List.head_mem hL1_ne)).2.2.1 (hL1_av _ (List.head_mem hL1_ne)).2.2.2
      have h1 : BipReachAvoiding H B02 (Sum.inl a1) (Sum.inr (K.pm (L1.head hL1_ne))) := by
        have hpos : 0 < L1.length := List.length_pos_of_ne_nil hL1_ne
        rw [List.head_eq_getElem_zero hL1_ne] at hhd_B ⊢
        exact BipReachAvoiding.stepU (BipReachAvoiding.refl haB.1) (hL1.head_adj hpos) hhd_B.2
      have hr := h1.trans hreach_hd
      have hEq := hS_reach B02 hB02 hr ⟨((a1, K.pm a1), false), K.hpm a1⟩ ⟨((u, K.pm u), false), K.hpm u⟩ rfl rfl
      rw [hP1_S a1 ha1 _ rfl] at hEq; exact hEq.symm
    · have htB := hnotB t1 (K.hP1_av t1 ht1).1 (K.hP1_av t1 ht1).2 (fun h ↦ K.h01 t1 h ht1) (K.h12 t1 ht1)
      have hlast_mem : L1[L1.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hL1_ne) Nat.one_pos) ∈ L1 :=
        List.getElem_mem _
      have hreach_last := altChain_bipReachAvoiding K.hpm hL1 hL1_ne B02
        (fun v hv ↦ hnotB v (hL1_av v hv).1 (hL1_av v hv).2.1 (hL1_av v hv).2.2.1 (hL1_av v hv).2.2.2) _ hlast_mem
      have hpos1 : 0 < L1.length := List.length_pos_of_ne_nil hL1_ne
      have hr_t1 : BipReachAvoiding H B02 (Sum.inr (K.pm (L1.head hL1_ne))) (Sum.inl t1) :=
        BipReachAvoiding.stepW (BipReachAvoiding.stepU hreach_last (hL1.last_adj hpos1) htB.2)
          (K.hpm t1) htB.1
      have hr := (bipReachAvoiding_symm hr_t1).trans hreach_hd
      have hEq := hS_reach B02 hB02 hr ⟨((t1, K.pm t1), false), K.hpm t1⟩ ⟨((u, K.pm u), false), K.hpm u⟩ rfl rfl
      rw [hP1_S t1 ht1 _ rfl] at hEq; exact hEq.symm
  have hS_u_3 : S (M.faceOf ⟨((u, K.pm u), false), K.hpm u⟩) = S (M.faceOf d3) := by
    have hL3_ne : L3 ≠ [] := List.ne_nil_of_mem hu3
    have hreach_hd := altChain_bipReachAvoiding K.hpm hL3 hL3_ne B02
      (fun v hv ↦ hnotB v (hL3_av v hv).1 (hL3_av v hv).2.1 (hL3_av v hv).2.2.1 (hL3_av v hv).2.2.2) u hu3
    rcases hL3_P3 with ha3 | ⟨t3, ht3, rfl⟩
    · have haB := hnotB a3 (K.hP3_av a3 ha3).1 (K.hP3_av a3 ha3).2 (fun h ↦ K.h03 a3 h ha3) (fun h ↦ K.h23 a3 h ha3)
      have hhd_B := hnotB (L3.head hL3_ne) (hL3_av _ (List.head_mem hL3_ne)).1 (hL3_av _ (List.head_mem hL3_ne)).2.1
        (hL3_av _ (List.head_mem hL3_ne)).2.2.1 (hL3_av _ (List.head_mem hL3_ne)).2.2.2
      have h1 : BipReachAvoiding H B02 (Sum.inl a3) (Sum.inr (K.pm (L3.head hL3_ne))) := by
        have hpos : 0 < L3.length := List.length_pos_of_ne_nil hL3_ne
        rw [List.head_eq_getElem_zero hL3_ne] at hhd_B ⊢
        exact BipReachAvoiding.stepU (BipReachAvoiding.refl haB.1) (hL3.head_adj hpos) hhd_B.2
      have hr := h1.trans hreach_hd
      have hEq := hS_reach B02 hB02 hr ⟨((a3, K.pm a3), false), K.hpm a3⟩ ⟨((u, K.pm u), false), K.hpm u⟩ rfl rfl
      rw [hP3_S a3 ha3 _ rfl] at hEq; exact hEq.symm
    · have htB := hnotB t3 (K.hP3_av t3 ht3).1 (K.hP3_av t3 ht3).2 (fun h ↦ K.h03 t3 h ht3) (fun h ↦ K.h23 t3 h ht3)
      have hlast_mem : L3[L3.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hL3_ne) Nat.one_pos) ∈ L3 :=
        List.getElem_mem _
      have hreach_last := altChain_bipReachAvoiding K.hpm hL3 hL3_ne B02
        (fun v hv ↦ hnotB v (hL3_av v hv).1 (hL3_av v hv).2.1 (hL3_av v hv).2.2.1 (hL3_av v hv).2.2.2) _ hlast_mem
      have hpos3 : 0 < L3.length := List.length_pos_of_ne_nil hL3_ne
      have hr_t3 : BipReachAvoiding H B02 (Sum.inr (K.pm (L3.head hL3_ne))) (Sum.inl t3) :=
        BipReachAvoiding.stepW (BipReachAvoiding.stepU hreach_last (hL3.last_adj hpos3) htB.2)
          (K.hpm t3) htB.1
      have hr := (bipReachAvoiding_symm hr_t3).trans hreach_hd
      have hEq := hS_reach B02 hB02 hr ⟨((t3, K.pm t3), false), K.hpm t3⟩ ⟨((u, K.pm u), false), K.hpm u⟩ rfl rfl
      rw [hP3_S t3 ht3 _ rfl] at hEq; exact hEq.symm
  exact hS_d1_ne_d3 (hS_u_1.symm.trans hS_u_3)

end PlanarH34cClose

end MathLean.Erdos151.D5.BicBoth

-- === Merged from hbicBoth_caseB_case5_part15.lean ===
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace MathLean.Erdos151.D5.BicBoth

open MathLean.Erdos151.C4 MathLean.Erdos151.D1 MathLean.Erdos151.D2 MathLean.Erdos151.D3
open MathLean.Erdos151.D4 MathLean.Erdos151.D5 MathLean.Erdos151.D5.SphereMap MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.CaseB2 MathLean.Erdos151.D5.BicW MathLean.Erdos151.D5.BicWCaseB

section PlanarH34cTheorem

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

private lemma mem_dropLast_of_ne_getLast {α : Type*} {L : List α} (hne : L ≠ []) {a : α}
    (hmem : a ∈ L) (hne_last : a ≠ L.getLast hne) : a ∈ L.dropLast := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
  have hlt : i < L.length - 1 := by
    by_contra hge
    have hi_eq : i = L.length - 1 := by omega
    apply hne_last; rw [List.getLast_eq_getElem hne]; congr 1
  exact List.mem_iff_getElem.mpr ⟨i, by rw [List.length_dropLast]; exact hlt, by rw [List.getElem_dropLast]⟩

private lemma altChain_change_pm' {H : BipGraph U W} {pm1 pm2 : U → W} {a : U} {b : W} {L : List U}
    (hL : AltChain H pm1 a b L) (heq : ∀ u ∈ L, pm2 u = pm1 u) :
    AltChain H pm2 a b L :=
  ⟨hL.nodup, hL.empty_adj,
   fun h ↦ by rw [heq _ (List.getElem_mem h)]; exact hL.head_adj h,
   fun k hk ↦ by rw [heq _ (List.getElem_mem hk)]; exact hL.mid_adj k hk,
   hL.last_adj⟩

/-- Cyclic rotation of a 4-fan: shifts `(0, 1, 2, 3) ↦ (1, 2, 3, 0)`. -/
def WellFittedFourFan.rot1 {H : BipGraph U W} {x : U} {y : W}
    (K : WellFittedFourFan H x y) : WellFittedFourFan H x y :=
  K.flip01.swap12.swap23

lemma fourFan_rot1_props {H : BipGraph U W} {x : U} {y : W}
    (K : WellFittedFourFan H x y) :
    let Kr := K.rot1
    Kr.firstW 0 = K.firstW 1 ∧ Kr.firstW 1 = K.firstW 2 ∧
    Kr.firstW 2 = K.firstW 3 ∧ Kr.firstW 3 = K.firstW 0 ∧
    Kr.lastU 0 = K.lastU 1 ∧ Kr.lastU 1 = K.lastU 2 ∧
    Kr.lastU 2 = K.lastU 3 ∧ Kr.lastU 3 = K.lastU 0 ∧
    Kr.P0 = K.P1.dropLast.reverse ∧ Kr.P1 = K.P2 ∧ Kr.P2 = K.P3 ∧
    Kr.P3 = (K.pm.symm y :: K.P0).reverse ∧ Kr.pm = K.flip01.pm := by
  exact ⟨K.flip01_firstW.1, K.flip01_firstW.2.2.1, K.flip01_firstW.2.2.2, K.flip01_firstW.2.1,
         K.flip01_lastU.1, K.flip01_lastU.2.2.1, K.flip01_lastU.2.2.2, K.flip01_lastU.2.1,
         rfl, rfl, rfl, rfl, rfl⟩

/-- Cyclic orbit shift helper for `(M.σ^[k]) d0`. -/
lemma sigma_orbit_shift {H : BipGraph U W} (M : SphereBipMap H) (d0 : Dart H)
    (m k1 k2 k3 : ℕ) (hk1 : 0 < k1) (hk12 : k1 < k2) (hk23 : k2 < k3) (hk3m : k3 < m)
    (hm_per : (M.σ^[m]) d0 = d0)
    (hm_inj : ∀ i j, i < m → j < m → (M.σ^[i]) d0 = (M.σ^[j]) d0 → i = j)
    (d1 d2 d3 : Dart H) (hd1 : (M.σ^[k1]) d0 = d1) (hd2 : (M.σ^[k2]) d0 = d2) (hd3 : (M.σ^[k3]) d0 = d3) :
    (∀ i j, i < m → j < m → (M.σ^[i]) d1 = (M.σ^[j]) d1 → i = j) ∧
    (M.σ^[m]) d1 = d1 ∧
    (M.σ^[k2 - k1]) d1 = d2 ∧ (M.σ^[k3 - k1]) d1 = d3 ∧ (M.σ^[m - k1]) d1 = d0 := by
  have hmod : ∀ n, (M.σ^[n]) d0 = (M.σ^[n % m]) d0 := fun n ↦ by
    have hdiv : n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
    conv_lhs => rw [hdiv, Nat.add_comm, Function.iterate_add_apply]
    have hmul : ∀ q, (M.σ^[m * q]) d0 = d0 := fun q ↦ by
      induction q with
      | zero => rfl
      | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hm_per, ih]
    rw [hmul]
  have hshift : ∀ i, (M.σ^[i]) d1 = (M.σ^[(i + k1) % m]) d0 := fun i ↦ by
    rw [← hd1, ← Function.iterate_add_apply, hmod]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj heq
    rw [hshift i, hshift j] at heq
    have h := hm_inj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) heq
    by_cases hi1 : i + k1 < m <;> by_cases hj1 : j + k1 < m
    · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at h; omega
    · rw [Nat.mod_eq_of_lt hi1, show (j + k1) % m = j + k1 - m by
        have := Nat.mod_eq_sub_mod (show m ≤ j + k1 by omega); rw [this, Nat.mod_eq_of_lt (by omega)]] at h; omega
    · rw [Nat.mod_eq_of_lt hj1, show (i + k1) % m = i + k1 - m by
        have := Nat.mod_eq_sub_mod (show m ≤ i + k1 by omega); rw [this, Nat.mod_eq_of_lt (by omega)]] at h; omega
    · rw [show (i + k1) % m = i + k1 - m by
        have := Nat.mod_eq_sub_mod (show m ≤ i + k1 by omega); rw [this, Nat.mod_eq_of_lt (by omega)],
        show (j + k1) % m = j + k1 - m by
        have := Nat.mod_eq_sub_mod (show m ≤ j + k1 by omega); rw [this, Nat.mod_eq_of_lt (by omega)]] at h; omega
  · rw [hshift m, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), hd1]
  · rw [← hd1, ← Function.iterate_add_apply, show k2 - k1 + k1 = k2 by omega, hd2]
  · rw [← hd1, ← Function.iterate_add_apply, show k3 - k1 + k1 = k3 by omega, hd3]
  · rw [← hd1, ← Function.iterate_add_apply, show m - k1 + k1 = m by omega, hm_per]

/-- **Planar Disjointness Helper 2 (`P2` vs `{sy} ∪ P0` across `C₁₃ = P1 ∪ P3`):**
Derived directly from `fourFan_disjoint_P1_P3` on `K.rot1`. -/
lemma fourFan_disjoint_P2_P0 {H : BipGraph U W} (hbr : H.IsBrace) (h4 : 4 ≤ Fintype.card U)
    (M : SphereBipMap H) {x : U} {y : W} (hnonadj : ¬ H.adj x y)
    (hnc : ¬ ∃ (d1 d2 : Dart H), d1.tail = Sum.inl x ∧ d2.tail = Sum.inr y ∧ M.faceOf d1 = M.faceOf d2)
    (K : WellFittedFourFan H x y)
    (m k1 k2 k3 : ℕ) (hk1 : 0 < k1) (hk12 : k1 < k2) (hk23 : k2 < k3) (hk3m : k3 < m)
    (hm_per : (M.σ^[m]) ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩ = ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩)
    (hm_inj : ∀ i j, i < m → j < m → (M.σ^[i]) ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩ =
      (M.σ^[j]) ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩ → i = j)
    (hd1 : (M.σ^[k1]) ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩ = ⟨((x, K.firstW 1), false), K.firstW_adj 1⟩)
    (hd2 : (M.σ^[k2]) ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩ = ⟨((x, K.firstW 2), false), K.firstW_adj 2⟩)
    (hd3 : (M.σ^[k3]) ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩ = ⟨((x, K.firstW 3), false), K.firstW_adj 3⟩)
    {a2 : U} {b2 : W} {L2 : List U} (hL2 : AltChain H K.pm a2 b2 L2)
    (hL2_av : ∀ u ∈ L2, u ≠ x ∧ u ≠ K.pm.symm y ∧ u ∉ K.P0 ∧ u ∉ K.P1 ∧ u ∉ K.P3)
    (hL2_P2 : a2 ∈ K.P2 ∨ ∃ t2 ∈ K.P2, b2 = K.pm t2)
    {a0 : U} {b0 : W} {L0 : List U} (hL0 : AltChain H K.pm a0 b0 L0)
    (hL0_av : ∀ u ∈ L0, u ≠ x ∧ u ≠ K.pm.symm y ∧ u ∉ K.P0 ∧ u ∉ K.P1 ∧ u ∉ K.P3)
    (hL0_P0 : a0 = K.pm.symm y ∨ a0 ∈ K.P0) :
    ∀ u ∈ L2, u ∉ L0 := by
  let Kr := K.rot1
  obtain ⟨hfw0, hfw1, hfw2, hfw3, hlu0, _, _, _, hP0, hP1, hP2, hP3, hpm_eq⟩ := fourFan_rot1_props K
  obtain ⟨hpm_out, _, _, hsy_f, _, _, _⟩ := fourFan_flip01_pm_props K
  obtain ⟨hr_inj, _, hr1, hr2, hr3⟩ := sigma_orbit_shift M ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩
    m k1 k2 k3 hk1 hk12 hk23 hk3m hm_per hm_inj
    ⟨((x, K.firstW 1), false), K.firstW_adj 1⟩ ⟨((x, K.firstW 2), false), K.firstW_adj 2⟩
    ⟨((x, K.firstW 3), false), K.firstW_adj 3⟩ hd1 hd2 hd3
  have hd_eq0 : (⟨((x, Kr.firstW 0), false), Kr.firstW_adj 0⟩ : Dart H) = ⟨((x, K.firstW 1), false), K.firstW_adj 1⟩ :=
    Subtype.ext (Prod.ext (Prod.ext rfl hfw0) rfl)
  have hd_eq1 : (⟨((x, Kr.firstW 1), false), Kr.firstW_adj 1⟩ : Dart H) = ⟨((x, K.firstW 2), false), K.firstW_adj 2⟩ :=
    Subtype.ext (Prod.ext (Prod.ext rfl hfw1) rfl)
  have hd_eq2 : (⟨((x, Kr.firstW 2), false), Kr.firstW_adj 2⟩ : Dart H) = ⟨((x, K.firstW 3), false), K.firstW_adj 3⟩ :=
    Subtype.ext (Prod.ext (Prod.ext rfl hfw2) rfl)
  have hd_eq3 : (⟨((x, Kr.firstW 3), false), Kr.firstW_adj 3⟩ : Dart H) = ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩ :=
    Subtype.ext (Prod.ext (Prod.ext rfl hfw3) rfl)
  have hL2_r : AltChain H Kr.pm a2 b2 L2 :=
    altChain_change_pm' hL2 fun u hu ↦ by
      rw [hpm_eq]; exact hpm_out u (hL2_av u hu).1 (hL2_av u hu).2.1 (hL2_av u hu).2.2.1 (hL2_av u hu).2.2.2.1
  have hL0_r : AltChain H Kr.pm a0 b0 L0 :=
    altChain_change_pm' hL0 fun u hu ↦ by
      rw [hpm_eq]; exact hpm_out u (hL0_av u hu).1 (hL0_av u hu).2.1 (hL0_av u hu).2.2.1 (hL0_av u hu).2.2.2.1
  have hL2_av_r : ∀ u ∈ L2, u ≠ x ∧ u ≠ Kr.pm.symm y ∧ u ∉ Kr.P0 ∧ u ∉ Kr.P2 := fun u hu ↦
    ⟨(hL2_av u hu).1,
     fun h ↦ (hL2_av u hu).2.2.2.1 (by rw [h]; change Kr.lastU 0 ∈ K.P1; rw [hlu0]; exact List.getLast_mem K.hP1_ne),
     fun h ↦ (hL2_av u hu).2.2.2.1 (by rw [hP0, List.mem_reverse] at h; exact List.dropLast_subset _ h),
     by rw [hP2]; exact (hL2_av u hu).2.2.2.2⟩
  have hL0_av_r : ∀ u ∈ L0, u ≠ x ∧ u ≠ Kr.pm.symm y ∧ u ∉ Kr.P0 ∧ u ∉ Kr.P2 := fun u hu ↦
    ⟨(hL0_av u hu).1,
     fun h ↦ (hL0_av u hu).2.2.2.1 (by rw [h]; change Kr.lastU 0 ∈ K.P1; rw [hlu0]; exact List.getLast_mem K.hP1_ne),
     fun h ↦ (hL0_av u hu).2.2.2.1 (by rw [hP0, List.mem_reverse] at h; exact List.dropLast_subset _ h),
     by rw [hP2]; exact (hL0_av u hu).2.2.2.2⟩
  have hL2_P1 : a2 ∈ Kr.P1 ∨ ∃ t2 ∈ Kr.P1, b2 = Kr.pm t2 := by
    rcases hL2_P2 with h | ⟨t2, ht2, rfl⟩
    · exact Or.inl (by rw [hP1]; exact h)
    · refine Or.inr ⟨t2, by rw [hP1]; exact ht2, ?_⟩
      rw [hpm_eq]
      exact (hpm_out t2 (K.hP2_av t2 ht2).1 (K.hP2_av t2 ht2).2 (fun h ↦ K.h02 _ h ht2) (fun h ↦ K.h12 _ h ht2)).symm
  have hL0_P3 : a0 ∈ Kr.P3 ∨ ∃ t3 ∈ Kr.P3, b0 = Kr.pm t3 :=
    Or.inl (by rw [hP3, List.mem_reverse, List.mem_cons]; exact hL0_P0)
  exact fourFan_disjoint_P1_P3 hbr h4 M hnonadj hnc Kr m (k2 - k1) (k3 - k1) (m - k1)
    (by omega) (by omega) (by omega) (by omega)
    (by rw [hd_eq0]; exact hr_inj) (by rw [hd_eq0, hd_eq1]; exact hr1)
    (by rw [hd_eq0, hd_eq2]; exact hr2) (by rw [hd_eq0, hd_eq3]; exact hr3)
    hL2_r hL2_av_r hL2_P1 hL0_r hL0_av_r hL0_P3

/-- **Sector `23` Ear Lemma:**
Extracts an ear `E23` inside Sector `23` (either `P2 → P3` or `P3 → P2`) such that `E23` is
disjoint from EVERY `AltChain` avoiding `{x, sy} ∪ P2 ∪ P3` that starts or ends in `{sy} ∪ P0 ∪ P1`. -/
lemma fourFan_ear_sector23 {H : BipGraph U W} (hbr : H.IsBrace) (h4 : 4 ≤ Fintype.card U)
    (M : SphereBipMap H) {x : U} {y : W} (hnonadj : ¬ H.adj x y)
    (hnc : ¬ ∃ (d1 d2 : Dart H), d1.tail = Sum.inl x ∧ d2.tail = Sum.inr y ∧ M.faceOf d1 = M.faceOf d2)
    (K : WellFittedFourFan H x y)
    (m k1 k2 k3 : ℕ) (hk1 : 0 < k1) (hk12 : k1 < k2) (hk23 : k2 < k3) (hk3m : k3 < m)
    (hm_inj : ∀ i j, i < m → j < m → (M.σ^[i]) ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩ =
      (M.σ^[j]) ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩ → i = j)
    (hd1 : (M.σ^[k1]) ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩ = ⟨((x, K.firstW 1), false), K.firstW_adj 1⟩)
    (hd2 : (M.σ^[k2]) ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩ = ⟨((x, K.firstW 2), false), K.firstW_adj 2⟩)
    (hd3 : (M.σ^[k3]) ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩ = ⟨((x, K.firstW 3), false), K.firstW_adj 3⟩) :
    ∃ (E23 : List U),
      (∀ u ∈ E23, u ≠ x ∧ u ≠ K.pm.symm y ∧ u ∉ K.P0 ∧ u ∉ K.P1 ∧ u ∉ K.P2 ∧ u ∉ K.P3) ∧
      ((∃ b ∈ K.P3, ∃ a ∈ K.P2, AltChain H K.pm b (K.pm a) E23) ∨
       (∃ a ∈ K.P2, ∃ b ∈ K.P3, AltChain H K.pm a (K.pm b) E23)) ∧
      (∀ {pm' : U ≃ W} {a : U} {b : W} {L : List U},
        (∀ u, H.adj u (pm' u)) →
        AltChain H pm' a b L →
        (∀ u ∈ L, u ≠ x ∧ u ≠ K.pm.symm y ∧ u ∉ K.P2 ∧ u ∉ K.P3 ∧
          pm' u ≠ y ∧ (∀ v ∈ K.P2, pm' u ≠ K.pm v) ∧ (∀ v ∈ K.P3, pm' u ≠ K.pm v)) →
        (a ∈ K.P1 ∨ a = K.pm.symm y ∨ a ∈ K.P0) →
        ∀ u ∈ E23, u ∉ L) := by
  classical
  let d0 : Dart H := ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩
  let d1 : Dart H := ⟨((x, K.firstW 1), false), K.firstW_adj 1⟩
  let d2 : Dart H := ⟨((x, K.firstW 2), false), K.firstW_adj 2⟩
  let d3 : Dart H := ⟨((x, K.firstW 3), false), K.firstW_adj 3⟩
  let K32 := K.swap13.flip01.swap12
  obtain ⟨hK32_pm_out, hK32_P0_mem, hK32_sy, hK32_P1, hK32_P2_mem, hK32_P3, hK32_pm_P0⟩ :=
    fourFan_K32_pm_props K
  have hK32_fw0 : K32.firstW 0 = K.firstW 3 := K.swap13.flip01_firstW.1
  have hK32_fw1 : K32.firstW 1 = K.firstW 2 := K.swap13.flip01_firstW.2.2.1
  have hK32_fw2 : K32.firstW 2 = K.firstW 0 := K.swap13.flip01_firstW.2.1
  have hK32_fw3 : K32.firstW 3 = K.firstW 1 := K.swap13.flip01_firstW.2.2.2
  have htail_iter : ∀ k, ((M.σ^[k]) d0).tail = Sum.inl x := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', M.tail_σ, ih]
  obtain ⟨xC2, S2, hxC2_x, hσ2_0, hσ2_1, _, _, hS2_P0, hS2_P1, _, hS2_reach, hEar2⟩ :=
    fourFan_cycle_S_and_ear hbr h4 M hnonadj hnc K32
  have hfl2 : ∀ k < m, (S2 (M.faceOf ((M.σ^[k + 1]) d0)) ≠ S2 (M.faceOf ((M.σ^[k]) d0))) ↔ (k = k2 ∨ k = k3) := by
    intro k hk
    rw [Function.iterate_succ_apply']
    have hfl : (S2 (M.faceOf (M.σ ((M.σ^[k]) d0))) ≠ S2 (M.faceOf ((M.σ^[k]) d0))) ↔
        xC2 ((M.σ^[k]) d0).edge ≠ 0 :=
      ⟨fun hne hx0 ↦ hne (hσ2_0 _ hx0), fun hx1 ↦ hσ2_1 _ hx1⟩
    rw [hfl, hxC2_x _ (htail_iter k), hK32_fw0, hK32_fw1]
    constructor
    · rintro (h | h)
      · right; exact hm_inj k k3 hk (by omega) (by
          rw [hd3]; have ht := htail_iter k; rcases hd : (M.σ^[k]) d0 with ⟨⟨⟨u', w'⟩, b'⟩, hadj'⟩
          rw [hd] at ht h; cases b'; · simp [Dart.tail] at ht; subst ht; simp at h; subst h; rfl
          · simp [Dart.tail] at ht)
      · left; exact hm_inj k k2 hk (by omega) (by
          rw [hd2]; have ht := htail_iter k; rcases hd : (M.σ^[k]) d0 with ⟨⟨⟨u', w'⟩, b'⟩, hadj'⟩
          rw [hd] at ht h; cases b'; · simp [Dart.tail] at ht; subst ht; simp at h; subst h; rfl
          · simp [Dart.tail] at ht)
    · rintro (rfl | rfl)
      · right; rw [hd2]
      · left; rw [hd3]
  obtain ⟨h2_lo, _, _⟩ := zmod2_two_flips (fun k ↦ S2 (M.faceOf ((M.σ^[k]) d0))) k2 k3 m hk23 hk3m
    (fun k hk ↦ ⟨(hfl2 k hk).mpr, fun h1 h2 ↦ Classical.byContradiction fun hne ↦ by
      rcases (hfl2 k hk).mp hne with rfl | rfl <;> contradiction⟩)
  have hS2_d1 : S2 (M.faceOf d1) = S2 (M.faceOf d0) := by
    dsimp only [d1]; rw [← hd1]; exact h2_lo k1 (by omega)
  let s2 : ZMod 2 := S2 (M.faceOf d0) + 1
  have hs2_ne0 : S2 (M.faceOf ⟨((x, K32.firstW 2), false), K32.firstW_adj 2⟩) ≠ s2 := by
    have heq : (⟨((x, K32.firstW 2), false), K32.firstW_adj 2⟩ : Dart H) = d0 :=
      Subtype.ext (Prod.ext (Prod.ext rfl hK32_fw2) rfl)
    rw [heq]; dsimp only [s2]; intro h; exact (by decide : (1 : ZMod 2) ≠ 0) (by simpa using h.symm)
  have hs2_ne1 : S2 (M.faceOf ⟨((x, K32.firstW 3), false), K32.firstW_adj 3⟩) ≠ s2 := by
    have heq : (⟨((x, K32.firstW 3), false), K32.firstW_adj 3⟩ : Dart H) = d1 :=
      Subtype.ext (Prod.ext (Prod.ext rfl hK32_fw3) rfl)
    rw [heq, hS2_d1]; dsimp only [s2]; intro h; exact (by decide : (1 : ZMod 2) ≠ 0) (by simpa using h.symm)
  let B23 : Set (U ⊕ W) := {v | v = Sum.inl x ∨ v = Sum.inr y ∨
    (∃ u, (u ∈ K.P2 ∨ u ∈ K.P3) ∧ (v = Sum.inl u ∨ v = Sum.inr (K.pm u)))}
  have hB23 : ∀ u, (u = x ∨ u = K32.pm.symm y ∨ u ∈ K32.P0 ∨ u ∈ K32.P1) →
      Sum.inl u ∈ B23 ∧ Sum.inr (K32.pm u) ∈ B23 := by
    intro u hu
    rcases hu with rfl | rfl | h0 | h1
    · refine ⟨Or.inl rfl, Or.inr (Or.inr ⟨K.P3.head K.hP3_ne, Or.inr (List.head_mem K.hP3_ne), Or.inr ?_⟩)⟩
      exact congrArg Sum.inr hK32_fw0
    · refine ⟨Or.inr (Or.inr ⟨K32.pm.symm y, Or.inr (by rw [hK32_sy]; exact List.getLast_mem K.hP3_ne), Or.inl rfl⟩),
              Or.inr (Or.inl (congrArg Sum.inr (K32.pm.apply_symm_apply y)))⟩
    · obtain ⟨b', hb', hbpm⟩ := hK32_pm_P0 u (Or.inr h0)
      exact ⟨Or.inr (Or.inr ⟨u, Or.inr (List.dropLast_subset _ ((hK32_P0_mem u).mp h0)), Or.inl rfl⟩),
             Or.inr (Or.inr ⟨b', Or.inr hb', Or.inr (congrArg Sum.inr hbpm)⟩)⟩
    · rw [hK32_P1] at h1
      have hpm_u : K32.pm u = K.pm u :=
        hK32_pm_out u (K.hP2_av u h1).1 (K.hP2_av u h1).2 (fun h ↦ K.h02 _ h h1) (fun h ↦ K.h23 _ h1 h)
      exact ⟨Or.inr (Or.inr ⟨u, Or.inl h1, Or.inl rfl⟩),
             Or.inr (Or.inr ⟨u, Or.inl h1, Or.inr (congrArg Sum.inr hpm_u)⟩)⟩
  have hdisj_of_S : ∀ (E23 : List U),
      (∀ u ∈ E23, u ≠ x ∧ u ≠ K.pm.symm y ∧ u ∉ K.P0 ∧ u ∉ K.P1 ∧ u ∉ K.P2 ∧ u ∉ K.P3) →
      (∀ u ∈ E23, ∀ d : Dart H, d.tail = Sum.inl u → S2 (M.faceOf d) = s2) →
      ∀ {pm' : U ≃ W} {a : U} {b : W} {L : List U},
        (∀ u, H.adj u (pm' u)) → AltChain H pm' a b L →
        (∀ u ∈ L, u ≠ x ∧ u ≠ K.pm.symm y ∧ u ∉ K.P2 ∧ u ∉ K.P3 ∧
          pm' u ≠ y ∧ (∀ v ∈ K.P2, pm' u ≠ K.pm v) ∧ (∀ v ∈ K.P3, pm' u ≠ K.pm v)) →
        (a ∈ K.P1 ∨ a = K.pm.symm y ∨ a ∈ K.P0) → ∀ u ∈ E23, u ∉ L := by
    intro E23 _ hE_S pm' a b L hpm' hL hLav ha u huE huL
    have hL_ne : L ≠ [] := List.ne_nil_of_mem huL
    have hnotB_L : ∀ v ∈ L, Sum.inl v ∉ B23 ∧ Sum.inr (pm' v) ∉ B23 := by
      intro v hv
      have h := hLav v hv
      refine ⟨?_, ?_⟩
      · rintro (heq | heq | ⟨w, hw, heq | heq⟩)
        · exact h.1 (Sum.inl.inj heq)
        · cases heq
        · have hvw := Sum.inl.inj heq; subst hvw
          rcases hw with h2 | h3
          · exact h.2.2.1 h2
          · exact h.2.2.2.1 h3
        · cases heq
      · rintro (heq | heq | ⟨w, hw, heq | heq⟩)
        · cases heq
        · exact h.2.2.2.2.1 (Sum.inr.inj heq)
        · cases heq
        · rcases hw with h2 | h3
          · exact h.2.2.2.2.2.1 w h2 (Sum.inr.inj heq)
          · exact h.2.2.2.2.2.2 w h3 (Sum.inr.inj heq)
    have ha_notB : Sum.inl a ∉ B23 := by
      rintro (heq | heq | ⟨w, hw, heq | heq⟩)
      · rcases ha with h1 | rfl | h0
        · exact (K.hP1_av _ h1).1 (Sum.inl.inj heq)
        · exact K.hxy ((congrArg K.pm (Sum.inl.inj heq).symm).trans (K.pm.apply_symm_apply y))
        · exact (K.hP0_av _ h0).1 (Sum.inl.inj heq)
      · cases heq
      · have haw := Sum.inl.inj heq; subst haw
        rcases ha with h1 | rfl | h0 <;> rcases hw with h2 | h3
        · exact K.h12 _ h1 h2
        · exact K.h13 _ h1 h3
        · exact (K.hP2_av _ h2).2 rfl
        · exact (K.hP3_av _ h3).2 rfl
        · exact K.h02 _ h0 h2
        · exact K.h03 _ h0 h3
      · cases heq
    have hreach_hd := altChain_bipReachAvoiding hpm' hL hL_ne B23 hnotB_L u huL
    have hpos : 0 < L.length := List.length_pos_of_ne_nil hL_ne
    have hhd_B := hnotB_L (L.head hL_ne) (List.head_mem hL_ne)
    have h1 : BipReachAvoiding H B23 (Sum.inl a) (Sum.inr (pm' (L.head hL_ne))) := by
      rw [List.head_eq_getElem_zero hL_ne] at hhd_B ⊢
      exact BipReachAvoiding.stepU (BipReachAvoiding.refl ha_notB) (hL.head_adj hpos) hhd_B.2
    have hr := h1.trans hreach_hd
    let da : Dart H := ⟨((a, pm' a), false), hpm' a⟩
    let du : Dart H := ⟨((u, pm' u), false), hpm' u⟩
    have hEq := hS2_reach B23 hB23 hr da du rfl rfl
    rw [hE_S u huE du rfl] at hEq
    rcases ha with h1 | h0
    · rw [hS2_P1 a (by rw [hK32_P3]; exact h1) da rfl] at hEq; exact hs2_ne1 hEq
    · rw [hS2_P0 a ((hK32_P2_mem a).mpr h0) da rfl] at hEq; exact hs2_ne0 hEq
  rcases hEar2 s2 hs2_ne0 hs2_ne1 with ⟨b, a, E23, hb, ha, hE, hEav, hE0, hE1, hE2, hE3, hES⟩ |
      ⟨a, b, E23, ha, hb, hE, hEav, hE0, hE1, hE2, hE3, hES⟩
  · have hEav' : ∀ u ∈ E23, u ≠ x ∧ u ≠ K.pm.symm y ∧ u ∉ K.P0 ∧ u ∉ K.P1 ∧ u ∉ K.P2 ∧ u ∉ K.P3 := by
      intro u hu
      have h2 := hE2 u hu; rw [hK32_P2_mem] at h2; push Not at h2
      refine ⟨(hEav u hu).1, h2.1, h2.2, by rw [← hK32_P3]; exact hE3 u hu, by rw [← hK32_P1]; exact hE1 u hu, ?_⟩
      intro hu3
      by_cases hlast : u = K.P3.getLast K.hP3_ne
      · exact (hEav u hu).2 (hlast.trans hK32_sy.symm)
      · exact hE0 u hu ((hK32_P0_mem u).mpr (mem_dropLast_of_ne_getLast K.hP3_ne hu3 hlast))
    have hE_K : AltChain H K.pm b (K.pm a) E23 := by
      rw [hK32_P1] at ha
      have ha_pm : K32.pm a = K.pm a :=
        hK32_pm_out a (K.hP2_av a ha).1 (K.hP2_av a ha).2 (fun h ↦ K.h02 _ h ha) (fun h ↦ K.h23 _ ha h)
      rw [← ha_pm]
      exact altChain_change_pm' hE fun u hu ↦
        (hK32_pm_out u (hEav' u hu).1 (hEav' u hu).2.1 (hEav' u hu).2.2.1 (hEav' u hu).2.2.2.2.2).symm
    have hb3 : b ∈ K.P3 := by
      rcases hb with rfl | hb0
      · rw [hK32_sy]; exact List.getLast_mem K.hP3_ne
      · exact List.dropLast_subset _ ((hK32_P0_mem b).mp hb0)
    exact ⟨E23, hEav', Or.inl ⟨b, hb3, a, by rw [← hK32_P1]; exact ha, hE_K⟩, hdisj_of_S E23 hEav' hES.1⟩
  · have hEav' : ∀ u ∈ E23, u ≠ x ∧ u ≠ K.pm.symm y ∧ u ∉ K.P0 ∧ u ∉ K.P1 ∧ u ∉ K.P2 ∧ u ∉ K.P3 := by
      intro u hu
      have h2 := hE2 u hu; rw [hK32_P2_mem] at h2; push Not at h2
      refine ⟨(hEav u hu).1, h2.1, h2.2, by rw [← hK32_P3]; exact hE3 u hu, by rw [← hK32_P1]; exact hE1 u hu, ?_⟩
      intro hu3
      by_cases hlast : u = K.P3.getLast K.hP3_ne
      · exact (hEav u hu).2 (hlast.trans hK32_sy.symm)
      · exact hE0 u hu ((hK32_P0_mem u).mpr (mem_dropLast_of_ne_getLast K.hP3_ne hu3 hlast))
    obtain ⟨b', hb3, hbpm⟩ := hK32_pm_P0 b hb
    have hE_K : AltChain H K.pm a (K.pm b') E23 := by
      rw [← hbpm]
      exact altChain_change_pm' hE fun u hu ↦
        (hK32_pm_out u (hEav' u hu).1 (hEav' u hu).2.1 (hEav' u hu).2.2.1 (hEav' u hu).2.2.2.2.2).symm
    exact ⟨E23, hEav', Or.inr ⟨a, by rw [← hK32_P1]; exact ha, b', hb3, hE_K⟩, hdisj_of_S E23 hEav' hES.1⟩


/-- Helper: find the LAST element of `L` that belongs to `M` and split `L` there, giving a suffix
of `AltChain H pm s t L` starting at `v ∈ M` whose internal vertices all avoid `M`. -/
private lemma altChain_suffix_after_last_hit {H : BipGraph U W} {pm : U ≃ W} {s : U} {t : W} {L M : List U}
    (hL : AltChain H pm s t L) (hhit : ∃ u ∈ L, u ∈ M) :
    ∃ (v : U) (R : List U), v ∈ M ∧ v ∈ L ∧ AltChain H pm v t R ∧
      (∀ u ∈ R, u ∈ L) ∧ (∀ u ∈ R, u ∉ M) := by
  classical
  let S : Finset ℕ := (Finset.range L.length).filter (fun i ↦ ∃ hi : i < L.length, L[i]'hi ∈ M)
  have hSne : S.Nonempty := by
    obtain ⟨u, huL, huM⟩ := hhit
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp huL
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, huM⟩⟩
  let i₀ := S.max' hSne
  have hi₀_mem := S.max'_mem hSne
  obtain ⟨hi₀_lt, hi₀_M⟩ := (Finset.mem_filter.mp hi₀_mem).2
  let v := L[i₀]'hi₀_lt
  have hvL : v ∈ L := List.getElem_mem hi₀_lt
  have hidx : L.idxOf v = i₀ := by
    have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hvL)
    exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hL.nodup)
      (a₁ := ⟨L.idxOf v, List.idxOf_lt_length_of_mem hvL⟩) (a₂ := ⟨i₀, hi₀_lt⟩) h1)
  obtain ⟨_, hL2⟩ := altChain_split hL hvL
  refine ⟨v, L.drop (L.idxOf v + 1), hi₀_M, hvL, hL2, fun u hu ↦ List.mem_of_mem_drop hu, ?_⟩
  intro u hu huM
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
  rw [List.length_drop] at hj
  rw [List.getElem_drop] at huM
  have hj_L : L.idxOf v + 1 + j < L.length := by omega
  have hjS : L.idxOf v + 1 + j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_L, hj_L, huM⟩
  have hle : L.idxOf v + 1 + j ≤ i₀ := S.le_max' _ hjS
  omega

/-- H34c Core (assuming Step 0 gave t0 in K0.P1):
Runs Steps 1, 2, 3 of McCuaig Lemma 31 using fourFan_lemma31_step_P1 three times
and invokes hasMatchingMinor_heawood_of_H34e_H. -/
lemma h34c_of_t0_P1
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
    (uA uB : U) (huAB : (uA = u₁ ∧ uB = u₂) ∨ (uA = u₂ ∧ uB = u₁))
    (wA wB : W) (hwAB : (wA = w₁.1 ∧ wB = w₂.1) ∨ (wA = w₂.1 ∧ wB = w₁.1))
    (K0 : WellFittedFourFan (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂)
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩)
    (m k1 k2 k3 : ℕ) (hk1 : 0 < k1) (hk12 : k1 < k2) (hk23 : k2 < k3) (hk3m : k3 < m)
    (hm_per : (M.σ^[m]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, K0.firstW 0), false), K0.firstW_adj 0⟩ =
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, K0.firstW 0), false), K0.firstW_adj 0⟩)
    (hm_inj : ∀ i j, i < m → j < m →
      (M.σ^[i]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, K0.firstW 0), false), K0.firstW_adj 0⟩ =
      (M.σ^[j]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, K0.firstW 0), false), K0.firstW_adj 0⟩ → i = j)
    (hd1 : (M.σ^[k1]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, K0.firstW 0), false), K0.firstW_adj 0⟩ =
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, K0.firstW 1), false), K0.firstW_adj 1⟩)
    (hd2 : (M.σ^[k2]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, K0.firstW 0), false), K0.firstW_adj 0⟩ =
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, K0.firstW 2), false), K0.firstW_adj 2⟩)
    (hd3 : (M.σ^[k3]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, K0.firstW 0), false), K0.firstW_adj 0⟩ =
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, K0.firstW 3), false), K0.firstW_adj 3⟩)
    (h0x : G.adj uB (K0.firstW 0).1.1) (h0y : G.adj (K0.lastU 0).1.1 wB)
    (h1x : G.adj uA (K0.firstW 1).1.1) (h1y : G.adj (K0.lastU 1).1.1 wA)
    (h2x : G.adj uB (K0.firstW 2).1.1) (h2y : G.adj (K0.lastU 2).1.1 wB)
    (h3x : G.adj uA (K0.firstW 3).1.1) (h3y : G.adj (K0.lastU 3).1.1 wA)
    (t0 : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) (ht0 : t0 ∈ K0.P1)
    (Q0 : List {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
    (hQ0 : AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) K0.pm (K0.pm.symm ⟨w₁, hdegU.1⟩) (K0.pm t0) Q0)
    (hQ0_av : ∀ u ∈ Q0, u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧
      u ≠ K0.pm.symm ⟨w₁, hdegU.1⟩ ∧ u ∉ K0.P0 ∧ u ∉ K0.P1 ∧ u ∉ K0.P2 ∧ u ∉ K0.P3) :
    HasMatchingMinor HeawoodGraph.toBipGraph G := by
  classical
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  -- 1. Extract Sector 23 ear E23 on K0; since Q0 : sy -> P1, E23 must go P2 -> P3!
  obtain ⟨E23, hE23_av, hE23_dir, hE23_disj⟩ :=
    fourFan_ear_sector23 hbr h4 M hnonadj hnc K0 m k1 k2 k3 hk1 hk12 hk23 hk3m hm_inj hd1 hd2 hd3
  have hQ0_disj_E23 : ∀ u ∈ Q0, u ∉ E23 := fun u huQ huE ↦
    hE23_disj K0.hpm hQ0 (fun v hv ↦ by
      have ha := hQ0_av v hv
      refine ⟨ha.1, ha.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2,
              fun h ↦ ha.2.1 (K0.pm.injective (h.trans (K0.pm.apply_symm_apply y).symm)),
              fun w hw h ↦ ha.2.2.2.2.1 ((K0.pm.injective h) ▸ hw),
              fun w hw h ↦ ha.2.2.2.2.2 ((K0.pm.injective h) ▸ hw)⟩)
      (Or.inr (Or.inl rfl)) u huE huQ
  have hE23_fwd : ∃ a2 ∈ K0.P2, ∃ b3 ∈ K0.P3, AltChain H K0.pm a2 (K0.pm b3) E23 := by
    rcases hE23_dir with ⟨b3, hb3, a2, ha2, hE⟩ | h
    · exfalso
      exact not_pfaffian_bicBoth_fourFan_matching_ears_fwd hpf hadj hdegW hdegU uA uB huAB wA wB hwAB
        K0.swap23 h0x h1y h3x h3y h2x h2y (K0.pm.symm y) t0 (Or.inl rfl) ht0 Q0 hQ0
        (fun u hu ↦ ⟨(hQ0_av u hu).1, (hQ0_av u hu).2.1⟩)
        (fun u hu ↦ (hQ0_av u hu).2.2.1) (fun u hu ↦ (hQ0_av u hu).2.2.2.1)
        (fun u hu ↦ (hQ0_av u hu).2.2.2.2.2) (fun u hu ↦ (hQ0_av u hu).2.2.2.2.1)
        b3 a2 hb3 ha2 E23 hE
        (fun u hu ↦ ⟨(hE23_av u hu).1, (hE23_av u hu).2.1⟩)
        (fun u hu ↦ (hE23_av u hu).2.2.1) (fun u hu ↦ (hE23_av u hu).2.2.2.1)
        (fun u hu ↦ (hE23_av u hu).2.2.2.2.2) (fun u hu ↦ (hE23_av u hu).2.2.2.2.1)
        hQ0_disj_E23
    · exact h
  obtain ⟨e2, he2, e3, he3, hE23⟩ := hE23_fwd
  -- 2. STEP 1: Modify P1 of K0 via fourFan_lemma31_step_P1, preserving Q0!
  obtain ⟨K1, t1, Q1, hK1_P0, hK1_P2, hK1_P3, hK1_fw, hK1_lu, hK1_pm_out, _, hK1_sy,
          _, _, ht1_or, hQ1, hQ1_av, hQ0'_or⟩ :=
    fourFan_lemma31_step_P1 hbr K0 ht0 hQ0 hQ0_av
  have hK1_d0 : (⟨((x, K1.firstW 0), false), K1.firstW_adj 0⟩ : Dart H) = ⟨((x, K0.firstW 0), false), K0.firstW_adj 0⟩ :=
    Subtype.ext (Prod.ext (Prod.ext rfl (hK1_fw 0)) rfl)
  have hK1_d1 : (⟨((x, K1.firstW 1), false), K1.firstW_adj 1⟩ : Dart H) = ⟨((x, K0.firstW 1), false), K0.firstW_adj 1⟩ :=
    Subtype.ext (Prod.ext (Prod.ext rfl (hK1_fw 1)) rfl)
  have hK1_d2 : (⟨((x, K1.firstW 2), false), K1.firstW_adj 2⟩ : Dart H) = ⟨((x, K0.firstW 2), false), K0.firstW_adj 2⟩ :=
    Subtype.ext (Prod.ext (Prod.ext rfl (hK1_fw 2)) rfl)
  have hK1_d3 : (⟨((x, K1.firstW 3), false), K1.firstW_adj 3⟩ : Dart H) = ⟨((x, K0.firstW 3), false), K0.firstW_adj 3⟩ :=
    Subtype.ext (Prod.ext (Prod.ext rfl (hK1_fw 3)) rfl)
  have hK1_pm_P2 : ∀ v ∈ K0.P2, K1.pm v = K0.pm v := fun v hv ↦
    hK1_pm_out v (K0.hP2_av v hv).1 (K0.hP2_av v hv).2 (fun h ↦ K0.h02 _ h hv)
      (fun h ↦ K0.h12 _ h hv) (fun h ↦ K1.h12 _ h (by rw [hK1_P2]; exact hv))
  have hK1_pm_P3 : ∀ v ∈ K0.P3, K1.pm v = K0.pm v := fun v hv ↦
    hK1_pm_out v (K0.hP3_av v hv).1 (K0.hP3_av v hv).2 (fun h ↦ K0.h03 _ h hv)
      (fun h ↦ K0.h13 _ h hv) (fun h ↦ K1.h13 _ h (by rw [hK1_P3]; exact hv))
  have hK1_P1_disj_E23 : ∀ u ∈ K1.P1, u ∉ E23 := by
    intro u hu1 huE
    by_cases hlast : u = K1.lastU 1
    · exact (hE23_av u huE).2.2.2.1 (by rw [hlast, hK1_lu 1]; exact List.getLast_mem K0.hP1_ne)
    · have hu_f0 : u ∈ K1.flip01.P0 := by
        rw [(fourFan_flip01_pm_props K1).2.1, List.mem_reverse]
        exact mem_dropLast_of_ne_getLast K1.hP1_ne hu1 hlast
      have hK1f_pm_out := (fourFan_flip01_pm_props K1).1
      exact hE23_disj K1.flip01.hpm K1.flip01.hP0 (fun v hv ↦ by
        have hv1 : v ∈ K1.P1 := List.dropLast_subset _ (List.mem_reverse.mp hv)
        have ha := K1.hP1_av v hv1
        refine ⟨ha.1, by rw [← hK1_sy]; exact ha.2,
                fun h ↦ K1.h12 _ hv1 (by rw [hK1_P2]; exact h),
                fun h ↦ K1.h13 _ hv1 (by rw [hK1_P3]; exact h),
                fun h ↦ (K1.flip01.hP0_av v hv).2 (K1.flip01.pm.injective (h.trans (K1.flip01.pm.apply_symm_apply y).symm)),
                fun w hw h ↦ ?_, fun w hw h ↦ ?_⟩
        · have hw_pm : K1.flip01.pm w = K0.pm w := by
            rw [hK1f_pm_out w (K1.hP2_av w (by rw [hK1_P2]; exact hw)).1 (K1.hP2_av w (by rw [hK1_P2]; exact hw)).2
              (fun h0 ↦ K1.h02 _ h0 (by rw [hK1_P2]; exact hw)) (fun h1 ↦ K1.h12 _ h1 (by rw [hK1_P2]; exact hw))]
            exact hK1_pm_P2 w hw
          exact K1.h12 _ hv1 (by rw [hK1_P2]; exact (K1.flip01.pm.injective (h.trans hw_pm.symm)) ▸ hw)
        · have hw_pm : K1.flip01.pm w = K0.pm w := by
            rw [hK1f_pm_out w (K1.hP3_av w (by rw [hK1_P3]; exact hw)).1 (K1.hP3_av w (by rw [hK1_P3]; exact hw)).2
              (fun h0 ↦ K1.h03 _ h0 (by rw [hK1_P3]; exact hw)) (fun h1 ↦ K1.h13 _ h1 (by rw [hK1_P3]; exact hw))]
            exact hK1_pm_P3 w hw
          exact K1.h13 _ hv1 (by rw [hK1_P3]; exact (K1.flip01.pm.injective (h.trans hw_pm.symm)) ▸ hw))
        (Or.inl (by change K1.flip01.lastU 0 ∈ K0.P1; rw [K1.flip01_lastU.1, hK1_lu 1]; exact List.getLast_mem K0.hP1_ne)) u huE hu_f0
  have hQ1_disj_E23 : ∀ u ∈ Q1, u ∉ E23 := fun u huQ huE ↦
    hE23_disj K1.hpm hQ1 (fun v hv ↦ by
      have ha := hQ1_av v hv
      refine ⟨ha.1, by rw [← hK1_sy]; exact ha.2.1,
              by rw [← hK1_P2]; exact ha.2.2.2.2.1, by rw [← hK1_P3]; exact ha.2.2.2.2.2,
              fun h ↦ ha.2.1 (K1.pm.injective (h.trans (K1.pm.apply_symm_apply y).symm)),
              fun w hw h ↦ ha.2.2.2.2.1 (by rw [hK1_P2]; exact (K1.pm.injective (h.trans (hK1_pm_P2 w hw).symm)) ▸ hw),
              fun w hw h ↦ ha.2.2.2.2.2 (by rw [hK1_P3]; exact (K1.pm.injective (h.trans (hK1_pm_P3 w hw).symm)) ▸ hw)⟩)
      (Or.inl (by rw [hK1_lu 1]; exact List.getLast_mem K0.hP1_ne)) u huE huQ
  have hE23_K1 : AltChain H K1.pm e2 (K1.pm e3) E23 := by
    rw [hK1_pm_P3 e3 he3]
    exact altChain_change_pm' hE23 fun u hu ↦
      hK1_pm_out u (hE23_av u hu).1 (hE23_av u hu).2.1 (hE23_av u hu).2.2.1 (hE23_av u hu).2.2.2.1
        (fun h1 ↦ hK1_P1_disj_E23 u h1 hu)
  have ht1 : t1 ∈ K1.P2 := by
    rcases ht1_or with ht1_0 | ht1_2 | ht1_3
    · exfalso
      exact not_pfaffian_bicBoth_fourFan_matching_ears_bwd hpf hadj hdegW hdegU uA uB huAB wA wB hwAB
        K1.swap23 (by change G.adj (K1.lastU 0).1.1 wB; rw [hK1_lu 0]; exact h0y)
        (by change G.adj uA (K1.firstW 1).1.1; rw [hK1_fw 1]; exact h1x)
        (by change G.adj uA (K1.firstW 3).1.1; rw [hK1_fw 3]; exact h3x)
        (by change G.adj (K1.lastU 3).1.1 wA; rw [hK1_lu 3]; exact h3y)
        (by change G.adj uB (K1.firstW 2).1.1; rw [hK1_fw 2]; exact h2x)
        (by change G.adj (K1.lastU 2).1.1 wB; rw [hK1_lu 2]; exact h2y)
        (K1.lastU 1) t1 (List.getLast_mem K1.hP1_ne) ht1_0 Q1 hQ1
        (fun u hu ↦ ⟨(hQ1_av u hu).1, (hQ1_av u hu).2.1⟩)
        (fun u hu ↦ (hQ1_av u hu).2.2.1) (fun u hu ↦ (hQ1_av u hu).2.2.2.1)
        (fun u hu ↦ (hQ1_av u hu).2.2.2.2.2) (fun u hu ↦ (hQ1_av u hu).2.2.2.2.1)
        e2 e3 (by change e2 ∈ K1.P2; rw [hK1_P2]; exact he2) (by change e3 ∈ K1.P3; rw [hK1_P3]; exact he3) E23 hE23_K1
        (fun u hu ↦ ⟨(hE23_av u hu).1, by change u ≠ K1.pm.symm y; rw [hK1_sy]; exact (hE23_av u hu).2.1⟩)
        (fun u hu ↦ by change u ∉ K1.P0; rw [hK1_P0]; exact (hE23_av u hu).2.2.1)
        (fun u hu h1 ↦ hK1_P1_disj_E23 u h1 hu)
        (fun u hu ↦ by change u ∉ K1.P3; rw [hK1_P3]; exact (hE23_av u hu).2.2.2.2.2)
        (fun u hu ↦ by change u ∉ K1.P2; rw [hK1_P2]; exact (hE23_av u hu).2.2.2.2.1)
        hQ1_disj_E23
    · exact ht1_2
    · exfalso
      exact (fourFan_no_cross_P1_P3 hbr h4 M hnonadj hnc K1 m k1 k2 k3 hk1 hk12 hk23 hk3m
        (by rw [hK1_d0]; exact hm_inj) (by rw [hK1_d0, hK1_d1]; exact hd1)
        (by rw [hK1_d0, hK1_d2]; exact hd2) (by rw [hK1_d0, hK1_d3]; exact hd3)).1
        (K1.lastU 1) t1 Q1 (List.getLast_mem K1.hP1_ne) ht1_3 hQ1
        (fun u hu ↦ ⟨(hQ1_av u hu).1, (hQ1_av u hu).2.1, (hQ1_av u hu).2.2.1, (hQ1_av u hu).2.2.2.2.1⟩)
  have hQ0'_ex : ∃ (t0' : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) (Q0' : List _),
      t0' ∈ K1.P1 ∧ AltChain H K1.pm (K1.pm.symm y) (K1.pm t0') Q0' ∧
      (∀ u ∈ Q0', u ≠ x ∧ u ≠ K1.pm.symm y ∧ u ∉ K1.P0 ∧ u ∉ K1.P1 ∧ u ∉ K1.P2 ∧ u ∉ K1.P3) ∧
      (∀ u ∈ Q0', u ∉ Q1) := by
    rcases hQ0'_or with ⟨t0', Q0', ht0', hQ0', _, hQ0'_av, hQ0'_Q1⟩ | ⟨Q_cross, hQ_cross, hQ_cross_av⟩
    · exact ⟨t0', Q0', ht0', by rw [hK1_sy]; exact hQ0', hQ0'_av, hQ0'_Q1⟩
    · exfalso
      exact (fourFan_no_cross_P2_P0 hbr h4 M hnonadj hnc K1 m k1 k2 k3 hk1 hk12 hk23 hk3m
        (by rw [hK1_d0]; exact hm_inj) (by rw [hK1_d0, hK1_d1]; exact hd1)
        (by rw [hK1_d0, hK1_d2]; exact hd2) (by rw [hK1_d0, hK1_d3]; exact hd3)).2
        (K1.pm.symm y) t1 Q_cross (Or.inl rfl) ht1 (by rw [hK1_sy]; exact hQ_cross)
        (fun u hu ↦ ⟨(hQ_cross_av u hu).1, (hQ_cross_av u hu).2.1, (hQ_cross_av u hu).2.2.2.1, (hQ_cross_av u hu).2.2.2.2.2⟩)
  obtain ⟨t0', Q0', ht0', hQ0', hQ0'_av, hQ0'_Q1⟩ := hQ0'_ex
  -- 3. Extract Sector 30 ear E30 on K1 (via K1.rot1)! Since Q1 : P1 -> P2, E30 must go P3 -> {x} ∪ P0!
  let K1r := K1.rot1
  obtain ⟨hr_fw0, hr_fw1, hr_fw2, hr_fw3, hr_sy, _, _, _, hr_P0, hr_P1, hr_P2, hr_P3, hr_pm⟩ := fourFan_rot1_props K1
  have hr_sy : K1r.pm.symm y = K1.lastU 1 := hr_sy
  obtain ⟨hK1f_pm_out, _, _, _, _, hK1f_P1_pm, _⟩ := fourFan_flip01_pm_props K1
  obtain ⟨hr_inj, _, hr1, hr2, hr3⟩ := sigma_orbit_shift M ⟨((x, K1.firstW 0), false), K1.firstW_adj 0⟩
    m k1 k2 k3 hk1 hk12 hk23 hk3m (by rw [hK1_d0]; exact hm_per) (by rw [hK1_d0]; exact hm_inj)
    ⟨((x, K1.firstW 1), false), K1.firstW_adj 1⟩ ⟨((x, K1.firstW 2), false), K1.firstW_adj 2⟩
    ⟨((x, K1.firstW 3), false), K1.firstW_adj 3⟩
    (by rw [hK1_d0, hK1_d1]; exact hd1) (by rw [hK1_d0, hK1_d2]; exact hd2) (by rw [hK1_d0, hK1_d3]; exact hd3)
  have hK1r_d0 : (⟨((x, K1r.firstW 0), false), K1r.firstW_adj 0⟩ : Dart H) = ⟨((x, K1.firstW 1), false), K1.firstW_adj 1⟩ :=
    Subtype.ext (Prod.ext (Prod.ext rfl hr_fw0) rfl)
  have hK1r_d1 : (⟨((x, K1r.firstW 1), false), K1r.firstW_adj 1⟩ : Dart H) = ⟨((x, K1.firstW 2), false), K1.firstW_adj 2⟩ :=
    Subtype.ext (Prod.ext (Prod.ext rfl hr_fw1) rfl)
  have hK1r_d2 : (⟨((x, K1r.firstW 2), false), K1r.firstW_adj 2⟩ : Dart H) = ⟨((x, K1.firstW 3), false), K1.firstW_adj 3⟩ :=
    Subtype.ext (Prod.ext (Prod.ext rfl hr_fw2) rfl)
  have hK1r_d3 : (⟨((x, K1r.firstW 3), false), K1r.firstW_adj 3⟩ : Dart H) = ⟨((x, K1.firstW 0), false), K1.firstW_adj 0⟩ :=
    Subtype.ext (Prod.ext (Prod.ext rfl hr_fw3) rfl)
  obtain ⟨E30, hE30_av_r, hE30_dir_r, hE30_disj_r⟩ :=
    fourFan_ear_sector23 hbr h4 M hnonadj hnc K1r m (k2 - k1) (k3 - k1) (m - k1)
      (by omega) (by omega) (by omega) (by omega)
      (by rw [hK1r_d0]; exact hr_inj) (by rw [hK1r_d0, hK1r_d1]; exact hr1)
      (by rw [hK1r_d0, hK1r_d2]; exact hr2) (by rw [hK1r_d0, hK1r_d3]; exact hr3)
  have hE30_av : ∀ u ∈ E30, u ≠ x ∧ u ≠ K1.pm.symm y ∧ u ∉ K1.P0 ∧ u ∉ K1.P1 ∧ u ∉ K1.P2 ∧ u ∉ K1.P3 := by
    intro u hu
    have ha := hE30_av_r u hu
    have h3 := ha.2.2.2.2.2; rw [hr_P3, List.mem_reverse, List.mem_cons] at h3; push Not at h3
    refine ⟨ha.1, h3.1, h3.2, ?_, by rw [← hr_P1]; exact ha.2.2.2.1, by rw [← hr_P2]; exact ha.2.2.2.2.1⟩
    intro hu1
    by_cases hlast : u = K1.lastU 1
    · exact ha.2.1 (by rw [hr_sy]; exact hlast)
    · exact ha.2.2.1 (by rw [hr_P0, List.mem_reverse]; exact mem_dropLast_of_ne_getLast K1.hP1_ne hu1 hlast)
  have hQ1_disj_E30 : ∀ u ∈ Q1, u ∉ E30 := fun u huQ huE ↦
    hE30_disj_r K1.hpm hQ1 (fun v hv ↦ by
      have ha := hQ1_av v hv
      refine ⟨ha.1, fun h ↦ ha.2.2.2.1 (by rw [h, hr_sy]; exact List.getLast_mem K1.hP1_ne),
              by rw [hr_P2]; exact ha.2.2.2.2.2,
              by rw [hr_P3, List.mem_reverse, List.mem_cons]; push Not; exact ⟨ha.2.1, ha.2.2.1⟩,
              fun h ↦ ha.2.1 (K1.pm.injective (h.trans (K1.pm.apply_symm_apply y).symm)),
              fun w hw h ↦ by
                rw [hr_P2] at hw
                have hw_pm : K1r.pm w = K1.pm w := by
                  rw [hr_pm]; exact hK1f_pm_out w (K1.hP3_av w hw).1 (K1.hP3_av w hw).2 (fun h0 ↦ K1.h03 _ h0 hw) (fun h1 ↦ K1.h13 _ h1 hw)
                exact ha.2.2.2.2.2 ((K1.pm.injective (h.trans hw_pm)) ▸ hw),
              fun w hw h ↦ by
                obtain ⟨b', hb', hbpm⟩ := hK1f_P1_pm w hw
                rw [hr_pm, hbpm] at h
                rcases hb' with rfl | hb0
                · exact ha.1 (K1.pm.injective h)
                · exact ha.2.2.1 ((K1.pm.injective h) ▸ hb0)⟩)
      (Or.inr (Or.inl (by rw [hr_sy]))) u huE huQ
  have hE30_bwd : ∃ e3' ∈ K1.P3, ∃ e0', (e0' = x ∨ e0' ∈ K1.P0) ∧ AltChain H K1.pm e3' (K1.pm e0') E30 := by
    rcases hE30_dir_r with ⟨b0, hb0, a3, ha3, hE⟩ | ⟨a3, ha3, b0, hb0, hE⟩
    · exfalso
      rw [hr_P3, List.mem_reverse, List.mem_cons] at hb0
      rw [hr_P2] at ha3
      have ha3_pm : K1r.pm a3 = K1.pm a3 := by
        rw [hr_pm]; exact hK1f_pm_out a3 (K1.hP3_av a3 ha3).1 (K1.hP3_av a3 ha3).2 (fun h0 ↦ K1.h03 _ h0 ha3) (fun h1 ↦ K1.h13 _ h1 ha3)
      have hE_K1 : AltChain H K1.pm b0 (K1.pm a3) E30 := by
        rw [← ha3_pm]
        exact altChain_change_pm' hE fun u hu ↦ Eq.symm (by
          rw [hr_pm]; exact hK1f_pm_out u (hE30_av u hu).1 (hE30_av u hu).2.1 (hE30_av u hu).2.2.1 (hE30_av u hu).2.2.2.1)
      exact not_pfaffian_bicBoth_fourFan_matching_ears_fwd hpf hadj hdegW hdegU uA uB huAB wA wB hwAB
        K1.swap13.swap23 (by change G.adj uB (K1.firstW 0).1.1; rw [hK1_fw 0]; exact h0x)
        (by change G.adj (K1.lastU 3).1.1 wA; rw [hK1_lu 3]; exact h3y)
        (by change G.adj uA (K1.firstW 1).1.1; rw [hK1_fw 1]; exact h1x)
        (by change G.adj (K1.lastU 1).1.1 wA; rw [hK1_lu 1]; exact h1y)
        (by change G.adj uB (K1.firstW 2).1.1; rw [hK1_fw 2]; exact h2x)
        (by change G.adj (K1.lastU 2).1.1 wB; rw [hK1_lu 2]; exact h2y)
        b0 a3 hb0 ha3 E30 hE_K1
        (fun u hu ↦ ⟨(hE30_av u hu).1, (hE30_av u hu).2.1⟩)
        (fun u hu ↦ (hE30_av u hu).2.2.1) (fun u hu ↦ (hE30_av u hu).2.2.2.2.2)
        (fun u hu ↦ (hE30_av u hu).2.2.2.1) (fun u hu ↦ (hE30_av u hu).2.2.2.2.1)
        (K1.lastU 1) t1 (List.getLast_mem K1.hP1_ne) ht1 Q1 hQ1
        (fun u hu ↦ ⟨(hQ1_av u hu).1, (hQ1_av u hu).2.1⟩)
        (fun u hu ↦ (hQ1_av u hu).2.2.1) (fun u hu ↦ (hQ1_av u hu).2.2.2.2.2)
        (fun u hu ↦ (hQ1_av u hu).2.2.2.1) (fun u hu ↦ (hQ1_av u hu).2.2.2.2.1)
        (fun u huE huQ ↦ hQ1_disj_E30 u huQ huE)
    · rw [hr_P2] at ha3
      obtain ⟨e0', he0', hbpm⟩ := hK1f_P1_pm b0 hb0
      refine ⟨a3, ha3, e0', he0', ?_⟩
      rw [← hbpm, ← hr_pm]
      exact altChain_change_pm' hE fun u hu ↦ Eq.symm (by
        rw [hr_pm]; exact hK1f_pm_out u (hE30_av u hu).1 (hE30_av u hu).2.1 (hE30_av u hu).2.2.1 (hE30_av u hu).2.2.2.1)
  obtain ⟨e3', he3', e0', he0', hE30⟩ := hE30_bwd
  -- 4. STEP 2: Modify P2 of K1 (slot 1 of K1.swap12) via fourFan_lemma31_step_P1, preserving Q1!
  obtain ⟨K2s, t2, Q2, hK2s_P0, hK2s_P2, hK2s_P3, hK2s_fw, hK2s_lu, hK2s_pm_out, hK2s_pm_P0, hK2s_sy,
          _, hK2s_P1_pm_K1, ht2_or, hQ2, hQ2_av_s, hQ1'_or⟩ :=
    fourFan_lemma31_step_P1 hbr K1.swap12 ht1 hQ1
      (fun u hu ↦ ⟨(hQ1_av u hu).1, (hQ1_av u hu).2.1, (hQ1_av u hu).2.2.1,
                   (hQ1_av u hu).2.2.2.2.1, (hQ1_av u hu).2.2.2.1, (hQ1_av u hu).2.2.2.2.2⟩)
  let K2 := K2s.swap12
  have hK2_P0 : K2.P0 = K1.P0 := hK2s_P0
  have hK2_P1 : K2.P1 = K1.P1 := hK2s_P2
  have hK2_P3 : K2.P3 = K1.P3 := hK2s_P3
  have hK2_fw : ∀ i : Fin 4, K2.firstW i = K0.firstW i := fun i ↦ by
    fin_cases i
    · exact (hK2s_fw 0).trans (hK1_fw 0)
    · exact (hK2s_fw 2).trans (hK1_fw 1)
    · exact (hK2s_fw 1).trans (hK1_fw 2)
    · exact (hK2s_fw 3).trans (hK1_fw 3)
  have hK2_lu : ∀ i : Fin 4, K2.lastU i = K0.lastU i := fun i ↦ by
    fin_cases i
    · exact (hK2s_lu 0).trans (hK1_lu 0)
    · exact (hK2s_lu 2).trans (hK1_lu 1)
    · exact (hK2s_lu 1).trans (hK1_lu 2)
    · exact (hK2s_lu 3).trans (hK1_lu 3)
  have hK2_sy : K2.pm.symm y = K1.pm.symm y := hK2s_sy
  have hK2_d0 : (⟨((x, K2.firstW 0), false), K2.firstW_adj 0⟩ : Dart H) = ⟨((x, K0.firstW 0), false), K0.firstW_adj 0⟩ :=
    Subtype.ext (Prod.ext (Prod.ext rfl (hK2_fw 0)) rfl)
  have hK2_d1 : (⟨((x, K2.firstW 1), false), K2.firstW_adj 1⟩ : Dart H) = ⟨((x, K0.firstW 1), false), K0.firstW_adj 1⟩ :=
    Subtype.ext (Prod.ext (Prod.ext rfl (hK2_fw 1)) rfl)
  have hK2_d2 : (⟨((x, K2.firstW 2), false), K2.firstW_adj 2⟩ : Dart H) = ⟨((x, K0.firstW 2), false), K0.firstW_adj 2⟩ :=
    Subtype.ext (Prod.ext (Prod.ext rfl (hK2_fw 2)) rfl)
  have hK2_d3 : (⟨((x, K2.firstW 3), false), K2.firstW_adj 3⟩ : Dart H) = ⟨((x, K0.firstW 3), false), K0.firstW_adj 3⟩ :=
    Subtype.ext (Prod.ext (Prod.ext rfl (hK2_fw 3)) rfl)
  have hQ2_av : ∀ u ∈ Q2, u ≠ x ∧ u ≠ K2.pm.symm y ∧ u ∉ K2.P0 ∧ u ∉ K2.P1 ∧ u ∉ K2.P2 ∧ u ∉ K2.P3 := fun u hu ↦
    ⟨(hQ2_av_s u hu).1, (hQ2_av_s u hu).2.1, (hQ2_av_s u hu).2.2.1,
     (hQ2_av_s u hu).2.2.2.2.1, (hQ2_av_s u hu).2.2.2.1, (hQ2_av_s u hu).2.2.2.2.2⟩
  have hK2_pm_P1 : ∀ v ∈ K1.P1, K2.pm v = K1.pm v := fun v hv ↦
    hK2s_pm_out v (K1.hP1_av v hv).1 (K1.hP1_av v hv).2 (fun h ↦ K1.h01 _ h hv)
      (fun h ↦ K1.h12 _ hv h) (fun h ↦ K2.h12 _ (by rw [hK2_P1]; exact hv) h)
  have hK2_pm_P3 : ∀ v ∈ K1.P3, K2.pm v = K1.pm v := fun v hv ↦
    hK2s_pm_out v (K1.hP3_av v hv).1 (K1.hP3_av v hv).2 (fun h ↦ K1.h03 _ h hv)
      (fun h ↦ K1.h23 _ h hv) (fun h ↦ K2.h23 _ h (by rw [hK2_P3]; exact hv))
  have hK2_P2_disj_E30 : ∀ u ∈ K2.P2, u ∉ E30 := by
    intro u hu2 huE
    by_cases hlast : u = K2.lastU 2
    · exact (hE30_av u huE).2.2.2.2.1 (by rw [hlast, hK2_lu 2, ← hK1_lu 2]; exact List.getLast_mem K1.hP2_ne)
    · have hu_f0 : u ∈ K2s.flip01.P0 := by
        rw [(fourFan_flip01_pm_props K2s).2.1, List.mem_reverse]
        exact mem_dropLast_of_ne_getLast K2.hP2_ne hu2 hlast
      have hK2sf_pm_out := (fourFan_flip01_pm_props K2s).1
      exact hE30_disj_r K2s.flip01.hpm K2s.flip01.hP0 (fun v hv ↦ by
        have hv2 : v ∈ K2.P2 := List.dropLast_subset _ (List.mem_reverse.mp hv)
        have ha := K2.hP2_av v hv2
        refine ⟨ha.1, fun h ↦ K2.h12 _ (by rw [hK2_P1, h, hr_sy]; exact List.getLast_mem K1.hP1_ne) hv2,
                fun h ↦ K2.h23 _ hv2 (by rw [hK2_P3, ← hr_P2]; exact h),
                by rw [hr_P3, List.mem_reverse, List.mem_cons]; push Not; exact ⟨by rw [← hK2_sy]; exact ha.2, fun h0 ↦ K2.h02 _ (by rw [hK2_P0]; exact h0) hv2⟩,
                fun h ↦ (K2s.flip01.hP0_av v hv).2 (K2s.flip01.pm.injective (h.trans (K2s.flip01.pm.apply_symm_apply y).symm)),
                fun w hw h ↦ ?_, fun w hw h ↦ ?_⟩
        · rw [hr_P2] at hw
          have hw_pm1 : K1r.pm w = K1.pm w := by
            rw [hr_pm]; exact hK1f_pm_out w (K1.hP3_av w hw).1 (K1.hP3_av w hw).2 (fun h0 ↦ K1.h03 _ h0 hw) (fun h1 ↦ K1.h13 _ h1 hw)
          have hw_pm2 : K2s.flip01.pm w = K1.pm w := by
            rw [hK2sf_pm_out w (K2.hP3_av w (by rw [hK2_P3]; exact hw)).1 (K2.hP3_av w (by rw [hK2_P3]; exact hw)).2
              (fun h0 ↦ K2.h03 _ h0 (by rw [hK2_P3]; exact hw)) (fun h2 ↦ K2.h23 _ h2 (by rw [hK2_P3]; exact hw))]
            exact hK2_pm_P3 w hw
          exact K2.h23 _ hv2 (by rw [hK2_P3]; exact (K2s.flip01.pm.injective (h.trans (hw_pm1.trans hw_pm2.symm))) ▸ hw)
        · obtain ⟨b', hb', hbpm⟩ := hK1f_P1_pm w hw
          rw [hr_pm, hbpm] at h
          rcases hb' with rfl | hb0
          · have hx_pm : K1.pm x = K2s.flip01.pm (K2s.flip01.P1.head K2s.flip01.hP1_ne) := by
              change K1.firstW 0 = K2s.flip01.firstW 1
              rw [K2s.flip01_firstW.2.1, hK2s_fw 0]; rfl
            exact K2s.flip01.h01 _ hv ((K2s.flip01.pm.injective (h.trans hx_pm)) ▸ List.head_mem K2s.flip01.hP1_ne)
          · have hb_pm : K1.pm b' = K2s.pm b' := (hK2s_pm_P0 b' hb0).symm
            obtain ⟨v', hv', hv'_pm⟩ := (fourFan_flip01_pm_props K2s).2.2.2.2.1 v (Or.inr hv)
            rw [hv'_pm, hb_pm] at h
            exact K2.h02 _ (by rw [hK2_P0]; exact hb0) ((K2s.pm.injective h) ▸ hv'))
        (Or.inl (by change K2s.flip01.lastU 0 ∈ K1r.P1; rw [K2s.flip01_lastU.1, hK2s_lu 1, hr_P1]; exact List.getLast_mem K1.hP2_ne)) u huE hu_f0
  have hQ2_disj_E30 : ∀ u ∈ Q2, u ∉ E30 := fun u huQ huE ↦
    hE30_disj_r K2.hpm hQ2 (fun v hv ↦ by
      have ha := hQ2_av v hv
      refine ⟨ha.1, fun h ↦ ha.2.2.2.1 (by rw [hK2_P1, h, hr_sy]; exact List.getLast_mem K1.hP1_ne),
              by rw [hr_P2, ← hK2_P3]; exact ha.2.2.2.2.2,
              by rw [hr_P3, List.mem_reverse, List.mem_cons]; push Not; exact ⟨by rw [← hK2_sy]; exact ha.2.1, by rw [← hK2_P0]; exact ha.2.2.1⟩,
              fun h ↦ ha.2.1 (K2.pm.injective (h.trans (K2.pm.apply_symm_apply y).symm)),
              fun w hw h ↦ by
                rw [hr_P2] at hw
                have hw_pm1 : K1r.pm w = K1.pm w := by
                  rw [hr_pm]; exact hK1f_pm_out w (K1.hP3_av w hw).1 (K1.hP3_av w hw).2 (fun h0 ↦ K1.h03 _ h0 hw) (fun h1 ↦ K1.h13 _ h1 hw)
                exact ha.2.2.2.2.2 (by rw [hK2_P3]; exact (K2.pm.injective (h.trans (hw_pm1.trans (hK2_pm_P3 w hw).symm))) ▸ hw),
              fun w hw h ↦ by
                obtain ⟨b', hb', hbpm⟩ := hK1f_P1_pm w hw
                rw [hr_pm, hbpm] at h
                rcases hb' with rfl | hb0
                · have hx_pm : K1.pm x = K2.pm x := (hK2s_fw 0).symm
                  exact ha.1 (K2.pm.injective (h.trans hx_pm))
                · exact ha.2.2.1 (by rw [hK2_P0]; exact (K2.pm.injective (h.trans (hK2s_pm_P0 b' hb0).symm)) ▸ hb0)⟩)
      (Or.inl (by rw [hK2s_lu 1, hr_P1]; exact List.getLast_mem K1.hP2_ne)) u huE huQ
  have hE30_K2 : AltChain H K2.pm e3' (K2.pm e0') E30 := by
    have he0'_pm : K2.pm e0' = K1.pm e0' := by
      rcases he0' with rfl | h0
      · exact hK2s_fw 0
      · exact hK2s_pm_P0 e0' h0
    rw [he0'_pm]
    exact altChain_change_pm' hE30 fun u hu ↦
      hK2s_pm_out u (hE30_av u hu).1 (hE30_av u hu).2.1 (hE30_av u hu).2.2.1 (hE30_av u hu).2.2.2.2.1
        (fun h2 ↦ hK2_P2_disj_E30 u h2 hu)
  have ht2 : t2 ∈ K2.P3 := by
    rcases ht2_or with ht2_0 | ht2_1 | ht2_3
    · exfalso
      exact (fourFan_no_cross_P2_P0 hbr h4 M hnonadj hnc K2 m k1 k2 k3 hk1 hk12 hk23 hk3m
        (by rw [hK2_d0]; exact hm_inj) (by rw [hK2_d0, hK2_d1]; exact hd1)
        (by rw [hK2_d0, hK2_d2]; exact hd2) (by rw [hK2_d0, hK2_d3]; exact hd3)).1
        (K2.lastU 2) t2 Q2 (List.getLast_mem K2.hP2_ne) ht2_0 hQ2
        (fun u hu ↦ ⟨(hQ2_av u hu).1, (hQ2_av u hu).2.1, (hQ2_av u hu).2.2.2.1, (hQ2_av u hu).2.2.2.2.2⟩)
    · exfalso
      exact not_pfaffian_bicBoth_fourFan_matching_ears_bwd hpf hadj hdegW hdegU uA uB huAB wA wB hwAB
        K2.swap13.swap23 (by change G.adj (K2.lastU 0).1.1 wB; rw [hK2_lu 0]; exact h0y)
        (by change G.adj uA (K2.firstW 3).1.1; rw [hK2_fw 3]; exact h3x)
        (by change G.adj uA (K2.firstW 1).1.1; rw [hK2_fw 1]; exact h1x)
        (by change G.adj (K2.lastU 1).1.1 wA; rw [hK2_lu 1]; exact h1y)
        (by change G.adj uB (K2.firstW 2).1.1; rw [hK2_fw 2]; exact h2x)
        (by change G.adj (K2.lastU 2).1.1 wB; rw [hK2_lu 2]; exact h2y)
        e3' e0' (by change e3' ∈ K2.P3; rw [hK2_P3]; exact he3') (by change e0' = x ∨ e0' ∈ K2.P0; rw [hK2_P0]; exact he0') E30 hE30_K2
        (fun u hu ↦ ⟨(hE30_av u hu).1, by change u ≠ K2.pm.symm y; rw [hK2_sy]; exact (hE30_av u hu).2.1⟩)
        (fun u hu ↦ by change u ∉ K2.P0; rw [hK2_P0]; exact (hE30_av u hu).2.2.1)
        (fun u hu ↦ by change u ∉ K2.P3; rw [hK2_P3]; exact (hE30_av u hu).2.2.2.2.2)
        (fun u hu ↦ by change u ∉ K2.P1; rw [hK2_P1]; exact (hE30_av u hu).2.2.2.1)
        (fun u hu h2 ↦ hK2_P2_disj_E30 u h2 hu)
        (K2.lastU 2) t2 (List.getLast_mem K2.hP2_ne) ht2_1 Q2 hQ2
        (fun u hu ↦ ⟨(hQ2_av u hu).1, (hQ2_av u hu).2.1⟩)
        (fun u hu ↦ (hQ2_av u hu).2.2.1) (fun u hu ↦ (hQ2_av u hu).2.2.2.2.2)
        (fun u hu ↦ (hQ2_av u hu).2.2.2.1) (fun u hu ↦ (hQ2_av u hu).2.2.2.2.1)
        (fun u huE huQ ↦ hQ2_disj_E30 u huQ huE)
    · exact ht2_3
  have hQ1'_ex : ∃ (t1' : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) (Q1' : List _),
      t1' ∈ K2.P2 ∧ AltChain H K2.pm (K2.lastU 1) (K2.pm t1') Q1' ∧
      (∀ u ∈ Q1', u ∈ Q1 ∨ u ∈ K1.P2.dropLast) ∧
      (∀ u ∈ Q1', u ≠ x ∧ u ≠ K2.pm.symm y ∧ u ∉ K2.P0 ∧ u ∉ K2.P1 ∧ u ∉ K2.P2 ∧ u ∉ K2.P3) ∧
      (∀ u ∈ Q1', u ∉ Q2) := by
    rcases hQ1'_or with ⟨t1', Q1', ht1', hQ1', hQ1'_sub, hQ1'_av_s, hQ1'_Q2⟩ | ⟨Q_cross, hQ_cross, hQ_cross_av_s⟩
    · refine ⟨t1', Q1', ht1', by rw [hK2_lu 1, ← hK1_lu 1]; exact hQ1', hQ1'_sub, fun u hu ↦
        ⟨(hQ1'_av_s u hu).1, (hQ1'_av_s u hu).2.1, (hQ1'_av_s u hu).2.2.1,
         (hQ1'_av_s u hu).2.2.2.2.1, (hQ1'_av_s u hu).2.2.2.1, (hQ1'_av_s u hu).2.2.2.2.2⟩, hQ1'_Q2⟩
    · exfalso
      exact (fourFan_no_cross_P1_P3 hbr h4 M hnonadj hnc K2 m k1 k2 k3 hk1 hk12 hk23 hk3m
        (by rw [hK2_d0]; exact hm_inj) (by rw [hK2_d0, hK2_d1]; exact hd1)
        (by rw [hK2_d0, hK2_d2]; exact hd2) (by rw [hK2_d0, hK2_d3]; exact hd3)).1
        (K2.lastU 1) t2 Q_cross (List.getLast_mem K2.hP1_ne) ht2 (by rw [hK2_lu 1, ← hK1_lu 1]; exact hQ_cross)
        (fun u hu ↦ ⟨(hQ_cross_av_s u hu).1, (hQ_cross_av_s u hu).2.1, (hQ_cross_av_s u hu).2.2.1, (hQ_cross_av_s u hu).2.2.2.1⟩)
  obtain ⟨t1', Q1', ht1', hQ1', hQ1'_sub, hQ1'_av, hQ1'_Q2⟩ := hQ1'_ex
  have hQ0'_disj_K2P2 : ∀ u ∈ Q0', u ∉ K2.P2 := by
    intro u hu0 hu2
    obtain ⟨v, L0, hv2, hvQ0, hL0, hL0_sub, hL0_no2⟩ := altChain_truncate_at_list hQ0' ⟨u, hu0, hu2⟩
    obtain ⟨t', ht', hpm_t'⟩ := hK2s_P1_pm_K1 v hv2 (hQ0'_av v hvQ0).2.2.2.2.1
    have hL0_K2 : AltChain H K2.pm (K2.pm.symm y) (K2.pm t') L0 := by
      change AltChain H K2s.pm (K2.pm.symm y) (K2s.pm t') L0
      rw [hK2_sy, hpm_t']
      exact altChain_change_pm' hL0 fun w hw ↦
        hK2s_pm_out w (hQ0'_av w (hL0_sub w hw)).1 (hQ0'_av w (hL0_sub w hw)).2.1
          (hQ0'_av w (hL0_sub w hw)).2.2.1 (hQ0'_av w (hL0_sub w hw)).2.2.2.2.1 (hL0_no2 w hw)
    exact (fourFan_no_cross_P2_P0 hbr h4 M hnonadj hnc K2 m k1 k2 k3 hk1 hk12 hk23 hk3m
      (by rw [hK2_d0]; exact hm_inj) (by rw [hK2_d0, hK2_d1]; exact hd1)
      (by rw [hK2_d0, hK2_d2]; exact hd2) (by rw [hK2_d0, hK2_d3]; exact hd3)).2
      (K2.pm.symm y) t' L0 (Or.inl rfl) ht' hL0_K2
      (fun w hw ↦ ⟨(hQ0'_av w (hL0_sub w hw)).1, by rw [hK2_sy]; exact (hQ0'_av w (hL0_sub w hw)).2.1,
                   by rw [hK2_P1]; exact (hQ0'_av w (hL0_sub w hw)).2.2.2.1,
                   by rw [hK2_P3]; exact (hQ0'_av w (hL0_sub w hw)).2.2.2.2.2⟩)
  have hQ0'_K2 : AltChain H K2.pm (K2.pm.symm y) (K2.pm t0') Q0' := by
    rw [hK2_sy, hK2_pm_P1 t0' ht0']
    exact altChain_change_pm' hQ0' fun w hw ↦
      hK2s_pm_out w (hQ0'_av w hw).1 (hQ0'_av w hw).2.1 (hQ0'_av w hw).2.2.1
        (hQ0'_av w hw).2.2.2.2.1 (hQ0'_disj_K2P2 w hw)
  have hQ0'_av_K2 : ∀ u ∈ Q0', u ≠ x ∧ u ≠ K2.pm.symm y ∧ u ∉ K2.P0 ∧ u ∉ K2.P1 ∧ u ∉ K2.P2 ∧ u ∉ K2.P3 := fun u hu ↦
    ⟨(hQ0'_av u hu).1, by rw [hK2_sy]; exact (hQ0'_av u hu).2.1,
     by rw [hK2_P0]; exact (hQ0'_av u hu).2.2.1, by rw [hK2_P1]; exact (hQ0'_av u hu).2.2.2.1,
     hQ0'_disj_K2P2 u hu, by rw [hK2_P3]; exact (hQ0'_av u hu).2.2.2.2.2⟩
  have hQ0'_Q1' : ∀ u ∈ Q0', u ∉ Q1' := fun u hu0 hu1' ↦ by
    rcases hQ1'_sub u hu1' with h | h
    · exact hQ0'_Q1 u hu0 h
    · exact (hQ0'_av u hu0).2.2.2.2.1 (List.dropLast_subset _ h)
  have hQ0'_Q2 : ∀ u ∈ Q0', u ∉ Q2 :=
    fourFan_disjoint_P1_P3 hbr h4 M hnonadj hnc K2 m k1 k2 k3 hk1 hk12 hk23 hk3m
      (by rw [hK2_d0]; exact hm_inj) (by rw [hK2_d0, hK2_d1]; exact hd1)
      (by rw [hK2_d0, hK2_d2]; exact hd2) (by rw [hK2_d0, hK2_d3]; exact hd3)
      hQ0'_K2 (fun u hu ↦ ⟨(hQ0'_av_K2 u hu).1, (hQ0'_av_K2 u hu).2.1, (hQ0'_av_K2 u hu).2.2.1, (hQ0'_av_K2 u hu).2.2.2.2.1⟩)
      (Or.inr ⟨t0', by rw [hK2_P1]; exact ht0', rfl⟩)
      hQ2 (fun u hu ↦ ⟨(hQ2_av u hu).1, (hQ2_av u hu).2.1, (hQ2_av u hu).2.2.1, (hQ2_av u hu).2.2.2.2.1⟩)
      (Or.inr ⟨t2, ht2, rfl⟩)
  -- 5. STEP 3: Modify P3 of K2 (slot 1 of K2.swap13) via fourFan_lemma31_step_P1, preserving Q2!
  obtain ⟨K3s, t3, Q3, hK3s_P0, hK3s_P2, hK3s_P3, hK3s_fw, hK3s_lu, hK3s_pm_out, _, hK3s_sy,
          _, hK3s_P1_pm_K2, ht3_or, hQ3, hQ3_av_s, hQ2'_or⟩ :=
    fourFan_lemma31_step_P1 hbr K2.swap13 ht2 hQ2
      (fun u hu ↦ ⟨(hQ2_av u hu).1, (hQ2_av u hu).2.1, (hQ2_av u hu).2.2.1,
                   (hQ2_av u hu).2.2.2.2.2, (hQ2_av u hu).2.2.2.2.1, (hQ2_av u hu).2.2.2.1⟩)
  let K3 := K3s.swap13
  have hK3_P0 : K3.P0 = K2.P0 := hK3s_P0
  have hK3_P1 : K3.P1 = K2.P1 := hK3s_P3
  have hK3_P2 : K3.P2 = K2.P2 := hK3s_P2
  have hK3_fw : ∀ i : Fin 4, K3.firstW i = K0.firstW i := fun i ↦ by
    fin_cases i
    · exact (hK3s_fw 0).trans (hK2_fw 0)
    · exact (hK3s_fw 3).trans (hK2_fw 1)
    · exact (hK3s_fw 2).trans (hK2_fw 2)
    · exact (hK3s_fw 1).trans (hK2_fw 3)
  have hK3_lu : ∀ i : Fin 4, K3.lastU i = K0.lastU i := fun i ↦ by
    fin_cases i
    · exact (hK3s_lu 0).trans (hK2_lu 0)
    · exact (hK3s_lu 3).trans (hK2_lu 1)
    · exact (hK3s_lu 2).trans (hK2_lu 2)
    · exact (hK3s_lu 1).trans (hK2_lu 3)
  have hK3_sy : K3.pm.symm y = K2.pm.symm y := hK3s_sy
  have hK3_d0 : (⟨((x, K3.firstW 0), false), K3.firstW_adj 0⟩ : Dart H) = ⟨((x, K0.firstW 0), false), K0.firstW_adj 0⟩ :=
    Subtype.ext (Prod.ext (Prod.ext rfl (hK3_fw 0)) rfl)
  have hK3_d1 : (⟨((x, K3.firstW 1), false), K3.firstW_adj 1⟩ : Dart H) = ⟨((x, K0.firstW 1), false), K0.firstW_adj 1⟩ :=
    Subtype.ext (Prod.ext (Prod.ext rfl (hK3_fw 1)) rfl)
  have hK3_d2 : (⟨((x, K3.firstW 2), false), K3.firstW_adj 2⟩ : Dart H) = ⟨((x, K0.firstW 2), false), K0.firstW_adj 2⟩ :=
    Subtype.ext (Prod.ext (Prod.ext rfl (hK3_fw 2)) rfl)
  have hK3_d3 : (⟨((x, K3.firstW 3), false), K3.firstW_adj 3⟩ : Dart H) = ⟨((x, K0.firstW 3), false), K0.firstW_adj 3⟩ :=
    Subtype.ext (Prod.ext (Prod.ext rfl (hK3_fw 3)) rfl)
  have hQ3_av : ∀ u ∈ Q3, u ≠ x ∧ u ≠ K3.pm.symm y ∧ u ∉ K3.P0 ∧ u ∉ K3.P1 ∧ u ∉ K3.P2 ∧ u ∉ K3.P3 := fun u hu ↦
    ⟨(hQ3_av_s u hu).1, (hQ3_av_s u hu).2.1, (hQ3_av_s u hu).2.2.1,
     (hQ3_av_s u hu).2.2.2.2.2, (hQ3_av_s u hu).2.2.2.2.1, (hQ3_av_s u hu).2.2.2.1⟩
  have hK3_pm_P1 : ∀ v ∈ K2.P1, K3.pm v = K2.pm v := fun v hv ↦
    hK3s_pm_out v (K2.hP1_av v hv).1 (K2.hP1_av v hv).2 (fun h ↦ K2.h01 _ h hv)
      (fun h ↦ K2.h13 _ hv h) (fun h ↦ K3.h13 _ (by rw [hK3_P1]; exact hv) h)
  have hK3_pm_P2 : ∀ v ∈ K2.P2, K3.pm v = K2.pm v := fun v hv ↦
    hK3s_pm_out v (K2.hP2_av v hv).1 (K2.hP2_av v hv).2 (fun h ↦ K2.h02 _ h hv)
      (fun h ↦ K2.h23 _ hv h) (fun h ↦ K3.h23 _ (by rw [hK3_P2]; exact hv) h)
  have hQ0'_disj_K3P3 : ∀ u ∈ Q0', u ∉ K3.P3 := by
    intro u hu0 hu3
    obtain ⟨v, R0, hv3, hvQ0, hR0, hR0_sub, hR0_no3⟩ := altChain_suffix_after_last_hit hQ0'_K2 ⟨u, hu0, hu3⟩
    have hR0_K3 : AltChain H K3.pm v (K3.pm t0') R0 := by
      rw [hK3_pm_P1 t0' (by rw [hK2_P1]; exact ht0')]
      exact altChain_change_pm' hR0 fun w hw ↦
        hK3s_pm_out w (hQ0'_av_K2 w (hR0_sub w hw)).1 (hQ0'_av_K2 w (hR0_sub w hw)).2.1
          (hQ0'_av_K2 w (hR0_sub w hw)).2.2.1 (hQ0'_av_K2 w (hR0_sub w hw)).2.2.2.2.2 (hR0_no3 w hw)
    exact (fourFan_no_cross_P1_P3 hbr h4 M hnonadj hnc K3 m k1 k2 k3 hk1 hk12 hk23 hk3m
      (by rw [hK3_d0]; exact hm_inj) (by rw [hK3_d0, hK3_d1]; exact hd1)
      (by rw [hK3_d0, hK3_d2]; exact hd2) (by rw [hK3_d0, hK3_d3]; exact hd3)).2
      v t0' R0 hv3 (by rw [hK3_P1, hK2_P1]; exact ht0') hR0_K3
      (fun w hw ↦ ⟨(hQ0'_av_K2 w (hR0_sub w hw)).1, by rw [hK3_sy]; exact (hQ0'_av_K2 w (hR0_sub w hw)).2.1,
                   by rw [hK3_P0]; exact (hQ0'_av_K2 w (hR0_sub w hw)).2.2.1,
                   by rw [hK3_P2]; exact (hQ0'_av_K2 w (hR0_sub w hw)).2.2.2.2.1⟩)
  have hQ1'_disj_K3P3 : ∀ u ∈ Q1', u ∉ K3.P3 := by
    intro u hu1 hu3
    obtain ⟨v, L1, hv3, hvQ1, hL1, hL1_sub, hL1_no3⟩ := altChain_truncate_at_list hQ1' ⟨u, hu1, hu3⟩
    obtain ⟨t', ht', hpm_t'⟩ := hK3s_P1_pm_K2 v hv3 (hQ1'_av v hvQ1).2.2.2.2.2
    have hL1_K3 : AltChain H K3.pm (K3.lastU 1) (K3.pm t') L1 := by
      change AltChain H K3s.pm (K3.lastU 1) (K3s.pm t') L1
      rw [hK3_lu 1, ← hK2_lu 1, hpm_t']
      exact altChain_change_pm' hL1 fun w hw ↦
        hK3s_pm_out w (hQ1'_av w (hL1_sub w hw)).1 (hQ1'_av w (hL1_sub w hw)).2.1
          (hQ1'_av w (hL1_sub w hw)).2.2.1 (hQ1'_av w (hL1_sub w hw)).2.2.2.2.2 (hL1_no3 w hw)
    exact (fourFan_no_cross_P1_P3 hbr h4 M hnonadj hnc K3 m k1 k2 k3 hk1 hk12 hk23 hk3m
      (by rw [hK3_d0]; exact hm_inj) (by rw [hK3_d0, hK3_d1]; exact hd1)
      (by rw [hK3_d0, hK3_d2]; exact hd2) (by rw [hK3_d0, hK3_d3]; exact hd3)).1
      (K3.lastU 1) t' L1 (List.getLast_mem K3.hP1_ne) ht' hL1_K3
      (fun w hw ↦ ⟨(hQ1'_av w (hL1_sub w hw)).1, by rw [hK3_sy]; exact (hQ1'_av w (hL1_sub w hw)).2.1,
                   by rw [hK3_P0]; exact (hQ1'_av w (hL1_sub w hw)).2.2.1,
                   by rw [hK3_P2]; exact (hQ1'_av w (hL1_sub w hw)).2.2.2.2.1⟩)
  have hQ0'_K3 : AltChain H K3.pm (K3.pm.symm y) (K3.pm t0') Q0' := by
    rw [hK3_sy, hK3_pm_P1 t0' (by rw [hK2_P1]; exact ht0')]
    exact altChain_change_pm' hQ0'_K2 fun w hw ↦
      hK3s_pm_out w (hQ0'_av_K2 w hw).1 (hQ0'_av_K2 w hw).2.1 (hQ0'_av_K2 w hw).2.2.1
        (hQ0'_av_K2 w hw).2.2.2.2.2 (hQ0'_disj_K3P3 w hw)
  have hQ1'_K3 : AltChain H K3.pm (K3.lastU 1) (K3.pm t1') Q1' := by
    rw [hK3_lu 1, ← hK2_lu 1, hK3_pm_P2 t1' ht1']
    exact altChain_change_pm' hQ1' fun w hw ↦
      hK3s_pm_out w (hQ1'_av w hw).1 (hQ1'_av w hw).2.1 (hQ1'_av w hw).2.2.1
        (hQ1'_av w hw).2.2.2.2.2 (hQ1'_disj_K3P3 w hw)
  have hQ0'_av_K3 : ∀ u ∈ Q0', u ≠ x ∧ u ≠ K3.pm.symm y ∧ u ∉ K3.P0 ∧ u ∉ K3.P1 ∧ u ∉ K3.P2 ∧ u ∉ K3.P3 := fun u hu ↦
    ⟨(hQ0'_av_K2 u hu).1, by rw [hK3_sy]; exact (hQ0'_av_K2 u hu).2.1,
     by rw [hK3_P0]; exact (hQ0'_av_K2 u hu).2.2.1, by rw [hK3_P1]; exact (hQ0'_av_K2 u hu).2.2.2.1,
     by rw [hK3_P2]; exact (hQ0'_av_K2 u hu).2.2.2.2.1, hQ0'_disj_K3P3 u hu⟩
  have hQ1'_av_K3 : ∀ u ∈ Q1', u ≠ x ∧ u ≠ K3.pm.symm y ∧ u ∉ K3.P0 ∧ u ∉ K3.P1 ∧ u ∉ K3.P2 ∧ u ∉ K3.P3 := fun u hu ↦
    ⟨(hQ1'_av u hu).1, by rw [hK3_sy]; exact (hQ1'_av u hu).2.1,
     by rw [hK3_P0]; exact (hQ1'_av u hu).2.2.1, by rw [hK3_P1]; exact (hQ1'_av u hu).2.2.2.1,
     by rw [hK3_P2]; exact (hQ1'_av u hu).2.2.2.2.1, hQ1'_disj_K3P3 u hu⟩
  have hQ0'_Q3 : ∀ u ∈ Q0', u ∉ Q3 :=
    fourFan_disjoint_P1_P3 hbr h4 M hnonadj hnc K3 m k1 k2 k3 hk1 hk12 hk23 hk3m
      (by rw [hK3_d0]; exact hm_inj) (by rw [hK3_d0, hK3_d1]; exact hd1)
      (by rw [hK3_d0, hK3_d2]; exact hd2) (by rw [hK3_d0, hK3_d3]; exact hd3)
      hQ0'_K3 (fun u hu ↦ ⟨(hQ0'_av_K3 u hu).1, (hQ0'_av_K3 u hu).2.1, (hQ0'_av_K3 u hu).2.2.1, (hQ0'_av_K3 u hu).2.2.2.2.1⟩)
      (Or.inr ⟨t0', by rw [hK3_P1, hK2_P1]; exact ht0', rfl⟩)
      hQ3 (fun u hu ↦ ⟨(hQ3_av u hu).1, (hQ3_av u hu).2.1, (hQ3_av u hu).2.2.1, (hQ3_av u hu).2.2.2.2.1⟩)
      (Or.inl (List.getLast_mem K3.hP3_ne))
  have hQ1'_Q3 : ∀ u ∈ Q1', u ∉ Q3 :=
    fourFan_disjoint_P1_P3 hbr h4 M hnonadj hnc K3 m k1 k2 k3 hk1 hk12 hk23 hk3m
      (by rw [hK3_d0]; exact hm_inj) (by rw [hK3_d0, hK3_d1]; exact hd1)
      (by rw [hK3_d0, hK3_d2]; exact hd2) (by rw [hK3_d0, hK3_d3]; exact hd3)
      hQ1'_K3 (fun u hu ↦ ⟨(hQ1'_av_K3 u hu).1, (hQ1'_av_K3 u hu).2.1, (hQ1'_av_K3 u hu).2.2.1, (hQ1'_av_K3 u hu).2.2.2.2.1⟩)
      (Or.inl (List.getLast_mem K3.hP1_ne))
      hQ3 (fun u hu ↦ ⟨(hQ3_av u hu).1, (hQ3_av u hu).2.1, (hQ3_av u hu).2.2.1, (hQ3_av u hu).2.2.2.2.1⟩)
      (Or.inl (List.getLast_mem K3.hP3_ne))
  -- Exclude t3 ∈ K3.P2 (via matching_ears_fwd on K3.swap23 with Q0' and Q3) and t3 ∈ K3.P1 (via no_cross_P1_P3):
  have ht3_pos : t3 = x ∨ t3 ∈ K3.P0 := by
    rcases ht3_or with h30 | h32 | h31
    · exact h30
    · exfalso
      exact not_pfaffian_bicBoth_fourFan_matching_ears_fwd hpf hadj hdegW hdegU
        uA uB huAB wA wB hwAB K3.swap23
        (by change G.adj uB (K3.firstW 0).1.1; rw [hK3_fw 0]; exact h0x)
        (by change G.adj (K3.lastU 1).1.1 wA; rw [hK3_lu 1]; exact h1y)
        (by change G.adj uA (K3.firstW 3).1.1; rw [hK3_fw 3]; exact h3x)
        (by change G.adj (K3.lastU 3).1.1 wA; rw [hK3_lu 3]; exact h3y)
        (by change G.adj uB (K3.firstW 2).1.1; rw [hK3_fw 2]; exact h2x)
        (by change G.adj (K3.lastU 2).1.1 wB; rw [hK3_lu 2]; exact h2y)
        (K3.pm.symm y) t0' (Or.inl rfl) (by change t0' ∈ K3.P1; rw [hK3_P1, hK2_P1]; exact ht0')
        Q0' hQ0'_K3
        (fun u hu ↦ ⟨(hQ0'_av_K3 u hu).1, (hQ0'_av_K3 u hu).2.1⟩)
        (fun u hu ↦ (hQ0'_av_K3 u hu).2.2.1) (fun u hu ↦ (hQ0'_av_K3 u hu).2.2.2.1)
        (fun u hu ↦ (hQ0'_av_K3 u hu).2.2.2.2.2) (fun u hu ↦ (hQ0'_av_K3 u hu).2.2.2.2.1)
        (K3.lastU 3) t3 (List.getLast_mem K3.hP3_ne) h32
        Q3 hQ3
        (fun u hu ↦ ⟨(hQ3_av u hu).1, (hQ3_av u hu).2.1⟩)
        (fun u hu ↦ (hQ3_av u hu).2.2.1) (fun u hu ↦ (hQ3_av u hu).2.2.2.1)
        (fun u hu ↦ (hQ3_av u hu).2.2.2.2.2) (fun u hu ↦ (hQ3_av u hu).2.2.2.2.1)
        hQ0'_Q3
    · exfalso
      exact (fourFan_no_cross_P1_P3 hbr h4 M hnonadj hnc K3 m k1 k2 k3 hk1 hk12 hk23 hk3m
        (by rw [hK3_d0]; exact hm_inj) (by rw [hK3_d0, hK3_d1]; exact hd1)
        (by rw [hK3_d0, hK3_d2]; exact hd2) (by rw [hK3_d0, hK3_d3]; exact hd3)).2
        (K3.lastU 3) t3 Q3 (List.getLast_mem K3.hP3_ne) h31 hQ3
        (fun u hu ↦ ⟨(hQ3_av u hu).1, (hQ3_av u hu).2.1, (hQ3_av u hu).2.2.1, (hQ3_av u hu).2.2.2.2.1⟩)
  -- Exclude the Q_cross branch of hQ2'_or via fourFan_no_cross_P1_P3 on K3.rot1!
  rcases hQ2'_or with ⟨t2', Q2', ht2', hQ2', hQ2'_sub, hQ2'_av_s, hQ2'_Q3⟩ | ⟨Q_cross, hQ_cross, hQ_cross_av_s⟩
  · have hQ2'_av : ∀ u ∈ Q2', u ≠ x ∧ u ≠ K3.pm.symm y ∧ u ∉ K3.P0 ∧ u ∉ K3.P1 ∧ u ∉ K3.P2 ∧ u ∉ K3.P3 := fun u hu ↦
      ⟨(hQ2'_av_s u hu).1, (hQ2'_av_s u hu).2.1, (hQ2'_av_s u hu).2.2.1,
       (hQ2'_av_s u hu).2.2.2.2.2, (hQ2'_av_s u hu).2.2.2.2.1, (hQ2'_av_s u hu).2.2.2.1⟩
    have hQ0'_Q2' : ∀ u ∈ Q0', u ∉ Q2' := fun u hu0 hu2' ↦ by
      rcases hQ2'_sub u hu2' with h | h
      · exact hQ0'_Q2 u hu0 h
      · exact (hQ0'_av_K2 u hu0).2.2.2.2.2 (List.dropLast_subset _ h)
    have hQ1'_Q2' : ∀ u ∈ Q1', u ∉ Q2' := fun u hu1 hu2' ↦ by
      rcases hQ2'_sub u hu2' with h | h
      · exact hQ1'_Q2 u hu1 h
      · exact (hQ1'_av u hu1).2.2.2.2.2 (List.dropLast_subset _ h)
    exact hasMatchingMinor_heawood_of_H34e_H hadj hdegW hdegU
      uA uB huAB wA wB hwAB K3
      (by rw [hK3_fw 0]; exact h0x) (by rw [hK3_lu 0]; exact h0y)
      (by rw [hK3_fw 1]; exact h1x) (by rw [hK3_lu 1]; exact h1y)
      (by rw [hK3_fw 2]; exact h2x) (by rw [hK3_lu 2]; exact h2y)
      (by rw [hK3_fw 3]; exact h3x) (by rw [hK3_lu 3]; exact h3y)
      t0' t1' t2' t3 (by rw [hK3_P1, hK2_P1]; exact ht0') (by rw [hK3_P2]; exact ht1') ht2' ht3_pos
      Q0' Q1' Q2' Q3
      hQ0'_K3 hQ1'_K3
      (by rw [hK3_lu 2, ← hK2_lu 2]; exact hQ2')
      hQ3
      (fun Q hQ ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
        rcases hQ with rfl | rfl | rfl | rfl
        · exact hQ0'_av_K3
        · exact hQ1'_av_K3
        · exact hQ2'_av
        · exact hQ3_av)
      (fun p q hpq u hup huq ↦ by
        fin_cases p <;> fin_cases q
        · exact absurd rfl hpq
        · exact hQ0'_Q1' u hup huq
        · exact hQ0'_Q2' u hup huq
        · exact hQ0'_Q3 u hup huq
        · exact hQ0'_Q1' u huq hup
        · exact absurd rfl hpq
        · exact hQ1'_Q2' u hup huq
        · exact hQ1'_Q3 u hup huq
        · exact hQ0'_Q2' u huq hup
        · exact hQ1'_Q2' u huq hup
        · exact absurd rfl hpq
        · exact hQ2'_Q3 u hup huq
        · exact hQ0'_Q3 u huq hup
        · exact hQ1'_Q3 u huq hup
        · exact hQ2'_Q3 u huq hup
        · exact absurd rfl hpq)
  · exfalso
    let K3r := K3.rot1
    obtain ⟨h3r_fw0, h3r_fw1, h3r_fw2, h3r_fw3, h3r_sy, _, _, _, h3r_P0, h3r_P1, h3r_P2, h3r_P3, h3r_pm⟩ :=
      fourFan_rot1_props K3
    obtain ⟨hsh_inj, _, hsh_d1, hsh_d2, hsh_d3⟩ :=
      sigma_orbit_shift M ⟨((x, K0.firstW 0), false), K0.firstW_adj 0⟩ m k1 k2 k3 hk1 hk12 hk23 hk3m
        hm_per hm_inj _ _ _ hd1 hd2 hd3
    have hK3r_d0 : (⟨((x, K3r.firstW 0), false), K3r.firstW_adj 0⟩ : Dart H) = ⟨((x, K0.firstW 1), false), K0.firstW_adj 1⟩ :=
      Subtype.ext (Prod.ext (Prod.ext rfl (h3r_fw0.trans (hK3_fw 1))) rfl)
    have hK3r_d1 : (⟨((x, K3r.firstW 1), false), K3r.firstW_adj 1⟩ : Dart H) = ⟨((x, K0.firstW 2), false), K0.firstW_adj 2⟩ :=
      Subtype.ext (Prod.ext (Prod.ext rfl (h3r_fw1.trans (hK3_fw 2))) rfl)
    have hK3r_d2 : (⟨((x, K3r.firstW 2), false), K3r.firstW_adj 2⟩ : Dart H) = ⟨((x, K0.firstW 3), false), K0.firstW_adj 3⟩ :=
      Subtype.ext (Prod.ext (Prod.ext rfl (h3r_fw2.trans (hK3_fw 3))) rfl)
    have hK3r_d3 : (⟨((x, K3r.firstW 3), false), K3r.firstW_adj 3⟩ : Dart H) = ⟨((x, K0.firstW 0), false), K0.firstW_adj 0⟩ :=
      Subtype.ext (Prod.ext (Prod.ext rfl (h3r_fw3.trans (hK3_fw 0))) rfl)
    -- Map K3.pm t3 to K3r.pm t3' for some t3' ∈ K3r.P3:
    have ht3_K3r : ∃ t3' ∈ K3r.P3, K3r.pm t3' = K3.pm t3 := by
      rcases ht3_pos with rfl | ht3_0
      · refine ⟨K3r.P3.head K3r.hP3_ne, List.head_mem K3r.hP3_ne, ?_⟩
        change K3r.firstW 3 = K3.firstW 0; exact h3r_fw3
      · obtain ⟨hpm_out, _, hP1_f, _, _, hP1_pm, _⟩ := fourFan_flip01_pm_props K3
        -- K3r.P3 = K3.flip01.P1 = (K3.pm.symm y :: K3.P0).reverse, and K3.flip01.pm shifts P0 by 1!
        -- Wait: we can use K3.flip01's path P1 directly: every K3.pm t (t ∈ K3.P0) is K3.flip01.pm t' for some t' ∈ K3.flip01.P1!
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht3_0
        have hlen : K3.flip01.P1.length = K3.P0.length + 1 := by rw [hP1_f, List.length_reverse, List.length_cons]
        have hmem_p1 : K3.flip01.P1[K3.P0.length - 1 - i]'(by omega) ∈ K3.flip01.P1 := List.getElem_mem _
        -- Even simpler: K3.pm t3 for t3 ∈ K3.P0 is matched in K3.flip01 to the previous element in K3.pm.symm y :: K3.P0!
        have hbi : ∃ t3' ∈ K3.flip01.P1, K3.flip01.pm t3' = K3.pm K3.P0[i] := by
          -- By bijection on the cycle C01: K3.flip01.pm maps K3.flip01.P1 onto {K3.pm b | b = x ∨ b ∈ K3.P0}!
          have hfin : (Finset.image K3.flip01.pm K3.flip01.P1.toFinset) =
              (Finset.image K3.pm (insert x K3.P0.toFinset)) := by
            apply Finset.eq_of_subset_of_card_le
            · intro w hw
              rw [Finset.mem_image] at hw ⊢
              obtain ⟨b, hb, rfl⟩ := hw
              rw [List.mem_toFinset] at hb
              obtain ⟨b', hb', hbpm⟩ := hP1_pm b hb
              exact ⟨b', by rw [Finset.mem_insert, List.mem_toFinset]; exact hb', hbpm.symm⟩
            · rw [Finset.card_image_of_injective _ K3.flip01.pm.injective,
                  Finset.card_image_of_injective _ K3.pm.injective,
                  List.toFinset_card_of_nodup K3.flip01.hP1.nodup,
                  Finset.card_insert_of_notMem (by rw [List.mem_toFinset]; exact fun h ↦ (K3.hP0_av x h).1 rfl),
                  List.toFinset_card_of_nodup K3.hP0.nodup, hlen]
          have hw_mem : K3.pm K3.P0[i] ∈ Finset.image K3.flip01.pm K3.flip01.P1.toFinset := by
            rw [hfin, Finset.mem_image]
            exact ⟨K3.P0[i], Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.getElem_mem hi)), rfl⟩
          rw [Finset.mem_image] at hw_mem
          obtain ⟨t3', ht3', hpm'⟩ := hw_mem
          exact ⟨t3', List.mem_toFinset.mp ht3', hpm'⟩
        obtain ⟨t3', ht3', hpm'⟩ := hbi
        exact ⟨t3', by rw [h3r_P3, ← hP1_f]; exact ht3', by rw [h3r_pm]; exact hpm'⟩
    obtain ⟨t3', ht3', hpm_t3'⟩ := ht3_K3r
    have hQc_K3r : AltChain H K3r.pm (K3r.lastU 1) (K3r.pm t3') Q_cross := by
      have hlu2 : K2.lastU 2 = K3r.lastU 1 := by
        rw [hK2_lu 2, ← hK3_lu 2]; exact (fourFan_rot1_props K3).2.2.2.2.2.1.symm
      rw [hpm_t3', ← hlu2]
      exact altChain_change_pm' hQ_cross fun u hu ↦ by
        rw [h3r_pm]
        exact (fourFan_flip01_pm_props K3).1 u (hQ_cross_av_s u hu).1 (hQ_cross_av_s u hu).2.1
          (hQ_cross_av_s u hu).2.2.1 (hQ_cross_av_s u hu).2.2.2.2.2
    exact (fourFan_no_cross_P1_P3 hbr h4 M hnonadj hnc K3r m (k2 - k1) (k3 - k1) (m - k1)
      (by omega) (by omega) (by omega) (by omega)
      (by rw [hK3r_d0]; exact hsh_inj) (by rw [hK3r_d0, hK3r_d1]; exact hsh_d1)
      (by rw [hK3r_d0, hK3r_d2]; exact hsh_d2) (by rw [hK3r_d0, hK3r_d3]; exact hsh_d3)).1
      (K3r.lastU 1) t3' Q_cross (List.getLast_mem K3r.hP1_ne) ht3' hQc_K3r
      (fun u hu ↦ ⟨(hQ_cross_av_s u hu).1,
        fun h ↦ (hQ_cross_av_s u hu).2.2.2.2.2 (by change u = K3r.lastU 0 at h; rw [h, h3r_sy]; exact List.getLast_mem K3.hP1_ne),
        fun h ↦ (hQ_cross_av_s u hu).2.2.2.2.2 (by rw [h3r_P0, List.mem_reverse] at h; exact List.dropLast_subset _ h),
        by rw [h3r_P2]; exact (hQ_cross_av_s u hu).2.2.2.1⟩)

/-- McCuaig Lemma 31 (H34c): if `Q₀` from `K.pm.symm y` hits `P1` or `P3`, then `G` has a Heawood matching minor. -/
theorem hasMatchingMinor_heawood_of_bicBoth_fourFan_H34c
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
    (uA uB : U) (huAB : (uA = u₁ ∧ uB = u₂) ∨ (uA = u₂ ∧ uB = u₁))
    (wA wB : W) (hwAB : (wA = w₁.1 ∧ wB = w₂.1) ∨ (wA = w₂.1 ∧ wB = w₁.1))
    (K : WellFittedFourFan (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂)
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩)
    (m k1 k2 k3 : ℕ) (hk1 : 0 < k1) (hk12 : k1 < k2) (hk23 : k2 < k3) (hk3m : k3 < m)
    (hm_per : (M.σ^[m]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, K.firstW 0), false), K.firstW_adj 0⟩ =
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, K.firstW 0), false), K.firstW_adj 0⟩)
    (hm_inj : ∀ i j, i < m → j < m →
      (M.σ^[i]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, K.firstW 0), false), K.firstW_adj 0⟩ =
      (M.σ^[j]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, K.firstW 0), false), K.firstW_adj 0⟩ → i = j)
    (hd1 : (M.σ^[k1]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, K.firstW 0), false), K.firstW_adj 0⟩ =
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, K.firstW 1), false), K.firstW_adj 1⟩)
    (hd2 : (M.σ^[k2]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, K.firstW 0), false), K.firstW_adj 0⟩ =
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, K.firstW 2), false), K.firstW_adj 2⟩)
    (hd3 : (M.σ^[k3]) ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, K.firstW 0), false), K.firstW_adj 0⟩ =
      ⟨((⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩, K.firstW 3), false), K.firstW_adj 3⟩)
    (h0x : G.adj uB (K.firstW 0).1.1) (h0y : G.adj (K.lastU 0).1.1 wB)
    (h1x : G.adj uA (K.firstW 1).1.1) (h1y : G.adj (K.lastU 1).1.1 wA)
    (h2x : G.adj uB (K.firstW 2).1.1) (h2y : G.adj (K.lastU 2).1.1 wB)
    (h3x : G.adj uA (K.firstW 3).1.1) (h3y : G.adj (K.lastU 3).1.1 wA)
    (t0 : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) (ht0 : t0 ∈ K.P1 ∨ t0 ∈ K.P3)
    (Q0 : List {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
    (hQ0 : AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) K.pm (K.pm.symm ⟨w₁, hdegU.1⟩) (K.pm t0) Q0)
    (hQ0_av : ∀ u ∈ Q0, u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧
      u ≠ K.pm.symm ⟨w₁, hdegU.1⟩ ∧ u ∉ K.P0 ∧ u ∉ K.P1 ∧ u ∉ K.P2 ∧ u ∉ K.P3) :
    HasMatchingMinor HeawoodGraph.toBipGraph G := by
  rcases ht0 with ht0_1 | ht0_3
  · exact h34c_of_t0_P1 hpf hadj hdegW hdegU hbr h4 M hnonadj hnc
      uA uB huAB wA wB hwAB K m k1 k2 k3 hk1 hk12 hk23 hk3m hm_per hm_inj hd1 hd2 hd3
      h0x h0y h1x h1y h2x h2y h3x h3y t0 ht0_1 Q0 hQ0 hQ0_av
  · let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
    let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
    let d0 : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) := ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩
    let Mmir := SphereBipMap.mirror M
    have hinv : ∀ n d, (M.σ^[n]) ((M.σ.symm^[n]) d) = d := by
      intro n; induction n with
      | zero => intro d; rfl
      | succ n ih => intro d; rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, M.σ.apply_symm_apply]
    have hinv_symm : ∀ k, k ≤ m → (M.σ.symm^[k]) d0 = (M.σ^[m - k]) d0 := by
      intro k hk
      apply M.σ.injective.iterate k
      rw [hinv, ← Function.iterate_add_apply, Nat.add_sub_cancel' hk, hm_per]
    have hmir_per : (Mmir.σ^[m]) d0 = d0 := by
      change (M.σ.symm^[m]) d0 = d0; rw [hinv_symm m le_rfl, Nat.sub_self]; rfl
    have hmir_inj : ∀ i j, i < m → j < m → (Mmir.σ^[i]) d0 = (Mmir.σ^[j]) d0 → i = j := by
      intro i j hi hj h
      change (M.σ.symm^[i]) d0 = (M.σ.symm^[j]) d0 at h
      by_cases hi0 : i = 0
      · subst hi0; by_cases hj0 : j = 0; · exact hj0.symm
        rw [hinv_symm j (by omega)] at h
        have := hm_inj 0 (m - j) (by omega) (by omega) h; omega
      · by_cases hj0 : j = 0
        · subst hj0; rw [hinv_symm i (by omega)] at h
          have := hm_inj (m - i) 0 (by omega) (by omega) h; omega
        · rw [hinv_symm i (by omega), hinv_symm j (by omega)] at h
          have := hm_inj (m - i) (m - j) (by omega) (by omega) h; omega
    have hrev_inv : ∀ d : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂), Dart.rev (Dart.rev d) = d :=
      fun ⟨⟨⟨u, w⟩, b⟩, _⟩ ↦ by cases b <;> rfl
    have hface_σ : ∀ d : Dart (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂), M.faceOf (M.σ d) = M.faceOf (Dart.rev d) := by
      intro d
      have hφ : M.φ (Dart.rev d) = M.σ d := by
        change M.σ (Dart.rev (Dart.rev d)) = M.σ d; rw [hrev_inv]
      symm; rw [← hφ, M.faceOf_eq_iff]; exact ⟨1, rfl⟩
    have hmir_nc : ¬∃ d1 d2, d1.tail = Sum.inl x ∧ d2.tail = Sum.inr y ∧ Mmir.faceOf d1 = Mmir.faceOf d2 := by
      rintro ⟨d1, d2, h1, h2, hf⟩
      exact hnc ⟨M.σ d1, M.σ d2, (M.tail_σ d1).trans h1, (M.tail_σ d2).trans h2,
        (hface_σ d1).trans (hf.trans (hface_σ d2).symm)⟩
    have : Nonempty Mmir.F := ‹Nonempty M.F›
    exact h34c_of_t0_P1 hpf hadj hdegW hdegU hbr h4 Mmir hnonadj hmir_nc
      uA uB huAB wA wB hwAB K.swap13 m (m - k3) (m - k2) (m - k1) (by omega) (by omega) (by omega) (by omega)
      hmir_per hmir_inj
      (by change (M.σ.symm^[m - k3]) d0 = _; rw [hinv_symm (m - k3) (by omega), Nat.sub_sub_self (by omega)]; exact hd3)
      (by change (M.σ.symm^[m - k2]) d0 = _; rw [hinv_symm (m - k2) (by omega), Nat.sub_sub_self (by omega)]; exact hd2)
      (by change (M.σ.symm^[m - k1]) d0 = _; rw [hinv_symm (m - k1) (by omega), Nat.sub_sub_self (by omega)]; exact hd1)
      h0x h0y h3x h3y h2x h2y h1x h1y t0 ht0_3 Q0 hQ0
      (fun u hu ↦ ⟨(hQ0_av u hu).1, (hQ0_av u hu).2.1, (hQ0_av u hu).2.2.1, (hQ0_av u hu).2.2.2.2.2,
                   (hQ0_av u hu).2.2.2.2.1, (hQ0_av u hu).2.2.2.1⟩)

end MathLean.Erdos151.D5.BicBoth.PlanarH34cTheorem

-- === Merged from hbicBoth_caseB_case5_part16.lean ===
set_option maxHeartbeats 800000

open MathLean.Erdos151.C4 MathLean.Erdos151.D1 MathLean.Erdos151.D2 MathLean.Erdos151.D3
open MathLean.Erdos151.D4 MathLean.Erdos151.D5 MathLean.Erdos151.D5.SphereMap MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.CaseB2 MathLean.Erdos151.D5.BicW MathLean.Erdos151.D5.BicWCaseB

namespace MathLean.Erdos151.D5.BicBoth

section FourFanClose

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

/-- Permute slots 1, 2, 3 of a `WellFittedFourFan` so that their `firstW` darts appear in strictly
increasing `M.σ`-orbit order `0 < k1 < k2 < k3 < m` starting from `firstW 0`. -/
lemma fourFan_sort_cyclic {H : BipGraph U W} (M : SphereBipMap H) {x : U} {y : W}
    (K : WellFittedFourFan H x y) (fx fy : Fin 4 → Bool)
    (hcard_x : (Finset.univ.filter (fun i : Fin 4 ↦ fx i = true)).card = 2)
    (hcard_y : (Finset.univ.filter (fun i : Fin 4 ↦ fy i = true)).card = 2)
    {cX₁ cX₂ : W → Prop} {cY₁ cY₂ : U → Prop}
    (hfx : ∀ i, if fx i then cX₁ (K.firstW i) else cX₂ (K.firstW i))
    (hfy : ∀ i, if fy i then cY₁ (K.lastU i) else cY₂ (K.lastU i)) :
    ∃ (K' : WellFittedFourFan H x y) (fx' fy' : Fin 4 → Bool) (m k1 k2 k3 : ℕ),
      (∀ i, if fx' i then cX₁ (K'.firstW i) else cX₂ (K'.firstW i)) ∧
      (∀ i, if fy' i then cY₁ (K'.lastU i) else cY₂ (K'.lastU i)) ∧
      (Finset.univ.filter (fun i : Fin 4 ↦ fx' i = true)).card = 2 ∧
      (Finset.univ.filter (fun i : Fin 4 ↦ fy' i = true)).card = 2 ∧
      0 < k1 ∧ k1 < k2 ∧ k2 < k3 ∧ k3 < m ∧
      (M.σ^[m]) ⟨((x, K'.firstW 0), false), K'.firstW_adj 0⟩ = ⟨((x, K'.firstW 0), false), K'.firstW_adj 0⟩ ∧
      (∀ i j, i < m → j < m →
        (M.σ^[i]) ⟨((x, K'.firstW 0), false), K'.firstW_adj 0⟩ =
        (M.σ^[j]) ⟨((x, K'.firstW 0), false), K'.firstW_adj 0⟩ → i = j) ∧
      (M.σ^[k1]) ⟨((x, K'.firstW 0), false), K'.firstW_adj 0⟩ = ⟨((x, K'.firstW 1), false), K'.firstW_adj 1⟩ ∧
      (M.σ^[k2]) ⟨((x, K'.firstW 0), false), K'.firstW_adj 0⟩ = ⟨((x, K'.firstW 2), false), K'.firstW_adj 2⟩ ∧
      (M.σ^[k3]) ⟨((x, K'.firstW 0), false), K'.firstW_adj 0⟩ = ⟨((x, K'.firstW 3), false), K'.firstW_adj 3⟩ := by
  let d0 : Dart H := ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩
  let d1 : Dart H := ⟨((x, K.firstW 1), false), K.firstW_adj 1⟩
  let d2 : Dart H := ⟨((x, K.firstW 2), false), K.firstW_adj 2⟩
  let d3 : Dart H := ⟨((x, K.firstW 3), false), K.firstW_adj 3⟩
  obtain ⟨m, hm_pos, hm_per, _, hm_inj, hm_surj⟩ := sphereBipMap_sigma_orbit M d0
  obtain ⟨r1, hr1, hdr1⟩ := hm_surj d1 rfl
  obtain ⟨r2, hr2, hdr2⟩ := hm_surj d2 rfl
  obtain ⟨r3, hr3, hdr3⟩ := hm_surj d3 rfl
  have hne : ∀ i j : Fin 4, i ≠ j → K.firstW i ≠ K.firstW j := by
    intro i j hij h
    have hmem : ∀ k : Fin 4, K.firstW k = K.pm (match k with | 0 => x | 1 => K.P1.head K.hP1_ne | 2 => K.P2.head K.hP2_ne | 3 => K.P3.head K.hP3_ne) := by
      intro k; fin_cases k <;> rfl
    rw [hmem i, hmem j] at h
    have hinj := K.pm.injective h
    fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false]
    · exact (K.hP1_av _ (List.head_mem K.hP1_ne)).1 hinj.symm
    · exact (K.hP2_av _ (List.head_mem K.hP2_ne)).1 hinj.symm
    · exact (K.hP3_av _ (List.head_mem K.hP3_ne)).1 hinj.symm
    · exact (K.hP1_av _ (List.head_mem K.hP1_ne)).1 hinj
    · exact K.h12 _ (List.head_mem K.hP1_ne) (hinj ▸ List.head_mem K.hP2_ne)
    · exact K.h13 _ (List.head_mem K.hP1_ne) (hinj ▸ List.head_mem K.hP3_ne)
    · exact (K.hP2_av _ (List.head_mem K.hP2_ne)).1 hinj
    · exact K.h12 _ (hinj ▸ List.head_mem K.hP1_ne) (List.head_mem K.hP2_ne)
    · exact K.h23 _ (List.head_mem K.hP2_ne) (hinj ▸ List.head_mem K.hP3_ne)
    · exact (K.hP3_av _ (List.head_mem K.hP3_ne)).1 hinj
    · exact K.h13 _ (hinj ▸ List.head_mem K.hP1_ne) (List.head_mem K.hP3_ne)
    · exact K.h23 _ (hinj ▸ List.head_mem K.hP2_ne) (List.head_mem K.hP3_ne)
  have hr1_pos : 0 < r1 := by
    by_contra h; have h0 : r1 = 0 := by omega
    subst h0; exact hne 0 1 (by decide) (congrArg (fun d : Dart H ↦ d.1.1.2) hdr1)
  have hr2_pos : 0 < r2 := by
    by_contra h; have h0 : r2 = 0 := by omega
    subst h0; exact hne 0 2 (by decide) (congrArg (fun d : Dart H ↦ d.1.1.2) hdr2)
  have hr3_pos : 0 < r3 := by
    by_contra h; have h0 : r3 = 0 := by omega
    subst h0; exact hne 0 3 (by decide) (congrArg (fun d : Dart H ↦ d.1.1.2) hdr3)
  have hr12 : r1 ≠ r2 := fun h ↦ hne 1 2 (by decide) (congrArg (fun d : Dart H ↦ d.1.1.2) (hdr1.symm.trans (h ▸ hdr2)))
  have hr13 : r1 ≠ r3 := fun h ↦ hne 1 3 (by decide) (congrArg (fun d : Dart H ↦ d.1.1.2) (hdr1.symm.trans (h ▸ hdr3)))
  have hr23 : r2 ≠ r3 := fun h ↦ hne 2 3 (by decide) (congrArg (fun d : Dart H ↦ d.1.1.2) (hdr2.symm.trans (h ▸ hdr3)))
  -- Helper: reindexing a Bool function on Fin 4 by a bijection preserves filter card!
  have hcard_perm : ∀ (f : Fin 4 → Bool) (π : Equiv.Perm (Fin 4)),
      (Finset.univ.filter (fun i : Fin 4 ↦ f (π i) = true)).card =
      (Finset.univ.filter (fun i : Fin 4 ↦ f i = true)).card := fun f π ↦ by
    refine Finset.card_bij (fun i _ ↦ π i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ π.injective h) (fun j hj ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
    · exact ⟨π.symm j, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hj ⊢; exact hj, Equiv.apply_symm_apply π j⟩
  -- 6 permutations of (1, 2, 3):
  by_cases h12 : r1 < r2
  · by_cases h23 : r2 < r3
    · exact ⟨K, fx, fy, m, r1, r2, r3, hfx, hfy, hcard_x, hcard_y, hr1_pos, h12, h23, hr3, hm_per, hm_inj, hdr1, hdr2, hdr3⟩
    · by_cases h13 : r1 < r3
      · -- (1, 3, 2): swap23
        let π : Equiv.Perm (Fin 4) := Equiv.swap 2 3
        refine ⟨K.swap23, fun i ↦ fx (π i), fun i ↦ fy (π i), m, r1, r3, r2, ?_, ?_,
          (hcard_perm fx π).trans hcard_x, (hcard_perm fy π).trans hcard_y,
          hr1_pos, h13, by omega, hr2, hm_per, hm_inj, hdr1, hdr3, hdr2⟩
        · intro i; fin_cases i; exact hfx 0; exact hfx 1; exact hfx 3; exact hfx 2
        · intro i; fin_cases i; exact hfy 0; exact hfy 1; exact hfy 3; exact hfy 2
      · -- (3, 1, 2): swap13.swap23
        let π : Equiv.Perm (Fin 4) := (Equiv.swap (1 : Fin 4) 3).trans (Equiv.swap 2 3)
        -- Wait: (K.swap13.swap23).firstW: 0 -> 0, 1 -> K.swap13 1 = K 3, 2 -> K.swap13 3 = K 1, 3 -> K.swap13 2 = K 2!
        let π' : Equiv.Perm (Fin 4) := (Equiv.swap (2 : Fin 4) 3).trans (Equiv.swap 1 3)
        refine ⟨K.swap13.swap23, fun i ↦ fx (π' i), fun i ↦ fy (π' i), m, r3, r1, r2, ?_, ?_,
          (hcard_perm fx π').trans hcard_x, (hcard_perm fy π').trans hcard_y,
          hr3_pos, by omega, h12, hr2, hm_per, hm_inj, hdr3, hdr1, hdr2⟩
        · intro i; fin_cases i; exact hfx 0; exact hfx 3; exact hfx 1; exact hfx 2
        · intro i; fin_cases i; exact hfy 0; exact hfy 3; exact hfy 1; exact hfy 2
  · by_cases h13 : r1 < r3
    · -- (2, 1, 3): swap12
      let π : Equiv.Perm (Fin 4) := Equiv.swap 1 2
      refine ⟨K.swap12, fun i ↦ fx (π i), fun i ↦ fy (π i), m, r2, r1, r3, ?_, ?_,
        (hcard_perm fx π).trans hcard_x, (hcard_perm fy π).trans hcard_y,
        hr2_pos, by omega, h13, hr3, hm_per, hm_inj, hdr2, hdr1, hdr3⟩
      · intro i; fin_cases i; exact hfx 0; exact hfx 2; exact hfx 1; exact hfx 3
      · intro i; fin_cases i; exact hfy 0; exact hfy 2; exact hfy 1; exact hfy 3
    · by_cases h23 : r2 < r3
      · -- (2, 3, 1): swap12.swap23 (1 -> K.swap12 1 = K 2, 2 -> K.swap12 3 = K 3, 3 -> K.swap12 2 = K 1)
        let π' : Equiv.Perm (Fin 4) := (Equiv.swap (2 : Fin 4) 3).trans (Equiv.swap 1 2)
        refine ⟨K.swap12.swap23, fun i ↦ fx (π' i), fun i ↦ fy (π' i), m, r2, r3, r1, ?_, ?_,
          (hcard_perm fx π').trans hcard_x, (hcard_perm fy π').trans hcard_y,
          hr2_pos, h23, by omega, hr1, hm_per, hm_inj, hdr2, hdr3, hdr1⟩
        · intro i; fin_cases i; exact hfx 0; exact hfx 2; exact hfx 3; exact hfx 1
        · intro i; fin_cases i; exact hfy 0; exact hfy 2; exact hfy 3; exact hfy 1
      · -- (3, 2, 1): swap13
        let π : Equiv.Perm (Fin 4) := Equiv.swap 1 3
        refine ⟨K.swap13, fun i ↦ fx (π i), fun i ↦ fy (π i), m, r3, r2, r1, ?_, ?_,
          (hcard_perm fx π).trans hcard_x, (hcard_perm fy π).trans hcard_y,
          hr3_pos, by omega, by omega, hr1, hm_per, hm_inj, hdr3, hdr2, hdr1⟩
        · intro i; fin_cases i; exact hfx 0; exact hfx 3; exact hfx 2; exact hfx 1
        · intro i; fin_cases i; exact hfy 0; exact hfy 3; exact hfy 2; exact hfy 1

/-- Helper: if a `WellFittedFourFan` has all 4 color pairs `(A,A), (A,B), (B,A), (B,B)` in any order
of its 4 slots, then `G` is NOT Pfaffian (by permuting slots and applying `not_pfaffian_bicBoth_H29g_of_fourFan_gen`). -/
private lemma not_pfaffian_of_fourFan_all_four_colors
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (hpf : HasBipartitePfaffianSigning G) (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (K : WellFittedFourFan (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂)
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩)
    (fx fy : Fin 4 → Bool)
    (hfx : ∀ i, G.adj (if fx i then u₁ else u₂) (K.firstW i).1.1)
    (hfy : ∀ i, G.adj (K.lastU i).1.1 (if fy i then w₁.1 else w₂.1))
    (hcard_x : (Finset.univ.filter (fun i : Fin 4 ↦ fx i = true)).card = 2)
    (hcard_y : (Finset.univ.filter (fun i : Fin 4 ↦ fy i = true)).card = 2)
    (hneq1 : fx ≠ fy) (hneq2 : fx ≠ fun i ↦ !fy i) : False := by
  -- Note: by swapping uA ↔ uB and wA ↔ wB so that slot 0 has (uA, wA), we only need to permute slots 1, 2, 3
  -- into ((A,B), (B,A), (B,B))!
  let uA : U := if fx 0 then u₁ else u₂
  let uB : U := if fx 0 then u₂ else u₁
  let wA : W := if fy 0 then w₁.1 else w₂.1
  let wB : W := if fy 0 then w₂.1 else w₁.1
  have huAB : (uA = u₁ ∧ uB = u₂) ∨ (uA = u₂ ∧ uB = u₁) := by cases h : fx 0 <;> simp [uA, uB, h]
  have hwAB : (wA = w₁.1 ∧ wB = w₂.1) ∨ (wA = w₂.1 ∧ wB = w₁.1) := by cases h : fy 0 <;> simp [wA, wB, h]
  let gx : Fin 4 → Bool := fun i ↦ fx i == fx 0
  let gy : Fin 4 → Bool := fun i ↦ fy i == fy 0
  have hgx : ∀ i, G.adj (if gx i then uA else uB) (K.firstW i).1.1 := fun i ↦ by
    have := hfx i; cases h0 : fx 0 <;> cases hi : fx i <;> simp_all [gx, uA, uB]
  have hgy : ∀ i, G.adj (K.lastU i).1.1 (if gy i then wA else wB) := fun i ↦ by
    have := hfy i; cases h0 : fy 0 <;> cases hi : fy i <;> simp_all [gy, wA, wB]
  have hgx0 : gx 0 = true := by simp [gx]
  have hgy0 : gy 0 = true := by simp [gy]
  -- Since card {fx = true} = 2, card {gx = true} = 2, so among {1, 2, 3} exactly ONE has gx = true and TWO have gx = false.
  -- Same for gy! And since fx ≠ fy and fx ≠ !fy, we have gx ≠ gy (since gx 0 = gy 0 = true, gx = gy ↔ fx = fy or fx = !fy).
  -- Therefore the unique i ∈ {1,2,3} with gx i = true is DIFFERENT from the unique j ∈ {1,2,3} with gy j = true!
  -- So among {1,2,3}, the pairs (gx, gy) are a permutation of (true,false), (false,true), (false,false)!
  have hcases :
      (gx 1 = true ∧ gy 1 = false ∧ gx 2 = false ∧ gy 2 = true ∧ gx 3 = false ∧ gy 3 = false) ∨
      (gx 1 = true ∧ gy 1 = false ∧ gx 3 = false ∧ gy 3 = true ∧ gx 2 = false ∧ gy 2 = false) ∨
      (gx 2 = true ∧ gy 2 = false ∧ gx 1 = false ∧ gy 1 = true ∧ gx 3 = false ∧ gy 3 = false) ∨
      (gx 2 = true ∧ gy 2 = false ∧ gx 3 = false ∧ gy 3 = true ∧ gx 1 = false ∧ gy 1 = false) ∨
      (gx 3 = true ∧ gy 3 = false ∧ gx 1 = false ∧ gy 1 = true ∧ gx 2 = false ∧ gy 2 = false) ∨
      (gx 3 = true ∧ gy 3 = false ∧ gx 2 = false ∧ gy 2 = true ∧ gx 1 = false ∧ gy 1 = false) := by
    -- Pure finite Boolean check on 8 Bool values (fx 0..3, fy 0..3)!
    have hbool4 : ∀ b0 b1 b2 b3 : Bool,
        (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) = 2 →
        (if (b1 == b0) then 1 else 0) + (if (b2 == b0) then 1 else 0) + (if (b3 == b0) then 1 else 0) = 1 := by
      decide
    have hcgx : (if gx 1 then 1 else 0) + (if gx 2 then 1 else 0) + (if gx 3 then 1 else 0) = 1 :=
      hbool4 (fx 0) (fx 1) (fx 2) (fx 3) (by rw [← hcard_x, Finset.card_filter, Fin.sum_univ_four])
    have hcgy : (if gy 1 then 1 else 0) + (if gy 2 then 1 else 0) + (if gy 3 then 1 else 0) = 1 :=
      hbool4 (fy 0) (fy 1) (fy 2) (fy 3) (by rw [← hcard_y, Finset.card_filter, Fin.sum_univ_four])
    have hne_g : ¬(gx 1 = gy 1 ∧ gx 2 = gy 2 ∧ gx 3 = gy 3) := by
      rintro ⟨h1, h2, h3⟩
      have hgx_eq : ∀ i : Fin 4, gx i = gy i := fun i ↦ by fin_cases i; exact hgx0.trans hgy0.symm; exact h1; exact h2; exact h3
      cases h0 : fx 0 == fy 0
      · apply hneq2; funext i
        have hi := hgx_eq i; dsimp only [gx, gy] at hi
        cases hfx0 : fx 0 <;> cases hfy0 : fy 0 <;> cases hfxi : fx i <;> cases hfyi : fy i <;> simp_all
      · apply hneq1; funext i
        have hi := hgx_eq i; dsimp only [gx, gy] at hi
        cases hfx0 : fx 0 <;> cases hfy0 : fy 0 <;> cases hfxi : fx i <;> cases hfyi : fy i <;> simp_all
    have hbool6 : ∀ a1 a2 a3 b1 b2 b3 : Bool,
        (if a1 then 1 else 0) + (if a2 then 1 else 0) + (if a3 then 1 else 0) = 1 →
        (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) = 1 →
        ¬(a1 = b1 ∧ a2 = b2 ∧ a3 = b3) →
        (a1 = true ∧ b1 = false ∧ a2 = false ∧ b2 = true ∧ a3 = false ∧ b3 = false) ∨
        (a1 = true ∧ b1 = false ∧ a3 = false ∧ b3 = true ∧ a2 = false ∧ b2 = false) ∨
        (a2 = true ∧ b2 = false ∧ a1 = false ∧ b1 = true ∧ a3 = false ∧ b3 = false) ∨
        (a2 = true ∧ b2 = false ∧ a3 = false ∧ b3 = true ∧ a1 = false ∧ b1 = false) ∨
        (a3 = true ∧ b3 = false ∧ a1 = false ∧ b1 = true ∧ a2 = false ∧ b2 = false) ∨
        (a3 = true ∧ b3 = false ∧ a2 = false ∧ b2 = true ∧ a1 = false ∧ b1 = false) := by
      intro a1 a2 a3 b1 b2 b3
      cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
    exact hbool6 (gx 1) (gx 2) (gx 3) (gy 1) (gy 2) (gy 3) hcgx hcgy hne_g
  rcases hcases with ⟨h1x, h1y, h2x, h2y, h3x, h3y⟩ | ⟨h1x, h1y, h3x, h3y, h2x, h2y⟩ |
                     ⟨h2x, h2y, h1x, h1y, h3x, h3y⟩ | ⟨h2x, h2y, h3x, h3y, h1x, h1y⟩ |
                     ⟨h3x, h3y, h1x, h1y, h2x, h2y⟩ | ⟨h3x, h3y, h2x, h2y, h1x, h1y⟩
  · exact not_pfaffian_bicBoth_H29g_of_fourFan_gen hpf hadj hdegW hdegU uA uB huAB wA wB hwAB K
      (by have h := hgx 0; rw [hgx0] at h; exact h) (by have h := hgy 0; rw [hgy0] at h; exact h)
      (by have h := hgx 1; rw [h1x] at h; exact h) (by have h := hgy 1; rw [h1y] at h; exact h)
      (by have h := hgx 2; rw [h2x] at h; exact h) (by have h := hgy 2; rw [h2y] at h; exact h)
      (by have h := hgx 3; rw [h3x] at h; exact h) (by have h := hgy 3; rw [h3y] at h; exact h)
  · exact not_pfaffian_bicBoth_H29g_of_fourFan_gen hpf hadj hdegW hdegU uA uB huAB wA wB hwAB K.swap23
      (by have h := hgx 0; rw [hgx0] at h; exact h) (by have h := hgy 0; rw [hgy0] at h; exact h)
      (by have h := hgx 1; rw [h1x] at h; exact h) (by have h := hgy 1; rw [h1y] at h; exact h)
      (by have h := hgx 3; rw [h3x] at h; exact h) (by have h := hgy 3; rw [h3y] at h; exact h)
      (by have h := hgx 2; rw [h2x] at h; exact h) (by have h := hgy 2; rw [h2y] at h; exact h)
  · exact not_pfaffian_bicBoth_H29g_of_fourFan_gen hpf hadj hdegW hdegU uA uB huAB wA wB hwAB K.swap12
      (by have h := hgx 0; rw [hgx0] at h; exact h) (by have h := hgy 0; rw [hgy0] at h; exact h)
      (by have h := hgx 2; rw [h2x] at h; exact h) (by have h := hgy 2; rw [h2y] at h; exact h)
      (by have h := hgx 1; rw [h1x] at h; exact h) (by have h := hgy 1; rw [h1y] at h; exact h)
      (by have h := hgx 3; rw [h3x] at h; exact h) (by have h := hgy 3; rw [h3y] at h; exact h)
  · exact not_pfaffian_bicBoth_H29g_of_fourFan_gen hpf hadj hdegW hdegU uA uB huAB wA wB hwAB K.swap12.swap23
      (by have h := hgx 0; rw [hgx0] at h; exact h) (by have h := hgy 0; rw [hgy0] at h; exact h)
      (by have h := hgx 2; rw [h2x] at h; exact h) (by have h := hgy 2; rw [h2y] at h; exact h)
      (by have h := hgx 3; rw [h3x] at h; exact h) (by have h := hgy 3; rw [h3y] at h; exact h)
      (by have h := hgx 1; rw [h1x] at h; exact h) (by have h := hgy 1; rw [h1y] at h; exact h)
  · exact not_pfaffian_bicBoth_H29g_of_fourFan_gen hpf hadj hdegW hdegU uA uB huAB wA wB hwAB K.swap13.swap23
      (by have h := hgx 0; rw [hgx0] at h; exact h) (by have h := hgy 0; rw [hgy0] at h; exact h)
      (by have h := hgx 3; rw [h3x] at h; exact h) (by have h := hgy 3; rw [h3y] at h; exact h)
      (by have h := hgx 1; rw [h1x] at h; exact h) (by have h := hgy 1; rw [h1y] at h; exact h)
      (by have h := hgx 2; rw [h2x] at h; exact h) (by have h := hgy 2; rw [h2y] at h; exact h)
  · exact not_pfaffian_bicBoth_H29g_of_fourFan_gen hpf hadj hdegW hdegU uA uB huAB wA wB hwAB K.swap13
      (by have h := hgx 0; rw [hgx0] at h; exact h) (by have h := hgy 0; rw [hgy0] at h; exact h)
      (by have h := hgx 3; rw [h3x] at h; exact h) (by have h := hgy 3; rw [h3y] at h; exact h)
      (by have h := hgx 2; rw [h2x] at h; exact h) (by have h := hgy 2; rw [h2y] at h; exact h)
      (by have h := hgx 1; rw [h1x] at h; exact h) (by have h := hgy 1; rw [h1y] at h; exact h)

/-- **Four-Fan Branch of Case 5 (McCuaig Lemma 49 + H29g + H34a + Lemma 31 / H34c):**
If `H = bicBothGraph G ...` is a planar brace with `x, y` non-adjacent and non-co-facial,
both `x` and `y` have at least 2 edges of each color in `G`, and `H` contains ANY `WellFittedFourFan H x y`,
then `G` contains the Heawood graph as a matching minor! -/
theorem hbicBoth_case5_fourFan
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
    (K₀ : WellFittedFourFan (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂)
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩) :
    HasMatchingMinor HeawoodGraph.toBipGraph G := by
  let H := bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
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
  obtain ⟨K1, fx1, fy1, hfx1, hfy1, hcx1, hcy1⟩ :=
    mccuaig_lemma49 hbr hnonadj (fun w ↦ G.adj u₁ w.1.1) (fun w ↦ G.adj u₂ w.1.1) hcX_cov hu1_2 hu2_2
      (fun u ↦ G.adj u.1.1 w₁.1) (fun u ↦ G.adj u.1.1 w₂.1) hcY_cov hw1_2 hw2_2 K₀
  obtain ⟨K, fx, fy, m, k1, k2, k3, hfx, hfy, hcx, hcy, hk1, hk12, hk23, hk3m, hm_per, hm_inj, hd1, hd2, hd3⟩ :=
    fourFan_sort_cyclic M K1 fx1 fy1 hcx1 hcy1
      (cX₁ := fun w ↦ G.adj u₁ w.1.1) (cX₂ := fun w ↦ G.adj u₂ w.1.1)
      (cY₁ := fun u ↦ G.adj u.1.1 w₁.1) (cY₂ := fun u ↦ G.adj u.1.1 w₂.1) hfx1 hfy1
  have hfx' : ∀ i, G.adj (if fx i then u₁ else u₂) (K.firstW i).1.1 := fun i ↦ by
    cases h : fx i <;> simpa [h] using hfx i
  have hfy' : ∀ i, G.adj (K.lastU i).1.1 (if fy i then w₁.1 else w₂.1) := fun i ↦ by
    cases h : fy i <;> simpa [h] using hfy i
  by_cases hsame : fx = fy ∨ fx = (fun i ↦ !fy i)
  · -- Define uB = color of slot 0 at x, uA = opposite; wB = color of slot 0 at y, wA = opposite!
    let uB : U := if fx 0 then u₁ else u₂
    let uA : U := if fx 0 then u₂ else u₁
    let wB : W := if fy 0 then w₁.1 else w₂.1
    let wA : W := if fy 0 then w₂.1 else w₁.1
    have huAB : (uA = u₁ ∧ uB = u₂) ∨ (uA = u₂ ∧ uB = u₁) := by cases h : fx 0 <;> simp [uA, uB, h]
    have hwAB : (wA = w₁.1 ∧ wB = w₂.1) ∨ (wA = w₂.1 ∧ wB = w₁.1) := by cases h : fy 0 <;> simp [wA, wB, h]
    let g : Fin 4 → Bool := fun i ↦ fx i != fx 0
    have hg0 : g 0 = false := by simp [g]
    have hbeq : ∀ (a b : Bool) {α : Type} (p q : α),
        (if (a != b) = true then if b = true then q else p else if b = true then p else q) =
        (if a = true then p else q) := fun a b _ p q ↦ by cases a <;> cases b <;> rfl
    have hbeq_not : ∀ (a b : Bool) {α : Type} (p q : α),
        (if ((!a) != (!b)) = true then if b = true then q else p else if b = true then p else q) =
        (if a = true then p else q) := fun a b _ p q ↦ by cases a <;> cases b <;> rfl
    have hgx : ∀ i, G.adj (if g i then uA else uB) (K.firstW i).1.1 := fun i ↦ by
      dsimp only [g, uA, uB]; rw [hbeq]; exact hfx' i
    have hgy : ∀ i, G.adj (K.lastU i).1.1 (if g i then wA else wB) := fun i ↦ by
      dsimp only [g, wA, wB]
      rcases hsame with rfl | hneg
      · rw [hbeq]; exact hfy' i
      · subst hneg; rw [hbeq_not]; exact hfy' i
    have hbool4' : ∀ b0 b1 b2 b3 : Bool,
        (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) = 2 →
        ((b1 != b0) = true ∧ (b2 != b0) = true ∧ (b3 != b0) = false) ∨
        ((b1 != b0) = false ∧ (b2 != b0) = true ∧ (b3 != b0) = true) ∨
        ((b1 != b0) = true ∧ (b2 != b0) = false ∧ (b3 != b0) = true) := by
      decide
    have hg_cases : (g 1 = true ∧ g 2 = true ∧ g 3 = false) ∨
                    (g 1 = false ∧ g 2 = true ∧ g 3 = true) ∨
                    (g 1 = true ∧ g 2 = false ∧ g 3 = true) :=
      hbool4' (fx 0) (fx 1) (fx 2) (fx 3) (by rw [← hcx, Finset.card_filter, Fin.sum_univ_four])
    rcases hg_cases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · -- (B, A, A, B): direct H34a contradiction!
      exfalso
      exact not_pfaffian_bicBoth_fourFan_H34a hpf hadj hdegW hdegU hbr h4 M hnonadj hnc
        uA uB huAB wA wB hwAB K m k1 k2 k3 hk1 hk12 hk23 hk3m hm_inj hd1 hd2 hd3
        (by simpa [hg0] using hgx 0) (by simpa [hg0] using hgy 0)
        (by simpa [h1] using hgx 1) (by simpa [h1] using hgy 1)
        (by simpa [h2] using hgx 2) (by simpa [h2] using hgy 2)
        (by simpa [h3] using hgx 3) (by simpa [h3] using hgy 3)
    · -- (B, B, A, A): rotate by K.rot1 so colors become (B, A, A, B) → H34a contradiction!
      exfalso
      let Kr := K.rot1
      obtain ⟨hr_fw0, hr_fw1, hr_fw2, hr_fw3, hr_lu0, hr_lu1, hr_lu2, hr_lu3, _, _, _, _, _⟩ := fourFan_rot1_props K
      obtain ⟨hsh_inj, _, hsh_d1, hsh_d2, hsh_d3⟩ :=
        sigma_orbit_shift M ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩ m k1 k2 k3 hk1 hk12 hk23 hk3m
          hm_per hm_inj _ _ _ hd1 hd2 hd3
      have hKr_d0 : (⟨((x, Kr.firstW 0), false), Kr.firstW_adj 0⟩ : Dart H) = ⟨((x, K.firstW 1), false), K.firstW_adj 1⟩ :=
        Subtype.ext (Prod.ext (Prod.ext rfl hr_fw0) rfl)
      have hKr_d1 : (⟨((x, Kr.firstW 1), false), Kr.firstW_adj 1⟩ : Dart H) = ⟨((x, K.firstW 2), false), K.firstW_adj 2⟩ :=
        Subtype.ext (Prod.ext (Prod.ext rfl hr_fw1) rfl)
      have hKr_d2 : (⟨((x, Kr.firstW 2), false), Kr.firstW_adj 2⟩ : Dart H) = ⟨((x, K.firstW 3), false), K.firstW_adj 3⟩ :=
        Subtype.ext (Prod.ext (Prod.ext rfl hr_fw2) rfl)
      have hKr_d3 : (⟨((x, Kr.firstW 3), false), Kr.firstW_adj 3⟩ : Dart H) = ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩ :=
        Subtype.ext (Prod.ext (Prod.ext rfl hr_fw3) rfl)
      exact not_pfaffian_bicBoth_fourFan_H34a hpf hadj hdegW hdegU hbr h4 M hnonadj hnc
        uA uB huAB wA wB hwAB Kr m (k2 - k1) (k3 - k1) (m - k1) (by omega) (by omega) (by omega) (by omega)
        (by rw [hKr_d0]; exact hsh_inj) (by rw [hKr_d0, hKr_d1]; exact hsh_d1)
        (by rw [hKr_d0, hKr_d2]; exact hsh_d2) (by rw [hKr_d0, hKr_d3]; exact hsh_d3)
        (by rw [hr_fw0]; simpa [h1] using hgx 1) (by rw [hr_lu0]; simpa [h1] using hgy 1)
        (by rw [hr_fw1]; simpa [h2] using hgx 2) (by rw [hr_lu1]; simpa [h2] using hgy 2)
        (by rw [hr_fw2]; simpa [h3] using hgx 3) (by rw [hr_lu2]; simpa [h3] using hgy 3)
        (by rw [hr_fw3]; simpa [hg0] using hgx 0) (by rw [hr_lu3]; simpa [hg0] using hgy 0)
    · -- (B, A, B, A): alternating! Apply fourFan_lemma31_step0 → exclude t0 ∈ P2 → H34c → Heawood!
      obtain ⟨K', t0, Q0, hK'pm, hK'P1, hK'P2, hK'P3, hK'fw, hK'lu, ht0_or, hQ0, hQ0_av, hQ0_0, hQ0_1, hQ0_2, hQ0_3⟩ :=
        fourFan_lemma31_step0 hbr K
      have hK'd0 : (⟨((x, K'.firstW 0), false), K'.firstW_adj 0⟩ : Dart H) = ⟨((x, K.firstW 0), false), K.firstW_adj 0⟩ :=
        Subtype.ext (Prod.ext (Prod.ext rfl (hK'fw 0)) rfl)
      have hK'd1 : (⟨((x, K'.firstW 1), false), K'.firstW_adj 1⟩ : Dart H) = ⟨((x, K.firstW 1), false), K.firstW_adj 1⟩ :=
        Subtype.ext (Prod.ext (Prod.ext rfl (hK'fw 1)) rfl)
      have hK'd2 : (⟨((x, K'.firstW 2), false), K'.firstW_adj 2⟩ : Dart H) = ⟨((x, K.firstW 2), false), K.firstW_adj 2⟩ :=
        Subtype.ext (Prod.ext (Prod.ext rfl (hK'fw 2)) rfl)
      have hK'd3 : (⟨((x, K'.firstW 3), false), K'.firstW_adj 3⟩ : Dart H) = ⟨((x, K.firstW 3), false), K.firstW_adj 3⟩ :=
        Subtype.ext (Prod.ext (Prod.ext rfl (hK'fw 3)) rfl)
      have hQ0_K' : AltChain H K'.pm (K'.pm.symm y) (K'.pm t0) Q0 := by rw [hK'pm]; exact hQ0
      have hQ0_av_K' : ∀ u ∈ Q0, u ≠ x ∧ u ≠ K'.pm.symm y ∧ u ∉ K'.P0 ∧ u ∉ K'.P1 ∧ u ∉ K'.P2 ∧ u ∉ K'.P3 :=
        fun u hu ↦ ⟨(hQ0_av u hu).1, by rw [hK'pm]; exact (hQ0_av u hu).2, hQ0_0 u hu,
          by rw [hK'P1]; exact hQ0_1 u hu, by rw [hK'P2]; exact hQ0_2 u hu, by rw [hK'P3]; exact hQ0_3 u hu⟩
      rcases ht0_or with ht0_1 | ht0_2 | ht0_3
      · exact hasMatchingMinor_heawood_of_bicBoth_fourFan_H34c hpf hadj hdegW hdegU hbr h4 M hnonadj hnc
          uA uB huAB wA wB hwAB K' m k1 k2 k3 hk1 hk12 hk23 hk3m
          (by rw [hK'd0]; exact hm_per) (by rw [hK'd0]; exact hm_inj)
          (by rw [hK'd0, hK'd1]; exact hd1) (by rw [hK'd0, hK'd2]; exact hd2) (by rw [hK'd0, hK'd3]; exact hd3)
          (by rw [hK'fw 0]; simpa [hg0] using hgx 0) (by rw [hK'lu 0]; simpa [hg0] using hgy 0)
          (by rw [hK'fw 1]; simpa [h1] using hgx 1) (by rw [hK'lu 1]; simpa [h1] using hgy 1)
          (by rw [hK'fw 2]; simpa [h2] using hgx 2) (by rw [hK'lu 2]; simpa [h2] using hgy 2)
          (by rw [hK'fw 3]; simpa [h3] using hgx 3) (by rw [hK'lu 3]; simpa [h3] using hgy 3)
          t0 (Or.inl (by rw [hK'P1]; exact ht0_1)) Q0 hQ0_K' hQ0_av_K'
      · exfalso
        exact (fourFan_no_cross_P2_P0 hbr h4 M hnonadj hnc K m k1 k2 k3 hk1 hk12 hk23 hk3m
          hm_inj hd1 hd2 hd3).2 (K.pm.symm y) t0 Q0 (Or.inl rfl) ht0_2 hQ0
          (fun u hu ↦ ⟨(hQ0_av u hu).1, (hQ0_av u hu).2, hQ0_1 u hu, hQ0_3 u hu⟩)
      · exact hasMatchingMinor_heawood_of_bicBoth_fourFan_H34c hpf hadj hdegW hdegU hbr h4 M hnonadj hnc
          uA uB huAB wA wB hwAB K' m k1 k2 k3 hk1 hk12 hk23 hk3m
          (by rw [hK'd0]; exact hm_per) (by rw [hK'd0]; exact hm_inj)
          (by rw [hK'd0, hK'd1]; exact hd1) (by rw [hK'd0, hK'd2]; exact hd2) (by rw [hK'd0, hK'd3]; exact hd3)
          (by rw [hK'fw 0]; simpa [hg0] using hgx 0) (by rw [hK'lu 0]; simpa [hg0] using hgy 0)
          (by rw [hK'fw 1]; simpa [h1] using hgx 1) (by rw [hK'lu 1]; simpa [h1] using hgy 1)
          (by rw [hK'fw 2]; simpa [h2] using hgx 2) (by rw [hK'lu 2]; simpa [h2] using hgy 2)
          (by rw [hK'fw 3]; simpa [h3] using hgx 3) (by rw [hK'lu 3]; simpa [h3] using hgy 3)
          t0 (Or.inr (by rw [hK'P3]; exact ht0_3)) Q0 hQ0_K' hQ0_av_K'
  · exfalso
    push Not at hsame
    exact not_pfaffian_of_fourFan_all_four_colors hpf hadj hdegW hdegU K fx fy hfx' hfy' hcx hcy hsame.1 hsame.2

end FourFanClose

end MathLean.Erdos151.D5.BicBoth

-- === Merged from hbicBoth_caseB_case5_part17.lean ===
set_option maxHeartbeats 800000

open MathLean.Erdos151.C4 MathLean.Erdos151.D1 MathLean.Erdos151.D2 MathLean.Erdos151.D3
open MathLean.Erdos151.D4 MathLean.Erdos151.D5 MathLean.Erdos151.D5.SphereMap MathLean.Erdos151.D5.CaseA
open MathLean.Erdos151.D5.CaseB2 MathLean.Erdos151.D5.BicW MathLean.Erdos151.D5.BicWCaseB

namespace MathLean.Erdos151.D5.BicBoth

open scoped Classical

section Case5GeneralPart17

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

private lemma bicBoth_adj_inner_G
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    {u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}} {w : {w : {w : W // w ≠ w₀} // w ≠ w₂}}
    (hux : u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩)
    (hwy : w ≠ ⟨w₁, hdegU.1⟩)
    (hadj : (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj u w) :
    G.adj u.1.1 w.1.1 := by
  have hu1 : u.1.1 ≠ u₁ := fun h ↦ hux (Subtype.ext (Subtype.ext h))
  have hw1 : w.1 ≠ w₁ := fun h ↦ hwy (Subtype.ext h)
  have h1 := (bicBoth_adj_iff hdegW u w).mp hadj
  simpa [hu1, hw1] using h1

/-- H35b Killer (not_pfaffian_bicBoth_H29l wrapper in H):
Given a colored 3-fan H35a (P₀ : (uB, wA), P₁ : (uA, wA), P₂ : (uB, wB))
and an ear Q : AltChain H pm x (pm z) starting with a uA-edge and ending at z ∈ P₂
(disjoint from P₀, P₁, P₂ and avoiding {x, pm.symm y}), G is not Pfaffian. -/
theorem not_pfaffian_bicBoth_H35b_of_H
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (hpf : HasBipartitePfaffianSigning G) (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (pm : ({u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) ≃ ({w : {w : W // w ≠ w₀} // w ≠ w₂}))
    (hpm : ∀ u, (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj u (pm u))
    (hxy : pm ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ≠ ⟨w₁, hdegU.1⟩)
    (uA uB : U) (huAB : (uA = u₁ ∧ uB = u₂) ∨ (uA = u₂ ∧ uB = u₁))
    (wA wB : W) (hwAB : (wA = w₁.1 ∧ wB = w₂.1) ∨ (wA = w₂.1 ∧ wB = w₁.1))
    (P₀ P₁ P₂ Q : List {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
    (hP0 : AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) pm
      (pm.symm ⟨w₁, hdegU.1⟩) (pm ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩) P₀)
    (hP1 : AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) pm
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩ P₁)
    (hP2 : AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) pm
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩ P₂)
    (hP1_ne : P₁ ≠ []) (hP2_ne : P₂ ≠ [])
    (z : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) (hz : z ∈ P₂)
    (hQ : AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) pm
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ (pm z) Q)
    (hTx : G.adj uB (pm ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩).1.1)
    (hTy : G.adj (pm.symm ⟨w₁, hdegU.1⟩).1.1 wA)
    (hAx : G.adj uA (pm (P₁.head hP1_ne)).1.1)
    (hAy : G.adj (P₁.getLast hP1_ne).1.1 wA)
    (hBx : G.adj uB (pm (P₂.head hP2_ne)).1.1)
    (hBy : G.adj (P₂.getLast hP2_ne).1.1 wB)
    (hQx : (Q = [] → G.adj uA (pm z).1.1) ∧ (∀ hne : Q ≠ [], G.adj uA (pm (Q.head hne)).1.1))
    (hP0_av : ∀ u ∈ P₀, u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧ u ≠ pm.symm ⟨w₁, hdegU.1⟩)
    (hP1_av : ∀ u ∈ P₁, u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧ u ≠ pm.symm ⟨w₁, hdegU.1⟩)
    (hP2_av : ∀ u ∈ P₂, u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧ u ≠ pm.symm ⟨w₁, hdegU.1⟩)
    (hQ_av : ∀ u ∈ Q, u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧ u ≠ pm.symm ⟨w₁, hdegU.1⟩)
    (h01 : ∀ u ∈ P₀, u ∉ P₁) (h02 : ∀ u ∈ P₀, u ∉ P₂) (h0Q : ∀ u ∈ P₀, u ∉ Q)
    (h12 : ∀ u ∈ P₁, u ∉ P₂) (h1Q : ∀ u ∈ P₁, u ∉ Q) (h2Q : ∀ u ∈ P₂, u ∉ Q) :
    False := by
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  have hxy' : pm x ≠ y := hxy
  have hsy_ne_x : pm.symm y ≠ x := fun h ↦ hxy' (by rw [← h, Equiv.apply_symm_apply])
  have hu01 : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
  have hu12 : u₁ ≠ u₂ := hdegW.1
  have hu0A : u₀ ≠ uA := by rcases huAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu01; exact hu₀
  have hu0B : u₀ ≠ uB := by rcases huAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu₀; exact hu01
  have huBA : uB ≠ uA := by rcases huAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu12.symm; exact hu12
  have hw0A : w₀ ≠ wA := by rcases hwAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact w₁.2.symm; exact w₂.2.symm
  have hadj10 : G.adj u₁ w₀ := ((hdegW.2 u₁).mpr (Or.inl rfl)).1
  have hadj20 : G.adj u₂ w₀ := ((hdegW.2 u₂).mpr (Or.inr rfl)).1
  have hadjB0 : G.adj uB w₀ := by rcases huAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hadj20; exact hadj10
  have hadjA0 : G.adj uA w₀ := by rcases huAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hadj10; exact hadj20
  have hadj01 : G.adj u₀ w₁.1 := by
    have h := (hdegU.2 w₁).mpr (Or.inl rfl)
    change (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj ⟨u₀, hu₀⟩ w₁ at h
    exact (by simpa [bicontractW, deleteEdge, hu01, hu₀] using h : G.adj _ _ ∧ _).1
  have hadj02 : G.adj u₀ w₂.1 := by
    have h := (hdegU.2 w₂).mpr (Or.inr rfl)
    change (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj ⟨u₀, hu₀⟩ w₂ at h
    exact (by simpa [bicontractW, deleteEdge, hu01, hu₀] using h : G.adj _ _ ∧ _).1
  have hadj0A : G.adj u₀ wA := by rcases hwAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hadj01; exact hadj02
  have hadj0B : G.adj u₀ wB := by rcases hwAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hadj02; exact hadj01
  obtain ⟨pmG, hpmG_u0, hpmG_uA, hpmG_uB, hpmG_sy, hpmG_other⟩ :=
    liftPM_bicBoth_gen_spec hdegW hdegU pm hxy uA uB huAB wA wB hwAB
  have hpmG_adj : ∀ u, G.adj u (pmG u) := by
    intro u
    by_cases hu0 : u = u₀
    · subst hu0; rw [hpmG_u0]; exact hadj0B
    · by_cases huA_eq : u = uA
      · subst huA_eq; rw [hpmG_uA]; exact hadjA0
      · by_cases huB_eq : u = uB
        · subst huB_eq; rw [hpmG_uB]; exact hTx
        · have hu2 : u ≠ u₂ := by rcases huAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact huB_eq; exact huA_eq
          have hu1 : u ≠ u₁ := by rcases huAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact huA_eq; exact huB_eq
          let uH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u, hu2⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩
          have huHx : uH ≠ x := fun h ↦ hu1 (congrArg (fun t ↦ t.1.1) h)
          by_cases hsy : uH = pm.symm y
          · have : u = (pm.symm y).1.1 := congrArg (fun t ↦ t.1.1) hsy
            rw [this, hpmG_sy]; exact hTy
          · have heq := hpmG_other uH huHx hsy
            change pmG u = (pm uH).1.1 at heq
            rw [heq]
            exact bicBoth_adj_inner_G hdegW hdegU huHx (fun h ↦ hsy (by exact (pm.eq_symm_apply.mpr h))) (hpm uH)
  have huH_av_frame : ∀ u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}, u ≠ x →
      u.1.1 ≠ u₀ ∧ u.1.1 ≠ uB ∧ u.1.1 ≠ uA := by
    intro u hux
    have h0 : u.1.1 ≠ u₀ := fun h ↦ u.2 (Subtype.ext h)
    have h1 : u.1.1 ≠ u₁ := fun h ↦ hux (Subtype.ext (Subtype.ext h))
    have h2 : u.1.1 ≠ u₂ := u.1.2
    rcases huAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h0, h2, h1⟩
    · exact ⟨h0, h1, h2⟩
  obtain ⟨L_lo, L_hi, hLlo, hLhi, hLlo_sub, hLhi_sub, hz_lo, hz_hi, hlo_hi,
    hlo_nil, hlo_hd, hhi_nil, hhi_lt⟩ := altChain_split_exists hP2 hP2_ne hz
  have hz_av : z ≠ x ∧ z ≠ pm.symm y := hP2_av z hz
  have hpmG_z : pmG z.1.1 = (pm z).1.1 := hpmG_other z hz_av.1 hz_av.2
  have hz_ne_y : pm z ≠ y := fun h ↦ hz_av.2 (by exact (pm.eq_symm_apply.mpr h))
  have hz_ne_w0 : (pm z).1.1 ≠ w₀ := (pm z).1.2
  have hz_ne_wA : (pm z).1.1 ≠ wA := by
    rcases hwAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun h ↦ hz_ne_y (Subtype.ext (Subtype.ext h))
    · exact fun h ↦ (pm z).2 (Subtype.ext h)
  have hP0_G : AltChain G pmG (pm.symm y).1.1 (pm x).1.1 (P₀.map (·.1.1)) :=
    altChain_lift_bicBoth hdegW hdegU hP0 (pm.symm y).1.1 (pm x).1.1
      (fun u hu ↦ ⟨(hP0_av u hu).1, fun h ↦ (hP0_av u hu).2 (by exact (pm.eq_symm_apply.mpr h))⟩)
      (fun u hu ↦ hpmG_other u (hP0_av u hu).1 (hP0_av u hu).2)
      (fun h ↦ bicBoth_adj_inner_G hdegW hdegU hsy_ne_x hxy' (hP0.empty_adj (List.length_eq_zero_iff.mpr h)))
      (fun hpos ↦ bicBoth_adj_inner_G hdegW hdegU hsy_ne_x
        (fun h ↦ (hP0_av _ (List.getElem_mem hpos)).2 (by exact (pm.eq_symm_apply.mpr h))) (hP0.head_adj hpos))
      (fun hpos ↦ bicBoth_adj_inner_G hdegW hdegU (hP0_av _ (List.getElem_mem (by omega : P₀.length - 1 < P₀.length))).1
        hxy' (hP0.last_adj hpos))
  have hP0_mc : MatchedChain G pmG uB wA ((P₀.map (·.1.1)).reverse ++ [(pm.symm y).1.1]) :=
    altChain_to_matchedChain_rev hP0_G hpmG_uB hpmG_sy (by
      intro hmem; rcases List.mem_map.mp hmem with ⟨v, hv, heq⟩
      exact (hP0_av v hv).2 (Subtype.ext (Subtype.ext heq)))
  have hLhi_av : ∀ u ∈ L_hi, u ≠ x ∧ u ≠ pm.symm y := fun u hu ↦ hP2_av u (hLhi_sub u hu)
  have hLhi_G : AltChain G pmG z.1.1 wB (L_hi.map (·.1.1)) :=
    altChain_lift_bicBoth hdegW hdegU hLhi z.1.1 wB
      (fun u hu ↦ ⟨(hLhi_av u hu).1, fun h ↦ (hLhi_av u hu).2 (by exact (pm.eq_symm_apply.mpr h))⟩)
      (fun u hu ↦ hpmG_other u (hLhi_av u hu).1 (hLhi_av u hu).2)
      (fun h ↦ by rw [hhi_nil h]; exact hBy)
      (fun hpos ↦ bicBoth_adj_inner_G hdegW hdegU hz_av.1
        (fun h ↦ (hLhi_av _ (List.getElem_mem hpos)).2 (by exact (pm.eq_symm_apply.mpr h))) (hLhi.head_adj hpos))
      (fun hpos ↦ by rw [hhi_lt hpos]; exact hBy)
  have hP0hi_mc : MatchedChain G pmG u₀ (pm z).1.1 ((L_hi.map (·.1.1)).reverse ++ [z.1.1]) :=
    altChain_to_matchedChain_rev hLhi_G hpmG_u0 hpmG_z (by
      intro hmem; rcases List.mem_map.mp hmem with ⟨v, hv, heq⟩
      exact hz_hi ((Subtype.ext (Subtype.ext heq) : v = z) ▸ hv))
  have hLlo_av : ∀ u ∈ L_lo, u ≠ x ∧ u ≠ pm.symm y := fun u hu ↦ hP2_av u (hLlo_sub u hu)
  have hLlo_G : AltChain G pmG uB (pm z).1.1 (L_lo.map (·.1.1)) :=
    altChain_lift_bicBoth hdegW hdegU hLlo uB (pm z).1.1
      (fun u hu ↦ ⟨(hLlo_av u hu).1, fun h ↦ (hLlo_av u hu).2 (by exact (pm.eq_symm_apply.mpr h))⟩)
      (fun u hu ↦ hpmG_other u (hLlo_av u hu).1 (hLlo_av u hu).2)
      (fun h ↦ by rw [hlo_nil h]; exact hBx)
      (fun hpos ↦ by rw [hlo_hd hpos]; exact hBx)
      (fun hpos ↦ bicBoth_adj_inner_G hdegW hdegU
        (hLlo_av _ (List.getElem_mem (by omega : L_lo.length - 1 < L_lo.length))).1 hz_ne_y (hLlo.last_adj hpos))
  have hP1_G : AltChain G pmG uA wA (P₁.map (·.1.1)) :=
    altChain_lift_bicBoth hdegW hdegU hP1 uA wA
      (fun u hu ↦ ⟨(hP1_av u hu).1, fun h ↦ (hP1_av u hu).2 (by exact (pm.eq_symm_apply.mpr h))⟩)
      (fun u hu ↦ hpmG_other u (hP1_av u hu).1 (hP1_av u hu).2)
      (fun h ↦ absurd h hP1_ne)
      (fun hpos ↦ by rw [← List.head_eq_getElem_zero]; exact hAx)
      (fun hpos ↦ by rw [← List.getLast_eq_getElem hP1_ne]; exact hAy)
  have hQ_G : AltChain G pmG uA (pm z).1.1 (Q.map (·.1.1)) :=
    altChain_lift_bicBoth hdegW hdegU hQ uA (pm z).1.1
      (fun u hu ↦ ⟨(hQ_av u hu).1, fun h ↦ (hQ_av u hu).2 (by exact (pm.eq_symm_apply.mpr h))⟩)
      (fun u hu ↦ hpmG_other u (hQ_av u hu).1 (hQ_av u hu).2)
      (fun h ↦ hQx.1 h)
      (fun hpos ↦ by
        have hne : Q ≠ [] := List.ne_nil_of_length_pos hpos
        rw [← List.head_eq_getElem_zero]; exact hQx.2 hne)
      (fun hpos ↦ bicBoth_adj_inner_G hdegW hdegU
        (hQ_av _ (List.getElem_mem (by omega : Q.length - 1 < Q.length))).1 hz_ne_y (hQ.last_adj hpos))
  have hval_inj : ∀ a b : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}, a.1.1 = b.1.1 → a = b :=
    fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  exact not_pfaffian_bicBoth_H29l hpf u₀ uB uA w₀ wA (pm z).1.1
    hu0B hu0A huBA hw0A hz_ne_w0 hz_ne_wA hadj hadjB0 hadj0A
    pmG hpmG_adj hpmG_uA
    ((L_hi.map (·.1.1)).reverse ++ [z.1.1])
    ((P₀.map (·.1.1)).reverse ++ [(pm.symm y).1.1])
    (L_lo.map (·.1.1))
    (P₁.map (·.1.1))
    (Q.map (·.1.1))
    hP0hi_mc hP0_mc hLlo_G hP1_G hQ_G
    (fun v hv ↦ by
      rcases List.mem_append.mp hv with hv1 | hv2
      · rcases List.mem_map.mp (List.mem_reverse.mp hv1) with ⟨u, hu, rfl⟩
        exact huH_av_frame u (hLhi_av u hu).1
      · rw [List.mem_singleton.mp hv2]; exact huH_av_frame z hz_av.1)
    (fun v hv ↦ by
      rcases List.mem_append.mp hv with hv1 | hv2
      · rcases List.mem_map.mp (List.mem_reverse.mp hv1) with ⟨u, hu, rfl⟩
        exact huH_av_frame u (hP0_av u hu).1
      · rw [List.mem_singleton.mp hv2]; exact huH_av_frame (pm.symm y) hsy_ne_x)
    (fun v hv ↦ by rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩; exact huH_av_frame u (hLlo_av u hu).1)
    (fun v hv ↦ by rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩; exact huH_av_frame u (hP1_av u hu).1)
    (fun v hv ↦ by rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩; exact huH_av_frame u (hQ_av u hu).1)
    (fun v hv1 hv2 ↦ by
      rcases List.mem_append.mp hv1 with h1 | h1
      · rcases List.mem_map.mp (List.mem_reverse.mp h1) with ⟨u1, hu1, rfl⟩
        rcases List.mem_append.mp hv2 with h2 | h2
        · rcases List.mem_map.mp (List.mem_reverse.mp h2) with ⟨u2, hu2, heq⟩
          exact h02 u2 hu2 (hval_inj u2 u1 heq ▸ hLhi_sub u1 hu1)
        · exact (hLhi_av u1 hu1).2 (hval_inj u1 (pm.symm y) (List.mem_singleton.mp h2))
      · rw [List.mem_singleton.mp h1] at hv2
        rcases List.mem_append.mp hv2 with h2 | h2
        · rcases List.mem_map.mp (List.mem_reverse.mp h2) with ⟨u2, hu2, heq⟩
          exact h02 u2 hu2 (hval_inj u2 z heq ▸ hz)
        · exact hz_av.2 (hval_inj z (pm.symm y) (List.mem_singleton.mp h2)))
    (fun v hv1 hv2 ↦ by
      rcases List.mem_map.mp hv2 with ⟨u2, hu2, rfl⟩
      rcases List.mem_append.mp hv1 with h1 | h1
      · rcases List.mem_map.mp (List.mem_reverse.mp h1) with ⟨u1, hu1, heq⟩
        exact hlo_hi u2 hu2 (hval_inj u1 u2 heq ▸ hu1)
      · exact hz_lo (hval_inj u2 z (List.mem_singleton.mp h1) ▸ hu2))
    (fun v hv1 hv2 ↦ by
      rcases List.mem_map.mp hv2 with ⟨u2, hu2, rfl⟩
      rcases List.mem_append.mp hv1 with h1 | h1
      · rcases List.mem_map.mp (List.mem_reverse.mp h1) with ⟨u1, hu1, heq⟩
        exact h12 u2 hu2 (hval_inj u1 u2 heq ▸ hLhi_sub u1 hu1)
      · exact h12 u2 hu2 (hval_inj u2 z (List.mem_singleton.mp h1) ▸ hz))
    (fun v hv1 hv2 ↦ by
      rcases List.mem_map.mp hv2 with ⟨u2, hu2, rfl⟩
      rcases List.mem_append.mp hv1 with h1 | h1
      · rcases List.mem_map.mp (List.mem_reverse.mp h1) with ⟨u1, hu1, heq⟩
        exact h2Q u1 (hLhi_sub u1 hu1) (hval_inj u1 u2 heq ▸ hu2)
      · exact h2Q z hz (hval_inj u2 z (List.mem_singleton.mp h1) ▸ hu2))
    (fun v hv1 hv2 ↦ by
      rcases List.mem_map.mp hv2 with ⟨u2, hu2, rfl⟩
      rcases List.mem_append.mp hv1 with h1 | h1
      · rcases List.mem_map.mp (List.mem_reverse.mp h1) with ⟨u1, hu1, heq⟩
        exact h02 u1 hu1 (hval_inj u1 u2 heq ▸ hLlo_sub u2 hu2)
      · exact (hLlo_av u2 hu2).2 (hval_inj u2 (pm.symm y) (List.mem_singleton.mp h1)))
    (fun v hv1 hv2 ↦ by
      rcases List.mem_map.mp hv2 with ⟨u2, hu2, rfl⟩
      rcases List.mem_append.mp hv1 with h1 | h1
      · rcases List.mem_map.mp (List.mem_reverse.mp h1) with ⟨u1, hu1, heq⟩
        exact h01 u1 hu1 (hval_inj u1 u2 heq ▸ hu2)
      · exact (hP1_av u2 hu2).2 (hval_inj u2 (pm.symm y) (List.mem_singleton.mp h1)))
    (fun v hv1 hv2 ↦ by
      rcases List.mem_map.mp hv2 with ⟨u2, hu2, rfl⟩
      rcases List.mem_append.mp hv1 with h1 | h1
      · rcases List.mem_map.mp (List.mem_reverse.mp h1) with ⟨u1, hu1, heq⟩
        exact h0Q u1 hu1 (hval_inj u1 u2 heq ▸ hu2)
      · exact (hQ_av u2 hu2).2 (hval_inj u2 (pm.symm y) (List.mem_singleton.mp h1)))
    (fun v hv1 hv2 ↦ by
      rcases List.mem_map.mp hv1 with ⟨u1, hu1, rfl⟩
      rcases List.mem_map.mp hv2 with ⟨u2, hu2, heq⟩
      exact h12 u2 hu2 (hval_inj u2 u1 heq ▸ hLlo_sub u1 hu1))
    (fun v hv1 hv2 ↦ by
      rcases List.mem_map.mp hv1 with ⟨u1, hu1, rfl⟩
      rcases List.mem_map.mp hv2 with ⟨u2, hu2, heq⟩
      exact h2Q u1 (hLlo_sub u1 hu1) (hval_inj u2 u1 heq ▸ hu2))
    (fun v hv1 hv2 ↦ by
      rcases List.mem_map.mp hv1 with ⟨u1, hu1, rfl⟩
      rcases List.mem_map.mp hv2 with ⟨u2, hu2, heq⟩
      exact h1Q u1 hu1 (hval_inj u2 u1 heq ▸ hu2))

/-- Dual H35b Killer (ear P : AltChain H pm w y from w ∈ P₁ ending with wB):
Proved directly via not_pfaffian_bicBoth_H29l on G.dual! -/
theorem not_pfaffian_bicBoth_H35b_dual_of_H
    {G : BipGraph U W} {u₀ u₁ u₂ : U} {w₀ : W} {hu₀ : u₀ ≠ u₂} {w₁ w₂ : {w : W // w ≠ w₀}}
    (hpf : HasBipartitePfaffianSigning G) (hadj : G.adj u₀ w₀)
    (hdegW : HasDegTwoW (deleteEdge G u₀ w₀) w₀ u₁ u₂)
    (hdegU : HasDegTwoU (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂) ⟨u₀, hu₀⟩ w₁ w₂)
    (pm : ({u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) ≃ ({w : {w : W // w ≠ w₀} // w ≠ w₂}))
    (hpm : ∀ u, (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂).adj u (pm u))
    (hxy : pm ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ≠ ⟨w₁, hdegU.1⟩)
    (uA uB : U) (huAB : (uA = u₁ ∧ uB = u₂) ∨ (uA = u₂ ∧ uB = u₁))
    (wA wB : W) (hwAB : (wA = w₁.1 ∧ wB = w₂.1) ∨ (wA = w₂.1 ∧ wB = w₁.1))
    (P₀ P₁ P₂ P : List {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩})
    (hP0 : AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) pm
      (pm.symm ⟨w₁, hdegU.1⟩) (pm ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩) P₀)
    (hP1 : AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) pm
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩ P₁)
    (hP2 : AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) pm
      ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ⟨w₁, hdegU.1⟩ P₂)
    (hP1_ne : P₁ ≠ []) (hP2_ne : P₂ ≠ [])
    (w : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) (hw : w ∈ P₁)
    (hP : AltChain (bicBothGraph G u₀ u₁ u₂ w₀ hu₀ w₁ w₂) pm w ⟨w₁, hdegU.1⟩ P)
    (hTx : G.adj uB (pm ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩).1.1)
    (hTy : G.adj (pm.symm ⟨w₁, hdegU.1⟩).1.1 wA)
    (hAx : G.adj uA (pm (P₁.head hP1_ne)).1.1)
    (hAy : G.adj (P₁.getLast hP1_ne).1.1 wA)
    (hBx : G.adj uB (pm (P₂.head hP2_ne)).1.1)
    (hBy : G.adj (P₂.getLast hP2_ne).1.1 wB)
    (hPy : (P = [] → G.adj w.1.1 wB) ∧ (∀ hne : P ≠ [], G.adj (P.getLast hne).1.1 wB))
    (hP0_av : ∀ u ∈ P₀, u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧ u ≠ pm.symm ⟨w₁, hdegU.1⟩)
    (hP1_av : ∀ u ∈ P₁, u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧ u ≠ pm.symm ⟨w₁, hdegU.1⟩)
    (hP2_av : ∀ u ∈ P₂, u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧ u ≠ pm.symm ⟨w₁, hdegU.1⟩)
    (hP_av : ∀ u ∈ P, u ≠ ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩ ∧ u ≠ pm.symm ⟨w₁, hdegU.1⟩)
    (h01 : ∀ u ∈ P₀, u ∉ P₁) (h02 : ∀ u ∈ P₀, u ∉ P₂) (h0P : ∀ u ∈ P₀, u ∉ P)
    (h12 : ∀ u ∈ P₁, u ∉ P₂) (h1P : ∀ u ∈ P₁, u ∉ P) (h2P : ∀ u ∈ P₂, u ∉ P) :
    False := by
  have hrev_dual : ∀ {G' : BipGraph U W} {pmG : U ≃ W} {a : U} {b : W} {L : List U},
      AltChain G' pmG a b L → AltChain G'.dual pmG.symm b a (L.reverse.map pmG) := by
    intro G' pmG a b L hL
    have hnd : (L.reverse.map pmG).Nodup := (List.nodup_reverse.mpr hL.nodup).map pmG.injective
    refine ⟨hnd, fun h0 ↦ ?_, fun hpos ↦ ?_, fun i hi ↦ ?_, fun hpos ↦ ?_⟩
    · have hnil : L.length = 0 := by simpa using h0
      exact hL.empty_adj hnil
    · have hLp : 0 < L.length := by simpa using hpos
      simp only [List.getElem_map, List.getElem_reverse, Equiv.symm_apply_apply]
      have h1 := hL.last_adj hLp
      have heq : L[L.length - 1 - 0]'(by omega) = L[L.length - 1]'(by omega) := by congr 1
      rw [heq]; exact h1
    · simp only [List.length_map, List.length_reverse] at hi
      simp only [List.getElem_map, List.getElem_reverse, Equiv.symm_apply_apply]
      have hst := hL.mid_adj (L.length - 2 - i) (by omega)
      have heq1 : L[L.length - 1 - (i + 1)]'(by omega) = L[L.length - 2 - i]'(by omega) := by congr 1; omega
      have heq2 : L[L.length - 1 - i]'(by omega) = L[L.length - 2 - i + 1]'(by omega) := by congr 1; omega
      change G'.adj (L[L.length - 1 - (i + 1)]'(by omega)) (pmG (L[L.length - 1 - i]'(by omega)))
      rw [heq1, heq2]; exact hst
    · have hLp : 0 < L.length := by simpa using hpos
      simp only [List.length_map, List.length_reverse, List.getElem_map, List.getElem_reverse]
      have heq : L[L.length - 1 - (L.length - 1)]'(by omega) = L[0]'hLp := by congr 1; omega
      change G'.adj a (pmG (L[L.length - 1 - (L.length - 1)]'(by omega)))
      rw [heq]; exact hL.head_adj hLp
  let x : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} :=
    ⟨⟨u₁, hdegW.1⟩, fun h ↦ u0_ne_u1_of_degW hdegW (congrArg Subtype.val h).symm⟩
  let y : {w : {w : W // w ≠ w₀} // w ≠ w₂} := ⟨w₁, hdegU.1⟩
  have hxy' : pm x ≠ y := hxy
  have hsy_ne_x : pm.symm y ≠ x := fun h ↦ hxy' (by rw [← h, Equiv.apply_symm_apply])
  have hu01 : u₀ ≠ u₁ := u0_ne_u1_of_degW hdegW
  have hu0B : u₀ ≠ uB := by rcases huAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu₀; exact hu01
  have hw0A : w₀ ≠ wA := by rcases hwAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact w₁.2.symm; exact w₂.2.symm
  have hw0B : w₀ ≠ wB := by rcases hwAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact w₂.2.symm; exact w₁.2.symm
  have hwAB_ne : wA ≠ wB := by
    rcases hwAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun h ↦ hdegU.1 (Subtype.ext h)
    · exact fun h ↦ hdegU.1 (Subtype.ext h.symm)
  have hadj10 : G.adj u₁ w₀ := ((hdegW.2 u₁).mpr (Or.inl rfl)).1
  have hadj20 : G.adj u₂ w₀ := ((hdegW.2 u₂).mpr (Or.inr rfl)).1
  have hadjB0 : G.adj uB w₀ := by rcases huAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hadj20; exact hadj10
  have hadjA0 : G.adj uA w₀ := by rcases huAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hadj10; exact hadj20
  have hadj01 : G.adj u₀ w₁.1 := by
    have h := (hdegU.2 w₁).mpr (Or.inl rfl)
    change (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj ⟨u₀, hu₀⟩ w₁ at h
    exact (by simpa [bicontractW, deleteEdge, hu01, hu₀] using h : G.adj _ _ ∧ _).1
  have hadj02 : G.adj u₀ w₂.1 := by
    have h := (hdegU.2 w₂).mpr (Or.inr rfl)
    change (bicontractW (deleteEdge G u₀ w₀) w₀ u₁ u₂).adj ⟨u₀, hu₀⟩ w₂ at h
    exact (by simpa [bicontractW, deleteEdge, hu01, hu₀] using h : G.adj _ _ ∧ _).1
  have hadj0A : G.adj u₀ wA := by rcases hwAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hadj01; exact hadj02
  have hadj0B : G.adj u₀ wB := by rcases hwAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hadj02; exact hadj01
  obtain ⟨pmG, hpmG_u0, hpmG_uA, hpmG_uB, hpmG_sy, hpmG_other⟩ :=
    liftPM_bicBoth_gen_spec hdegW hdegU pm hxy uA uB huAB wA wB hwAB
  have hpmG_adj : ∀ u, G.adj u (pmG u) := by
    intro u
    by_cases hu0 : u = u₀
    · subst hu0; rw [hpmG_u0]; exact hadj0B
    · by_cases huA_eq : u = uA
      · subst huA_eq; rw [hpmG_uA]; exact hadjA0
      · by_cases huB_eq : u = uB
        · subst huB_eq; rw [hpmG_uB]; exact hTx
        · have hu2 : u ≠ u₂ := by rcases huAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact huB_eq; exact huA_eq
          have hu1 : u ≠ u₁ := by rcases huAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact huA_eq; exact huB_eq
          let uH : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩} := ⟨⟨u, hu2⟩, fun h ↦ hu0 (congrArg Subtype.val h)⟩
          have huHx : uH ≠ x := fun h ↦ hu1 (congrArg (fun t ↦ t.1.1) h)
          by_cases hsy : uH = pm.symm y
          · have : u = (pm.symm y).1.1 := congrArg (fun t ↦ t.1.1) hsy
            rw [this, hpmG_sy]; exact hTy
          · have heq := hpmG_other uH huHx hsy
            change pmG u = (pm uH).1.1 at heq
            rw [heq]
            exact bicBoth_adj_inner_G hdegW hdegU huHx (fun h ↦ hsy (by exact (pm.eq_symm_apply.mpr h))) (hpm uH)
  have hpmG_symm_adj : ∀ w' : W, G.dual.adj w' (pmG.symm w') := fun w' ↦ by
    change G.adj (pmG.symm w') w'; simpa using hpmG_adj (pmG.symm w')
  have hpmG_symm_w0 : pmG.symm w₀ = uA := by rw [← hpmG_uA, Equiv.symm_apply_apply]
  have hpmG_symm_wB : pmG.symm wB = u₀ := by rw [← hpmG_u0, Equiv.symm_apply_apply]
  have hpmG_symm_wA : pmG.symm wA = (pm.symm y).1.1 := by rw [← hpmG_sy, Equiv.symm_apply_apply]
  have hpmG_symm_pmx : pmG.symm (pm x).1.1 = uB := by rw [← hpmG_uB, Equiv.symm_apply_apply]
  obtain ⟨L_lo, L_hi, hLlo, hLhi, hLlo_sub, hLhi_sub, hw_lo, hw_hi, hlo_hi,
    hlo_nil, hlo_hd, hhi_nil, hhi_lt⟩ := altChain_split_exists hP1 hP1_ne hw
  have hw_av : w ≠ x ∧ w ≠ pm.symm y := hP1_av w hw
  have hw_ne_y : pm w ≠ y := fun h ↦ hw_av.2 (by exact (pm.eq_symm_apply.mpr h))
  have hpmG_w : pmG w.1.1 = (pm w).1.1 := hpmG_other w hw_av.1 hw_av.2
  have hpmG_symm_pmw : pmG.symm (pm w).1.1 = w.1.1 := by rw [← hpmG_w, Equiv.symm_apply_apply]
  have hw_ne_u0 : w.1.1 ≠ u₀ := fun h ↦ w.2 (Subtype.ext h)
  have hw_ne_uB : w.1.1 ≠ uB := by
    rcases huAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact w.1.2
    · exact fun h ↦ hw_av.1 (Subtype.ext (Subtype.ext h))
  have hP0_G : AltChain G pmG (pm.symm y).1.1 (pm x).1.1 (P₀.map (·.1.1)) :=
    altChain_lift_bicBoth hdegW hdegU hP0 (pm.symm y).1.1 (pm x).1.1
      (fun u hu ↦ ⟨(hP0_av u hu).1, fun h ↦ (hP0_av u hu).2 (by exact (pm.eq_symm_apply.mpr h))⟩)
      (fun u hu ↦ hpmG_other u (hP0_av u hu).1 (hP0_av u hu).2)
      (fun h ↦ bicBoth_adj_inner_G hdegW hdegU hsy_ne_x hxy' (hP0.empty_adj (List.length_eq_zero_iff.mpr h)))
      (fun hpos ↦ bicBoth_adj_inner_G hdegW hdegU hsy_ne_x
        (fun h ↦ (hP0_av _ (List.getElem_mem hpos)).2 (by exact (pm.eq_symm_apply.mpr h))) (hP0.head_adj hpos))
      (fun hpos ↦ bicBoth_adj_inner_G hdegW hdegU (hP0_av _ (List.getElem_mem (by omega : P₀.length - 1 < P₀.length))).1
        hxy' (hP0.last_adj hpos))
  have hP0_dual : AltChain G.dual pmG.symm (pm x).1.1 (pm.symm y).1.1 ((P₀.map (·.1.1)).reverse.map pmG) :=
    hrev_dual hP0_G
  have hP0_mc_dual : MatchedChain G.dual pmG.symm wA uB
      ((((P₀.map (·.1.1)).reverse.map pmG).reverse) ++ [(pm x).1.1]) :=
    altChain_to_matchedChain_rev hP0_dual hpmG_symm_wA hpmG_symm_pmx (by
      intro hmem
      rcases List.mem_map.mp hmem with ⟨u, hu, heq⟩
      rcases List.mem_map.mp (List.mem_reverse.mp hu) with ⟨v, hv, rfl⟩
      have h1 := hpmG_other v (hP0_av v hv).1 (hP0_av v hv).2
      rw [h1] at heq
      exact (hP0_av v hv).1 (pm.injective (Subtype.ext (Subtype.ext heq))))
  have hLlo_av : ∀ u ∈ L_lo, u ≠ x ∧ u ≠ pm.symm y := fun u hu ↦ hP1_av u (hLlo_sub u hu)
  have hLlo_G : AltChain G pmG uA (pm w).1.1 (L_lo.map (·.1.1)) :=
    altChain_lift_bicBoth hdegW hdegU hLlo uA (pm w).1.1
      (fun u hu ↦ ⟨(hLlo_av u hu).1, fun h ↦ (hLlo_av u hu).2 (by exact (pm.eq_symm_apply.mpr h))⟩)
      (fun u hu ↦ hpmG_other u (hLlo_av u hu).1 (hLlo_av u hu).2)
      (fun h ↦ by rw [hlo_nil h]; exact hAx)
      (fun hpos ↦ by rw [hlo_hd hpos]; exact hAx)
      (fun hpos ↦ bicBoth_adj_inner_G hdegW hdegU
        (hLlo_av _ (List.getElem_mem (by omega : L_lo.length - 1 < L_lo.length))).1 hw_ne_y (hLlo.last_adj hpos))
  have hLlo_dual : AltChain G.dual pmG.symm (pm w).1.1 uA ((L_lo.map (·.1.1)).reverse.map pmG) :=
    hrev_dual hLlo_G
  have hP0hi_mc_dual : MatchedChain G.dual pmG.symm w₀ w.1.1
      ((((L_lo.map (·.1.1)).reverse.map pmG).reverse) ++ [(pm w).1.1]) :=
    altChain_to_matchedChain_rev hLlo_dual hpmG_symm_w0 hpmG_symm_pmw (by
      intro hmem
      rcases List.mem_map.mp hmem with ⟨u, hu, heq⟩
      rcases List.mem_map.mp (List.mem_reverse.mp hu) with ⟨v, hv, rfl⟩
      have h1 := hpmG_other v (hLlo_av v hv).1 (hLlo_av v hv).2
      rw [h1] at heq
      exact hw_lo (pm.injective (Subtype.ext (Subtype.ext heq)) ▸ hv))
  have hLhi_av : ∀ u ∈ L_hi, u ≠ x ∧ u ≠ pm.symm y := fun u hu ↦ hP1_av u (hLhi_sub u hu)
  have hLhi_G : AltChain G pmG w.1.1 wA (L_hi.map (·.1.1)) :=
    altChain_lift_bicBoth hdegW hdegU hLhi w.1.1 wA
      (fun u hu ↦ ⟨(hLhi_av u hu).1, fun h ↦ (hLhi_av u hu).2 (by exact (pm.eq_symm_apply.mpr h))⟩)
      (fun u hu ↦ hpmG_other u (hLhi_av u hu).1 (hLhi_av u hu).2)
      (fun h ↦ by rw [hhi_nil h]; exact hAy)
      (fun hpos ↦ bicBoth_adj_inner_G hdegW hdegU hw_av.1
        (fun h ↦ (hLhi_av _ (List.getElem_mem hpos)).2 (by exact (pm.eq_symm_apply.mpr h))) (hLhi.head_adj hpos))
      (fun hpos ↦ by rw [hhi_lt hpos]; exact hAy)
  have hLhi_dual : AltChain G.dual pmG.symm wA w.1.1 ((L_hi.map (·.1.1)).reverse.map pmG) :=
    hrev_dual hLhi_G
  have hP2_G : AltChain G pmG uB wB (P₂.map (·.1.1)) :=
    altChain_lift_bicBoth hdegW hdegU hP2 uB wB
      (fun u hu ↦ ⟨(hP2_av u hu).1, fun h ↦ (hP2_av u hu).2 (by exact (pm.eq_symm_apply.mpr h))⟩)
      (fun u hu ↦ hpmG_other u (hP2_av u hu).1 (hP2_av u hu).2)
      (fun h ↦ absurd h hP2_ne)
      (fun hpos ↦ by rw [← List.head_eq_getElem_zero]; exact hBx)
      (fun hpos ↦ by rw [← List.getLast_eq_getElem hP2_ne]; exact hBy)
  have hP2_dual : AltChain G.dual pmG.symm wB uB ((P₂.map (·.1.1)).reverse.map pmG) :=
    hrev_dual hP2_G
  have hP_G : AltChain G pmG w.1.1 wB (P.map (·.1.1)) :=
    altChain_lift_bicBoth hdegW hdegU hP w.1.1 wB
      (fun u hu ↦ ⟨(hP_av u hu).1, fun h ↦ (hP_av u hu).2 (by exact (pm.eq_symm_apply.mpr h))⟩)
      (fun u hu ↦ hpmG_other u (hP_av u hu).1 (hP_av u hu).2)
      (fun h ↦ hPy.1 h)
      (fun hpos ↦ bicBoth_adj_inner_G hdegW hdegU hw_av.1
        (fun h ↦ (hP_av _ (List.getElem_mem hpos)).2 (by exact (pm.eq_symm_apply.mpr h))) (hP.head_adj hpos))
      (fun hpos ↦ by
        have hne : P ≠ [] := List.ne_nil_of_length_pos hpos
        rw [← List.getLast_eq_getElem hne]; exact hPy.2 hne)
  have hP_dual : AltChain G.dual pmG.symm wB w.1.1 ((P.map (·.1.1)).reverse.map pmG) :=
    hrev_dual hP_G
  have hwH_av_frame : ∀ u : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}, u ≠ x → u ≠ pm.symm y →
      pmG u.1.1 ≠ w₀ ∧ pmG u.1.1 ≠ wA ∧ pmG u.1.1 ≠ wB := by
    intro u hux husy
    rw [hpmG_other u hux husy]
    have h0 : (pm u).1.1 ≠ w₀ := (pm u).1.2
    have h1 : (pm u).1.1 ≠ w₁.1 := fun h ↦ husy (by
      have : pm u = y := Subtype.ext (Subtype.ext h); rw [← this, Equiv.symm_apply_apply])
    have h2 : (pm u).1.1 ≠ w₂.1 := fun h ↦ (pm u).2 (Subtype.ext h)
    rcases hwAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h0, h1, h2⟩
    · exact ⟨h0, h2, h1⟩
  have hpmx_av : (pm x).1.1 ≠ w₀ ∧ (pm x).1.1 ≠ wA ∧ (pm x).1.1 ≠ wB := by
    have h0 : (pm x).1.1 ≠ w₀ := (pm x).1.2
    have h1 : (pm x).1.1 ≠ w₁.1 := fun h ↦ hxy' (Subtype.ext (Subtype.ext h))
    have h2 : (pm x).1.1 ≠ w₂.1 := fun h ↦ (pm x).2 (Subtype.ext h)
    rcases hwAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h0, h1, h2⟩
    · exact ⟨h0, h2, h1⟩
  have hpmw_av : (pm w).1.1 ≠ w₀ ∧ (pm w).1.1 ≠ wA ∧ (pm w).1.1 ≠ wB := by
    rw [← hpmG_w]; exact hwH_av_frame w hw_av.1 hw_av.2
  have hval_inj : ∀ a b : {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}, a.1.1 = b.1.1 → a = b :=
    fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  have hmem_rev_map : ∀ (L : List {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) (v : W),
      v ∈ ((L.map (·.1.1)).reverse.map pmG) ↔ ∃ u ∈ L, pmG u.1.1 = v := by
    intro L v; constructor
    · intro h
      rcases List.mem_map.mp h with ⟨a, ha, rfl⟩
      rcases List.mem_map.mp (List.mem_reverse.mp ha) with ⟨u, hu, rfl⟩
      exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact List.mem_map.mpr ⟨u.1.1, List.mem_reverse.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩), rfl⟩
  have hmem_rev_rev : ∀ (L : List {u : {u : U // u ≠ u₂} // u ≠ ⟨u₀, hu₀⟩}) (v : W),
      v ∈ (((L.map (·.1.1)).reverse.map pmG).reverse) ↔ ∃ u ∈ L, pmG u.1.1 = v := by
    intro L v; rw [List.mem_reverse, hmem_rev_map]
  exact not_pfaffian_bicBoth_H29l (hasBipartitePfaffianSigning_dual.mp hpf)
    w₀ wA wB u₀ uB w.1.1
    hw0A hw0B hwAB_ne hu0B hw_ne_u0 hw_ne_uB hadj hadj0A hadjB0
    pmG.symm hpmG_symm_adj hpmG_symm_wB
    ((((L_lo.map (·.1.1)).reverse.map pmG).reverse) ++ [(pm w).1.1])
    ((((P₀.map (·.1.1)).reverse.map pmG).reverse) ++ [(pm x).1.1])
    ((L_hi.map (·.1.1)).reverse.map pmG)
    ((P₂.map (·.1.1)).reverse.map pmG)
    ((P.map (·.1.1)).reverse.map pmG)
    hP0hi_mc_dual hP0_mc_dual hLhi_dual hP2_dual hP_dual
    (fun v hv ↦ by
      rcases List.mem_append.mp hv with h1 | h1
      · rcases (hmem_rev_rev L_lo v).mp h1 with ⟨u, hu, rfl⟩
        exact hwH_av_frame u (hLlo_av u hu).1 (hLlo_av u hu).2
      · rw [List.mem_singleton.mp h1]; exact hpmw_av)
    (fun v hv ↦ by
      rcases List.mem_append.mp hv with h1 | h1
      · rcases (hmem_rev_rev P₀ v).mp h1 with ⟨u, hu, rfl⟩
        exact hwH_av_frame u (hP0_av u hu).1 (hP0_av u hu).2
      · rw [List.mem_singleton.mp h1]; exact hpmx_av)
    (fun v hv ↦ by rcases (hmem_rev_map L_hi v).mp hv with ⟨u, hu, rfl⟩; exact hwH_av_frame u (hLhi_av u hu).1 (hLhi_av u hu).2)
    (fun v hv ↦ by rcases (hmem_rev_map P₂ v).mp hv with ⟨u, hu, rfl⟩; exact hwH_av_frame u (hP2_av u hu).1 (hP2_av u hu).2)
    (fun v hv ↦ by rcases (hmem_rev_map P v).mp hv with ⟨u, hu, rfl⟩; exact hwH_av_frame u (hP_av u hu).1 (hP_av u hu).2)
    (fun v hv1 hv2 ↦ by
      rcases List.mem_append.mp hv1 with h1 | h1
      · rcases (hmem_rev_rev L_lo v).mp h1 with ⟨u1, hu1, rfl⟩
        rcases List.mem_append.mp hv2 with h2 | h2
        · rcases (hmem_rev_rev P₀ _).mp h2 with ⟨u2, hu2, heq⟩
          exact h01 u2 hu2 (hval_inj u2 u1 (pmG.injective heq) ▸ hLlo_sub u1 hu1)
        · rw [hpmG_other u1 (hLlo_av u1 hu1).1 (hLlo_av u1 hu1).2] at h2
          exact (hLlo_av u1 hu1).1 (pm.injective (Subtype.ext (Subtype.ext (List.mem_singleton.mp h2))))
      · rw [List.mem_singleton.mp h1] at hv2
        rcases List.mem_append.mp hv2 with h2 | h2
        · rcases (hmem_rev_rev P₀ _).mp h2 with ⟨u2, hu2, heq⟩
          rw [← hpmG_w] at heq
          exact h01 u2 hu2 (hval_inj u2 w (pmG.injective heq) ▸ hw)
        · exact hw_av.1 (pm.injective (Subtype.ext (Subtype.ext (List.mem_singleton.mp h2)))))
    (fun v hv1 hv2 ↦ by
      rcases (hmem_rev_map L_hi v).mp hv2 with ⟨u2, hu2, rfl⟩
      rcases List.mem_append.mp hv1 with h1 | h1
      · rcases (hmem_rev_rev L_lo _).mp h1 with ⟨u1, hu1, heq⟩
        exact hlo_hi u1 hu1 (hval_inj u1 u2 (pmG.injective heq) ▸ hu2)
      · rw [← hpmG_w] at h1
        exact hw_hi (hval_inj u2 w (pmG.injective (List.mem_singleton.mp h1)) ▸ hu2))
    (fun v hv1 hv2 ↦ by
      rcases (hmem_rev_map P₂ v).mp hv2 with ⟨u2, hu2, rfl⟩
      rcases List.mem_append.mp hv1 with h1 | h1
      · rcases (hmem_rev_rev L_lo _).mp h1 with ⟨u1, hu1, heq⟩
        exact h12 u1 (hLlo_sub u1 hu1) (hval_inj u1 u2 (pmG.injective heq) ▸ hu2)
      · rw [← hpmG_w] at h1
        exact h12 w hw (hval_inj u2 w (pmG.injective (List.mem_singleton.mp h1)) ▸ hu2))
    (fun v hv1 hv2 ↦ by
      rcases (hmem_rev_map P v).mp hv2 with ⟨u2, hu2, rfl⟩
      rcases List.mem_append.mp hv1 with h1 | h1
      · rcases (hmem_rev_rev L_lo _).mp h1 with ⟨u1, hu1, heq⟩
        exact h1P u1 (hLlo_sub u1 hu1) (hval_inj u1 u2 (pmG.injective heq) ▸ hu2)
      · rw [← hpmG_w] at h1
        exact h1P w hw (hval_inj u2 w (pmG.injective (List.mem_singleton.mp h1)) ▸ hu2))
    (fun v hv1 hv2 ↦ by
      rcases (hmem_rev_map L_hi v).mp hv2 with ⟨u2, hu2, rfl⟩
      rcases List.mem_append.mp hv1 with h1 | h1
      · rcases (hmem_rev_rev P₀ _).mp h1 with ⟨u1, hu1, heq⟩
        exact h01 u1 hu1 (hval_inj u1 u2 (pmG.injective heq) ▸ hLhi_sub u2 hu2)
      · rw [hpmG_other u2 (hLhi_av u2 hu2).1 (hLhi_av u2 hu2).2] at h1
        exact (hLhi_av u2 hu2).1 (pm.injective (Subtype.ext (Subtype.ext (List.mem_singleton.mp h1)))))
    (fun v hv1 hv2 ↦ by
      rcases (hmem_rev_map P₂ v).mp hv2 with ⟨u2, hu2, rfl⟩
      rcases List.mem_append.mp hv1 with h1 | h1
      · rcases (hmem_rev_rev P₀ _).mp h1 with ⟨u1, hu1, heq⟩
        exact h02 u1 hu1 (hval_inj u1 u2 (pmG.injective heq) ▸ hu2)
      · rw [hpmG_other u2 (hP2_av u2 hu2).1 (hP2_av u2 hu2).2] at h1
        exact (hP2_av u2 hu2).1 (pm.injective (Subtype.ext (Subtype.ext (List.mem_singleton.mp h1)))))
    (fun v hv1 hv2 ↦ by
      rcases (hmem_rev_map P v).mp hv2 with ⟨u2, hu2, rfl⟩
      rcases List.mem_append.mp hv1 with h1 | h1
      · rcases (hmem_rev_rev P₀ _).mp h1 with ⟨u1, hu1, heq⟩
        exact h0P u1 hu1 (hval_inj u1 u2 (pmG.injective heq) ▸ hu2)
      · rw [hpmG_other u2 (hP_av u2 hu2).1 (hP_av u2 hu2).2] at h1
        exact (hP_av u2 hu2).1 (pm.injective (Subtype.ext (Subtype.ext (List.mem_singleton.mp h1)))))
    (fun v hv1 hv2 ↦ by
      rcases (hmem_rev_map L_hi v).mp hv1 with ⟨u1, hu1, rfl⟩
      rcases (hmem_rev_map P₂ _).mp hv2 with ⟨u2, hu2, heq⟩
      exact h12 u1 (hLhi_sub u1 hu1) (hval_inj u2 u1 (pmG.injective heq) ▸ hu2))
    (fun v hv1 hv2 ↦ by
      rcases (hmem_rev_map L_hi v).mp hv1 with ⟨u1, hu1, rfl⟩
      rcases (hmem_rev_map P _).mp hv2 with ⟨u2, hu2, heq⟩
      exact h1P u1 (hLhi_sub u1 hu1) (hval_inj u2 u1 (pmG.injective heq) ▸ hu2))
    (fun v hv1 hv2 ↦ by
      rcases (hmem_rev_map P₂ v).mp hv1 with ⟨u1, hu1, rfl⟩
      rcases (hmem_rev_map P _).mp hv2 with ⟨u2, hu2, heq⟩
      exact h2P u1 hu1 (hval_inj u2 u1 (pmG.injective heq) ▸ hu2))


/-- Helper: Build the pm-alternating cycle C = P0 + PA and its Jordan 2-coloring S on M,
together with all properties needed for the D = S01 + S02 separation argument. -/
private lemma threeFan_cycle_S_build {H : BipGraph U W} (hbr : H.IsBrace) (h4 : 4 ≤ Fintype.card U)
    (M : SphereBipMap H) {x : U} {y : W}
    (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u)) (hxy : pm x ≠ y)
    (P0 PA : List U)
    (hP0 : AltChain H pm (pm.symm y) (pm x) P0)
    (hPA : AltChain H pm x y PA) (hPA_ne : PA ≠ [])
    (hP0_av : ∀ u ∈ P0, u ≠ x ∧ u ≠ pm.symm y)
    (hPA_av : ∀ u ∈ PA, u ≠ x ∧ u ≠ pm.symm y)
    (h0A : ∀ u ∈ P0, u ∉ PA) :
    let Clist : List U := x :: PA ++ (pm.symm y) :: P0
    let t : ℕ := 1 + PA.length
    let n : ℕ := Clist.length
    let uC : Fin n → U := fun r ↦ Clist[r.val]'r.isLt
    let wC : Fin n → W := fun r ↦ pm (uC r)
    ∃ (hn2 : 2 ≤ n) (ht1 : 1 ≤ t) (htn : t < n)
      (huC_inj : Function.Injective uC) (hwC_inj : Function.Injective wC)
      (hadj_next : ∀ r : Fin n, H.adj (uC r) (wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
      (xC : SphereMap.Edge H → ZMod 2) (S : M.F → ZMod 2),
      uC ⟨0, by omega⟩ = x ∧
      wC ⟨t, htn⟩ = y ∧
      (∀ u, (∃ r : Fin n, u = uC r) ↔ u = x ∨ u = pm.symm y ∨ u ∈ P0 ∨ u ∈ PA) ∧
      (∀ r : Fin n, 1 ≤ r.val → r.val < t → uC r ∈ PA) ∧
      (∀ r : Fin n, t ≤ r.val → uC r = pm.symm y ∨ uC r ∈ P0) ∧
      (∀ r : Fin n, (t < r.val ∨ r.val = 0) → uC r = x ∨ uC r ∈ P0) ∧
      (∀ d : Dart H, xC d.edge ≠ 0 ↔
        ∃ r : Fin n, d.1.1 = (uC r, wC r) ∨ d.1.1 = (uC r, wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) ∧
      (∀ d : Dart H, d.tail = Sum.inl x → (xC d.edge ≠ 0 ↔ d.1.1.2 = pm x ∨ d.1.1.2 = pm (PA.head hPA_ne))) ∧
      (∀ d : Dart H, xC d.edge = 0 → S (M.faceOf (M.σ d)) = S (M.faceOf d)) ∧
      (∀ d : Dart H, xC d.edge ≠ 0 → S (M.faceOf (M.σ d)) ≠ S (M.faceOf d)) ∧
      (∀ d : Dart H, xC d.edge = 0 → S (M.faceOf (Dart.rev d)) = S (M.faceOf d)) ∧
      (∀ d : Dart H, xC d.edge ≠ 0 → S (M.faceOf (Dart.rev d)) ≠ S (M.faceOf d)) ∧
      (∀ (K : Set (U ⊕ W)), (∀ d : Dart H, xC d.edge ≠ 0 → d.tail ∈ K) →
        ∀ {v1 v2 : U ⊕ W}, BipReachAvoiding H K v1 v2 →
        ∀ d1 d2 : Dart H, d1.tail = v1 → d2.tail = v2 → S (M.faceOf d1) = S (M.faceOf d2)) := by
  classical
  let Clist : List U := x :: PA ++ (pm.symm y) :: P0
  let t : ℕ := 1 + PA.length
  let n : ℕ := Clist.length
  have hPApos : 0 < PA.length := List.length_pos_iff_ne_nil.mpr hPA_ne
  have hn_eq : n = 1 + PA.length + 1 + P0.length := by simp [n, Clist]; omega
  have ht1 : 1 ≤ t := by omega
  have htn : t < n := by omega
  have hn2 : 2 ≤ n := by omega
  have hClist_nd : Clist.Nodup := by
    have hnd1 : (x :: PA).Nodup := List.nodup_cons.mpr ⟨fun h ↦ (hPA_av x h).1 rfl, hPA.nodup⟩
    have hnd2 : ((pm.symm y) :: P0).Nodup := List.nodup_cons.mpr ⟨fun h ↦ (hP0_av _ h).2 rfl, hP0.nodup⟩
    rw [show Clist = (x :: PA) ++ ((pm.symm y) :: P0) from rfl, List.nodup_append]
    refine ⟨hnd1, hnd2, fun u hu1 v hv2 heq ↦ ?_⟩
    subst heq
    rcases List.mem_cons.mp hu1 with rfl | h1
    · rcases List.mem_cons.mp hv2 with h | h0
      · exact hxy (by have := congrArg pm h; simpa using this)
      · exact (hP0_av _ h0).1 rfl
    · rcases List.mem_cons.mp hv2 with rfl | h0
      · exact (hPA_av _ h1).2 rfl
      · exact h0A u h0 h1
  let uC : Fin n → U := fun r ↦ Clist[r.val]'r.isLt
  let wC : Fin n → W := fun r ↦ pm (uC r)
  have huC_inj : Function.Injective uC := fun a b h ↦
    (List.nodup_iff_injective_getElem.mp hClist_nd) (a₁ := a) (a₂ := b) h
  have hwC_inj : Function.Injective wC := pm.injective.comp huC_inj
  have huC_0 : uC ⟨0, by omega⟩ = x := rfl
  have huC_t : uC ⟨t, htn⟩ = pm.symm y := by
    dsimp [uC, Clist, t]
    have h1 : (x :: (PA ++ pm.symm y :: P0))[1 + PA.length]'(by simp; omega) =
        (PA ++ pm.symm y :: P0)[PA.length]'(by simp) := by
      have hidx : 1 + PA.length = PA.length + 1 := by omega
      simp only [hidx]; rfl
    rw [h1, List.getElem_append_right (le_refl _)]; simp
  have hwC_t : wC ⟨t, htn⟩ = y := by simp [wC, huC_t]
  have huC_mem_iff : ∀ u, (∃ r : Fin n, u = uC r) ↔ u = x ∨ u = pm.symm y ∨ u ∈ P0 ∨ u ∈ PA := by
    intro u; constructor
    · rintro ⟨r, rfl⟩
      have hm : uC r ∈ Clist := List.getElem_mem r.isLt
      rcases List.mem_cons.mp hm with h | hm1
      · exact Or.inl h
      · rcases List.mem_append.mp hm1 with h1 | hm2
        · exact Or.inr (Or.inr (Or.inr h1))
        · rcases List.mem_cons.mp hm2 with h | h0
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h0))
    · intro h
      have hm : u ∈ Clist := by
        rcases h with rfl | rfl | h0 | h1
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ h0))
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ h1)
      rcases List.getElem_of_mem hm with ⟨i, hi, heq⟩
      exact ⟨⟨i, hi⟩, heq.symm⟩
  have huC_PA : ∀ r : Fin n, 1 ≤ r.val → r.val < t → uC r ∈ PA := by
    rintro ⟨rv, hrv⟩ hr1 hrt
    cases rv with
    | zero => simp at hr1
    | succ k =>
      have hlt : k < PA.length := by dsimp [t] at hrt; omega
      change (PA ++ pm.symm y :: P0)[k]'(by simp; omega) ∈ PA
      rw [List.getElem_append_left hlt]; exact List.getElem_mem hlt
  have huC_P0 : ∀ r : Fin n, t ≤ r.val → uC r = pm.symm y ∨ uC r ∈ P0 := by
    rintro ⟨rv, hrv⟩ hrt
    by_cases hteq : rv = t
    · left; have : (⟨rv, hrv⟩ : Fin n) = ⟨t, htn⟩ := Fin.ext hteq; rw [this]; exact huC_t
    · right
      cases rv with
      | zero => dsimp [t] at hrt; simp at hrt
      | succ k =>
        change (PA ++ pm.symm y :: P0)[k]'(by simp; omega) ∈ P0
        rw [List.getElem_append_right (by dsimp [t] at hrt; omega)]
        have hpos_k : k - PA.length ≠ 0 := by dsimp [t] at hrt hteq; omega
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos_k
        have hlt : m < P0.length := by simp [n, Clist] at hrv; dsimp [t] at hrt; omega
        have heq : (pm.symm y :: P0)[k - PA.length]'(by simp; omega) = P0[m]'hlt := by
          trans (pm.symm y :: P0)[m + 1]'(by simp; omega)
          · congr 1
          · rfl
        rw [heq]; exact List.getElem_mem hlt
  have huC_P0x : ∀ r : Fin n, (t < r.val ∨ r.val = 0) → uC r = x ∨ uC r ∈ P0 := by
    intro r hr
    rcases hr with hgt | h0
    · rcases huC_P0 r (by omega) with hsy | hp0
      · exfalso
        have : r = ⟨t, htn⟩ := huC_inj (hsy.trans huC_t.symm)
        have : r.val = t := congrArg Fin.val this
        omega
      · exact Or.inr hp0
    · left; have : r = ⟨0, by omega⟩ := Fin.ext h0; rw [this]; exact huC_0
  have hfull_ac : AltChain H pm x (pm x) (PA ++ (pm.symm y) :: P0) :=
    altChain_append_mid (by rw [Equiv.apply_symm_apply]; exact hPA) hP0
      (fun h ↦ (hPA_av _ h).2 rfl) (fun h ↦ (hP0_av _ h).2 rfl) (fun u h1 h0 ↦ h0A u h0 h1)
  have hadj_next : ∀ r : Fin n, H.adj (uC r) (wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := fun r ↦
    altChain_to_cycle_adj hfull_ac (by simp) r.val r.isLt
  let xC := altCycleVec pm hpm n hn2 uC wC (fun _ ↦ rfl) hadj_next
  have hconn : IsBipConnected H := isBipConnected_of_isBrace hbr h4
  have : Nonempty (U ⊕ W) := ⟨Sum.inl x⟩
  let d0 : Dart H := ⟨((x, pm x), false), hpm x⟩
  have : Nonempty M.F := ⟨M.faceOf d0⟩
  obtain ⟨S, hS_bdry, hS_rev, hS_reach⟩ :=
    sphereBipMap_cycle_separates M hconn xC (altCycleVec_mem_cycleSpace pm hpm n hn2 uC wC (fun _ ↦ rfl) hadj_next)
  have hS_rev_C : ∀ d : Dart H, xC d.edge ≠ 0 → S (M.faceOf (Dart.rev d)) ≠ S (M.faceOf d) :=
    fun d hC ↦ faceColor_rev_ne_of_bdry M hS_bdry d hC
  have hxC_iff : ∀ d : Dart H, xC d.edge ≠ 0 ↔
      ∃ r : Fin n, d.1.1 = (uC r, wC r) ∨ d.1.1 = (uC r, wC ⟨(r.val + 1) % n, Nat.mod_lt _ (by omega)⟩) :=
    altCycleVec_ne_zero_iff pm hpm n hn2 uC wC huC_inj hwC_inj (fun _ ↦ rfl) hadj_next
  have huC_1 : uC ⟨1, by omega⟩ = PA.head hPA_ne := by
    dsimp [uC, Clist]; rw [List.getElem_append_left hPApos, List.head_eq_getElem_zero]
  have hxC_x : ∀ d : Dart H, d.tail = Sum.inl x →
      (xC d.edge ≠ 0 ↔ d.1.1.2 = pm x ∨ d.1.1.2 = pm (PA.head hPA_ne)) := by
    intro d hd
    have hdb : d.1.2 = false := by cases hb : d.1.2 <;> simp [Dart.tail, hb] at hd; rfl
    have hdu : d.1.1.1 = x := by simp [Dart.tail, hdb] at hd; exact hd
    rw [hxC_iff d]
    constructor
    · rintro ⟨r, h1 | h2⟩
      · have hr0 : r = ⟨0, by omega⟩ := huC_inj (by rw [huC_0, ← hdu]; exact (congrArg Prod.fst h1).symm)
        subst hr0; left; exact congrArg Prod.snd h1
      · have hr0 : r = ⟨0, by omega⟩ := huC_inj (by rw [huC_0, ← hdu]; exact (congrArg Prod.fst h2).symm)
        subst hr0; right
        have hmod : (0 + 1) % n = 1 := Nat.mod_eq_of_lt (by omega)
        have h2' := congrArg Prod.snd h2
        simpa [hmod, wC, huC_1] using h2'
    · intro h; rcases h with h0 | h1
      · refine ⟨⟨0, by omega⟩, Or.inl (Prod.ext (hdu.trans huC_0.symm) h0)⟩
      · refine ⟨⟨0, by omega⟩, Or.inr (Prod.ext (hdu.trans huC_0.symm) ?_)⟩
        have hmod : (0 + 1) % n = 1 := Nat.mod_eq_of_lt (by omega)
        simpa [hmod, wC, huC_1] using h1
  refine ⟨hn2, ht1, htn, huC_inj, hwC_inj, hadj_next, xC, S,
    huC_0, hwC_t, huC_mem_iff, huC_PA, huC_P0, huC_P0x, hxC_iff, hxC_x,
    fun d h0 ↦ (faceColor_sigma_iff M hS_rev hS_rev_C d).1 h0,
    fun d hne ↦ (faceColor_sigma_iff M hS_rev hS_rev_C d).2 hne,
    fun d h0 ↦ (hS_rev d h0).symm,
    hS_rev_C,
    fun K hK v1 v2 hreach d1 d2 hd1 hd2 ↦ hS_reach K hK hreach d1 d2 hd1 hd2⟩

/-- **Jordan D = S₀₁ + S₀₂ Separation + Lemma 44 Ear between P₁ and P₂:**
Given ANY 3-fan (pm, P₀, P₁, P₂) in a planar brace (H, M) with x, y non-adjacent and non-co-facial,
there is a ZMod 2 face function D and constant dB such that:
1. Every ear Q from x to z ∈ P₀ (disjoint from P₀, P₁, P₂) has D = dB.
2. Every ear P from w ∈ P₀ to y (disjoint from P₀, P₁, P₂) has D = dB.
3. Either there is a Forward ear L : AltChain H pm a (pm v_b) (a ∈ P₁, v_b ∈ P₂) avoiding P₀, P₁, P₂,
   OR there is a Backward ear L : AltChain H pm v_b (pm a) (v_b ∈ P₂, a ∈ P₁) avoiding P₀, P₁, P₂
   whose every internal vertex has D ≠ dB (hence automatically disjoint from Q and P!). -/
theorem threeFan_ear_between_P1_P2 {H : BipGraph U W} (hbr : H.IsBrace) (h4 : 4 ≤ Fintype.card U)
    (M : SphereBipMap H) {x : U} {y : W} (hnonadj : ¬ H.adj x y)
    (hnc : ¬ ∃ (d1 d2 : Dart H), d1.tail = Sum.inl x ∧ d2.tail = Sum.inr y ∧ M.faceOf d1 = M.faceOf d2)
    (pm : U ≃ W) (hpm : ∀ u, H.adj u (pm u)) (hxy : pm x ≠ y)
    (P0 P1 P2 : List U)
    (hP0 : AltChain H pm (pm.symm y) (pm x) P0)
    (hP1 : AltChain H pm x y P1) (hP1_ne : P1 ≠ [])
    (hP2 : AltChain H pm x y P2) (hP2_ne : P2 ≠ [])
    (hP0_av : ∀ u ∈ P0, u ≠ x ∧ u ≠ pm.symm y)
    (hP1_av : ∀ u ∈ P1, u ≠ x ∧ u ≠ pm.symm y)
    (hP2_av : ∀ u ∈ P2, u ≠ x ∧ u ≠ pm.symm y)
    (h01 : ∀ u ∈ P0, u ∉ P1) (h02 : ∀ u ∈ P0, u ∉ P2) (h12 : ∀ u ∈ P1, u ∉ P2) :
    ∃ (D : M.F → ZMod 2) (dB : ZMod 2),
      (∀ (Q : List U) (z : U), z ∈ P0 → AltChain H pm x (pm z) Q →
        (∀ u ∈ Q, u ≠ x ∧ u ≠ pm.symm y ∧ u ∉ P0 ∧ u ∉ P1 ∧ u ∉ P2) →
        ∀ u ∈ Q, ∀ d : Dart H, d.tail = Sum.inl u → D (M.faceOf d) = dB) ∧
      (∀ (P : List U) (w : U), w ∈ P0 → AltChain H pm w y P →
        (∀ u ∈ P, u ≠ x ∧ u ≠ pm.symm y ∧ u ∉ P0 ∧ u ∉ P1 ∧ u ∉ P2) →
        ∀ u ∈ P, ∀ d : Dart H, d.tail = Sum.inl u → D (M.faceOf d) = dB) ∧
      ((∃ (a v_b : U) (L : List U), a ∈ P1 ∧ v_b ∈ P2 ∧ AltChain H pm a (pm v_b) L ∧
          (∀ u ∈ L, u ≠ x ∧ u ≠ pm.symm y ∧ u ∉ P0 ∧ u ∉ P1 ∧ u ∉ P2)) ∨
       (∃ (v_b a : U) (L : List U), v_b ∈ P2 ∧ a ∈ P1 ∧ AltChain H pm v_b (pm a) L ∧
          (∀ u ∈ L, u ≠ x ∧ u ≠ pm.symm y ∧ u ∉ P0 ∧ u ∉ P1 ∧ u ∉ P2) ∧
          (∀ u ∈ L, ∀ d : Dart H, d.tail = Sum.inl u → D (M.faceOf d) ≠ dB))) := by
  classical
  -- Build C01 = P0 + P1 and C02 = P0 + P2
  obtain ⟨hn1, ht1_1, htn1, huC1_inj, hwC1_inj, hadj1, xC1, S1,
    huC1_0, hwC1_t, huC1_mem, huC1_P1, huC1_P0, huC1_P0x, hxC1_iff, hxC1_x,
    hS1_sig0, hS1_sig1, hS1_rev0, hS1_rev1, hS1_avoid⟩ :=
    threeFan_cycle_S_build hbr h4 M pm hpm hxy P0 P1 hP0 hP1 hP1_ne hP0_av hP1_av h01
  obtain ⟨hn2, ht1_2, htn2, huC2_inj, hwC2_inj, hadj2, xC2, S2,
    huC2_0, hwC2_t, huC2_mem, huC2_P2, huC2_P0, huC2_P0x, hxC2_iff, hxC2_x,
    hS2_sig0, hS2_sig1, hS2_rev0, hS2_rev1, hS2_avoid⟩ :=
    threeFan_cycle_S_build hbr h4 M pm hpm hxy P0 P2 hP0 hP2 hP2_ne hP0_av hP2_av h02
  let d0 : Dart H := ⟨((x, pm x), false), hpm x⟩
  let d1 : Dart H := ⟨((x, pm (P1.head hP1_ne)), false), by
    have hpos : 0 < P1.length := List.length_pos_iff_ne_nil.mpr hP1_ne
    rw [List.head_eq_getElem_zero]; exact hP1.head_adj hpos⟩
  let d2 : Dart H := ⟨((x, pm (P2.head hP2_ne)), false), by
    have hpos : 0 < P2.length := List.length_pos_iff_ne_nil.mpr hP2_ne
    rw [List.head_eq_getElem_zero]; exact hP2.head_adj hpos⟩
  let s2 : ZMod 2 := S1 (M.faceOf d2)
  let s1 : ZMod 2 := S2 (M.faceOf d1)
  -- S1 is constant (= s2) on P2, and S2 is constant (= s1) on P1!
  let K1 : Set (U ⊕ W) := { v | (∃ u, (u = x ∨ u = pm.symm y ∨ u ∈ P0 ∨ u ∈ P1) ∧ (v = Sum.inl u ∨ v = Sum.inr (pm u))) }
  have hK1_cov : ∀ d : Dart H, xC1 d.edge ≠ 0 → d.tail ∈ K1 := by
    intro d hd
    rcases (hxC1_iff d).mp hd with ⟨r, h | h⟩
    · rcases hd0 : d with ⟨⟨⟨u, w⟩, b⟩, _⟩
      rw [hd0] at h; dsimp at h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      cases b
      · exact ⟨_, (huC1_mem _).mp ⟨r, rfl⟩, Or.inl rfl⟩
      · exact ⟨_, (huC1_mem _).mp ⟨r, rfl⟩, Or.inr rfl⟩
    · rcases hd0 : d with ⟨⟨⟨u, w⟩, b⟩, _⟩
      rw [hd0] at h; dsimp at h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      cases b
      · exact ⟨_, (huC1_mem _).mp ⟨r, rfl⟩, Or.inl rfl⟩
      · exact ⟨_, (huC1_mem _).mp ⟨⟨(r.val + 1) % _, Nat.mod_lt _ (by omega)⟩, rfl⟩, Or.inr rfl⟩
  let K2 : Set (U ⊕ W) := { v | (∃ u, (u = x ∨ u = pm.symm y ∨ u ∈ P0 ∨ u ∈ P2) ∧ (v = Sum.inl u ∨ v = Sum.inr (pm u))) }
  have hK2_cov : ∀ d : Dart H, xC2 d.edge ≠ 0 → d.tail ∈ K2 := by
    intro d hd
    rcases (hxC2_iff d).mp hd with ⟨r, h | h⟩
    · rcases hd0 : d with ⟨⟨⟨u, w⟩, b⟩, _⟩
      rw [hd0] at h; dsimp at h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      cases b
      · exact ⟨_, (huC2_mem _).mp ⟨r, rfl⟩, Or.inl rfl⟩
      · exact ⟨_, (huC2_mem _).mp ⟨r, rfl⟩, Or.inr rfl⟩
    · rcases hd0 : d with ⟨⟨⟨u, w⟩, b⟩, _⟩
      rw [hd0] at h; dsimp at h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      cases b
      · exact ⟨_, (huC2_mem _).mp ⟨r, rfl⟩, Or.inl rfl⟩
      · exact ⟨_, (huC2_mem _).mp ⟨⟨(r.val + 1) % _, Nat.mod_lt _ (by omega)⟩, rfl⟩, Or.inr rfl⟩
  have hP2_not_K1 : ∀ u ∈ P2, Sum.inl u ∉ K1 ∧ Sum.inr (pm u) ∉ K1 := by
    intro u hu; constructor <;> rintro ⟨v, hv, h | h⟩
    · have : u = v := Sum.inl.inj h; subst this
      rcases hv with rfl | rfl | h0 | h1
      · exact (hP2_av _ hu).1 rfl
      · exact (hP2_av _ hu).2 rfl
      · exact h02 _ h0 hu
      · exact h12 _ h1 hu
    · cases h
    · cases h
    · have : u = v := pm.injective (Sum.inr.inj h); subst this
      rcases hv with rfl | rfl | h0 | h1
      · exact (hP2_av _ hu).1 rfl
      · exact (hP2_av _ hu).2 rfl
      · exact h02 _ h0 hu
      · exact h12 _ h1 hu
  have hP1_not_K2 : ∀ u ∈ P1, Sum.inl u ∉ K2 ∧ Sum.inr (pm u) ∉ K2 := by
    intro u hu; constructor <;> rintro ⟨v, hv, h | h⟩
    · have : u = v := Sum.inl.inj h; subst this
      rcases hv with rfl | rfl | h0 | h2
      · exact (hP1_av _ hu).1 rfl
      · exact (hP1_av _ hu).2 rfl
      · exact h01 _ h0 hu
      · exact h12 _ hu h2
    · cases h
    · cases h
    · have : u = v := pm.injective (Sum.inr.inj h); subst this
      rcases hv with rfl | rfl | h0 | h2
      · exact (hP1_av _ hu).1 rfl
      · exact (hP1_av _ hu).2 rfl
      · exact h01 _ h0 hu
      · exact h12 _ hu h2
  have hS1_on_P2 : ∀ u ∈ P2, ∀ d : Dart H, d.tail = Sum.inl u → S1 (M.faceOf d) = s2 := by
    intro u hu d hd
    have hreach := altChain_bipReachAvoiding hpm hP2 hP2_ne K1 hP2_not_K1 u hu
    have hd2_nC1 : xC1 d2.edge = 0 := by
      by_contra hne
      rcases (hxC1_x d2 rfl).mp hne with h0 | h1
      · exact (hP2_av _ (List.head_mem hP2_ne)).1 (pm.injective h0)
      · exact h12 _ (List.head_mem hP1_ne) (pm.injective h1 ▸ List.head_mem hP2_ne)
    have hrev := hS1_rev0 d2 hd2_nC1
    have hreach_eq := hS1_avoid K1 hK1_cov hreach (Dart.rev d2) d rfl hd
    exact hreach_eq.symm.trans (hrev.trans rfl)
  have hS2_on_P1 : ∀ u ∈ P1, ∀ d : Dart H, d.tail = Sum.inl u → S2 (M.faceOf d) = s1 := by
    intro u hu d hd
    have hreach := altChain_bipReachAvoiding hpm hP1 hP1_ne K2 hP1_not_K2 u hu
    have hd1_nC2 : xC2 d1.edge = 0 := by
      by_contra hne
      rcases (hxC2_x d1 rfl).mp hne with h0 | h2
      · exact (hP1_av _ (List.head_mem hP1_ne)).1 (pm.injective h0)
      · exact h12 _ (List.head_mem hP1_ne) (pm.injective h2 ▸ List.head_mem hP2_ne)
    have hrev := hS2_rev0 d1 hd1_nC2
    have hreach_eq := hS2_avoid K2 hK2_cov hreach (Dart.rev d1) d rfl hd
    exact hreach_eq.symm.trans (hrev.trans rfl)
  -- Step 3: Compute D := S1 + S2 at d0 via zmod2_two_flips on M.σ-orbit at x!
  let D : M.F → ZMod 2 := fun F ↦ S1 F + S2 F
  let dB : ZMod 2 := s2 + s1 + 1
  have hD_d0 : D (M.faceOf d0) = dB := by
    obtain ⟨m, hm_pos, hm_per, _, hm_inj, hm_surj⟩ := sphereBipMap_sigma_orbit M d0
    obtain ⟨k1, hk1_lt, hk1_eq⟩ := hm_surj d1 rfl
    obtain ⟨k2, hk2_lt, hk2_eq⟩ := hm_surj d2 rfl
    have hk1_pos : 0 < k1 := by
      by_contra h0; have : k1 = 0 := by omega
      subst this; simp at hk1_eq
      exact (hP1_av _ (List.head_mem hP1_ne)).1 (pm.injective (congrArg (fun d : Dart H ↦ d.1.1.2) hk1_eq).symm)
    have hk2_pos : 0 < k2 := by
      by_contra h0; have : k2 = 0 := by omega
      subst this; simp at hk2_eq
      exact (hP2_av _ (List.head_mem hP2_ne)).1 (pm.injective (congrArg (fun d : Dart H ↦ d.1.1.2) hk2_eq).symm)
    have hk12_ne : k1 ≠ k2 := fun h ↦ by
      rw [h] at hk1_eq
      have heq : d1 = d2 := hk1_eq.symm.trans hk2_eq
      exact h12 _ (List.head_mem hP1_ne) (pm.injective (congrArg (fun d : Dart H ↦ d.1.1.2) heq) ▸ List.head_mem hP2_ne)
    let f1 : ℕ → ZMod 2 := fun k ↦ S1 (M.faceOf ((M.σ^[k]) d0))
    let f2 : ℕ → ZMod 2 := fun k ↦ S2 (M.faceOf ((M.σ^[k]) d0))
    have htail_k : ∀ k, ((M.σ^[k]) d0).tail = Sum.inl x := by
      intro k; induction k with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', M.tail_σ]; exact ih
    have hstep1 : ∀ k < m, (k = 0 ∨ k = k1 → f1 (k + 1) ≠ f1 k) ∧ (k ≠ 0 → k ≠ k1 → f1 (k + 1) = f1 k) := by
      intro k hk
      have hdk : ((M.σ^[k]) d0).tail = Sum.inl x := htail_k k
      have hiff : xC1 ((M.σ^[k]) d0).edge ≠ 0 ↔ k = 0 ∨ k = k1 := by
        rw [hxC1_x _ hdk]
        constructor
        · rintro (h0 | h1)
          · left; apply hm_inj k 0 hk hm_pos
            apply Subtype.ext; apply Prod.ext
            · apply Prod.ext
              · have hdb : ((M.σ^[k]) d0).1.2 = false := by cases hb : ((M.σ^[k]) d0).1.2 <;> simp [Dart.tail, hb] at hdk; rfl
                simpa [Dart.tail, hdb] using hdk
              · exact h0
            · cases hb : ((M.σ^[k]) d0).1.2 <;> simp [Dart.tail, hb] at hdk; rfl
          · right; apply hm_inj k k1 hk hk1_lt
            rw [hk1_eq]; apply Subtype.ext; apply Prod.ext
            · apply Prod.ext
              · have hdb : ((M.σ^[k]) d0).1.2 = false := by cases hb : ((M.σ^[k]) d0).1.2 <;> simp [Dart.tail, hb] at hdk; rfl
                simpa [Dart.tail, hdb] using hdk
              · exact h1
            · cases hb : ((M.σ^[k]) d0).1.2 <;> simp [Dart.tail, hb] at hdk; rfl
        · rintro (rfl | rfl)
          · left; rfl
          · right; rw [hk1_eq]
      constructor
      · intro h; simp only [f1, Function.iterate_succ_apply']; exact hS1_sig1 _ (hiff.mpr h)
      · intro h0 h1; simp only [f1, Function.iterate_succ_apply']
        exact hS1_sig0 _ (by by_contra hne; rcases hiff.mp hne with rfl | rfl; exact h0 rfl; exact h1 rfl)
    have hstep2 : ∀ k < m, (k = 0 ∨ k = k2 → f2 (k + 1) ≠ f2 k) ∧ (k ≠ 0 → k ≠ k2 → f2 (k + 1) = f2 k) := by
      intro k hk
      have hdk : ((M.σ^[k]) d0).tail = Sum.inl x := htail_k k
      have hiff : xC2 ((M.σ^[k]) d0).edge ≠ 0 ↔ k = 0 ∨ k = k2 := by
        rw [hxC2_x _ hdk]
        constructor
        · rintro (h0 | h2)
          · left; apply hm_inj k 0 hk hm_pos
            apply Subtype.ext; apply Prod.ext
            · apply Prod.ext
              · have hdb : ((M.σ^[k]) d0).1.2 = false := by cases hb : ((M.σ^[k]) d0).1.2 <;> simp [Dart.tail, hb] at hdk; rfl
                simpa [Dart.tail, hdb] using hdk
              · exact h0
            · cases hb : ((M.σ^[k]) d0).1.2 <;> simp [Dart.tail, hb] at hdk; rfl
          · right; apply hm_inj k k2 hk hk2_lt
            rw [hk2_eq]; apply Subtype.ext; apply Prod.ext
            · apply Prod.ext
              · have hdb : ((M.σ^[k]) d0).1.2 = false := by cases hb : ((M.σ^[k]) d0).1.2 <;> simp [Dart.tail, hb] at hdk; rfl
                simpa [Dart.tail, hdb] using hdk
              · exact h2
            · cases hb : ((M.σ^[k]) d0).1.2 <;> simp [Dart.tail, hb] at hdk; rfl
        · rintro (rfl | rfl)
          · left; rfl
          · right; rw [hk2_eq]
      constructor
      · intro h; simp only [f2, Function.iterate_succ_apply']; exact hS2_sig1 _ (hiff.mpr h)
      · intro h0 h2; simp only [f2, Function.iterate_succ_apply']
        exact hS2_sig0 _ (by by_contra hne; rcases hiff.mp hne with rfl | rfl; exact h0 rfl; exact h2 rfl)
    obtain ⟨_, hf1_mid, hf1_hi⟩ := zmod2_two_flips f1 0 k1 m hk1_pos hk1_lt hstep1
    obtain ⟨_, hf2_mid, hf2_hi⟩ := zmod2_two_flips f2 0 k2 m hk2_pos hk2_lt hstep2
    have hf1_k2 : f1 k2 = s2 := by simp [f1, hk2_eq, s2]
    have hf2_k1 : f2 k1 = s1 := by simp [f2, hk1_eq, s1]
    have hadd_cancel : ∀ a b : ZMod 2, a = b + 1 → b = a + 1 := by decide
    change f1 0 + f2 0 = s2 + s1 + 1
    rcases lt_or_gt_of_ne hk12_ne with hlt | hgt
    · have h1 : s2 = f1 0 := hf1_k2.symm.trans (hf1_hi k2 hlt (by omega))
      have h2 : s1 = f2 0 + 1 := hf2_k1.symm.trans (hf2_mid k1 hk1_pos (by omega))
      rw [← h1, hadd_cancel _ _ h2]; ring
    · have h1 : s2 = f1 0 + 1 := hf1_k2.symm.trans (hf1_mid k2 hk2_pos (by omega))
      have h2 : s1 = f2 0 := hf2_k1.symm.trans (hf2_hi k1 hgt (by omega))
      rw [← h2, hadd_cancel _ _ h1]; ring
  -- Step 4: D does not flip across ANY edge not in P1 ∪ P2 (including all of P0)!
  let K12 : Set (U ⊕ W) := { v | v = Sum.inl x ∨ v = Sum.inr y ∨
    (∃ u ∈ P1, v = Sum.inl u ∨ v = Sum.inr (pm u)) ∨
    (∃ u ∈ P2, v = Sum.inl u ∨ v = Sum.inr (pm u)) }
  have hlen1 : (x :: (P1 ++ pm.symm y :: P0)).length = 1 + P1.length + 1 + P0.length := by simp; omega
  have hlen2 : (x :: (P2 ++ pm.symm y :: P0)).length = 1 + P2.length + 1 + P0.length := by simp; omega
  have hget_eq : ∀ j : ℕ, (hj : j < 1 + P0.length) →
      (x :: (P1 ++ pm.symm y :: P0))[1 + P1.length + j]'(by simp; omega) =
      (x :: (P2 ++ pm.symm y :: P0))[1 + P2.length + j]'(by simp; omega) := by
    intro j hj
    have h1 : (x :: (P1 ++ pm.symm y :: P0))[1 + P1.length + j]'(by simp; omega) =
        (pm.symm y :: P0)[j]'(by simp; omega) := by
      have hidx : 1 + P1.length + j = (P1.length + j) + 1 := by omega
      trans (x :: (P1 ++ pm.symm y :: P0))[(P1.length + j) + 1]'(by simp; omega)
      · congr 1
      · change (P1 ++ pm.symm y :: P0)[P1.length + j]'(by simp; omega) = _
        rw [List.getElem_append_right (by omega)]; simp
    have h2 : (x :: (P2 ++ pm.symm y :: P0))[1 + P2.length + j]'(by simp; omega) =
        (pm.symm y :: P0)[j]'(by simp; omega) := by
      have hidx : 1 + P2.length + j = (P2.length + j) + 1 := by omega
      trans (x :: (P2 ++ pm.symm y :: P0))[(P2.length + j) + 1]'(by simp; omega)
      · congr 1
      · change (P2 ++ pm.symm y :: P0)[P2.length + j]'(by simp; omega) = _
        rw [List.getElem_append_right (by omega)]; simp
    rw [h1, h2]
  have hnot_P1 : ∀ d : Dart H, xC1 d.edge ≠ 0 → xC2 d.edge = 0 → d.tail ∈ K12 := by
    intro d hd1 hd2
    rcases (hxC1_iff d).mp hd1 with ⟨r, h | h⟩
    · by_cases hr0 : r.val = 0
      · exfalso
        have hne : xC2 d.edge ≠ 0 := (hxC2_iff d).mpr ⟨⟨0, by simp⟩, Or.inl (by
          have hreq : r = ⟨0, by simp⟩ := Fin.ext hr0
          rw [hreq] at h; exact h.trans (by dsimp; rfl))⟩
        exact hne hd2
      · by_cases hrt : r.val < 1 + P1.length
        · have hu : (x :: (P1 ++ pm.symm y :: P0))[r.val]'r.isLt ∈ P1 := huC1_P1 r (by omega) hrt
          rcases hd0 : d with ⟨⟨⟨u, w⟩, b⟩, _⟩
          rw [hd0] at h; dsimp at h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          cases b
          · exact Or.inr (Or.inr (Or.inl ⟨_, hu, Or.inl rfl⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨_, hu, Or.inr rfl⟩))
        · exfalso
          let k := r.val - (1 + P1.length)
          have hk : k < 1 + P0.length := by have := r.isLt; simp at this; omega
          have hne : xC2 d.edge ≠ 0 := (hxC2_iff d).mpr ⟨⟨1 + P2.length + k, by simp; omega⟩, Or.inl (by
            have hr_eq : r.val = 1 + P1.length + k := by omega
            have heq : (x :: (P1 ++ pm.symm y :: P0))[r.val]'r.isLt =
                (x :: (P2 ++ pm.symm y :: P0))[1 + P2.length + k]'(by simp; omega) := by
              trans (x :: (P1 ++ pm.symm y :: P0))[1 + P1.length + k]'(by simp; omega)
              · congr 1
              · exact hget_eq k hk
            exact h.trans (by dsimp; rw [heq]))⟩
          exact hne hd2
    · by_cases hr0 : r.val = 0
      · have h1lt : 1 < 1 + P1.length := by cases P1 with | nil => exact absurd rfl hP1_ne | cons _ _ => simp
        have hmod1 : (r.val + 1) % (x :: (P1 ++ pm.symm y :: P0)).length = 1 := by
          rw [hr0]; exact Nat.mod_eq_of_lt (by omega)
        let r1 : Fin (x :: (P1 ++ pm.symm y :: P0)).length := ⟨1, by simp⟩
        have hu1 : (x :: (P1 ++ pm.symm y :: P0))[r1.val]'r1.isLt ∈ P1 := huC1_P1 r1 (le_refl 1) h1lt
        have hreq : r = ⟨0, by simp⟩ := Fin.ext hr0
        rw [hreq] at h
        have hmod_eq : (x :: (P1 ++ pm.symm y :: P0))[(0 + 1) % (x :: (P1 ++ pm.symm y :: P0)).length]'(Nat.mod_lt _ (by simp)) =
            (x :: (P1 ++ pm.symm y :: P0))[r1.val]'r1.isLt := by
          have hidx : (0 + 1) % (x :: (P1 ++ pm.symm y :: P0)).length = r1.val := by dsimp [r1]; exact Nat.mod_eq_of_lt (by simp)
          simp only [hidx]
        change d.1.1 = (x, pm ((x :: (P1 ++ pm.symm y :: P0))[(0 + 1) % (x :: (P1 ++ pm.symm y :: P0)).length]'(Nat.mod_lt _ (by simp)))) at h
        rw [hmod_eq] at h
        rcases hd0 : d with ⟨⟨⟨u, w⟩, b⟩, _⟩
        rw [hd0] at h; dsimp at h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        cases b
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl ⟨_, hu1, Or.inr rfl⟩))
      · by_cases hrt : r.val < 1 + P1.length
        · have hu : (x :: (P1 ++ pm.symm y :: P0))[r.val]'r.isLt ∈ P1 := huC1_P1 r (by omega) hrt
          have hmod_lt : r.val + 1 < (x :: (P1 ++ pm.symm y :: P0)).length := by omega
          have hmod_eq : (r.val + 1) % (x :: (P1 ++ pm.symm y :: P0)).length = r.val + 1 := Nat.mod_eq_of_lt hmod_lt
          let rn : Fin (x :: (P1 ++ pm.symm y :: P0)).length := ⟨r.val + 1, hmod_lt⟩
          rcases hd0 : d with ⟨⟨⟨u, w⟩, b⟩, _⟩
          rw [hd0] at h; dsimp at h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          cases b
          · exact Or.inr (Or.inr (Or.inl ⟨_, hu, Or.inl rfl⟩))
          · by_cases hlast : r.val + 1 < 1 + P1.length
            · have hu' : (x :: (P1 ++ pm.symm y :: P0))[(r.val + 1) % (x :: (P1 ++ pm.symm y :: P0)).length]'(Nat.mod_lt _ (by simp)) ∈ P1 := by
                have h1 := huC1_P1 rn (by dsimp [rn]; omega) hlast
                have h2 : (x :: (P1 ++ pm.symm y :: P0))[(r.val + 1) % (x :: (P1 ++ pm.symm y :: P0)).length]'(Nat.mod_lt _ (by simp)) =
                    (x :: (P1 ++ pm.symm y :: P0))[rn.val]'rn.isLt := by congr 1
                rw [h2]; exact h1
              exact Or.inr (Or.inr (Or.inl ⟨_, hu', Or.inr rfl⟩))
            · have hrn_eq : rn = ⟨1 + P1.length, htn1⟩ := Fin.ext (by dsimp [rn]; omega)
              have hwy : pm ((x :: (P1 ++ pm.symm y :: P0))[(r.val + 1) % (x :: (P1 ++ pm.symm y :: P0)).length]'(Nat.mod_lt _ (by simp))) = y := by
                have : (x :: (P1 ++ pm.symm y :: P0))[(r.val + 1) % (x :: (P1 ++ pm.symm y :: P0)).length]'(Nat.mod_lt _ (by simp)) =
                    (x :: (P1 ++ pm.symm y :: P0))[1 + P1.length]'htn1 := by
                  congr 1; rw [hmod_eq]; omega
                rw [this]; exact hwC1_t
              exact Or.inr (Or.inl (by dsimp [Dart.tail]; exact congrArg Sum.inr hwy))
        · exfalso
          let k := r.val - (1 + P1.length)
          have hk : k < 1 + P0.length := by have := r.isLt; simp at this; omega
          let r2 : Fin (x :: (P2 ++ pm.symm y :: P0)).length := ⟨1 + P2.length + k, by simp; omega⟩
          have hr_eq : r.val = 1 + P1.length + k := by omega
          have heq1 : (x :: (P1 ++ pm.symm y :: P0))[r.val]'r.isLt =
              (x :: (P2 ++ pm.symm y :: P0))[r2.val]'r2.isLt := by
            trans (x :: (P1 ++ pm.symm y :: P0))[1 + P1.length + k]'(by simp; omega)
            · congr 1
            · exact hget_eq k hk
          have heq2 : (x :: (P1 ++ pm.symm y :: P0))[(r.val + 1) % (x :: (P1 ++ pm.symm y :: P0)).length]'(Nat.mod_lt _ (by simp)) =
              (x :: (P2 ++ pm.symm y :: P0))[(r2.val + 1) % (x :: (P2 ++ pm.symm y :: P0)).length]'(Nat.mod_lt _ (by simp)) := by
            by_cases hlast : k + 1 < 1 + P0.length
            · have hm1 : (r.val + 1) % (x :: (P1 ++ pm.symm y :: P0)).length = 1 + P1.length + (k + 1) := by
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              have hm2 : (r2.val + 1) % (x :: (P2 ++ pm.symm y :: P0)).length = 1 + P2.length + (k + 1) := by
                rw [Nat.mod_eq_of_lt (by dsimp [r2]; simp; omega)]; dsimp [r2]; omega
              trans (x :: (P1 ++ pm.symm y :: P0))[1 + P1.length + (k + 1)]'(by simp; omega)
              · congr 1
              · trans (x :: (P2 ++ pm.symm y :: P0))[1 + P2.length + (k + 1)]'(by simp; omega)
                · exact hget_eq (k + 1) hlast
                · congr 1; exact hm2.symm
            · have hm1 : (r.val + 1) % (x :: (P1 ++ pm.symm y :: P0)).length = 0 := by
                have : r.val + 1 = (x :: (P1 ++ pm.symm y :: P0)).length := by omega
                rw [this, Nat.mod_self]
              have hm2 : (r2.val + 1) % (x :: (P2 ++ pm.symm y :: P0)).length = 0 := by
                have : r2.val + 1 = (x :: (P2 ++ pm.symm y :: P0)).length := by dsimp [r2]; simp; omega
                rw [this, Nat.mod_self]
              trans (x :: (P1 ++ pm.symm y :: P0))[0]'(by simp)
              · congr 1
              · trans (x :: (P2 ++ pm.symm y :: P0))[0]'(by simp)
                · rfl
                · congr 1; exact hm2.symm
          have hne : xC2 d.edge ≠ 0 := (hxC2_iff d).mpr ⟨r2, Or.inr (h.trans (by dsimp; exact Prod.ext heq1 (congrArg pm heq2)))⟩
          exact hne hd2
  have hnot_P2 : ∀ d : Dart H, xC2 d.edge ≠ 0 → xC1 d.edge = 0 → d.tail ∈ K12 := by
    intro d hd2 hd1
    rcases (hxC2_iff d).mp hd2 with ⟨r, h | h⟩
    · by_cases hr0 : r.val = 0
      · exfalso
        have hne : xC1 d.edge ≠ 0 := (hxC1_iff d).mpr ⟨⟨0, by simp⟩, Or.inl (by
          have hreq : r = ⟨0, by simp⟩ := Fin.ext hr0
          rw [hreq] at h; exact h.trans (by dsimp; rfl))⟩
        exact hne hd1
      · by_cases hrt : r.val < 1 + P2.length
        · have hu : (x :: (P2 ++ pm.symm y :: P0))[r.val]'r.isLt ∈ P2 := huC2_P2 r (by omega) hrt
          rcases hd0 : d with ⟨⟨⟨u, w⟩, b⟩, _⟩
          rw [hd0] at h; dsimp at h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          cases b
          · exact Or.inr (Or.inr (Or.inr ⟨_, hu, Or.inl rfl⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨_, hu, Or.inr rfl⟩))
        · exfalso
          let k := r.val - (1 + P2.length)
          have hk : k < 1 + P0.length := by have := r.isLt; simp at this; omega
          have hne : xC1 d.edge ≠ 0 := (hxC1_iff d).mpr ⟨⟨1 + P1.length + k, by simp; omega⟩, Or.inl (by
            have hr_eq : r.val = 1 + P2.length + k := by omega
            have heq : (x :: (P2 ++ pm.symm y :: P0))[r.val]'r.isLt =
                (x :: (P1 ++ pm.symm y :: P0))[1 + P1.length + k]'(by simp; omega) := by
              trans (x :: (P2 ++ pm.symm y :: P0))[1 + P2.length + k]'(by simp; omega)
              · congr 1
              · exact (hget_eq k hk).symm
            exact h.trans (by dsimp; rw [heq]))⟩
          exact hne hd1
    · by_cases hr0 : r.val = 0
      · have h1lt : 1 < 1 + P2.length := by cases P2 with | nil => exact absurd rfl hP2_ne | cons _ _ => simp
        have hmod1 : (r.val + 1) % (x :: (P2 ++ pm.symm y :: P0)).length = 1 := by
          rw [hr0]; exact Nat.mod_eq_of_lt (by omega)
        let r1 : Fin (x :: (P2 ++ pm.symm y :: P0)).length := ⟨1, by simp⟩
        have hu1 : (x :: (P2 ++ pm.symm y :: P0))[r1.val]'r1.isLt ∈ P2 := huC2_P2 r1 (le_refl 1) h1lt
        have hreq : r = ⟨0, by simp⟩ := Fin.ext hr0
        rw [hreq] at h
        have hmod_eq : (x :: (P2 ++ pm.symm y :: P0))[(0 + 1) % (x :: (P2 ++ pm.symm y :: P0)).length]'(Nat.mod_lt _ (by simp)) =
            (x :: (P2 ++ pm.symm y :: P0))[r1.val]'r1.isLt := by
          have hidx : (0 + 1) % (x :: (P2 ++ pm.symm y :: P0)).length = r1.val := by dsimp [r1]; exact Nat.mod_eq_of_lt (by simp)
          simp only [hidx]
        change d.1.1 = (x, pm ((x :: (P2 ++ pm.symm y :: P0))[(0 + 1) % (x :: (P2 ++ pm.symm y :: P0)).length]'(Nat.mod_lt _ (by simp)))) at h
        rw [hmod_eq] at h
        rcases hd0 : d with ⟨⟨⟨u, w⟩, b⟩, _⟩
        rw [hd0] at h; dsimp at h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        cases b
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr ⟨_, hu1, Or.inr rfl⟩))
      · by_cases hrt : r.val < 1 + P2.length
        · have hu : (x :: (P2 ++ pm.symm y :: P0))[r.val]'r.isLt ∈ P2 := huC2_P2 r (by omega) hrt
          have hmod_lt : r.val + 1 < (x :: (P2 ++ pm.symm y :: P0)).length := by omega
          have hmod_eq : (r.val + 1) % (x :: (P2 ++ pm.symm y :: P0)).length = r.val + 1 := Nat.mod_eq_of_lt hmod_lt
          let rn : Fin (x :: (P2 ++ pm.symm y :: P0)).length := ⟨r.val + 1, hmod_lt⟩
          rcases hd0 : d with ⟨⟨⟨u, w⟩, b⟩, _⟩
          rw [hd0] at h; dsimp at h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          cases b
          · exact Or.inr (Or.inr (Or.inr ⟨_, hu, Or.inl rfl⟩))
          · by_cases hlast : r.val + 1 < 1 + P2.length
            · have hu' : (x :: (P2 ++ pm.symm y :: P0))[(r.val + 1) % (x :: (P2 ++ pm.symm y :: P0)).length]'(Nat.mod_lt _ (by simp)) ∈ P2 := by
                have h1 := huC2_P2 rn (by dsimp [rn]; omega) hlast
                have h2 : (x :: (P2 ++ pm.symm y :: P0))[(r.val + 1) % (x :: (P2 ++ pm.symm y :: P0)).length]'(Nat.mod_lt _ (by simp)) =
                    (x :: (P2 ++ pm.symm y :: P0))[rn.val]'rn.isLt := by congr 1
                rw [h2]; exact h1
              exact Or.inr (Or.inr (Or.inr ⟨_, hu', Or.inr rfl⟩))
            · have hwy : pm ((x :: (P2 ++ pm.symm y :: P0))[(r.val + 1) % (x :: (P2 ++ pm.symm y :: P0)).length]'(Nat.mod_lt _ (by simp))) = y := by
                have : (x :: (P2 ++ pm.symm y :: P0))[(r.val + 1) % (x :: (P2 ++ pm.symm y :: P0)).length]'(Nat.mod_lt _ (by simp)) =
                    (x :: (P2 ++ pm.symm y :: P0))[1 + P2.length]'htn2 := by
                  congr 1; rw [hmod_eq]; omega
                rw [this]; exact hwC2_t
              exact Or.inr (Or.inl (by dsimp [Dart.tail]; exact congrArg Sum.inr hwy))
        · exfalso
          let k := r.val - (1 + P2.length)
          have hk : k < 1 + P0.length := by have := r.isLt; simp at this; omega
          let r1 : Fin (x :: (P1 ++ pm.symm y :: P0)).length := ⟨1 + P1.length + k, by simp; omega⟩
          have hr_eq : r.val = 1 + P2.length + k := by omega
          have heq1 : (x :: (P2 ++ pm.symm y :: P0))[r.val]'r.isLt =
              (x :: (P1 ++ pm.symm y :: P0))[r1.val]'r1.isLt := by
            trans (x :: (P2 ++ pm.symm y :: P0))[1 + P2.length + k]'(by simp; omega)
            · congr 1
            · exact (hget_eq k hk).symm
          have heq2 : (x :: (P2 ++ pm.symm y :: P0))[(r.val + 1) % (x :: (P2 ++ pm.symm y :: P0)).length]'(Nat.mod_lt _ (by simp)) =
              (x :: (P1 ++ pm.symm y :: P0))[(r1.val + 1) % (x :: (P1 ++ pm.symm y :: P0)).length]'(Nat.mod_lt _ (by simp)) := by
            by_cases hlast : k + 1 < 1 + P0.length
            · have hm1 : (r.val + 1) % (x :: (P2 ++ pm.symm y :: P0)).length = 1 + P2.length + (k + 1) := by
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              have hm2 : (r1.val + 1) % (x :: (P1 ++ pm.symm y :: P0)).length = 1 + P1.length + (k + 1) := by
                rw [Nat.mod_eq_of_lt (by dsimp [r1]; simp; omega)]; dsimp [r1]; omega
              trans (x :: (P2 ++ pm.symm y :: P0))[1 + P2.length + (k + 1)]'(by simp; omega)
              · congr 1
              · trans (x :: (P1 ++ pm.symm y :: P0))[1 + P1.length + (k + 1)]'(by simp; omega)
                · exact (hget_eq (k + 1) hlast).symm
                · congr 1; exact hm2.symm
            · have hm1 : (r.val + 1) % (x :: (P2 ++ pm.symm y :: P0)).length = 0 := by
                have : r.val + 1 = (x :: (P2 ++ pm.symm y :: P0)).length := by omega
                rw [this, Nat.mod_self]
              have hm2 : (r1.val + 1) % (x :: (P1 ++ pm.symm y :: P0)).length = 0 := by
                have : r1.val + 1 = (x :: (P1 ++ pm.symm y :: P0)).length := by dsimp [r1]; simp; omega
                rw [this, Nat.mod_self]
              trans (x :: (P2 ++ pm.symm y :: P0))[0]'(by simp)
              · congr 1
              · trans (x :: (P1 ++ pm.symm y :: P0))[0]'(by simp)
                · rfl
                · congr 1; exact hm2.symm
          have hne : xC1 d.edge ≠ 0 := (hxC1_iff d).mpr ⟨r1, Or.inr (h.trans (by dsimp; exact Prod.ext heq1 (congrArg pm heq2)))⟩
          exact hne hd1
  have hD_rev_outside : ∀ d : Dart H, d.tail ∉ K12 → D (M.faceOf (Dart.rev d)) = D (M.faceOf d) := by
    intro d hd
    have hflip_same : xC1 d.edge ≠ 0 ↔ xC2 d.edge ≠ 0 :=
      ⟨fun h1 => by
         by_cases h2 : xC2 d.edge = 0
         · exact False.elim (hd (hnot_P1 d h1 h2))
         · exact h2,
       fun h2 => by
         by_cases h1 : xC1 d.edge = 0
         · exact False.elim (hd (hnot_P2 d h2 h1))
         · exact h1⟩
    have hneq_add1 : ∀ a b : ZMod 2, a ≠ b → a = b + 1 := by decide
    by_cases h1 : xC1 d.edge = 0
    · have h2 : xC2 d.edge = 0 := by by_contra hne; exact (hflip_same.mpr hne) h1
      simp only [D, hS1_rev0 d h1, hS2_rev0 d h2]
    · have h2 : xC2 d.edge ≠ 0 := hflip_same.mp h1
      have hr1 := hneq_add1 _ _ (hS1_rev1 d h1)
      have hr2 := hneq_add1 _ _ (hS2_rev1 d h2)
      have h2 : ∀ a b : ZMod 2, (a + 1) + (b + 1) = a + b := by decide
      simp only [D, hr1, hr2]; exact h2 _ _
  -- Similarly D is invariant under M.σ at any vertex v ∉ K12!
  have hD_sig_outside : ∀ d : Dart H, d.tail ∉ K12 → D (M.faceOf (M.σ d)) = D (M.faceOf d) := by
    intro d hd
    have hrev := hD_rev_outside d hd
    have hφ : M.faceOf (M.σ d) = M.faceOf (Dart.rev d) :=
      ((M.faceOf_eq_iff (Dart.rev d) (M.σ d)).mpr ⟨1, by simp [Dart.rev_rev]⟩).symm
    rw [hφ]; exact hrev
  -- Hence D is constant along any BipReachAvoiding H K12!
  have hD_same_tail : ∀ {v : U ⊕ W}, v ∉ K12 → ∀ d₁ d₂ : Dart H, d₁.tail = v → d₂.tail = v →
      D (M.faceOf d₁) = D (M.faceOf d₂) := by
    intro v hv d₁ d₂ hd1 hd2
    obtain ⟨m, _, _, _, _, hm_surj⟩ := sphereBipMap_sigma_orbit M d₁
    obtain ⟨r, _, hr_eq⟩ := hm_surj d₂ (hd2.trans hd1.symm)
    rw [← hr_eq]
    have hiter : ∀ k, ((M.σ^[k]) d₁).tail = v ∧ D (M.faceOf ((M.σ^[k]) d₁)) = D (M.faceOf d₁) := by
      intro k; induction k with
      | zero => exact ⟨hd1, rfl⟩
      | succ j ih =>
        rw [Function.iterate_succ_apply', M.tail_σ, ih.1]
        exact ⟨rfl, (hD_sig_outside _ (ih.1.symm ▸ hv)).trans ih.2⟩
    exact (hiter r).2.symm
  have hD_avoid : ∀ {v₁ v₂ : U ⊕ W}, BipReachAvoiding H K12 v₁ v₂ →
      ∀ d₁ d₂ : Dart H, d₁.tail = v₁ → d₂.tail = v₂ → D (M.faceOf d₁) = D (M.faceOf d₂) := by
    intro v₁ v₂ hreach
    induction hreach with
    | refl hv => exact fun d₁ d₂ hd1 hd2 ↦ hD_same_tail hv d₁ d₂ hd1 hd2
    | @stepU u w hprev hadj hw ih =>
      intro d₁ d₂ hd1 hd2
      have hu : Sum.inl u ∉ K12 := by cases hprev with | refl h => exact h | stepW _ _ h => exact h
      let duw : Dart H := ⟨((u, w), false), hadj⟩
      have h1 := ih d₁ duw hd1 rfl
      have h2 := hD_rev_outside duw hu
      have h3 := hD_same_tail hw (Dart.rev duw) d₂ rfl hd2
      exact h1.trans (h2.symm.trans h3)
    | @stepW u w hprev hadj hu ih =>
      intro d₁ d₂ hd1 hd2
      have hw : Sum.inr w ∉ K12 := by cases hprev with | refl h => exact h | stepU _ _ h => exact h
      let dwu : Dart H := ⟨((u, w), true), hadj⟩
      have h1 := ih d₁ dwu hd1 rfl
      have h2 := hD_rev_outside dwu hw
      have h3 := hD_same_tail hu (Dart.rev dwu) d₂ rfl hd2
      exact h1.trans (h2.symm.trans h3)
  -- D = dB at pm x (since Dart.rev d0 has tail Sum.inr (pm x) and xC1 d0 = xC2 d0 = 1!)
  have hpmx_not_K12 : Sum.inr (pm x) ∉ K12 := by
    rintro (h | h | ⟨u, hu, h | h⟩ | ⟨u, hu, h | h⟩)
    · cases h
    · exact hxy (Sum.inr.inj h)
    · cases h
    · exact (hP1_av u hu).1 (pm.injective (Sum.inr.inj h)).symm
    · cases h
    · exact (hP2_av u hu).1 (pm.injective (Sum.inr.inj h)).symm
  have hD_pmx : ∀ d : Dart H, d.tail = Sum.inr (pm x) → D (M.faceOf d) = dB := by
    intro d hd
    have hneq_add1 : ∀ a b : ZMod 2, a ≠ b → a = b + 1 := by decide
    have h1 : xC1 d0.edge ≠ 0 := (hxC1_x d0 rfl).mpr (Or.inl rfl)
    have h2 : xC2 d0.edge ≠ 0 := (hxC2_x d0 rfl).mpr (Or.inl rfl)
    have hrev : D (M.faceOf (Dart.rev d0)) = D (M.faceOf d0) := by
      have hr1 := hneq_add1 _ _ (hS1_rev1 d0 h1)
      have hr2 := hneq_add1 _ _ (hS2_rev1 d0 h2)
      have h2 : ∀ a b : ZMod 2, (a + 1) + (b + 1) = a + b := by decide
      simp only [D, hr1, hr2]; exact h2 _ _
    exact (hD_same_tail hpmx_not_K12 d (Dart.rev d0) hd rfl).trans (hrev.trans hD_d0)
  -- Every vertex in Arc B = {pm.symm y} ∪ P0 ∪ {pm x} is BipReachAvoiding H K12 from Sum.inr (pm x)!
  have hP0_not_K12 : ∀ u ∈ P0, Sum.inl u ∉ K12 ∧ Sum.inr (pm u) ∉ K12 := by
    intro u hu; constructor
    · rintro (h | h | ⟨v, hv, h | h⟩ | ⟨v, hv, h | h⟩)
      · exact (hP0_av u hu).1 (Sum.inl.inj h)
      · cases h
      · exact h01 u hu (Sum.inl.inj h ▸ hv)
      · cases h
      · exact h02 u hu (Sum.inl.inj h ▸ hv)
      · cases h
    · rintro (h | h | ⟨v, hv, h | h⟩ | ⟨v, hv, h | h⟩)
      · cases h
      · exact (hP0_av u hu).2 (pm.eq_symm_apply.mpr (Sum.inr.inj h))
      · cases h
      · exact h01 u hu (pm.injective (Sum.inr.inj h) ▸ hv)
      · cases h
      · exact h02 u hu (pm.injective (Sum.inr.inj h) ▸ hv)
  have hsy_not_K12 : Sum.inl (pm.symm y) ∉ K12 := by
    rintro (h | h | ⟨v, hv, h | h⟩ | ⟨v, hv, h | h⟩)
    · exact hxy (by have := congrArg pm (Sum.inl.inj h); simpa using this.symm)
    · cases h
    · exact (hP1_av v hv).2 (Sum.inl.inj h).symm
    · cases h
    · exact (hP2_av v hv).2 (Sum.inl.inj h).symm
    · cases h
  have hreach_P0_all : (∀ u ∈ P0, BipReachAvoiding H K12 (Sum.inr (pm x)) (Sum.inl u) ∧
        BipReachAvoiding H K12 (Sum.inr (pm x)) (Sum.inr (pm u))) ∧
      BipReachAvoiding H K12 (Sum.inr (pm x)) (Sum.inl (pm.symm y)) := by
    by_cases hP0_nil : P0 = []
    · refine ⟨fun u hu ↦ by simp [hP0_nil] at hu, ?_⟩
      exact BipReachAvoiding.stepW (BipReachAvoiding.refl hpmx_not_K12)
        (hP0.empty_adj (List.length_eq_zero_iff.mpr hP0_nil)) hsy_not_K12
    · have hpos : 0 < P0.length := List.length_pos_iff_ne_nil.mpr hP0_nil
      have hback : ∀ k (hk : k < P0.length),
          BipReachAvoiding H K12 (Sum.inr (pm x)) (Sum.inl (P0[P0.length - 1 - k]'(by omega))) ∧
          BipReachAvoiding H K12 (Sum.inr (pm x)) (Sum.inr (pm (P0[P0.length - 1 - k]'(by omega)))) := by
        intro k
        induction k with
        | zero =>
          intro hk
          have hmem : P0[P0.length - 1 - 0]'(by omega) ∈ P0 := List.getElem_mem _
          have hu : BipReachAvoiding H K12 (Sum.inr (pm x)) (Sum.inl (P0[P0.length - 1 - 0]'(by omega))) :=
            BipReachAvoiding.stepW (BipReachAvoiding.refl hpmx_not_K12) (hP0.last_adj hpos) (hP0_not_K12 _ hmem).1
          exact ⟨hu, BipReachAvoiding.stepU hu (hpm _) (hP0_not_K12 _ hmem).2⟩
        | succ j ih =>
          intro hk
          have hj : j < P0.length := by omega
          have hprev := (ih hj).2
          have hmem : P0[P0.length - 1 - (j + 1)]'(by omega) ∈ P0 := List.getElem_mem _
          have hadj_j := hP0.mid_adj (P0.length - 1 - (j + 1)) (by omega)
          have heq : P0[P0.length - 1 - (j + 1) + 1]'(by omega) = P0[P0.length - 1 - j]'(by omega) := by congr 1; omega
          rw [heq] at hadj_j
          have hu := BipReachAvoiding.stepW hprev hadj_j (hP0_not_K12 _ hmem).1
          exact ⟨hu, BipReachAvoiding.stepU hu (hpm _) (hP0_not_K12 _ hmem).2⟩
      refine ⟨fun u hu ↦ ?_, ?_⟩
      · rcases List.getElem_of_mem hu with ⟨i, hi, rfl⟩
        have heq : P0[P0.length - 1 - (P0.length - 1 - i)]'(by omega) = P0[i]'hi := by congr 1; omega
        simpa [heq] using hback (P0.length - 1 - i) (by omega)
      · have h0 := (hback (P0.length - 1) (by omega)).2
        have heq : P0[P0.length - 1 - (P0.length - 1)]'(by omega) = P0[0]'hpos := by congr 1; omega
        rw [heq] at h0
        exact BipReachAvoiding.stepW h0 (hP0.head_adj hpos) hsy_not_K12
  have hD_on_ArcB : (∀ u ∈ P0, (∀ d : Dart H, d.tail = Sum.inl u → D (M.faceOf d) = dB) ∧
        (∀ d : Dart H, d.tail = Sum.inr (pm u) → D (M.faceOf d) = dB)) ∧
      (∀ d : Dart H, d.tail = Sum.inl (pm.symm y) → D (M.faceOf d) = dB) := by
    refine ⟨fun u hu ↦ ⟨fun d hd ↦ ?_, fun d hd ↦ ?_⟩, fun d hd ↦ ?_⟩
    · exact (hD_avoid (hreach_P0_all.1 u hu).1 (Dart.rev d0) d rfl hd).symm.trans (hD_pmx (Dart.rev d0) rfl)
    · exact (hD_avoid (hreach_P0_all.1 u hu).2 (Dart.rev d0) d rfl hd).symm.trans (hD_pmx (Dart.rev d0) rfl)
    · exact (hD_avoid hreach_P0_all.2 (Dart.rev d0) d rfl hd).symm.trans (hD_pmx (Dart.rev d0) rfl)
  -- Helper: D = dB on any ear Q to z ∈ P0 and any ear P from w ∈ P0!
  have hD_Q : ∀ (Q : List U) (z : U), z ∈ P0 → AltChain H pm x (pm z) Q →
      (∀ u ∈ Q, u ≠ x ∧ u ≠ pm.symm y ∧ u ∉ P0 ∧ u ∉ P1 ∧ u ∉ P2) →
      ∀ u ∈ Q, ∀ d : Dart H, d.tail = Sum.inl u → D (M.faceOf d) = dB := by
    intro Q z hz hQ hQav u hu d hd
    have hQ_not_K12 : ∀ v ∈ Q, Sum.inl v ∉ K12 ∧ Sum.inr (pm v) ∉ K12 := by
      intro v hv; have hav := hQav v hv
      constructor
      · rintro (h | h | ⟨a, ha, h | h⟩ | ⟨a, ha, h | h⟩)
        · exact hav.1 (Sum.inl.inj h)
        · cases h
        · exact hav.2.2.2.1 (Sum.inl.inj h ▸ ha)
        · cases h
        · exact hav.2.2.2.2 (Sum.inl.inj h ▸ ha)
        · cases h
      · rintro (h | h | ⟨a, ha, h | h⟩ | ⟨a, ha, h | h⟩)
        · cases h
        · exact hav.2.1 (pm.eq_symm_apply.mpr (Sum.inr.inj h))
        · cases h
        · exact hav.2.2.2.1 (pm.injective (Sum.inr.inj h) ▸ ha)
        · cases h
        · exact hav.2.2.2.2 (pm.injective (Sum.inr.inj h) ▸ ha)
    have hQ_ne : Q ≠ [] := List.ne_nil_of_mem hu
    have hpos : 0 < Q.length := List.length_pos_iff_ne_nil.mpr hQ_ne
    have hreach_Q : ∀ k (hk : k < Q.length),
        BipReachAvoiding H K12 (Sum.inr (pm z)) (Sum.inl (Q[Q.length - 1 - k]'(by omega))) ∧
        BipReachAvoiding H K12 (Sum.inr (pm z)) (Sum.inr (pm (Q[Q.length - 1 - k]'(by omega)))) := by
      intro k; induction k with
      | zero =>
        intro hk
        have hmem : Q[Q.length - 1 - 0]'(by omega) ∈ Q := List.getElem_mem _
        have hr := BipReachAvoiding.stepW (BipReachAvoiding.refl (hP0_not_K12 z hz).2) (hQ.last_adj hpos) (hQ_not_K12 _ hmem).1
        exact ⟨hr, BipReachAvoiding.stepU hr (hpm _) (hQ_not_K12 _ hmem).2⟩
      | succ j ih =>
        intro hk
        have hprev := (ih (by omega)).2
        have hmem : Q[Q.length - 1 - (j + 1)]'(by omega) ∈ Q := List.getElem_mem _
        have hadj_j := hQ.mid_adj (Q.length - 1 - (j + 1)) (by omega)
        have heq : Q[Q.length - 1 - (j + 1) + 1]'(by omega) = Q[Q.length - 1 - j]'(by omega) := by congr 1; omega
        rw [heq] at hadj_j
        have hr := BipReachAvoiding.stepW hprev hadj_j (hQ_not_K12 _ hmem).1
        exact ⟨hr, BipReachAvoiding.stepU hr (hpm _) (hQ_not_K12 _ hmem).2⟩
    rcases List.getElem_of_mem hu with ⟨i, hi, rfl⟩
    have heq : Q[Q.length - 1 - (Q.length - 1 - i)]'(by omega) = Q[i]'hi := by congr 1; omega
    have hru : BipReachAvoiding H K12 (Sum.inr (pm z)) (Sum.inl (Q[i]'hi)) := by
      simpa [heq] using (hreach_Q (Q.length - 1 - i) (by omega)).1
    let dz : Dart H := ⟨((z, pm z), true), hpm z⟩
    exact (hD_avoid hru dz d rfl hd).symm.trans ((hD_on_ArcB.1 z hz).2 dz rfl)
  have hD_P : ∀ (P : List U) (w : U), w ∈ P0 → AltChain H pm w y P →
      (∀ u ∈ P, u ≠ x ∧ u ≠ pm.symm y ∧ u ∉ P0 ∧ u ∉ P1 ∧ u ∉ P2) →
      ∀ u ∈ P, ∀ d : Dart H, d.tail = Sum.inl u → D (M.faceOf d) = dB := by
    intro P w hw hP hPav u hu d hd
    have hP_not_K12 : ∀ v ∈ P, Sum.inl v ∉ K12 ∧ Sum.inr (pm v) ∉ K12 := by
      intro v hv; have hav := hPav v hv
      constructor
      · rintro (h | h | ⟨a, ha, h | h⟩ | ⟨a, ha, h | h⟩)
        · exact hav.1 (Sum.inl.inj h)
        · cases h
        · exact hav.2.2.2.1 (Sum.inl.inj h ▸ ha)
        · cases h
        · exact hav.2.2.2.2 (Sum.inl.inj h ▸ ha)
        · cases h
      · rintro (h | h | ⟨a, ha, h | h⟩ | ⟨a, ha, h | h⟩)
        · cases h
        · exact hav.2.1 (pm.eq_symm_apply.mpr (Sum.inr.inj h))
        · cases h
        · exact hav.2.2.2.1 (pm.injective (Sum.inr.inj h) ▸ ha)
        · cases h
        · exact hav.2.2.2.2 (pm.injective (Sum.inr.inj h) ▸ ha)
    have hP_ne : P ≠ [] := List.ne_nil_of_mem hu
    have hpos : 0 < P.length := List.length_pos_iff_ne_nil.mpr hP_ne
    have h1 := BipReachAvoiding.stepU (BipReachAvoiding.refl (hP0_not_K12 w hw).1)
      (by rw [List.head_eq_getElem_zero]; exact hP.head_adj hpos) (hP_not_K12 _ (List.head_mem hP_ne)).2
    have h2 := altChain_bipReachAvoiding hpm hP hP_ne K12 hP_not_K12 u hu
    let dw : Dart H := ⟨((w, pm w), false), hpm w⟩
    have hdw_eq := hD_avoid h1 dw ⟨((P.head hP_ne, pm (P.head hP_ne)), true), hpm _⟩ rfl rfl
    have hu_eq := hD_avoid h2 ⟨((P.head hP_ne, pm (P.head hP_ne)), true), hpm _⟩ d rfl hd
    exact hu_eq.symm.trans (hdw_eq.symm.trans ((hD_on_ArcB.1 w hw).1 dw rfl))
  -- Step 5: Apply mccuaig_lemma44_xy to C02 on side s1 (the side containing P1)!
  refine ⟨D, dB, hD_Q, hD_P, ?_⟩
  have hL44 := mccuaig_lemma44_xy hbr M pm hpm _ hn2 _ ht1_2 htn2 _ _ huC2_inj hwC2_inj
    (fun _ ↦ rfl) hadj2
    (by
      have ht : pm ((x :: (P2 ++ pm.symm y :: P0))[1 + P2.length]'htn2) = y := hwC2_t
      simpa [ht] using hnonadj)
    (by
      have ht : pm ((x :: (P2 ++ pm.symm y :: P0))[1 + P2.length]'htn2) = y := hwC2_t
      simpa [ht] using hnc) xC2 hxC2_iff S2 hS2_rev0 hS2_rev1 hS2_avoid s1
  have hnot_eq_dB : s2 + s1 ≠ dB := by
    intro heq
    have h1 : (0 : ZMod 2) = 1 := by
      have heq' : s2 + s1 = s2 + s1 + 1 := heq
      have h2 := congrArg (fun z : ZMod 2 => z - (s2 + s1)) heq'
      simpa using h2
    exact absurd h1 (by decide)
  rcases hL44 with ⟨i, j, L, hi1, hit, hj, hL, hL_avC2, hL_S2, hL_nil⟩ |
                   ⟨i, j, L, hit, hj1, hjt, hL, hL_avC2, hL_S2, hL_nil⟩
  · -- Case 1: Forward on C02: v_b = uC2 i ∈ P2, wC2 j ∈ {pm u | u ∈ P0} ∪ {pm x}, S2 = s1!
    have hvb : (x :: P2 ++ pm.symm y :: P0)[i.val]'i.isLt ∈ P2 := huC2_P2 i hi1 hit
    have hwj_mem : (x :: P2 ++ pm.symm y :: P0)[j.val]'j.isLt = x ∨
        (x :: P2 ++ pm.symm y :: P0)[j.val]'j.isLt ∈ P0 := huC2_P0x j hj
    have hL_av_P02 : ∀ u ∈ L, u ≠ x ∧ u ≠ pm.symm y ∧ u ∉ P0 ∧ u ∉ P2 := by
      intro u hu
      have hne : ∀ r : Fin (x :: P2 ++ pm.symm y :: P0).length, u ≠ (x :: P2 ++ pm.symm y :: P0)[r.val]'r.isLt := hL_avC2 u hu
      have hnot : ¬ (u = x ∨ u = pm.symm y ∨ u ∈ P0 ∨ u ∈ P2) := fun h ↦ by
        rcases (huC2_mem u).mpr h with ⟨r, rfl⟩; exact hne r rfl
      push Not at hnot; exact hnot
    -- Prove L MUST hit P1!
    have hhit : ∃ u ∈ L, u ∈ P1 := by
      by_contra hno
      push Not at hno
      -- If L avoids P1, then L avoids ALL of K1!
      have hL_not_K1 : ∀ u ∈ L, Sum.inl u ∉ K1 ∧ Sum.inr (pm u) ∉ K1 := by
        intro u hu; have hav := hL_av_P02 u hu
        constructor <;> rintro ⟨v, hv, h | h⟩
        · have : u = v := Sum.inl.inj h; subst this
          rcases hv with rfl | rfl | h0 | h1
          · exact hav.1 rfl
          · exact hav.2.1 rfl
          · exact hav.2.2.1 h0
          · exact hno u hu h1
        · cases h
        · cases h
        · have : u = v := pm.injective (Sum.inr.inj h); subst this
          rcases hv with rfl | rfl | h0 | h1
          · exact hav.1 rfl
          · exact hav.2.1 rfl
          · exact hav.2.2.1 h0
          · exact hno u hu h1
      -- Get a dart d_end with tail Sum.inr (wC2 j) having S1 = s2 AND S2 = s1 → D = s2 + s1 ≠ dB, contradiction!
      have hD_wj : ∀ d : Dart H, d.tail = Sum.inr (pm ((x :: P2 ++ pm.symm y :: P0)[j.val]'j.isLt)) → D (M.faceOf d) = dB := by
        rcases hwj_mem with hxj | hp0j
        · rw [hxj]; exact hD_pmx
        · exact (hD_on_ArcB.1 _ hp0j).2
      by_cases hLnil : L = []
      · obtain ⟨d, hd_eq, hd_S2⟩ := hL_nil hLnil
        have hd_nC1 : xC1 d.edge = 0 := by
          by_contra hne
          rcases (hxC1_iff d).mp hne with ⟨r, hr | hr⟩ <;>
          · rw [hd_eq] at hr; rcases Prod.mk.inj hr with ⟨hu_eq, _⟩
            have := (huC1_mem _).mp ⟨r, hu_eq⟩
            rcases this with h | h | h | h
            · exact (hP2_av _ hvb).1 h
            · exact (hP2_av _ hvb).2 h
            · exact h02 _ h hvb
            · exact h12 _ h hvb
        have hd_nC2 : xC2 d.edge = 0 := by
          by_contra hne
          rcases (hxC2_iff d).mp hne with ⟨r, hr | hr⟩
          · rw [hd_eq] at hr; rcases Prod.mk.inj hr with ⟨hu_eq, hw_eq⟩
            have hri : i = r := huC2_inj hu_eq
            have hrj : j = r := hwC2_inj hw_eq
            have : i.val = j.val := congrArg Fin.val (hri.trans hrj.symm)
            omega
          · rw [hd_eq] at hr; rcases Prod.mk.inj hr with ⟨hu_eq, hw_eq⟩
            have hri : i = r := huC2_inj hu_eq
            have hrj : j = ⟨(r.val + 1) % _, Nat.mod_lt _ (by omega)⟩ := hwC2_inj hw_eq
            have hjval : j.val = (i.val + 1) % (x :: P2 ++ pm.symm y :: P0).length := by
              rw [← hri] at hrj; exact congrArg Fin.val hrj
            have hmod : (i.val + 1) % (x :: P2 ++ pm.symm y :: P0).length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            rw [hmod] at hjval; omega
        let du : Dart H := ⟨(( (x :: P2 ++ pm.symm y :: P0)[i.val]'i.isLt, pm ((x :: P2 ++ pm.symm y :: P0)[j.val]'j.isLt)), false), by
          rw [← hd_eq]; exact d.2⟩
        have hS1_du : S1 (M.faceOf (Dart.rev du)) = s2 := by
          have h1 := hS1_on_P2 _ hvb du rfl
          have h2 : xC1 du.edge = 0 := by
            have : du.edge = d.edge := by simp [Dart.edge, du, hd_eq]
            rw [this]; exact hd_nC1
          rw [hS1_rev0 du h2]; exact h1
        have hS2_du : S2 (M.faceOf (Dart.rev du)) = s1 := by
          have h2 : xC2 du.edge = 0 := by
            have : du.edge = d.edge := by simp [Dart.edge, du, hd_eq]
            rw [this]; exact hd_nC2
          rcases hd0 : d with ⟨⟨⟨u', w'⟩, b'⟩, _⟩
          rw [hd0] at hd_eq hd_S2; dsimp at hd_eq; rcases Prod.mk.inj hd_eq with ⟨rfl, rfl⟩
          cases b'
          · rw [hS2_rev0 du h2]; exact hd_S2
          · exact hd_S2
        have hD_eq : D (M.faceOf (Dart.rev du)) = s2 + s1 := by simp [D, hS1_du, hS2_du]
        exact hnot_eq_dB (hD_eq.symm.trans (hD_wj (Dart.rev du) rfl))
      · have hpos : 0 < L.length := List.length_pos_iff_ne_nil.mpr hLnil
        have hL_last_mem : L[L.length - 1]'(by omega) ∈ L := List.getElem_mem _
        let d_last : Dart H := ⟨((L[L.length - 1]'(by omega), pm ((x :: P2 ++ pm.symm y :: P0)[j.val]'j.isLt)), false), hL.last_adj hpos⟩
        have hS1_last : S1 (M.faceOf d_last) = s2 := by
          have h1 := BipReachAvoiding.stepU (BipReachAvoiding.refl (hP2_not_K1 _ hvb).1)
            (by rw [List.head_eq_getElem_zero]; exact hL.head_adj hpos) (hL_not_K1 _ (List.head_mem hLnil)).2
          have h2 := altChain_bipReachAvoiding hpm hL hLnil K1 hL_not_K1 _ hL_last_mem
          let dvb : Dart H := ⟨((_, pm _), false), hpm ((x :: P2 ++ pm.symm y :: P0)[i.val]'i.isLt)⟩
          have e1 := hS1_avoid K1 hK1_cov h1 dvb ⟨((L.head hLnil, pm (L.head hLnil)), true), hpm _⟩ rfl rfl
          have e2 := hS1_avoid K1 hK1_cov h2 ⟨((L.head hLnil, pm (L.head hLnil)), true), hpm _⟩ d_last rfl rfl
          exact e2.symm.trans (e1.symm.trans (hS1_on_P2 _ hvb dvb rfl))
        have hS2_last : S2 (M.faceOf d_last) = s1 := hL_S2 _ hL_last_mem d_last rfl
        have hd_nC1 : xC1 d_last.edge = 0 := by
          by_contra hne; exact (hL_not_K1 _ hL_last_mem).1 (hK1_cov d_last hne)
        have hd_nC2 : xC2 d_last.edge = 0 := by
          by_contra hne
          have hmem := hK2_cov d_last hne
          rcases hmem with ⟨v, hv, h | h⟩
          · have : L[L.length - 1]'(by omega) = v := Sum.inl.inj h
            rw [← this] at hv
            have hav := hL_av_P02 _ hL_last_mem
            rcases hv with h' | h' | h' | h'
            · exact hav.1 h'
            · exact hav.2.1 h'
            · exact hav.2.2.1 h'
            · exact hav.2.2.2 h'
          · cases h
        have hD_eq : D (M.faceOf (Dart.rev d_last)) = s2 + s1 := by
          simp only [D, hS1_rev0 d_last hd_nC1, hS2_rev0 d_last hd_nC2, hS1_last, hS2_last]
        exact hnot_eq_dB (hD_eq.symm.trans (hD_wj (Dart.rev d_last) rfl))
    -- Truncate L at its FIRST hit a ∈ P1 → Backward ear v_b ∈ P2 → pm a (a ∈ P1) with D ≠ dB!
    obtain ⟨a, L', haP1, _, hL', hL'_sub, hL'_noP1⟩ := altChain_truncate_at_list hL hhit
    right
    refine ⟨_, a, L', hvb, haP1, hL', fun u hu ↦ ?_, fun u hu d hd ↦ ?_⟩
    · have hav := hL_av_P02 u (hL'_sub u hu)
      exact ⟨hav.1, hav.2.1, hav.2.2.1, hL'_noP1 u hu, hav.2.2.2⟩
    · -- S1 = s2 (via reachability from v_b ∈ P2 along L' avoiding K1) and S2 = s1 (from hL_S2)!
      have hS2_u : S2 (M.faceOf d) = s1 := hL_S2 u (hL'_sub u hu) d hd
      have hL'_not_K1 : ∀ v ∈ L', Sum.inl v ∉ K1 ∧ Sum.inr (pm v) ∉ K1 := by
        intro v hv; have hav := hL_av_P02 v (hL'_sub v hv)
        constructor <;> rintro ⟨w, hw, h | h⟩
        · have : v = w := Sum.inl.inj h; subst this
          rcases hw with rfl | rfl | h0 | h1
          · exact hav.1 rfl
          · exact hav.2.1 rfl
          · exact hav.2.2.1 h0
          · exact hL'_noP1 v hv h1
        · cases h
        · cases h
        · have : v = w := pm.injective (Sum.inr.inj h); subst this
          rcases hw with rfl | rfl | h0 | h1
          · exact hav.1 rfl
          · exact hav.2.1 rfl
          · exact hav.2.2.1 h0
          · exact hL'_noP1 v hv h1
      have hL'_ne : L' ≠ [] := List.ne_nil_of_mem hu
      have hpos : 0 < L'.length := List.length_pos_iff_ne_nil.mpr hL'_ne
      have h1 := BipReachAvoiding.stepU (BipReachAvoiding.refl (hP2_not_K1 _ hvb).1)
        (by rw [List.head_eq_getElem_zero]; exact hL'.head_adj hpos) (hL'_not_K1 _ (List.head_mem hL'_ne)).2
      have h2 := altChain_bipReachAvoiding hpm hL' hL'_ne K1 hL'_not_K1 u hu
      let dvb : Dart H := ⟨((_, pm _), false), hpm ((x :: P2 ++ pm.symm y :: P0)[i.val]'i.isLt)⟩
      have e1 := hS1_avoid K1 hK1_cov h1 dvb ⟨((L'.head hL'_ne, pm (L'.head hL'_ne)), true), hpm _⟩ rfl rfl
      have e2 := hS1_avoid K1 hK1_cov h2 ⟨((L'.head hL'_ne, pm (L'.head hL'_ne)), true), hpm _⟩ d rfl hd
      have hS1_u : S1 (M.faceOf d) = s2 := e2.symm.trans (e1.symm.trans (hS1_on_P2 _ hvb dvb rfl))
      have hD_u : D (M.faceOf d) = s2 + s1 := by simp [D, hS1_u, hS2_u]
      rw [hD_u]; exact hnot_eq_dB
  · -- Case 2: Backward on C02: uC2 i ∈ {pm.symm y} ∪ P0, v_b = uC2 j ∈ P2, S2 = s1!
    have hvb : (x :: P2 ++ pm.symm y :: P0)[j.val]'j.isLt ∈ P2 := huC2_P2 j hj1 hjt
    have hui_mem : (x :: P2 ++ pm.symm y :: P0)[i.val]'i.isLt = pm.symm y ∨
        (x :: P2 ++ pm.symm y :: P0)[i.val]'i.isLt ∈ P0 := huC2_P0 i hit
    have hL_av_P02 : ∀ u ∈ L, u ≠ x ∧ u ≠ pm.symm y ∧ u ∉ P0 ∧ u ∉ P2 := by
      intro u hu
      have hne : ∀ r : Fin (x :: P2 ++ pm.symm y :: P0).length, u ≠ (x :: P2 ++ pm.symm y :: P0)[r.val]'r.isLt := hL_avC2 u hu
      have hnot : ¬ (u = x ∨ u = pm.symm y ∨ u ∈ P0 ∨ u ∈ P2) := fun h ↦ by
        rcases (huC2_mem u).mpr h with ⟨r, rfl⟩; exact hne r rfl
      push Not at hnot; exact hnot
    -- Prove L MUST hit P1!
    have hhit : ∃ u ∈ L, u ∈ P1 := by
      by_contra hno
      push Not at hno
      have hL_not_K1 : ∀ u ∈ L, Sum.inl u ∉ K1 ∧ Sum.inr (pm u) ∉ K1 := by
        intro u hu; have hav := hL_av_P02 u hu
        constructor <;> rintro ⟨v, hv, h | h⟩
        · have : u = v := Sum.inl.inj h; subst this
          rcases hv with rfl | rfl | h0 | h1
          · exact hav.1 rfl
          · exact hav.2.1 rfl
          · exact hav.2.2.1 h0
          · exact hno u hu h1
        · cases h
        · cases h
        · have : u = v := pm.injective (Sum.inr.inj h); subst this
          rcases hv with rfl | rfl | h0 | h1
          · exact hav.1 rfl
          · exact hav.2.1 rfl
          · exact hav.2.2.1 h0
          · exact hno u hu h1
      have hD_ui : ∀ d : Dart H, d.tail = Sum.inl ((x :: P2 ++ pm.symm y :: P0)[i.val]'i.isLt) → D (M.faceOf d) = dB := by
        rcases hui_mem with hsyi | hp0i
        · rw [hsyi]; exact hD_on_ArcB.2
        · exact (hD_on_ArcB.1 _ hp0i).1
      by_cases hLnil : L = []
      · obtain ⟨d, hd_eq, hd_S2⟩ := hL_nil hLnil
        have hd_nC1 : xC1 d.edge = 0 := by
          by_contra hne
          rcases (hxC1_iff d).mp hne with ⟨r, hr | hr⟩ <;>
          · rw [hd_eq] at hr; rcases Prod.mk.inj hr with ⟨_, hw_eq⟩
            have := (huC1_mem _).mp ⟨_, pm.injective hw_eq⟩
            rcases this with h | h | h | h
            · exact (hP2_av _ hvb).1 h
            · exact (hP2_av _ hvb).2 h
            · exact h02 _ h hvb
            · exact h12 _ h hvb
        have hd_nC2 : xC2 d.edge = 0 := by
          by_contra hne
          rcases (hxC2_iff d).mp hne with ⟨r, hr | hr⟩
          · rw [hd_eq] at hr; rcases Prod.mk.inj hr with ⟨hu_eq, hw_eq⟩
            have hri : i = r := huC2_inj hu_eq
            have hrj : j = r := hwC2_inj hw_eq
            have : i.val = j.val := congrArg Fin.val (hri.trans hrj.symm)
            omega
          · rw [hd_eq] at hr; rcases Prod.mk.inj hr with ⟨hu_eq, hw_eq⟩
            have hri : i = r := huC2_inj hu_eq
            have hrj : j = ⟨(r.val + 1) % _, Nat.mod_lt _ (by omega)⟩ := hwC2_inj hw_eq
            have hjval : j.val = (i.val + 1) % (x :: P2 ++ pm.symm y :: P0).length := by
              rw [← hri] at hrj; exact congrArg Fin.val hrj
            by_cases hlt_n : i.val + 1 < (x :: P2 ++ pm.symm y :: P0).length
            · rw [Nat.mod_eq_of_lt hlt_n] at hjval; omega
            · have : i.val + 1 = (x :: P2 ++ pm.symm y :: P0).length := by omega
              rw [this, Nat.mod_self] at hjval; omega
        let du : Dart H := ⟨(((x :: P2 ++ pm.symm y :: P0)[i.val]'i.isLt, pm ((x :: P2 ++ pm.symm y :: P0)[j.val]'j.isLt)), false), by
          rw [← hd_eq]; exact d.2⟩
        have hS1_du : S1 (M.faceOf du) = s2 := by
          have h1 : S1 (M.faceOf (Dart.rev du)) = s2 := by
            let dvb : Dart H := ⟨((_, pm _), false), hpm ((x :: P2 ++ pm.symm y :: P0)[j.val]'j.isLt)⟩
            have hreach : BipReachAvoiding H K1 (Sum.inl ((x :: P2 ++ pm.symm y :: P0)[j.val]'j.isLt))
                (Sum.inr (pm ((x :: P2 ++ pm.symm y :: P0)[j.val]'j.isLt))) :=
              BipReachAvoiding.stepU (BipReachAvoiding.refl (hP2_not_K1 _ hvb).1) (hpm _) (hP2_not_K1 _ hvb).2
            exact (hS1_avoid K1 hK1_cov hreach dvb (Dart.rev du) rfl rfl).symm.trans (hS1_on_P2 _ hvb dvb rfl)
          have h2 : xC1 du.edge = 0 := by
            have : du.edge = d.edge := by simp [Dart.edge, du, hd_eq]
            rw [this]; exact hd_nC1
          rw [← hS1_rev0 du h2]; exact h1
        have hS2_du : S2 (M.faceOf du) = s1 := by
          have h2 : xC2 du.edge = 0 := by
            have : du.edge = d.edge := by simp [Dart.edge, du, hd_eq]
            rw [this]; exact hd_nC2
          rcases hd0 : d with ⟨⟨⟨u', w'⟩, b'⟩, _⟩
          rw [hd0] at hd_eq hd_S2; dsimp at hd_eq; rcases Prod.mk.inj hd_eq with ⟨rfl, rfl⟩
          cases b'
          · exact hd_S2
          · rw [← hS2_rev0 du h2]; exact hd_S2
        have hD_eq : D (M.faceOf du) = s2 + s1 := by simp [D, hS1_du, hS2_du]
        exact hnot_eq_dB (hD_eq.symm.trans (hD_ui du rfl))
      · have hpos : 0 < L.length := List.length_pos_iff_ne_nil.mpr hLnil
        have hL_hd_mem : L[0]'hpos ∈ L := List.getElem_mem hpos
        let d_first : Dart H := ⟨(((x :: P2 ++ pm.symm y :: P0)[i.val]'i.isLt, pm (L[0]'hpos)), false), hL.head_adj hpos⟩
        have hS1_first : S1 (M.faceOf (Dart.rev d_first)) = s2 := by
          have hL_last_mem : L[L.length - 1]'(by omega) ∈ L := List.getElem_mem _
          have h1 := altChain_bipReachAvoiding hpm hL hLnil K1 hL_not_K1 _ hL_last_mem
          have h2 := BipReachAvoiding.stepU h1 (hL.last_adj hpos) (hP2_not_K1 _ hvb).2
          have h3 := BipReachAvoiding.stepW h2 (hpm _) (hP2_not_K1 _ hvb).1
          let dvb : Dart H := ⟨((_, pm _), false), hpm ((x :: P2 ++ pm.symm y :: P0)[j.val]'j.isLt)⟩
          have e1 := hS1_avoid K1 hK1_cov h3 (Dart.rev d_first) dvb (by simp [d_first, Dart.rev, Dart.tail, List.head_eq_getElem_zero]) rfl
          exact e1.trans (hS1_on_P2 _ hvb dvb rfl)
        have hS2_first : S2 (M.faceOf (Dart.rev d_first)) = s1 := by
          let d_hd : Dart H := ⟨((L[0]'hpos, pm (L[0]'hpos)), false), hpm _⟩
          have h1 := hL_S2 _ hL_hd_mem d_hd rfl
          have h2 : xC2 d_hd.edge = 0 := by
            by_contra hne
            rcases hK2_cov d_hd hne with ⟨v, hv, h | h⟩
            · have : L[0]'hpos = v := Sum.inl.inj h
              rw [← this] at hv; have hav := hL_av_P02 _ hL_hd_mem
              rcases hv with h' | h' | h' | h'
              · exact hav.1 h'
              · exact hav.2.1 h'
              · exact hav.2.2.1 h'
              · exact hav.2.2.2 h'
            · cases h
          have hreach : BipReachAvoiding H K2 (Sum.inr (pm (L[0]'hpos))) (Sum.inr (pm (L[0]'hpos))) :=
            BipReachAvoiding.refl (by
              rintro ⟨v, hv, h | h⟩
              · cases h
              · have : L[0]'hpos = v := pm.injective (Sum.inr.inj h)
                rw [← this] at hv; have hav := hL_av_P02 _ hL_hd_mem
                rcases hv with h' | h' | h' | h'
                · exact hav.1 h'
                · exact hav.2.1 h'
                · exact hav.2.2.1 h'
                · exact hav.2.2.2 h')
          exact (hS2_avoid K2 hK2_cov hreach (Dart.rev d_first) (Dart.rev d_hd) rfl rfl).trans
            ((hS2_rev0 d_hd h2).trans h1)
        have hd_nC1 : xC1 d_first.edge = 0 := by
          by_contra hne
          have hne_rev : xC1 (Dart.rev d_first).edge ≠ 0 := hne
          exact (hL_not_K1 _ hL_hd_mem).2 (hK1_cov (Dart.rev d_first) hne_rev)
        have hd_nC2 : xC2 d_first.edge = 0 := by
          by_contra hne
          have hne_rev : xC2 (Dart.rev d_first).edge ≠ 0 := hne
          rcases hK2_cov (Dart.rev d_first) hne_rev with ⟨v, hv, h | h⟩
          · cases h
          · have : L[0]'hpos = v := pm.injective (Sum.inr.inj h)
            rw [← this] at hv; have hav := hL_av_P02 _ hL_hd_mem
            rcases hv with h' | h' | h' | h'
            · exact hav.1 h'
            · exact hav.2.1 h'
            · exact hav.2.2.1 h'
            · exact hav.2.2.2 h'
        have hD_eq : D (M.faceOf d_first) = s2 + s1 := by
          simp only [D, ← hS1_rev0 d_first hd_nC1, ← hS2_rev0 d_first hd_nC2, hS1_first, hS2_first]
        exact hnot_eq_dB (hD_eq.symm.trans (hD_ui d_first rfl))
    -- Take suffix of L after its LAST hit a ∈ P1 → Forward ear a ∈ P1 → pm v_b (v_b ∈ P2)!
    -- (Inline last-hit suffix so we don't depend on private altChain_suffix_after_last_hit.)
    let S_idx : Finset ℕ := (Finset.range L.length).filter (fun k ↦ ∃ hk : k < L.length, L[k]'hk ∈ P1)
    have hSne : S_idx.Nonempty := by
      obtain ⟨u, huL, huP1⟩ := hhit
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp huL
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hk, huP1⟩⟩
    let i₀ := S_idx.max' hSne
    obtain ⟨hi₀_lt, hi₀_P1⟩ := (Finset.mem_filter.mp (S_idx.max'_mem hSne)).2
    let a := L[i₀]'hi₀_lt
    have haL : a ∈ L := List.getElem_mem hi₀_lt
    have hidx : L.idxOf a = i₀ := by
      have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem haL)
      exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hL.nodup)
        (a₁ := ⟨L.idxOf a, List.idxOf_lt_length_of_mem haL⟩) (a₂ := ⟨i₀, hi₀_lt⟩) h1)
    obtain ⟨_, hL2⟩ := altChain_split hL haL
    left
    refine ⟨a, _, L.drop (L.idxOf a + 1), hi₀_P1, hvb, hL2, fun u hu ↦ ?_⟩
    have huL : u ∈ L := List.mem_of_mem_drop hu
    have hav := hL_av_P02 u huL
    have hu_not_P1 : u ∉ P1 := fun huP1 ↦ by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
      rw [List.length_drop] at hk
      rw [List.getElem_drop] at huP1
      have hkL : L.idxOf a + 1 + k < L.length := by omega
      have hkS : L.idxOf a + 1 + k ∈ S_idx := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkL, hkL, huP1⟩
      have hle : L.idxOf a + 1 + k ≤ i₀ := S_idx.le_max' _ hkS
      omega
    exact ⟨hav.1, hav.2.1, hav.2.2.1, hu_not_P1, hav.2.2.2⟩

end Case5GeneralPart17

end MathLean.Erdos151.D5.BicBoth
